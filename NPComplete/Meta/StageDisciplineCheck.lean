module

public meta import Lean.Elab.Command
public meta import NPComplete.Meta.StageDiscipline
public meta import NPComplete.Meta.ApiLayerCheck

/-!
# Checker for the stage discipline

`#check_stage_discipline ns A B` checks every declaration of the current module whose name lies
under namespace `A` or `B`; `#check_stage_discipline all` checks every declaration of the current
module.  Each such declaration must carry exactly one of the tags of
`StageDiscipline.lean`, and the tag decides what it may mention.

* `stage_layout` and `stage_impl` declarations are not restricted: they are the places that own the
  register numbers and the raw semantics.
* `stage_contract` declarations are the published contracts of an implementation.  The statement
  is checked like a boundary; the proof of a lemma is free.  A contract that is a definition (a
  bundled stage) is judged by its data: the proofs it carries are not read.
* `stage_boundary` declarations (facts, programs written against a layout, compositions) are
  checked in the type and in the body.  The body of a lemma is read in full; the proofs that a
  definition carries are not.

A checked declaration must not
1. contain a register number: a numeric literal as the register of `Expr.reg`, as the target of
   `Program.assign`, `Program.lookup` and `Program.scanList`, as the whole address of
   `Program.assignInd` or `Expr.regInd`, or as the argument of a `Store`.  Data values (`.const 2`),
   iteration counts and numbers elsewhere are allowed;
2. mention `writeReg`, `emptyStore`, `bitInputStore`, an unfolding lemma of the evaluation function
   (`eval_seq` and the like), a raw contract entry (`StageSpec.assign`, `LayoutSpec.of_direct`, ...), build a `Store` by a lambda, or pass a closed `Store` to a function;
3. mention a `stage_impl` or `stage_adapter` declaration, or an in-scope declaration that carries no
   tag;
4. mention a raw constructor or a raw-constructor entry, even with layout roles as arguments: a raw
   constructor is a program builder that takes register numbers as `ℕ` (marked `stage_raw_ctor`),
   and a raw-constructor entry is any declaration whose statement mentions one — the contract
   lemmas of the constructor are raw entries by this rule, without carrying the mark.  The
   declaration calls the layout wrapper of the constructor and the wrapper's restated contract
   instead, which take the registers as roles.

A layout accessor, a fact or a contract is a boundary of the check: it is classified once where it
is defined and never unfolded here.  The layout wrapper of a raw constructor is such a boundary
too: its body calls the raw constructor and is never read here, so using the wrapper keeps the raw
constructor invisible.  The lemmas that restate the contract of a wrapper on layout roles are not
raw-constructor entries: their statements name the wrapper, not the raw constructor.

## Defaults

`stage_default <cls>` registers a default classification for the current namespace (in the current
module), so only the exceptions need individual tags.  A declaration without a tag is held to the
rules of its scope's default exactly as if it carried the tag: a default is enforced, never a way
to skip the check.  The innermost namespace with a default wins.  Scopes without a default keep the
old rule — an untagged declaration is an error.

The strict command accepts only the checked classes (`boundary`, `contract`).  The unchecked classes
(`layout`, `impl`, `adapter`, `unchecked`) relax the discipline for whatever follows, so they must
be spelled `stage_default_free <cls>`: a lenient default is always visible and greppable in the
source, and never falls out of a strict command.

What is not detected: a register number hidden behind a definition outside the checked namespaces,
an arithmetic expression on non-literal data that evaluates to a register, memory addresses written
as numerals (except a bare numeral address), a numeral that reaches a register through
`simp`-normalised proof terms that a user never wrote, and whether two definitions of a program
agree.  The proof of a lemma is read from the environment, so a declaration of an imported module
whose proof is hidden by the module system is checked by its statement only.
-/

open Lean Elab Command Meta

public meta section

namespace NPComplete.StageDiscipline

/-- The classes of the tags. -/
inductive Cls where
  | layout
  | impl
  | contract
  | boundary
  | adapter
  | unchecked
  deriving BEq, Inhabited

def Cls.toString : Cls → String
  | .layout => "stage_layout"
  | .impl => "stage_impl"
  | .contract => "stage_contract"
  | .boundary => "stage_boundary"
  | .adapter => "stage_adapter"
  | .unchecked => "stage_unchecked"

def clsAttrs : List (Cls × TagAttribute) :=
  [(.layout, stageLayoutAttr), (.impl, stageImplAttr), (.contract, stageContractAttr),
    (.boundary, stageBoundaryAttr), (.adapter, stageAdapterAttr), (.unchecked, stageUncheckedAttr)]

/-- Is the class checked (`boundary`, whose full rules apply, or `contract`, whose statement is held
to them)?  A default to an unchecked class relaxes the discipline and must be spelled
`stage_default_free`. -/
def Cls.checked : Cls → Bool
  | .boundary | .contract => true
  | _ => false

def Cls.ofIdent : Name → Option Cls
  | `layout | `stage_layout => some .layout
  | `impl | `stage_impl => some .impl
  | `contract | `stage_contract => some .contract
  | `boundary | `stage_boundary => some .boundary
  | `adapter | `stage_adapter => some .adapter
  | `unchecked | `stage_unchecked => some .unchecked
  | _ => none

/-- A default classification registered for a namespace in one module.  The `free` flag records
whether the default was spelled `stage_default_free`, i.e. relaxes the check. -/
structure StageDefault where
  /-- The module the default was registered in.  It classifies only the declarations of that
  module, so one module's default never reclassifies another's. -/
  modName : Name
  ns : Name
  cls : Cls
  free : Bool
  deriving Inhabited

/-- Defaults, keyed by (module, namespace).  A default classifies the untagged declarations of its
namespace and its sub-namespaces *in the module that registered it*; the classification of a
declaration is decided by its own module, and is visible to every importer for the purpose of the
mention rules.  Registering a different class for the same namespace twice is an error, so a default
can never change meaning behind a reader's back. -/
initialize stageDefaultExt :
    SimplePersistentEnvExtension StageDefault (Array StageDefault) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun as a => as.push a
    addImportedFn := fun ess => ess.foldl (fun acc es => acc ++ es) #[] }

/-- The module a constant belongs to; constants being elaborated belong to the main module. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i]!
  | none => env.header.mainModule

/-- The default of the innermost namespace registered for `n`'s own module, if any. -/
def defaultOf (env : Environment) (n : Name) : Option StageDefault :=
  let m := moduleOf env n
  (stageDefaultExt.getState env).foldl (init := none) fun best d =>
    if d.modName == m && d.ns.isPrefixOf n then
      match best with
      | some b => if b.ns.getNumParts < d.ns.getNumParts then some d else best
      | none => some d
    else best

/-- All classes a declaration carries; a well-formed declaration carries one. -/
def classesOf (env : Environment) (n : Name) : List Cls :=
  clsAttrs.filterMap fun (c, a) => if a.hasTag env n then some c else none

/-- The class a declaration is held to: its explicit tags if it has any, else the default of its
scope.  An explicit tag is an exception to the default and always wins. -/
def classOf (env : Environment) (n : Name) : List Cls :=
  match classesOf env n with
  | [] => (defaultOf env n).toList.map (·.cls)
  | cs => cs

/-- Classes that a declaration of the given class must not mention.  An adapter, which imports a
raw program and its proof into a bundled stage, is usable from the implementation side: the
implementation and the published contract of a stage. -/
def forbidden (c : Cls) : Cls → Bool
  | .impl | .unchecked => c == .boundary || c == .contract
  | .adapter => c == .boundary
  | _ => false

/-- Names of a class that is accounted to the inductive type they are generated for. -/
def deriveClasses : List Name := [``Repr, ``DecidableEq, ``BEq, ``Inhabited, ``Hashable, ``Ord, ``Nonempty]

/-- Lemmas that `simp` and `unfold` realize on demand under the name of a definition. -/
def isRealizedSuffix (s : String) : Bool :=
  ["eq_def", "eq_unfold", "congr_simp", "induct", "fun_cases", "functional_induction"].contains s
    || s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3
    || s.startsWith "hcongr_" || s.startsWith "congr_simp"

/-- Helpers that `deriving` and the `inductive` command generate under the type's name. -/
def isDeriveHelper (s : String) : Bool :=
  ["ctorElim", "ctorElimType", "noConfusionType", "noConfusion", "sizeOf_spec", "_sizeOf_1"].contains s
    || s.startsWith "toCtorIdx" || s.startsWith "ofNat" || s.endsWith "ctorIdx"
    || s.startsWith "ctorIdx"

/-- The user-level declaration a constant is accounted to: constructors, projections, recursors and
generated helpers of an inductive type map to the type, the instances that `deriving` creates map
to the type they are for, and generated auxiliary definitions map to the declaration they come
from. -/
partial def accountOwner (env : Environment) (c : Name) : Name :=
  let u := NPComplete.ApiLayer.layerCheckName c
  if isPrivateName c && u.isInternalDetail then NPComplete.ApiLayer.stripInternal u
  else
  let o := NPComplete.ApiLayer.owner env c
  if o != c then o
  else
    let isInst := (instanceExtension.getState env).instanceNames.contains c
    let derived : Option Name := do
      guard isInst
      let ci ← env.find? c
      let e := NPComplete.ApiLayer.instanceResult ci.type
      let cls ← e.getAppFn.constName?
      guard (deriveClasses.contains cls)
      let arg ← e.getAppArgs[0]?
      let t ← arg.getAppFn.constName?
      let .inductInfo _ ← env.find? t | none
      return t
    match derived with
    | some t => t
    | none =>
      match c with
      | .str p s =>
        if isRealizedSuffix s && (env.find? p).isSome then accountOwner env p
        else
          match env.find? p with
          | some (.inductInfo _) => if isDeriveHelper s then p else c
          | _ => c
      | _ => c

/-- Is the declaration inside the checked scope?  The scope is the given namespaces, or, for an empty
list (`all`), the module being elaborated. -/
def inNs (env : Environment) (nss : Array Name) (n : Name) : Bool :=
  if nss.isEmpty then (env.getModuleIdxFor? n).isNone
  else
    let n := NPComplete.ApiLayer.layerCheckName n
    nss.any fun ns => ns.isPrefixOf n

/-- The declarations of the current module that the check covers. -/
def scopeOf (env : Environment) (nss : Array Name) : Array Name :=
  let all := env.constants.map₂.foldl (fun (acc : Array Name) n _ => acc.push n) #[]
  (all.filter fun n =>
    inNs env nss n && !n.isInternalDetail && accountOwner env n == n
      && !(isAuxRecursor env n) && !(isNoConfusion env n)).qsort Name.lt

/-! ### Syntactic checks -/

/-- A closed natural number literal or arithmetic on such literals. -/
partial def isNumeral : Expr → Bool
  | .lit (.natVal _) => true
  | .mdata _ e => isNumeral e
  | e =>
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``OfNat.ofNat, #[_, .lit (.natVal _), _] => true
    | some ``instOfNatNat, #[.lit (.natVal _)] => true
    | some ``Nat.zero, #[] => true
    | some ``Nat.succ, #[a] => isNumeral a
    | some ``HAdd.hAdd, #[_, _, _, _, a, b] => isNumeral a && isNumeral b
    | some ``HMul.hMul, #[_, _, _, _, a, b] => isNumeral a && isNumeral b
    | some ``HSub.hSub, #[_, _, _, _, a, b] => isNumeral a && isNumeral b
    | _, _ => false

/-- A bare constant address: `Expr.const <numeral>` (data values elsewhere are fine). -/
def isConstNumeral (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.constName?, e.consumeMData.getAppArgs with
  | some `NPComplete.BoundedWhile.Expr.const, #[a] => isNumeral a
  | _, _ => false

def isStoreType (t : Expr) : Bool :=
  t.consumeMData.isConstOf `NPComplete.BoundedWhile.Store

/-- Raw store operations, the unfolding lemmas of the evaluation function, and the contract entries
whose obligations are stated on raw stores; only an implementation may use them.  The evaluation
functions `Program.eval` and `Expr.eval` themselves are the semantics that every contract
statement is about, so mentioning them is allowed. -/
def isRaw (c : Name) : Bool :=
  let bw := `NPComplete.BoundedWhile
  let rm := `NPComplete.RAMToTM
  let direct : List Name :=
    [`writeReg, `writeReg_same, `writeReg_diff, `emptyStore, `bitInputStore, `StageSpec.of_avoids, `StageSpec.of_writesIn,
      `StageSpec.assign, `LayoutSpec.of_direct, `LayoutSpec.of_direct_regs, `LayoutSpec.of_writesIn,
      `LayoutSpec.assign, `LayoutSpec.assignCell]
  (direct.any fun d => c == bw ++ d || c == rm ++ d) ||
    ((bw.isPrefixOf c || rm.isPrefixOf c) &&
      (match c with
        | .str _ s => ["eval_", "loopEval_", "scanListEval_"].any (s.startsWith ·)
        | _ => false))

/-- The raw constructor a statement is written against: a constant occurring in the statement of
`n` is tagged `stage_raw_ctor`, directly or through the declaration it is accounted to.  A lemma
whose statement shows the program of a raw constructor is a raw-constructor entry just like the
constructor itself, so the entry needs no mark of its own. -/
def stmtRawCtor? (env : Environment) (n : Name) : Option Name :=
  match env.find? n with
  | none => none
  | some ci =>
    ci.type.getUsedConstants.findSome? fun c =>
      if stageRawCtorAttr.hasTag env c then some c
      else
        let o := accountOwner env c
        if stageRawCtorAttr.hasTag env o then some o else none

/-- What a traversal collects: the violations found in the shape of the term, and the constants
occurring outside the proofs that were skipped. -/
structure St where
  found : Array String := #[]
  consts : NameSet := {}

abbrev M := StateRefT St MetaM

def note (s : String) : M Unit :=
  modify fun st => if st.found.contains s then st else { st with found := st.found.push s }

def record (c : Name) : M Unit := modify fun st => { st with consts := st.consts.insert c }

def isProofSafe (e : Expr) : M Bool := do
  try Meta.isProof e catch _ => pure false

/-- Number-of-register positions of an application `fn args`. -/
def checkRegPositions (fn : Expr) (args : Array Expr) : M Unit := do
  let some c := fn.constName? | return
  let bw := `NPComplete.BoundedWhile
  let num (i : Nat) (what : String) : M Unit := do
    if let some a := args[i]? then
      if isNumeral a then note s!"a numeric register in {what}"
  if c == bw ++ `Expr.reg then num 0 "`Expr.reg`"
  else if c == bw ++ `Program.assign then num 0 "the target of `Program.assign`"
  else if c == bw ++ `Program.lookup then
    num 1 "a register of `Program.lookup`"; num 2 "a register of `Program.lookup`"
  else if c == bw ++ `Program.scanList then num 1 "the register of `Program.scanList`"
  else if c == bw ++ `Expr.regInd then
    if let some a := args[0]? then
      if isNumeral a || isConstNumeral a then note "a numeric address in `Expr.regInd`"
  else if c == bw ++ `Program.assignInd then
    if let some a := args[0]? then
      if isConstNumeral a then note "a numeric address in `Program.assignInd`"

/-- Store-typed positions: application of a store to a numeral, and a concrete store passed as an
argument. -/
def checkStorePositions (fn : Expr) (args : Array Expr) : M Unit := do
  for h : i in [0:args.size] do
    let a := args[i]
    let isNum := isNumeral a
    let isConcrete := a.consumeMData.isLambda ||
      (!a.hasFVar && !a.hasMVar && !a.hasLooseBVars && !a.isSort && a.getAppFn.isConst &&
        !isNum)
    unless isNum || isConcrete do continue
    let pre := mkAppN fn (args.extract 0 i)
    let some ty ← (try some <$> inferType pre catch _ => pure none) | continue
    if isNum && isStoreType ty then
      note "a numeral applied to a `Store`"
    else if isConcrete then
      let ty ← whnfR ty
      if ty.isForall && isStoreType ty.bindingDomain! then
        note "a closed `Store` passed as an argument"

/-- Walk a term.  With `skip`, the proof arguments are not visited: a data-valued definition is
judged by its data, not by the proofs it carries. -/
partial def visit (skip : Bool) (e : Expr) : M Unit := do
  match e with
  | .const c _ => record c
  | .lam n t b bi =>
    visit skip t; withLocalDecl n bi t fun x => visit skip (b.instantiate1 x)
  | .forallE n t b bi =>
    visit skip t; withLocalDecl n bi t fun x => visit skip (b.instantiate1 x)
  | .letE n t v b _ =>
    visit skip t; visit skip v
    withLetDecl n t v fun x => visit skip (b.instantiate1 x)
  | .mdata _ b => visit skip b
  | .proj _ _ b => visit skip b
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    checkRegPositions fn args
    checkStorePositions fn args
    visit skip fn
    for a in args do
      unless skip && (← isProofSafe a) do visit skip a
  | _ => pure ()

/-- Does the body build a `Store` by a lambda: a definition whose result type is `Store`? -/
def buildsStore (ty value : Expr) : Bool :=
  let rec arity : Expr → Nat
    | .forallE _ _ b _ => arity b + 1
    | _ => 0
  let rec resultType : Expr → Expr
    | .forallE _ _ b _ => resultType b
    | t => t
  let rec strip : Nat → Expr → Expr
    | 0, v => v
    | k + 1, .lam _ _ b _ => strip k b
    | _, v => v
  isStoreType (resultType ty) && (strip (arity ty) value.consumeMData).consumeMData.isLambda

/-- The parts of a declaration that a class inspects: label, expression, whether it is a proof. -/
def partsOf (env : Environment) (n : Name) (c : Cls) : Array (String × Expr) := Id.run do
  let some ci := env.find? n | return #[]
  let mut ps : Array (String × Expr) := #[("type", ci.type)]
  let value? : Option Expr := match ci with
    | .defnInfo d => some d.value
    | .thmInfo t => some t.value
    | _ => none
  if let some v := value? then
    if c == .boundary || (c == .contract && ci matches .defnInfo _) then
      ps := ps.push ("body", v)
  -- generated auxiliary definitions that hold the real body of `n`
  if c == .boundary || c == .contract then
    for aux in env.constants.map₂.foldl (fun (acc : Array Name) m _ => acc.push m) #[] do
      if let some b := NPComplete.ApiLayer.auxBody? env n aux then
        ps := ps.push ("body", b)
  return ps

/-- Classes of a constant occurring in a term: its own and those of the declaration it belongs to. -/
def classesOfUse (env : Environment) (c d : Name) : List Cls :=
  let cs := classOf env c ++ classOf env d
  cs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ### How to fix, appended to every rejection -/

def hintNumeric :=
  "how to fix: register numbers and concrete stores live in `stage_layout` (implementation work in \
`stage_impl`); write this declaration against a layout role, or move it into `stage_impl`"

def hintRaw :=
  "how to fix: derive the step from a published `stage_contract` instead of the raw semantics, or \
move this proof into `stage_impl`"

def hintRawCtor :=
  "how to fix: call the layout wrapper of this constructor (registers as roles of a layout) \
instead, or move this declaration into `stage_impl`"

def hintRawCtorLemma :=
  "how to fix: use the layout-wrapper lemma that restates this contract on layout roles instead, \
or move this declaration into `stage_impl`"

def hintMention :=
  "how to fix: use the published contract of the mentioned stage instead, or move this declaration \
into `stage_impl`"

def hintUnclassifiedMention :=
  "how to fix: classify the mentioned declaration too (a tag or its namespace's `stage_default`), \
or move both into `stage_impl`"

def hintUnclassified :=
  "how to fix: add exactly one of stage_layout, stage_impl, stage_contract, stage_boundary, \
stage_adapter, stage_unchecked, or register a `stage_default` (lenient classes: `stage_default_free`) \
for its namespace"

def hintMulti :=
  "how to fix: keep exactly one tag; a declaration under a `stage_default` needs no tag at all"

/-- Violations of the discipline for the declaration `n` of class `c`. -/
def violationsOf (env : Environment) (nss : Array Name) (n : Name) (c : Cls) :
    MetaM (Array String) := do
  let disp := NPComplete.ApiLayer.layerCheckName n
  let mut out : Array String := #[]
  if c == .layout || c == .impl || c == .adapter || c == .unchecked then return out
  let isDef := (env.find? n).any fun ci => ci matches .defnInfo _
  for (where_, e) in partsOf env n c do
    let skip := isDef && where_ == "body"
    let ((), st) ← (visit skip e).run {}
    for f in st.found do
      out := out.push s!"{c.toString} declaration `{disp}` has {f} in its {where_} ({hintNumeric})"
    if where_ == "body" then
      let ci := (env.find? n).get!
      if let .defnInfo d := ci then
        if buildsStore d.type e then
          out := out.push
            s!"{c.toString} declaration `{disp}` builds a `Store` by a lambda ({hintNumeric})"
    let mut seen : NameSet := {}
    for raw in st.consts.toList.toArray.qsort Name.lt do
      let d := accountOwner env raw
      let dd := NPComplete.ApiLayer.layerCheckName d
      if dd == disp || seen.contains d then continue
      seen := seen.insert d
      if stageRawCtorAttr.hasTag env d then
        out := out.push
          s!"{c.toString} declaration `{disp}` mentions the raw constructor `{dd}` in its {where_} ({hintRawCtor})"
      else if let some y := stmtRawCtor? env raw <|> stmtRawCtor? env d then
        out := out.push
          s!"{c.toString} declaration `{disp}` mentions the raw-constructor lemma `{dd}`, which is \
stated on the raw constructor `{NPComplete.ApiLayer.layerCheckName y}`, in its {where_} ({hintRawCtorLemma})"
      else if isRaw dd then
        out := out.push
          s!"{c.toString} declaration `{disp}` mentions the raw store operation `{dd}` in its {where_} ({hintRaw})"
      else
        match classesOfUse env raw d with
        | [] =>
          if inNs env nss d then
            out := out.push
              s!"{c.toString} declaration `{disp}` mentions unclassified `{dd}` in its {where_} ({hintUnclassifiedMention})"
        | cs =>
          if cs.any (forbidden c) then
            let what := NPComplete.ApiLayer.layerCheckName raw
            out := out.push
              s!"{c.toString} declaration `{disp}` mentions {", ".intercalate (cs.map Cls.toString)} `{what}` in its {where_} ({hintMention})"
  return out

def runCheck (stx : Syntax) (nss : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  for n in scopeOf env nss do
    let disp := NPComplete.ApiLayer.layerCheckName n
    match classesOf env n with
    | [] =>
      match defaultOf env n with
      | some d =>
        let vs ← liftTermElabM (violationsOf env nss n d.cls)
        for v in vs do
          logErrorAt stx s!"{v} (classified by `stage_default{if d.free then "_free" else ""}` of namespace `{d.ns}`)"
      | none =>
        logErrorAt stx s!"declaration `{disp}` is not classified (stage_layout, stage_impl, stage_contract, stage_boundary, stage_adapter or stage_unchecked) ({hintUnclassified})"
    | [c] =>
      let vs ← liftTermElabM (violationsOf env nss n c)
      for v in vs do logErrorAt stx v
    | cs =>
      logErrorAt stx s!"declaration `{disp}` carries more than one classification: {", ".intercalate (cs.map Cls.toString)} ({hintMulti})"

syntax (name := checkStageDisciplineNs) "#check_stage_discipline " &"ns" (ppSpace ident)+ : command

@[command_elab checkStageDisciplineNs] def elabCheckStageDisciplineNs : CommandElab := fun stx =>
  runCheck stx (stx[2].getArgs.map (·.getId))

syntax (name := checkStageDisciplineAll) "#check_stage_discipline " &"all" : command

@[command_elab checkStageDisciplineAll] def elabCheckStageDisciplineAll : CommandElab := fun stx =>
  runCheck stx #[]

/-! ### Registering a default classification

`stage_default <cls>` registers the classification of the untagged declarations of the current
namespace (and its sub-namespaces).  Only the checked classes can be defaulted this way: a scope
whose default is `boundary` is *checked* as `boundary`.  The unchecked classes relax the discipline,
so they must be spelled `stage_default_free <cls>` — a relaxed scope is always visible in the
source.  An individual tag on a declaration overrides the default; it is the exception mechanism. -/

syntax (name := stageDefault) "stage_default " ident : command
syntax (name := stageDefaultFree) "stage_default_free " ident : command

def registerDefault (stx : Syntax) (clsIdent : Syntax) (free : Bool) : CommandElabM Unit := do
  let some cls := Cls.ofIdent clsIdent.getId |
    throwErrorAt clsIdent
      s!"unknown classification `{clsIdent.getId}`; expected one of \
layout, impl, contract, boundary, adapter, unchecked"
  if free != !cls.checked then
    if free then
      throwErrorAt clsIdent
        s!"{cls.toString} is checked, so its default is enforced; \
write `stage_default {clsIdent.getId}` (only the unchecked classes need `stage_default_free`)"
    else
      throwErrorAt clsIdent
        s!"{cls.toString} is unchecked: defaulting it would relax the check silently; \
write `stage_default_free {clsIdent.getId}` to make the relaxed scope explicit"
  let ns ← getCurrNamespace
  let env ← getEnv
  let me := env.header.mainModule
  for d in stageDefaultExt.getState env do
    if d.ns == ns && d.modName == me && d.cls != cls then
      throwErrorAt stx
        s!"namespace `{ns}` already has a default `{d.cls.toString}`; \
conflicting defaults would silently reclassify declarations"
  modifyEnv (stageDefaultExt.addEntry · ⟨me, ns, cls, free⟩)

@[command_elab stageDefault] def elabStageDefault : CommandElab := fun stx =>
  registerDefault stx stx[1] false

@[command_elab stageDefaultFree] def elabStageDefaultFree : CommandElab := fun stx =>
  registerDefault stx stx[1] true

end NPComplete.StageDiscipline

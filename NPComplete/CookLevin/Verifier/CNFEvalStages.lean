module

meta import NPComplete.Meta.ApiLayer
meta import NPComplete.Meta.StageDiscipline
meta import NPComplete.Meta.StageDisciplineCheck
public import NPComplete.CookLevin.Verifier.CNFEvalTop
public import NPComplete.RAMToTM.Generic.Api.ValuesLeOn
public import NPComplete.RAMToTM.Generic.Api.ResStages

/-!
# Resource-connected stage contracts for the CNF evaluator

The stage contracts of `CNFEvalAt.lean` take the resource component (`ProgramBoundedIn`)
as an explicit obligation `hbnd`, because the verifier's resource lemmas live downstream
of that module and are stated over `StoreValuesLe` — a hypothesis no `LayoutFact` can
supply (a fact reads only its footprint, while `StoreValuesLe` constrains every address).

This module closes the gap from the other side: a value-bounds resource proof that needs
no store hypothesis at all.  `ProgramBoundedIn` never constrains the value of a cell it
reads (only `regInd` addresses and arithmetic operands), and every register whose value
enters an operand is either pinned by the entry facts or written by the program before it
is read, so the store hypothesis of the downstream lemmas is dead weight.  Each resource
statement is proved once against a role assignment (the core, which still accepts
placements where some registers coincide), the layout version supplies separation and
index bounds wholesale from a `RegLayout`, and the `..._stage_of_bounds` contracts then
discharge the resource component inside the contract from role-level budgets alone.  A
caller supplies numeric budgets over the fact values and never reasons about the
program's internals.
-/

@[expose] public section

namespace NPComplete.CookLevin

open NPComplete.RAMToTM
open NPComplete.BoundedWhile
  (Program Store Expr eval_assign eval_seq writeReg writeReg_diff writeReg_same
    eval_ifNZ eval_forN loopEval loopEval_succ eval_assignInd eval_skip ReadsOnly)
open NPComplete.BoundedWhile (RegLayout LayoutFact StoreFact Separates RegsLe)
open NPComplete.BitEncoding (Bits encodeNat_length encodeList encodeNat)
open NPComplete.SAT (Literal)

stage_default boundary

/-! ## The value-bounds resource chain -/

/-- The value-bounds name the stage chain uses for the prefix-step resource: forwards to
`programBoundedIn_decodeClauseWithLengthPrefixAt_of_bounds`, whose budget hypothesis is
already local to the cells this step reads. -/
@[stage_impl] lemma programBoundedIn_decodeClauseWithLengthPrefixAt_of_value_bounds
    (B cursorReg doneReg remainingReg lengthReg boundReg : ℕ) (σ : Store)
    (hidx : cursorReg ≤ B ∧ doneReg ≤ B ∧ remainingReg ≤ B ∧ lengthReg ≤ B ∧
      boundReg ≤ B)
    (hdist : cursorReg ≠ doneReg ∧ cursorReg ≠ lengthReg ∧ lengthReg ≠ doneReg ∧
      boundReg ≠ cursorReg ∧ boundReg ≠ lengthReg ∧ boundReg ≠ doneReg)
    (hbudget : σ cursorReg + 1 + σ boundReg ≤ B) :
    ProgramBoundedIn B σ
      (decodeClauseWithLengthPrefixAt cursorReg doneReg remainingReg lengthReg boundReg) :=
  programBoundedIn_decodeClauseWithLengthPrefixAt_of_bounds B cursorReg doneReg remainingReg
    lengthReg boundReg σ hidx hdist hbudget

/-- One `decodeClauseEvalStepAt` visit never raises `remainingReg`: the guarded step
decrements it and every other write target is distinct. -/
@[stage_impl] lemma decodeClauseEvalStepAt_eval_remaining_le
    (cursorReg polReg varReg doneReg remainingReg satReg bitReg valReg wBaseReg boundReg : ℕ)
    (σ : Store)
    (hrc : remainingReg ≠ cursorReg) (hrp : remainingReg ≠ polReg) (hrv : remainingReg ≠ varReg)
    (hrd : remainingReg ≠ doneReg) (hrbit : remainingReg ≠ bitReg) (hrval : remainingReg ≠ valReg)
    (hrs : remainingReg ≠ satReg) :
    (decodeClauseEvalStepAt cursorReg polReg varReg doneReg remainingReg satReg bitReg valReg
      wBaseReg boundReg).eval σ remainingReg ≤ σ remainingReg := by
  have hstep : ∀ τ,
      ((decodeLiteralValueProgramAt cursorReg polReg varReg doneReg boundReg).seq
        ((Program.assign remainingReg (.sub (.reg remainingReg) (.const 1))).seq
          ((readAssignBitProg wBaseReg varReg bitReg).seq
            ((literalValueProg polReg bitReg valReg).seq
              (orIntoProg valReg satReg))))).eval τ remainingReg ≤ τ remainingReg := by
    intro τ
    rw [eval_seq, eval_seq, eval_seq, eval_seq]
    rw [orIntoProg_frame valReg satReg remainingReg _ hrs,
      literalValueProg_frame polReg bitReg valReg remainingReg _ hrval,
      readAssignBitProg_frame wBaseReg varReg bitReg remainingReg _ hrbit]
    simp only [eval_assign, Expr.eval, writeReg_same]
    rw [decodeLiteralValueProgramAt_frame cursorReg polReg varReg doneReg boundReg remainingReg τ
      hrc hrp hrv hrd]
    exact Nat.sub_le _ _
  unfold decodeClauseEvalStepAt
  rw [eval_ifNZ]
  split_ifs
  · exact hstep _
  · simp [eval_skip]

/-- Iterating `decodeClauseEvalStepAt` never raises `remainingReg`. -/
@[stage_impl] lemma decodeClauseEvalStepAt_loopEval_remaining_le
    (cursorReg polReg varReg doneReg remainingReg satReg bitReg valReg wBaseReg boundReg k : ℕ)
    (σ : Store)
    (hrc : remainingReg ≠ cursorReg) (hrp : remainingReg ≠ polReg) (hrv : remainingReg ≠ varReg)
    (hrd : remainingReg ≠ doneReg) (hrbit : remainingReg ≠ bitReg) (hrval : remainingReg ≠ valReg)
    (hrs : remainingReg ≠ satReg) :
    loopEval
      (decodeClauseEvalStepAt cursorReg polReg varReg doneReg remainingReg satReg bitReg valReg
        wBaseReg boundReg) k σ remainingReg ≤ σ remainingReg := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [loopEval_succ]
    exact le_trans (ih _)
      (decodeClauseEvalStepAt_eval_remaining_le cursorReg polReg varReg doneReg remainingReg
        satReg bitReg valReg wBaseReg boundReg _ hrc hrp hrv hrd hrbit hrval hrs)

def decodeClauseEvalLoopPairs {Role : Type} (c p v d r s bit val w b : Role) : List (Role × Role) :=
 [(c,p),(c,v),(c,d),(v,d),(b,c),(b,p),(b,v),(b,d),(r,c),(c,bit),(c,val),
  (b,r),(b,bit),(b,val),(c,w),(p,w),(v,w),(d,w),(r,w),(bit,w),(val,w),
  (r,v),(r,p),(r,d),(r,bit),(r,val),(s,c),(s,r),(s,b),(s,w)]

def decodeClauseEvalLoopUsed {Role : Type} (c p v d r s bit val w b : Role) : Set Role :=
 {c,p,v,d,r,s,bit,val,w,b}

@[stage_impl] lemma programBoundedIn_decodeClauseEvalLoopAt_core {Role : Type} (B N : ℕ) (reg : Role → ℕ)
    (c p v d r s bit val w b : Role) (σ : Store) (e : Expr)
    (hsep : Separates reg (decodeClauseEvalLoopPairs c p v d r s bit val w b))
    (hidx : RegsLe reg (decodeClauseEvalLoopUsed c p v d r s bit val w b) B)
    (he : ExprBoundedIn B σ e) (hcount : e.eval σ ≤ N) (hrem : σ (reg r) ≤ N)
    (hN : N ≤ B) (hcursor : σ (reg c) + N * (σ (reg b) + 1) + 1 + σ (reg b) ≤ B)
    (hw : σ (reg w) + σ (reg b) ≤ B) :
    ProgramBoundedIn B σ (Program.forN e (decodeClauseEvalStepAt (reg c) (reg p) (reg v)
      (reg d) (reg r) (reg s) (reg bit) (reg val) (reg w) (reg b))) := by
  have hpairs (a z : Role) (hm : (a,z) ∈ decodeClauseEvalLoopPairs c p v d r s bit val w b) := hsep a z hm
  have hcp := hpairs c p (by simp [decodeClauseEvalLoopPairs])
  have hcv := hpairs c v (by simp [decodeClauseEvalLoopPairs])
  have hcd := hpairs c d (by simp [decodeClauseEvalLoopPairs])
  have hvd := hpairs v d (by simp [decodeClauseEvalLoopPairs])
  have hbc := hpairs b c (by simp [decodeClauseEvalLoopPairs])
  have hbp := hpairs b p (by simp [decodeClauseEvalLoopPairs])
  have hbv := hpairs b v (by simp [decodeClauseEvalLoopPairs])
  have hbd := hpairs b d (by simp [decodeClauseEvalLoopPairs])
  have hrc := hpairs r c (by simp [decodeClauseEvalLoopPairs])
  have hcbit := hpairs c bit (by simp [decodeClauseEvalLoopPairs])
  have hcval := hpairs c val (by simp [decodeClauseEvalLoopPairs])
  have hbr := hpairs b r (by simp [decodeClauseEvalLoopPairs])
  have hbb := hpairs b bit (by simp [decodeClauseEvalLoopPairs])
  have hbval := hpairs b val (by simp [decodeClauseEvalLoopPairs])
  have hcw := hpairs c w (by simp [decodeClauseEvalLoopPairs])
  have hpw := hpairs p w (by simp [decodeClauseEvalLoopPairs])
  have hvw := hpairs v w (by simp [decodeClauseEvalLoopPairs])
  have hdw := hpairs d w (by simp [decodeClauseEvalLoopPairs])
  have hrw := hpairs r w (by simp [decodeClauseEvalLoopPairs])
  have hbitw := hpairs bit w (by simp [decodeClauseEvalLoopPairs])
  have hvalw := hpairs val w (by simp [decodeClauseEvalLoopPairs])
  have hrv := hpairs r v (by simp [decodeClauseEvalLoopPairs])
  have hrp := hpairs r p (by simp [decodeClauseEvalLoopPairs])
  have hrd := hpairs r d (by simp [decodeClauseEvalLoopPairs])
  have hrbit := hpairs r bit (by simp [decodeClauseEvalLoopPairs])
  have hrval := hpairs r val (by simp [decodeClauseEvalLoopPairs])
  have hsc := hpairs s c (by simp [decodeClauseEvalLoopPairs])
  have hsr := hpairs s r (by simp [decodeClauseEvalLoopPairs])
  have hsb := hpairs s b (by simp [decodeClauseEvalLoopPairs])
  have hsw := hpairs s w (by simp [decodeClauseEvalLoopPairs])
  refine programBoundedIn_forN_of_invariant B N σ e _
    (fun j τ => τ (reg b) = σ (reg b) ∧ τ (reg w) = σ (reg w) ∧
      τ (reg r) ≤ σ (reg r) ∧ τ (reg c) ≤ σ (reg c) + j * (σ (reg b) + 1))
    he hcount (fun j _ => ?_) (fun j _ τ hI => ?_)
  · exact ⟨decodeClauseEvalStepAt_loopEval_bound_frame (reg c) (reg p) (reg v) (reg d) (reg r)
      (reg s) (reg bit) (reg val) (reg w) (reg b) j σ hbc hbp hbv hbd hbr hsb.symm hbb hbval,
      decodeClauseEvalStepAt_loopEval_wBase_frame (reg c) (reg p) (reg v) (reg d) (reg r)
      (reg s) (reg bit) (reg val) (reg w) (reg b) j σ hcw hpw hvw hdw hrw hbitw hvalw hsw,
      decodeClauseEvalStepAt_loopEval_remaining_le (reg c) (reg p) (reg v) (reg d) (reg r)
      (reg s) (reg bit) (reg val) (reg w) (reg b) j σ hrc hrp hrv hrd hrbit hrval hsr.symm,
      decodeClauseEvalStepAt_cursor_le (reg c) (reg p) (reg v) (reg d) (reg r)
      (reg s) (reg bit) (reg val) (reg w) (reg b) j σ hcp hcv hcd hrc hcbit hcval
        hsc.symm hbc hbp hbv hbd hbr hbb hbval hsb.symm⟩
  · obtain ⟨hbdτ, hwτ, hremτ, hcurτ⟩ := hI
    have hjN : j ≤ N := by omega
    have hmb := Nat.mul_le_mul_right (σ (reg b) + 1) hjN
    have hcurm : τ (reg c) ≤ B := by omega
    have hremm : ((decodeLiteralValueProgramAt (reg c) (reg p) (reg v) (reg d)
        (reg b)).eval τ) (reg r) ≤ B := by
      rw [decodeLiteralValueProgramAt_frame (reg c) (reg p) (reg v) (reg d) (reg b)
        (reg r) τ hrc hrp hrv hrd]
      omega
    have hbudm : τ (reg c) + 1 + τ (reg b) ≤ B := by rw [hbdτ]; omega
    have hwbm : τ (reg w) + τ (reg b) ≤ B := by rw [hwτ, hbdτ]; exact hw
    exact programBoundedIn_decodeClauseEvalStepAt_of_local_bounds B (reg c) (reg p) (reg v)
      (reg d) (reg r) (reg s) (reg bit) (reg val) (reg w) (reg b) τ
      ⟨hidx c (by simp [decodeClauseEvalLoopUsed]), hidx p (by simp [decodeClauseEvalLoopUsed]),
       hidx v (by simp [decodeClauseEvalLoopUsed]), hidx d (by simp [decodeClauseEvalLoopUsed]),
       hidx r (by simp [decodeClauseEvalLoopUsed]), hidx s (by simp [decodeClauseEvalLoopUsed]),
       hidx bit (by simp [decodeClauseEvalLoopUsed]), hidx val (by simp [decodeClauseEvalLoopUsed]),
       hidx w (by simp [decodeClauseEvalLoopUsed]), hidx b (by simp [decodeClauseEvalLoopUsed])⟩
      ⟨hcp, hcv, hcd, hvd, hbc, hbp, hbv, hbd⟩
      hcw hpw hvw hdw hrw hrv hcurm hremm hbudm hwbm

/-! ## The clause step's necessary-separation core

The proof body of the clause step's resource bound is stated once against a role assignment
`reg`, taking only the pairs of distinct roles its proof reads (`clauseStepPairs`) and the
index bounds of the roles it names (`clauseStepUsed`).  The layout version assembles that
evidence wholesale from the layout; placements where some registers coincide (which a
layout cannot express) go through the core directly. -/

/-- The register pairs the clause-step resource proof separates. -/
def clauseStepPairs : List (CNFEvalRole × CNFEvalRole) :=
  [(.cursor, .pol), (.cursor, .var), (.cursor, .done), (.var, .done), (.bound, .cursor),
    (.bound, .pol), (.bound, .var), (.bound, .done), (.bound, .remaining), (.cursor, .length),
    (.length, .done), (.remaining, .cursor), (.remaining, .var), (.bound, .length),
    (.remaining, .pol), (.remaining, .done), (.remaining, .bit), (.remaining, .val),
    (.cursor, .wBase), (.pol, .wBase), (.var, .wBase), (.done, .wBase), (.remaining, .wBase),
    (.length, .wBase), (.cursor, .bit), (.cursor, .val), (.bound, .bit), (.bound, .val),
    (.bit, .wBase), (.val, .wBase), (.sat, .cursor), (.sat, .done), (.sat, .remaining),
    (.sat, .length), (.sat, .bound), (.sat, .wBase)]

/-- The roles the clause-step resource proof indexes. -/
def clauseStepUsed : Set CNFEvalRole :=
  {.cursor, .pol, .var, .done, .remaining, .sat, .bit, .val, .wBase, .length, .cnf, .bound}

/-- The pairs of `clauseStepPairs` are pairs of distinct roles. -/
lemma clauseStepPairs_ne (a b : CNFEvalRole) (h : (a, b) ∈ clauseStepPairs) : a ≠ b := by
  simp only [clauseStepPairs, List.mem_cons, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
  all_goals first | decide | nomatch hm

/-- The clause-step budgets at one store: the length-prefix budget, the `wBase` budget and
the inner-loop budget. -/
def clauseStepBudgets (B c wBase bound : ℕ) : Prop :=
  c + 1 + bound ≤ B ∧ wBase + bound ≤ B ∧ c + 2 + 2 * bound + bound * (bound + 1) ≤ B

lemma clauseStepBudgets.prefix {B c wBase bound : ℕ} (h : clauseStepBudgets B c wBase bound) :
    c + 1 + bound ≤ B :=
  h.1

lemma clauseStepBudgets.wb {B c wBase bound : ℕ} (h : clauseStepBudgets B c wBase bound) :
    wBase + bound ≤ B :=
  h.2.1

lemma clauseStepBudgets.inner {B c wBase bound : ℕ} (h : clauseStepBudgets B c wBase bound) :
    c + 2 + 2 * bound + bound * (bound + 1) ≤ B :=
  h.2.2

/-- The clause-loop budgets at one store: the `wBase` budget and the coarse outer budget at
the loop-entry values. -/
def clauseLoopBudgets (B CUR WB BND : ℕ) : Prop :=
  WB + BND ≤ B ∧ CUR + BND * (1 + BND + BND * (BND + 1)) + 2 + 2 * BND + BND * (BND + 1) ≤ B

lemma clauseLoopBudgets.wb {B CUR WB BND : ℕ} (h : clauseLoopBudgets B CUR WB BND) :
    WB + BND ≤ B :=
  h.1

lemma clauseLoopBudgets.outerCoarse {B CUR WB BND : ℕ} (h : clauseLoopBudgets B CUR WB BND) :
    CUR + BND * (1 + BND + BND * (BND + 1)) + 2 + 2 * BND + BND * (BND + 1) ≤ B :=
  h.2

/-- The program's budgets at one store: the `wBase` budget and the coarse outer budget at the
entry values. -/
def decodeCNFEvalBudgets (B c wBase bound : ℕ) : Prop :=
  wBase + bound ≤ B ∧
    c + bound + bound * (1 + bound + bound * (bound + 1)) + 2 + 2 * bound +
      bound * (bound + 1) ≤ B

lemma decodeCNFEvalBudgets.wb {B c wBase bound : ℕ} (h : decodeCNFEvalBudgets B c wBase bound) :
    wBase + bound ≤ B :=
  h.1

lemma decodeCNFEvalBudgets.outerCoarse {B c wBase bound : ℕ}
    (h : decodeCNFEvalBudgets B c wBase bound) :
    c + bound + bound * (1 + bound + bound * (bound + 1)) + 2 + 2 * bound +
      bound * (bound + 1) ≤ B :=
  h.2

def clauseLengthPairs : List (CNFEvalRole × CNFEvalRole) :=
  decodeClauseEvalLoopPairs .cursor .pol .var .done .remaining .sat .bit .val .wBase .bound ++
    [(.cursor, .length), (.length, .done), (.bound, .length), (.length, .wBase)]

def clauseLengthUsed : Set CNFEvalRole :=
  {.cursor, .pol, .var, .done, .remaining, .sat, .bit, .val, .wBase, .length, .bound}

@[stage_impl] lemma programBoundedIn_decodeClauseEvalWithLengthProgramAt_core
    (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store)
    (hsep : Separates reg clauseLengthPairs) (hidx : RegsLe reg clauseLengthUsed B)
    (hb : clauseStepBudgets B (σ (reg .cursor)) (σ (reg .wBase)) (σ (reg .bound))) :
    ProgramBoundedIn B σ (decodeClauseEvalWithLengthProgramAt (reg .cursor) (reg .pol) (reg .var)
      (reg .done) (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .length)
      (reg .bound)) := by
  rcases hb with ⟨hbudget, hwbudget, hinner⟩
  have hloopsep : Separates reg (decodeClauseEvalLoopPairs .cursor .pol .var .done .remaining
      .sat .bit .val .wBase .bound) := by
    have hsub : decodeClauseEvalLoopPairs .cursor .pol .var .done .remaining .sat .bit .val
        .wBase .bound ⊆ clauseLengthPairs := by decide
    intro a b hab
    exact hsep a b (hsub hab)
  have hloopidx : RegsLe reg (decodeClauseEvalLoopUsed .cursor .pol .var .done .remaining
      .sat .bit .val .wBase .bound) B := by
    intro a ha
    apply hidx
    simp only [decodeClauseEvalLoopUsed, clauseLengthUsed, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha ⊢
    tauto
  have hci := hidx .cursor (by simp [clauseLengthUsed])
  have hdi := hidx .done (by simp [clauseLengthUsed])
  have hri := hidx .remaining (by simp [clauseLengthUsed])
  have hli := hidx .length (by simp [clauseLengthUsed])
  have hbi := hidx .bound (by simp [clauseLengthUsed])
  have hsi := hidx .sat (by simp [clauseLengthUsed])
  have hcd := hsep .cursor .done (by decide)
  have hcl := hsep .cursor .length (by decide)
  have hld := hsep .length .done (by decide)
  have hbc := hsep .bound .cursor (by decide)
  have hbl := hsep .bound .length (by decide)
  have hbd := hsep .bound .done (by decide)
  have hbr := hsep .bound .remaining (by decide)
  have hrc := hsep .remaining .cursor (by decide)
  have hcw := hsep .cursor .wBase (by decide)
  have hdw := hsep .done .wBase (by decide)
  have hrw := hsep .remaining .wBase (by decide)
  have hlw := hsep .length .wBase (by decide)
  have hsr := hsep .sat .remaining (by decide)
  have hsb := hsep .sat .bound (by decide)
  have hsw := hsep .sat .wBase (by decide)
  have hsc := hsep .sat .cursor (by decide)
  have hprefix : ProgramBoundedIn B σ
      (decodeClauseWithLengthPrefixAt (reg .cursor) (reg .done) (reg .remaining) (reg .length)
        (reg .bound)) :=
    programBoundedIn_decodeClauseWithLengthPrefixAt_of_value_bounds B (reg .cursor) (reg .done)
      (reg .remaining) (reg .length) (reg .bound) σ ⟨hci, hdi, hri, hli, hbi⟩
      ⟨hcd, hcl, hld, hbc, hbl, hbd⟩ hbudget
  have hprefixBound := decodeClauseWithLengthPrefixAt_bound_frame (reg .cursor) (reg .done)
      (reg .remaining) (reg .length) (reg .bound) σ hbc hbd hbl hbr
  have hprefixRem := decodeClauseWithLengthPrefixAt_remaining_le (reg .cursor) (reg .done)
      (reg .remaining) (reg .length) (reg .bound) σ hcl hld hbd hbl
  have hprefixCur := decodeClauseWithLengthPrefixAt_cursor_le (reg .cursor) (reg .done)
      (reg .remaining) (reg .length) (reg .bound) σ hcd hcl hrc hbl hbd
  have hprefixW := decodeClauseWithLengthPrefixAt_frame (reg .cursor) (reg .done) (reg .remaining)
      (reg .length) (reg .bound) (reg .wBase) σ hcw.symm hdw.symm hrw.symm hlw.symm
  set σ0 := (decodeClauseWithLengthPrefixAt (reg .cursor) (reg .done) (reg .remaining)
    (reg .length) (reg .bound)).eval σ with hσ0def
  set σ1 := (Program.assign (reg .sat) (.const 0)).eval σ0 with hσ1def
  have hσ1rem : σ1 (reg .remaining) = σ0 (reg .remaining) := by
    rw [hσ1def, eval_assign, Expr.eval]; exact writeReg_diff σ0 (reg .sat) 0 (reg .remaining) hsr.symm
  have hσ1bnd : σ1 (reg .bound) = σ0 (reg .bound) := by
    rw [hσ1def, eval_assign, Expr.eval]; exact writeReg_diff σ0 (reg .sat) 0 (reg .bound) hsb.symm
  have hσ1w : σ1 (reg .wBase) = σ0 (reg .wBase) := by
    rw [hσ1def, eval_assign, Expr.eval]; exact writeReg_diff σ0 (reg .sat) 0 (reg .wBase) hsw.symm
  have hσ1cur : σ1 (reg .cursor) = σ0 (reg .cursor) := by
    rw [hσ1def, eval_assign, Expr.eval]; exact writeReg_diff σ0 (reg .sat) 0 (reg .cursor) hsc.symm
  have hN : σ (reg .bound) ≤ B := by omega
  have hloop := programBoundedIn_decodeClauseEvalLoopAt_core B (σ (reg .bound)) reg
    .cursor .pol .var .done .remaining .sat .bit .val .wBase .bound σ1 (.reg (reg .remaining))
    hloopsep hloopidx hri (by simpa [Expr.eval, hσ1rem] using hprefixRem)
    (by simpa [hσ1rem] using hprefixRem) hN
    (by rw [hσ1cur, hσ1bnd, hprefixBound]; omega)
    (by rw [hσ1w, hσ1bnd, hprefixBound, hprefixW]; exact hwbudget)
  unfold decodeClauseEvalWithLengthProgramAt
  simp only [ProgramBoundedIn]
  exact ⟨hprefix, ⟨⟨hsi, Nat.zero_le B⟩, hloop⟩⟩

/-- The clause step's resource body at a role assignment: one proof against `reg`, from the
pairs it separates and the index bounds of the roles it names. -/
@[stage_impl] lemma programBoundedIn_decodeCNFEvalClauseStepAt_core
    (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store)
    (hsep : Separates reg clauseStepPairs) (hidx : RegsLe reg clauseStepUsed B)
    (hb : clauseStepBudgets B (σ (reg .cursor)) (σ (reg .wBase)) (σ (reg .bound))) :
    ProgramBoundedIn B σ (decodeCNFEvalClauseStepAtL reg) := by
  have hsep' : Separates reg clauseLengthPairs := by
    have hsub : clauseLengthPairs ⊆ clauseStepPairs := by decide
    intro a b hab
    exact hsep a b (hsub hab)
  have hsmall : RegsLe reg clauseLengthUsed B := by
    intro a ha
    apply hidx
    simp only [clauseLengthUsed, clauseStepUsed, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    tauto
  change ProgramBoundedIn B σ
    ((decodeClauseEvalWithLengthProgramAt (reg .cursor) (reg .pol) (reg .var) (reg .done)
      (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .length)
      (reg .bound)).seq (andIntoProg (reg .sat) (reg .cnf)))
  simp only [ProgramBoundedIn]
  exact ⟨programBoundedIn_decodeClauseEvalWithLengthProgramAt_core B reg σ hsep' hsmall hb,
    programBoundedIn_andIntoProg B (reg .sat) (reg .cnf) _
      (hidx .sat (by simp [clauseStepUsed])) (hidx .cnf (by simp [clauseStepUsed]))⟩

/-- Layout version of the clause-step resource core: separation and index bounds come
wholesale from the layout. -/
@[stage_impl] lemma programBoundedIn_decodeCNFEvalClauseStepAt_layout
    (R : RegLayout CNFEvalRole) (B : ℕ) (σ : Store) (hRB : R.top ≤ B + 1)
    (hb : clauseStepBudgets B (σ (R.reg .cursor)) (σ (R.reg .wBase)) (σ (R.reg .bound))) :
    ProgramBoundedIn B σ (decodeCNFEvalClauseStepAtL R.reg) :=
  programBoundedIn_decodeCNFEvalClauseStepAt_core B R.reg σ
    (R.separates clauseStepPairs clauseStepPairs_ne) (R.regsLe clauseStepUsed hRB) hb

/-! ## The clause loop's necessary-separation core

The loop's proof body is stated once against `reg`; its pairs are the clause step's plus the
pairs the loop's own frame/growth lemmas read, and its used set adds the count role. -/

/-- The register pairs the clause-loop resource proof separates: the clause step's plus the
loop's own pairs. -/
def clauseLoopPairs : List (CNFEvalRole × CNFEvalRole) :=
  clauseStepPairs ++ [(.bound, .cnf), (.cursor, .cnf), (.cnf, .wBase)]

/-- The roles the clause-loop resource proof indexes. -/
def clauseLoopUsed : Set CNFEvalRole := insert .outer clauseStepUsed

lemma clauseStepPairs_subset_clauseLoopPairs : clauseStepPairs ⊆ clauseLoopPairs :=
  List.subset_append_left _ _

lemma clauseStepUsed_subset_clauseLoopUsed : clauseStepUsed ⊆ clauseLoopUsed :=
  Set.subset_insert _ _

/-- The pairs of `clauseLoopPairs` are pairs of distinct roles. -/
lemma clauseLoopPairs_ne (a b : CNFEvalRole) (h : (a, b) ∈ clauseLoopPairs) : a ≠ b := by
  simp only [clauseLoopPairs, List.mem_append] at h
  rcases h with h | h
  · exact clauseStepPairs_ne a b h
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
    all_goals first | decide | nomatch hm

/-- The clause loop's resource body at a role assignment: one proof against `reg`, from the
pairs it separates and the index bounds of the roles it names. -/
@[stage_impl] lemma programBoundedIn_decodeCNFEvalClauseLoop_core
    (B : ℕ) (reg : CNFEvalRole → ℕ) (CUR WB BND : ℕ) (ρ : Store)
    (hsep : Separates reg clauseLoopPairs) (hidx : RegsLe reg clauseLoopUsed B)
    (hcount : ρ (reg .outer) ≤ BND) (hcur : ρ (reg .cursor) ≤ CUR) (hwb : ρ (reg .wBase) = WB)
    (hbd : ρ (reg .bound) = BND) (hb : clauseLoopBudgets B CUR WB BND) :
    ProgramBoundedIn B ρ
      (Program.forN (.reg (reg .outer)) (decodeCNFEvalClauseStepAtL reg)) := by
  rcases hb with ⟨hwbudget, houterCoarse⟩
  rcases (⟨hidx .cursor (by simp [clauseLoopUsed, clauseStepUsed]), hidx .pol (by simp [clauseLoopUsed, clauseStepUsed]), hidx .var (by simp [clauseLoopUsed, clauseStepUsed]), hidx .done (by simp [clauseLoopUsed, clauseStepUsed]), hidx .outer (by simp [clauseLoopUsed, clauseStepUsed]), hidx .remaining (by simp [clauseLoopUsed, clauseStepUsed]), hidx .sat (by simp [clauseLoopUsed, clauseStepUsed]), hidx .bit (by simp [clauseLoopUsed, clauseStepUsed]), hidx .val (by simp [clauseLoopUsed, clauseStepUsed]), hidx .wBase (by simp [clauseLoopUsed, clauseStepUsed]), hidx .length (by simp [clauseLoopUsed, clauseStepUsed]), hidx .cnf (by simp [clauseLoopUsed, clauseStepUsed]), hidx .bound (by simp [clauseLoopUsed, clauseStepUsed])⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) with
    ⟨hci, hpi, hvi, hdi, hoi, hri, hsi, hbiti, hvali, hwi, hli, hki, hbi⟩
  rcases (⟨hsep .cursor .pol (by decide : (.cursor, .pol) ∈ clauseLoopPairs), hsep .cursor .var (by decide : (.cursor, .var) ∈ clauseLoopPairs), hsep .cursor .done (by decide : (.cursor, .done) ∈ clauseLoopPairs), hsep .var .done (by decide : (.var, .done) ∈ clauseLoopPairs), hsep .bound .cursor (by decide : (.bound, .cursor) ∈ clauseLoopPairs), hsep .bound .pol (by decide : (.bound, .pol) ∈ clauseLoopPairs), hsep .bound .var (by decide : (.bound, .var) ∈ clauseLoopPairs), hsep .bound .done (by decide : (.bound, .done) ∈ clauseLoopPairs), hsep .bound .remaining (by decide : (.bound, .remaining) ∈ clauseLoopPairs), hsep .cursor .length (by decide : (.cursor, .length) ∈ clauseLoopPairs), hsep .length .done (by decide : (.length, .done) ∈ clauseLoopPairs), hsep .remaining .cursor (by decide : (.remaining, .cursor) ∈ clauseLoopPairs), hsep .cursor .bit (by decide : (.cursor, .bit) ∈ clauseLoopPairs), hsep .cursor .val (by decide : (.cursor, .val) ∈ clauseLoopPairs), (hsep .sat .cursor (by decide : (.sat, .cursor) ∈ clauseLoopPairs)).symm, hsep .bound .length (by decide : (.bound, .length) ∈ clauseLoopPairs), hsep .bound .bit (by decide : (.bound, .bit) ∈ clauseLoopPairs), hsep .bound .val (by decide : (.bound, .val) ∈ clauseLoopPairs), (hsep .sat .bound (by decide : (.sat, .bound) ∈ clauseLoopPairs)).symm, hsep .bound .cnf (by decide : (.bound, .cnf) ∈ clauseLoopPairs), hsep .cursor .cnf (by decide : (.cursor, .cnf) ∈ clauseLoopPairs), (hsep .sat .remaining (by decide : (.sat, .remaining) ∈ clauseLoopPairs)).symm, hsep .sat .done (by decide : (.sat, .done) ∈ clauseLoopPairs), hsep .sat .length (by decide : (.sat, .length) ∈ clauseLoopPairs), hsep .cursor .wBase (by decide : (.cursor, .wBase) ∈ clauseLoopPairs), hsep .pol .wBase (by decide : (.pol, .wBase) ∈ clauseLoopPairs), hsep .var .wBase (by decide : (.var, .wBase) ∈ clauseLoopPairs), hsep .done .wBase (by decide : (.done, .wBase) ∈ clauseLoopPairs), hsep .remaining .wBase (by decide : (.remaining, .wBase) ∈ clauseLoopPairs), hsep .bit .wBase (by decide : (.bit, .wBase) ∈ clauseLoopPairs), hsep .val .wBase (by decide : (.val, .wBase) ∈ clauseLoopPairs), hsep .sat .wBase (by decide : (.sat, .wBase) ∈ clauseLoopPairs), hsep .length .wBase (by decide : (.length, .wBase) ∈ clauseLoopPairs), hsep .cnf .wBase (by decide : (.cnf, .wBase) ∈ clauseLoopPairs), hsep .remaining .var (by decide : (.remaining, .var) ∈ clauseLoopPairs), hsep .remaining .pol (by decide : (.remaining, .pol) ∈ clauseLoopPairs), hsep .remaining .done (by decide : (.remaining, .done) ∈ clauseLoopPairs), hsep .remaining .bit (by decide : (.remaining, .bit) ∈ clauseLoopPairs), hsep .remaining .val (by decide : (.remaining, .val) ∈ clauseLoopPairs)⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) with
    ⟨hcp, hcv, hcdN, hvd, hbc, hbp, hbv, hbdN, hbr, hcl, hld, hrc, hcbit, hcval, hcsat, hbl, hbb, hbval, hbs, hbk, hck, hrs, hsd, hsl, hcw, hpw, hvw, hdw, hrw, hbw, hvalw, hsw, hlw, hkw, hrv, hrp, hrd, hrbit, hrval⟩
  set body := decodeCNFEvalClauseStepAt (reg .cursor) (reg .pol) (reg .var) (reg .done) (reg .remaining) (reg .sat)
    (reg .bit) (reg .val) (reg .wBase) (reg .length) (reg .cnf) (reg .bound)
  refine programBoundedIn_forN_of_invariant B BND ρ (Expr.reg (reg .outer)) body
    (fun j τ => τ (reg .bound) = BND ∧ τ (reg .wBase) = WB ∧
      τ (reg .cursor) ≤ CUR + j * (1 + BND + BND * (BND + 1)))
    ?_ hcount (fun j _ => ?_) (fun j _ τ hI => ?_)
  · show ExprBoundedIn B ρ (Expr.reg (reg .outer))
    exact hoi
  · have hboundτ : (loopEval body j ρ) (reg .bound) = BND :=
      (decodeCNFEvalClauseStepAt_loopEval_bound_frame (reg .cursor) (reg .pol) (reg .var) (reg .done)
        (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .length) (reg .cnf) (reg .bound) j ρ
        hbc hbp hbv hbdN hbl hbr hbs hbb hbval hbk).trans hbd
    have hwτ : (loopEval body j ρ) (reg .wBase) = WB :=
      (decodeCNFEvalClauseStepAt_loopEval_wBase_frame (reg .cursor) (reg .pol) (reg .var) (reg .done)
        (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .length) (reg .cnf) (reg .bound) j ρ
        hcw hpw hvw hdw hrw hbw hvalw hsw hlw hkw).trans hwb
    have hcurτ : (loopEval body j ρ) (reg .cursor) ≤ CUR + j * (1 + BND + BND * (BND + 1)) := by
      have hg : (loopEval body j ρ) (reg .cursor) ≤
          ρ (reg .cursor) + j * (1 + ρ (reg .bound) + ρ (reg .bound) * (ρ (reg .bound) + 1)) :=
        decodeCNFEvalClauseStepAt_cursor_le (reg .cursor) (reg .pol) (reg .var) (reg .done)
          (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .length) (reg .cnf) (reg .bound) j ρ
          hcp hcv hcdN hcl hld hrc hcbit hcval hcsat hbc hbp hbv hbdN hbl hbr hbb hbval hbs hbk
          hck hrs
      rw [hbd] at hg
      omega
    exact ⟨hboundτ, hwτ, hcurτ⟩
  · obtain ⟨hbdτ, hwτ, hcurτ⟩ := hI
    have hjB : j ≤ BND := by omega
    have hmb : j * (1 + BND + BND * (BND + 1)) ≤ BND * (1 + BND + BND * (BND + 1)) :=
      Nat.mul_le_mul_right _ hjB
    refine programBoundedIn_decodeCNFEvalClauseStepAt_core B reg τ
      (Separates.of_subset hsep clauseStepPairs_subset_clauseLoopPairs)
      (RegsLe.mono clauseStepUsed_subset_clauseLoopUsed hidx) ⟨?_, ?_, ?_⟩
    · rw [hbdτ]; omega
    · rw [hwτ, hbdτ]; exact hwbudget
    · rw [hbdτ]; omega
/-- Layout version of the clause-loop resource core: separation and index bounds come
wholesale from the layout. -/
@[stage_impl] lemma programBoundedIn_decodeCNFEvalClauseLoop_layout
    (R : RegLayout CNFEvalRole) (B CUR WB BND : ℕ) (ρ : Store) (hRB : R.top ≤ B + 1)
    (hcount : ρ (R.reg .outer) ≤ BND) (hcur : ρ (R.reg .cursor) ≤ CUR) (hwb : ρ (R.reg .wBase) = WB)
    (hbd : ρ (R.reg .bound) = BND) (hb : clauseLoopBudgets B CUR WB BND) :
    ProgramBoundedIn B ρ
      (Program.forN (.reg (R.reg .outer)) (decodeCNFEvalClauseStepAtL R.reg)) :=
  programBoundedIn_decodeCNFEvalClauseLoop_core B R.reg CUR WB BND ρ
    (R.separates clauseLoopPairs clauseLoopPairs_ne) (R.regsLe clauseLoopUsed hRB)
    hcount hcur hwb hbd hb

/-! ## Resource-carrying composition of the prefix and the outer loop

The evaluator's resource proof composed from stages that carry the local value bounds as
facts: `decodeCNFEvalResBounds` bounds the budget cells (`ValuesLeOn`) and pins them to the
entry store, the prefix stages transport the facts, and the loop's per-visit resource proof
reads its budgets off the loop invariant (the cursor growth and the pinned `wBase`/`bound`
values).  No stage assumes a global store bound; the composition replaces the manual
unfolding of the evaluator's `ProgramBoundedIn`. -/

/-- The local resource facts of one evaluator store: the budget cells are bounded by `B`
(`ValuesLeOn`) and pinned to the entry store's values; the scratch cell is pinned without a
value bound, as no resource computation reads it. -/
@[stage_impl] def decodeCNFEvalResBounds (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store) :
    Store → Prop :=
  fun τ => ValuesLeOn B {reg .wBase, reg .bound, reg .cursor} τ ∧
    τ (reg .wBase) = σ (reg .wBase) ∧ τ (reg .bound) = σ (reg .bound)
      ∧ τ (reg .cursor) = σ (reg .cursor) ∧ τ (reg .scratch) = σ (reg .scratch)

/-- The value-fixing pins of one evaluator store, assembled from cells. -/
def decodeCNFEvalPins (reg : CNFEvalRole → ℕ) (σ : Store) : StoreFact :=
  StoreFact.bigAnd [StoreFact.cell (reg .wBase) (σ (reg .wBase)),
    StoreFact.cell (reg .bound) (σ (reg .bound)), StoreFact.cell (reg .cursor) (σ (reg .cursor)),
    StoreFact.cell (reg .scratch) (σ (reg .scratch))]

/-- The facts carried at the composition entry: the budget cells bounded and pinned. -/
def decodeCNFEvalEntryFacts (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store) : Store → Prop :=
  fun ρ => ValuesLeOn B {reg .wBase, reg .bound, reg .cursor} ρ ∧
    (decodeCNFEvalPins reg σ).holds ρ

/-- The facts carried after the done seed. -/
def decodeCNFEvalDoneFacts (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store) :
    Store → Prop :=
  fun ρ => ValuesLeOn B {reg .wBase, reg .bound, reg .cursor} ρ ∧
    ((decodeCNFEvalPins reg σ).holds ρ ∧ ρ (reg .done) = 0)

/-- The facts carried after the outer-count seed: the `wBase`/`scratch`/`bound` pins, the
cursor relaxed to a bound and the count role seeded. -/
def decodeCNFEvalSeededFacts (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store) :
    Store → Prop :=
  fun ρ => ValuesLeOn B {reg .wBase, reg .bound, reg .cursor} ρ ∧
    (((StoreFact.cell (reg .wBase) (σ (reg .wBase))).holds ρ ∧
        (StoreFact.cell (reg .scratch) (σ (reg .scratch))).holds ρ) ∧
      (ρ (reg .cursor) ≤ σ (reg .cursor) ∧
        ((StoreFact.cell (reg .bound) (σ (reg .bound))).holds ρ ∧
          (StoreFact.cell (reg .outer) 0).holds ρ)))

/-- The facts carried after the count decode: the `wBase`/`scratch`/`bound` pins and the
cursor/counter growth bounds. -/
def decodeCNFEvalDecodedFacts (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store) :
    Store → Prop :=
  fun ρ => ValuesLeOn B {reg .wBase, reg .bound, reg .cursor} ρ ∧
    (((StoreFact.cell (reg .wBase) (σ (reg .wBase))).holds ρ ∧
        (StoreFact.cell (reg .scratch) (σ (reg .scratch))).holds ρ) ∧
      ((StoreFact.cell (reg .bound) (σ (reg .bound))).holds ρ ∧
        (ρ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧
          ρ (reg .outer) ≤ 0 + σ (reg .bound))))

/-- The register pairs the program's resource proof separates: the clause loop's plus the
count-role pairs and the scratch pairs read by the carried pins. -/
def progPairs : List (CNFEvalRole × CNFEvalRole) :=
  clauseLoopPairs ++ [(.cursor, .outer), (.done, .outer), (.outer, .bound), (.outer, .wBase),
    (.scratch, .done), (.scratch, .outer), (.scratch, .cursor)]

/-- The roles the program's resource proof indexes. -/
def progUsed : Set CNFEvalRole := clauseLoopUsed

lemma clauseLoopPairs_subset_progPairs : clauseLoopPairs ⊆ progPairs :=
  List.subset_append_left _ _

lemma clauseLoopUsed_subset_progUsed : clauseLoopUsed ⊆ progUsed :=
  fun _ hr => hr

/-- The pairs of `progPairs` are pairs of distinct roles. -/
lemma progPairs_ne (a b : CNFEvalRole) (h : (a, b) ∈ progPairs) : a ≠ b := by
  simp only [progPairs, List.mem_append] at h
  rcases h with h | h
  · exact clauseLoopPairs_ne a b h
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | hm
    all_goals first | decide | nomatch hm

/-- The evaluator's resource composition at a role assignment: one proof against `reg`, from
the pairs it separates and the index bounds of the roles it names. -/
@[stage_impl] lemma decodeCNFEvalProgramAt_resource_stage_core
    (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store)
    (hsep : Separates reg progPairs) (hidx : RegsLe reg progUsed B)
    (hb : decodeCNFEvalBudgets B (σ (reg .cursor)) (σ (reg .wBase)) (σ (reg .bound))) :
    StageSpec B (decodeCNFEvalResBounds B reg σ)
      (decodeCNFEvalProgramAtL reg)
      (({reg .done} : Set ℕ) ∪ ({reg .outer} ∪
        ({r | r = reg .cursor ∨ r = reg .outer ∨ r = reg .done} ∪
          {r | r = reg .cursor ∨ r = reg .pol ∨ r = reg .var ∨ r = reg .done ∨
            r = reg .remaining ∨ r = reg .sat ∨ r = reg .bit ∨ r = reg .val ∨
            r = reg .length ∨ r = reg .cnf})))
      (fun _ => True) := by
  rcases hb with ⟨hwbudget, houterCoarse⟩
  rcases (⟨hidx .cursor (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .pol (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .var (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .done (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .outer (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .remaining (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .sat (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .bit (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .val (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .wBase (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .length (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .cnf (by simp [progUsed, clauseLoopUsed, clauseStepUsed]), hidx .bound (by simp [progUsed, clauseLoopUsed, clauseStepUsed])⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) with
    ⟨hci, hpi, hvi, hdi, hoi, hri, hsi, hbiti, hvali, hwi, hli, hki, hbi⟩
  rcases (⟨hsep .cursor .pol (by decide : (.cursor, .pol) ∈ progPairs), hsep .cursor .var (by decide : (.cursor, .var) ∈ progPairs), hsep .cursor .done (by decide : (.cursor, .done) ∈ progPairs), hsep .var .done (by decide : (.var, .done) ∈ progPairs), hsep .bound .cursor (by decide : (.bound, .cursor) ∈ progPairs), hsep .bound .pol (by decide : (.bound, .pol) ∈ progPairs), hsep .bound .var (by decide : (.bound, .var) ∈ progPairs), hsep .bound .done (by decide : (.bound, .done) ∈ progPairs), hsep .bound .remaining (by decide : (.bound, .remaining) ∈ progPairs), hsep .cursor .length (by decide : (.cursor, .length) ∈ progPairs), hsep .length .done (by decide : (.length, .done) ∈ progPairs), hsep .remaining .cursor (by decide : (.remaining, .cursor) ∈ progPairs), hsep .cursor .bit (by decide : (.cursor, .bit) ∈ progPairs), hsep .cursor .val (by decide : (.cursor, .val) ∈ progPairs), (hsep .sat .cursor (by decide : (.sat, .cursor) ∈ progPairs)).symm, hsep .bound .length (by decide : (.bound, .length) ∈ progPairs), hsep .bound .bit (by decide : (.bound, .bit) ∈ progPairs), hsep .bound .val (by decide : (.bound, .val) ∈ progPairs), (hsep .sat .bound (by decide : (.sat, .bound) ∈ progPairs)).symm, hsep .bound .cnf (by decide : (.bound, .cnf) ∈ progPairs), hsep .cursor .cnf (by decide : (.cursor, .cnf) ∈ progPairs), (hsep .sat .remaining (by decide : (.sat, .remaining) ∈ progPairs)).symm, hsep .sat .done (by decide : (.sat, .done) ∈ progPairs), hsep .sat .length (by decide : (.sat, .length) ∈ progPairs), hsep .cursor .wBase (by decide : (.cursor, .wBase) ∈ progPairs), hsep .pol .wBase (by decide : (.pol, .wBase) ∈ progPairs), hsep .var .wBase (by decide : (.var, .wBase) ∈ progPairs), hsep .done .wBase (by decide : (.done, .wBase) ∈ progPairs), hsep .remaining .wBase (by decide : (.remaining, .wBase) ∈ progPairs), hsep .bit .wBase (by decide : (.bit, .wBase) ∈ progPairs), hsep .val .wBase (by decide : (.val, .wBase) ∈ progPairs), hsep .sat .wBase (by decide : (.sat, .wBase) ∈ progPairs), hsep .length .wBase (by decide : (.length, .wBase) ∈ progPairs), hsep .cnf .wBase (by decide : (.cnf, .wBase) ∈ progPairs), hsep .remaining .var (by decide : (.remaining, .var) ∈ progPairs), hsep .cursor .outer (by decide : (.cursor, .outer) ∈ progPairs), hsep .done .outer (by decide : (.done, .outer) ∈ progPairs), hsep .outer .bound (by decide : (.outer, .bound) ∈ progPairs), hsep .outer .wBase (by decide : (.outer, .wBase) ∈ progPairs), hsep .remaining .pol (by decide : (.remaining, .pol) ∈ progPairs), hsep .remaining .done (by decide : (.remaining, .done) ∈ progPairs), hsep .remaining .bit (by decide : (.remaining, .bit) ∈ progPairs), hsep .remaining .val (by decide : (.remaining, .val) ∈ progPairs)⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) with
    ⟨hcp, hcv, hcd, hvd, hbc, hbp, hbv, hbd, hbr, hcl, hld, hrc, hcbit, hcval, hcsat, hbl, hbb, hbval, hbs, hbk, hck, hrs, hsd, hsl, hcw, hpw, hvw, hdw, hrw, hbw, hvalw, hsw, hlw, hkw, hrv, hco, hdo, hoBnd, how, hrp, hrd, hrbit, hrval⟩
  have hskd : reg .scratch ≠ reg .done :=
    hsep .scratch .done (by decide : (.scratch, .done) ∈ progPairs)
  have hsko : reg .scratch ≠ reg .outer :=
    hsep .scratch .outer (by decide : (.scratch, .outer) ∈ progPairs)
  have hskc : reg .scratch ≠ reg .cursor :=
    hsep .scratch .cursor (by decide : (.scratch, .cursor) ∈ progPairs)
  have hC1 : ReadsOnly (fun a => a ≠ (reg .done))
      (decodeCNFEvalPins reg σ).holds := by
    intro τ τ' he hτ
    exact ⟨(he (reg .wBase) hdw.symm).trans hτ.1, (he (reg .bound) hbd).trans hτ.2.1,
      (he (reg .cursor) hcd).trans hτ.2.2.1, (he (reg .scratch) hskd).trans hτ.2.2.2⟩
  have s1 : StageSpec B
      (decodeCNFEvalEntryFacts B reg σ)
      (Program.assign (reg .done) (.const 0)) {(reg .done)}
      (decodeCNFEvalDoneFacts B reg σ) :=
    StageSpec.assign_const_carry (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hdi (by omega) hC1
  have hC2 : ReadsOnly (fun a => a ≠ (reg .outer))
      (fun ρ => (decodeCNFEvalPins reg σ).holds ρ ∧
        ρ (reg .done) = 0) := by
    intro τ τ' he hτ
    exact ⟨⟨(he (reg .wBase) how.symm).trans hτ.1.1, (he (reg .bound) hoBnd.symm).trans hτ.1.2.1,
      (he (reg .cursor) hco).trans hτ.1.2.2.1, (he (reg .scratch) hsko).trans hτ.1.2.2.2⟩,
      (he (reg .done) hdo).trans hτ.2⟩
  have s2 : StageSpec B
      (decodeCNFEvalDoneFacts B reg σ)
      (Program.assign (reg .outer) (.const 0)) {(reg .outer)}
      (decodeCNFEvalSeededFacts B reg σ) :=
    (StageSpec.assign_const_carry (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hoi (by omega)
      hC2).weaken (fun _ => id) (fun r => id) (fun ρ hρ => by
      obtain ⟨hvals, hpins, hout⟩ := hρ
      obtain ⟨⟨hw, hb, hc, hs⟩, hdone⟩ := hpins
      have hc' : ρ (reg .cursor) = σ (reg .cursor) := hc
      exact ⟨hvals, ⟨hw, hs⟩, by omega, hb, hout⟩)
  have hC3 : ReadsOnly (fun a => a ≠ (reg .cursor) ∧ a ≠ (reg .outer) ∧ a ≠ (reg .done))
      (fun ρ => (StoreFact.cell (reg .wBase) (σ (reg .wBase))).holds ρ ∧
        (StoreFact.cell (reg .scratch) (σ (reg .scratch))).holds ρ) := by
    intro τ τ' he ⟨hw, hs⟩
    exact ⟨(he (reg .wBase) ⟨hcw.symm, how.symm, hdw.symm⟩).trans hw,
      (he (reg .scratch) ⟨hskc, hsko, hskd⟩).trans hs⟩
  have hdS : (reg .done) ∉ ({(reg .wBase), (reg .bound), (reg .cursor)} : Set ℕ) := by
    intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h
    · exact hdw h
    · exact hbd.symm h
    · exact hcd.symm h
  have s3 : StageSpec B
      (decodeCNFEvalSeededFacts B reg σ)
      (decodeNatProgramAt (reg .cursor) (reg .outer) (reg .done) (reg .bound))
      {r | r = (reg .cursor) ∨ r = (reg .outer) ∨ r = (reg .done)}
      (decodeCNFEvalDecodedFacts B reg σ) :=
    StageSpec.decodeUnaryAt (cg := σ (reg .cursor)) (k0 := 0) (lrv := σ (reg .bound))
      (c := (reg .cursor)) (k := (reg .outer)) (d := (reg .done)) (lr := (reg .bound))
      (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hco hcd hdo.symm
      ⟨hbc, hoBnd.symm, hbd⟩ ⟨hci, hoi, hdi, hbi⟩ hC3 hdS (by omega) (by omega)
  have s4 : StageSpec B
      (decodeCNFEvalDecodedFacts B reg σ)
      (Program.forN (.reg (reg .outer))
        (decodeCNFEvalClauseStepAt (reg .cursor) (reg .pol) (reg .var) (reg .done) (reg .remaining) (reg .sat) (reg .bit)
          (reg .val) (reg .wBase) (reg .length) (reg .cnf) (reg .bound)))
      {r | r = (reg .cursor) ∨ r = (reg .pol) ∨ r = (reg .var) ∨ r = (reg .done) ∨ r = (reg .remaining) ∨
        r = (reg .sat) ∨ r = (reg .bit) ∨ r = (reg .val) ∨ r = (reg .length) ∨ r = (reg .cnf)}
      (fun _ => True) := by
    refine StageSpec.of_avoids ?_ (fun _ _ => trivial) (fun ρ hρ => ?_)
    · refine Program.Avoids.mono (P := fun r => r ≠ (reg .cursor) ∧ r ≠ (reg .pol) ∧ r ≠ (reg .var) ∧
          r ≠ (reg .done) ∧ r ≠ (reg .remaining) ∧ r ≠ (reg .sat) ∧ r ≠ (reg .bit) ∧ r ≠ (reg .val) ∧
          r ≠ (reg .length) ∧ r ≠ (reg .cnf)) ?_
        (fun r hr => ⟨fun h => hr (Or.inl h), fun h => hr (Or.inr (Or.inl h)),
          fun h => hr (Or.inr (Or.inr (Or.inl h))), fun h => hr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
          fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
          fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))),
          fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))⟩)
      exact decodeCNFEvalClauseStepAt_avoids_frame (reg .cursor) (reg .pol) (reg .var) (reg .done) (reg .remaining)
        (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .length) (reg .cnf) (reg .bound)
    · obtain ⟨hvals, ⟨hwρ, _⟩, hbdρ, hcurρ, houtρ⟩ := hρ
      exact programBoundedIn_decodeCNFEvalClauseLoop_core B reg
        (σ (reg .cursor) + σ (reg .bound)) (σ (reg .wBase)) (σ (reg .bound)) ρ
        (Separates.of_subset hsep clauseLoopPairs_subset_progPairs)
        (RegsLe.mono clauseLoopUsed_subset_progUsed hidx)
        (by omega) hcurρ hwρ hbdρ ⟨hwbudget, houterCoarse⟩
  exact StageSpec.seq s1 (StageSpec.seq s2 (StageSpec.seq s3 s4))
/-- Layout version of the resource composition core: separation and index bounds come
wholesale from the layout. -/
@[stage_impl] lemma decodeCNFEvalProgramAt_resource_stage_layout
    (R : RegLayout CNFEvalRole) (B : ℕ) (σ : Store) (hRB : R.top ≤ B + 1)
    (hb : decodeCNFEvalBudgets B (σ (R.reg .cursor)) (σ (R.reg .wBase)) (σ (R.reg .bound))) :
    StageSpec B (decodeCNFEvalResBounds B R.reg σ)
      (decodeCNFEvalProgramAtL R.reg)
      (({R.reg .done} : Set ℕ) ∪ ({R.reg .outer} ∪
        ({r | r = R.reg .cursor ∨ r = R.reg .outer ∨ r = R.reg .done} ∪
          {r | r = R.reg .cursor ∨ r = R.reg .pol ∨ r = R.reg .var ∨ r = R.reg .done ∨
            r = R.reg .remaining ∨ r = R.reg .sat ∨ r = R.reg .bit ∨ r = R.reg .val ∨
            r = R.reg .length ∨ r = R.reg .cnf})))
      (fun _ => True) :=
  decodeCNFEvalProgramAt_resource_stage_core B R.reg σ
    (R.separates progPairs progPairs_ne) (R.regsLe progUsed hRB) hb

/-- The program's resource body at a role assignment: the composed stage's resource
component read off at the entry store. -/
@[stage_impl] lemma programBoundedIn_decodeCNFEvalProgramAt_core
    (B : ℕ) (reg : CNFEvalRole → ℕ) (σ : Store)
    (hsep : Separates reg progPairs) (hidx : RegsLe reg progUsed B)
    (hb : decodeCNFEvalBudgets B (σ (reg .cursor)) (σ (reg .wBase)) (σ (reg .bound))) :
    ProgramBoundedIn B σ (decodeCNFEvalProgramAtL reg) := by
  rcases hb with ⟨hwbudget, houterCoarse⟩
  exact ((decodeCNFEvalProgramAt_resource_stage_core B reg σ hsep hidx
    ⟨hwbudget, houterCoarse⟩) σ
    ⟨fun a ha => by
      rcases Set.mem_insert_iff.mp ha with h | h
      · subst h; omega
      · rcases Set.mem_insert_iff.mp h with h | h
        · subst h; omega
        · rw [Set.mem_singleton_iff] at h
          subst h
          omega,
      rfl, rfl, rfl, rfl⟩).2.2

/-- Layout version of the program's resource core: separation and index bounds come
wholesale from the layout. -/
@[stage_impl] lemma programBoundedIn_decodeCNFEvalProgramAt_layout
    (R : RegLayout CNFEvalRole) (B : ℕ) (σ : Store) (hRB : R.top ≤ B + 1)
    (hb : decodeCNFEvalBudgets B (σ (R.reg .cursor)) (σ (R.reg .wBase)) (σ (R.reg .bound))) :
    ProgramBoundedIn B σ (decodeCNFEvalProgramAtL R.reg) :=
  programBoundedIn_decodeCNFEvalProgramAt_core B R.reg σ
    (R.separates progPairs progPairs_ne) (R.regsLe progUsed hRB) hb

/-! ## Resource-connected stage contracts

Each contract below is the `CNFEvalAt` stage contract with its resource component proved
inside, from role-level budgets over the fact values: `hwbudget`/`hinner`/`houterCoarse`
pin the arithmetic the program's operands perform, and the layout's injectivity supplies
every distinctness obligation.  A caller never proves `ProgramBoundedIn` of the program
and never sees a register number. -/

/-- The clause step as a bundled stage whose resource component follows from the entry
budgets. -/
@[stage_contract] lemma decodeCNFEvalClauseStepAt_stage_of_bounds (R : RegLayout CNFEvalRole)
    (B addr v wBase bound : ℕ) (c : Clause) (cs : List Clause) (rest : Bits) (w : List Bool)
    (haddr : R.top ≤ addr) (hb : R.top ≤ wBase) (hWA : wBase < addr)
    (hbound_c : c.lits.length + 1 ≤ bound)
    (hvarbound_c : ∀ l ∈ c.lits, l.var + 1 ≤ bound)
    (hwbudget : wBase + bound ≤ B)
    (hinner : addr + 2 + 2 * bound + bound * (bound + 1) ≤ B) :
    LayoutStage R B (decodeCNFEvalClauseStepAtL R.reg)
      (clauseInvFact R addr v wBase bound (((c :: cs).map encodeClause).flatten ++ rest)
        (c :: cs) w haddr hb)
      (clauseInvFact R (addr + (encodeClause c).length) (if clauseSatBool w c then v else 0)
        wBase bound ((cs.map encodeClause).flatten ++ rest) cs w (by omega) hb)
      (stepFoot R) := by
  refine decodeCNFEvalClauseStepAt_stage R B addr v wBase bound c cs rest w haddr hb hWA
    hbound_c hvarbound_c (fun σ hσ => ?_)
  obtain ⟨hcur, hcnf, hwb, hbd, hbits, hwit⟩ := hσ
  have hRB : R.top ≤ B + 1 := by
    have h1 : addr ≤ B := by omega
    omega
  exact programBoundedIn_decodeCNFEvalClauseStepAt_layout R B σ hRB
    ⟨by rw [hcur, hbd]; omega, by rw [hwb, hbd]; exact hwbudget,
      by rw [hcur, hbd]; exact hinner⟩

/-- The clause loop as a bundled stage whose resource component follows from the entry
budgets and the loop count carried by the outer role. -/
@[stage_contract] lemma decodeCNFEvalClauseLoop_stage_of_bounds (R : RegLayout CNFEvalRole)
    (B addr v wBase bound : ℕ) (cs : List Clause) (rest : Bits) (w : List Bool)
    (haddr : R.top ≤ addr) (hb : R.top ≤ wBase) (hWA : wBase < addr)
    (hs0 : v = 0 ∨ v = 1)
    (hbound : ∀ c ∈ cs, c.lits.length + 1 ≤ bound)
    (hvarbound : ∀ c ∈ cs, ∀ l ∈ c.lits, l.var + 1 ≤ bound)
    (hlen : cs.length + 1 ≤ bound)
    (hwbudget : wBase + bound ≤ B)
    (houterCoarse : addr + bound + bound * (1 + bound + bound * (bound + 1)) +
        2 + 2 * bound + bound * (bound + 1) ≤ B) :
    LayoutStage R B
      (Program.forN (.reg (R.reg .outer)) (decodeCNFEvalClauseStepAtL R.reg))
      (LayoutFact.bigAnd [LayoutFact.reg .outer cs.length,
        clauseInvFact R addr v wBase bound ((cs.map encodeClause).flatten ++ rest) cs w haddr
          hb])
      (LayoutFact.bigAnd [LayoutFact.reg .outer cs.length,
        clauseInvFact R (addr + (cs.map encodeClause).flatten.length)
          (if v = 1 ∧ ∀ c ∈ cs, clauseSatBool w c = true then 1 else 0) wBase bound rest [] w
          (by omega) hb])
      (stepFoot R) := by
  refine decodeCNFEvalClauseLoop_stage R B addr v wBase bound cs rest w haddr hb hWA hs0 hbound
    hvarbound (fun σ hσ => ?_)
  obtain ⟨hcount, hcur, hcnf, hwb, hbd, hbits, hwit⟩ := hσ
  have hRB : R.top ≤ B + 1 := by
    have h1 : addr ≤ B := by omega
    omega
  exact programBoundedIn_decodeCNFEvalClauseLoop_layout R B (addr + bound) wBase bound σ hRB
    (by rw [hcount]; omega) (by rw [hcur]; exact Nat.le_add_right _ _) hwb hbd
    ⟨hwbudget, houterCoarse⟩

/-- The whole evaluator as a bundled stage whose resource component follows from the entry
budgets. -/
@[stage_contract] lemma decodeCNFEvalProgramAt_stage_of_bounds (R : RegLayout CNFEvalRole)
    (B addr wBase bound : ℕ) (cs : List Clause) (rest : Bits) (w : List Bool)
    (haddr : R.top ≤ addr) (hb : R.top ≤ wBase) (hWA : wBase < addr)
    (hbound : cs.length + 1 ≤ bound) (hbound2 : ∀ c ∈ cs, c.lits.length + 1 ≤ bound)
    (hvarbound : ∀ c ∈ cs, ∀ l ∈ c.lits, l.var + 1 ≤ bound)
    (hwbudget : wBase + bound ≤ B)
    (houterCoarse : addr + bound + bound * (1 + bound + bound * (bound + 1)) +
        2 + 2 * bound + bound * (bound + 1) ≤ B) :
    LayoutStage R B (decodeCNFEvalProgramAtL R.reg)
      (clauseInvFact R addr 1 wBase bound (encodeList encodeClause cs ++ rest) cs w haddr hb)
      (LayoutFact.reg .cnf (if ∀ c ∈ cs, clauseSatBool w c = true then 1 else 0))
      (progFoot R) := by
  refine decodeCNFEvalProgramAt_stage R B addr wBase bound cs rest w haddr hb hWA hbound
    hbound2 hvarbound (fun σ hσ => ?_)
  obtain ⟨hcur, hcnf, hwb, hbd, hbits, hwit⟩ := hσ
  have hRB : R.top ≤ B + 1 := by
    have h1 : addr ≤ B := by omega
    omega
  exact programBoundedIn_decodeCNFEvalProgramAt_layout R B σ hRB
    ⟨by rw [hwb, hbd]; exact hwbudget, by rw [hcur, hbd]; exact houterCoarse⟩

#check_stage_discipline all

end NPComplete.CookLevin

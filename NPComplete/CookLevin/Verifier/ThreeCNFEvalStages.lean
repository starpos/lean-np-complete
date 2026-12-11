module

meta import NPComplete.Meta.ApiLayer
meta import NPComplete.Meta.StageDiscipline
meta import NPComplete.Meta.StageDisciplineCheck
public import NPComplete.CookLevin.Verifier.ThreeCNFEvalTop
public import NPComplete.CookLevin.Verifier.ThreeCNFEvalOuterBounded
public import NPComplete.CookLevin.Verifier.CNFEvalStages
public import NPComplete.RAMToTM.Generic.Api.ResStages

/-!
# Resource-carrying stage composition for the ThreeCNF evaluator

The second client of the `ResStages` combinators: the same resource composition shape as
`CNFEvalStages.lean` — value-bounds facts carried across the prefix seeds and unary decoders,
the clause-count loop's per-visit budgets read off the loop invariant — written from
`StageSpec.assign_const_carry`, `StageSpec.decodeUnaryAt` and `StageSpec.forN_le` alone.  The
fixed-arity clause step (`remaining := 3`, constant-count literal loop) shares the literal
leaf (`programBoundedIn_decodeClauseEvalStepAt_of_local_bounds`) with `CNFEvalStages`; only
the budget arithmetic and the frame/growth lemmas are system-specific.
-/

@[expose] public section

namespace NPComplete.CookLevin

open NPComplete.RAMToTM
open NPComplete.BoundedWhile
  (Program Store Expr eval_assign eval_seq writeReg writeReg_diff writeReg_same
    eval_ifNZ eval_forN loopEval loopEval_succ eval_assignInd eval_skip ReadsOnly)
open NPComplete.BoundedWhile (RegLayout LayoutFact Separates RegsLe)

stage_default boundary

/-- The local resource facts of one ThreeCNF-evaluator store: the budget cells are bounded by
`B` (`ValuesLeOn`) and pinned to the entry store's `wBase`/`bound`/`cursor` values. -/
@[stage_impl] def decodeThreeCNFEvalResBounds (B cursorReg wBaseReg boundReg : ℕ) (σ : Store) :
    Store → Prop :=
  fun τ => ValuesLeOn B {wBaseReg, boundReg, cursorReg} τ ∧ τ wBaseReg = σ wBaseReg
    ∧ τ boundReg = σ boundReg ∧ τ cursorReg = σ cursorReg

/-! ## The ThreeCNF evaluator's necessary-separation core

The same shape as `CNFEvalStages.lean`: one proof body per lemma against a role assignment,
and a layout version that supplies separation and index bounds wholesale. -/


/-- The placement used by the standard instantiation. -/
@[stage_layout] def threeStdReg : ThreeCNFEvalRole → Fin 17
  | .bound => ⟨0, by decide⟩
  | .cursor => ⟨1, by decide⟩
  | .wBase => ⟨5, by decide⟩
  | .pol => ⟨6, by decide⟩
  | .var => ⟨7, by decide⟩
  | .outer => ⟨8, by decide⟩
  | .done => ⟨9, by decide⟩
  | .remaining => ⟨10, by decide⟩
  | .sat => ⟨11, by decide⟩
  | .bit => ⟨12, by decide⟩
  | .val => ⟨13, by decide⟩
  | .cnf => ⟨15, by decide⟩
  | .numVarsSkip => ⟨16, by decide⟩

@[stage_layout] lemma threeStdReg_injective : Function.Injective threeStdReg :=
  RegLayout.pairwise_ne_injective ThreeCNFEvalRole.mem_list (by decide)

@[stage_layout] def threeStdLayout : RegLayout ThreeCNFEvalRole :=
  ⟨17, ⟨threeStdReg, threeStdReg_injective⟩⟩

@[stage_layout] lemma threeStdLayout_top : threeStdLayout.top = 17 := rfl

/-- The standard layout fits below the prelude's witness-base lower bound. -/
lemma threeStdLayout_top_le_prelude : threeStdLayout.top ≤ 100 := by decide
@[stage_layout] lemma threeStdLayout_reg_bound : threeStdLayout.reg .bound = 0 := rfl
@[stage_layout] lemma threeStdLayout_reg_cursor : threeStdLayout.reg .cursor = 1 := rfl
@[stage_layout] lemma threeStdLayout_reg_wBase : threeStdLayout.reg .wBase = 5 := rfl
@[stage_layout] lemma threeStdLayout_reg_pol : threeStdLayout.reg .pol = 6 := rfl
@[stage_layout] lemma threeStdLayout_reg_var : threeStdLayout.reg .var = 7 := rfl
@[stage_layout] lemma threeStdLayout_reg_outer : threeStdLayout.reg .outer = 8 := rfl
@[stage_layout] lemma threeStdLayout_reg_done : threeStdLayout.reg .done = 9 := rfl
@[stage_layout] lemma threeStdLayout_reg_remaining : threeStdLayout.reg .remaining = 10 := rfl
@[stage_layout] lemma threeStdLayout_reg_sat : threeStdLayout.reg .sat = 11 := rfl
@[stage_layout] lemma threeStdLayout_reg_bit : threeStdLayout.reg .bit = 12 := rfl
@[stage_layout] lemma threeStdLayout_reg_val : threeStdLayout.reg .val = 13 := rfl
@[stage_layout] lemma threeStdLayout_reg_cnf : threeStdLayout.reg .cnf = 15 := rfl
@[stage_layout] lemma threeStdLayout_reg_numVarsSkip : threeStdLayout.reg .numVarsSkip = 16 := rfl

/-- The register pairs the ThreeCNF clause step's resource proof separates. -/
def threeStepPairs : List (ThreeCNFEvalRole × ThreeCNFEvalRole) :=
  [(.cursor, .pol), (.cursor, .var), (.cursor, .done), (.var, .done), (.bound, .cursor),
    (.bound, .pol), (.bound, .var), (.bound, .done), (.remaining, .cursor), (.cursor, .bit),
    (.cursor, .val), (.bound, .remaining), (.bound, .bit), (.bound, .val), (.cursor, .wBase),
    (.pol, .wBase), (.var, .wBase), (.done, .wBase), (.remaining, .wBase), (.bit, .wBase),
    (.val, .wBase), (.remaining, .var), (.remaining, .pol), (.remaining, .done),
    (.remaining, .bit), (.remaining, .val), (.sat, .cursor), (.sat, .done), (.sat, .remaining),
    (.sat, .bound), (.sat, .wBase)]

/-- The roles the ThreeCNF clause step's resource proof indexes. -/
def threeStepUsed : Set ThreeCNFEvalRole :=
  {.cursor, .pol, .var, .done, .remaining, .sat, .bit, .val, .wBase, .cnf, .bound}

/-- The clause-step budgets at one store: the fixed loop count fits, the `wBase` budget and
the inner-loop budget. -/
def threeStepBudgets (B c wBase bound : ℕ) : Prop :=
  (3:ℕ) ≤ B ∧ wBase + bound ≤ B ∧ c + 3 * (bound + 1) + 1 + bound ≤ B

lemma threeStepBudgets.three {B c wBase bound : ℕ} (h : threeStepBudgets B c wBase bound) :
    (3:ℕ) ≤ B :=
  h.1

lemma threeStepBudgets.wb {B c wBase bound : ℕ} (h : threeStepBudgets B c wBase bound) :
    wBase + bound ≤ B :=
  h.2.1

lemma threeStepBudgets.inner {B c wBase bound : ℕ} (h : threeStepBudgets B c wBase bound) :
    c + 3 * (bound + 1) + 1 + bound ≤ B :=
  h.2.2

/-- The program's budgets at one store. -/
def threeProgramBudgets (B c wBase bound : ℕ) : Prop :=
  wBase + bound ≤ B ∧ (3:ℕ) ≤ B ∧
    c + 2 * bound + bound * (3 * (bound + 1)) + 3 * (bound + 1) + 1 + bound ≤ B

lemma threeProgramBudgets.wb {B c wBase bound : ℕ} (h : threeProgramBudgets B c wBase bound) :
    wBase + bound ≤ B :=
  h.1

lemma threeProgramBudgets.three {B c wBase bound : ℕ} (h : threeProgramBudgets B c wBase bound) :
    (3:ℕ) ≤ B :=
  h.2.1

lemma threeProgramBudgets.outerCoarse {B c wBase bound : ℕ}
    (h : threeProgramBudgets B c wBase bound) :
    c + 2 * bound + bound * (3 * (bound + 1)) + 3 * (bound + 1) + 1 + bound ≤ B :=
  h.2.2

/-- The pairs of `threeStepPairs` are pairs of distinct roles. -/
lemma threeStepPairs_ne (a b : ThreeCNFEvalRole) (h : (a, b) ∈ threeStepPairs) : a ≠ b := by
  simp only [threeStepPairs, List.mem_cons, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
  all_goals first | decide | nomatch hm

def threeClauseUsed : Set ThreeCNFEvalRole :=
  {.cursor, .pol, .var, .done, .remaining, .sat, .bit, .val, .wBase, .bound}

@[stage_impl] lemma programBoundedIn_decodeThreeClauseEvalStepAt_core
    (B : ℕ) (reg : ThreeCNFEvalRole → ℕ) (σ : Store)
    (hsep : Separates reg (decodeClauseEvalLoopPairs .cursor .pol .var .done .remaining
      .sat .bit .val .wBase .bound)) (hidx : RegsLe reg threeClauseUsed B)
    (hb : threeStepBudgets B (σ (reg .cursor)) (σ (reg .wBase)) (σ (reg .bound))) :
    ProgramBoundedIn B σ (decodeThreeClauseEvalStepAt (reg .cursor) (reg .pol) (reg .var)
      (reg .done) (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .bound)) := by
  rcases hb with ⟨h3, hwbudget, hinner⟩
  have hloopidx : RegsLe reg (decodeClauseEvalLoopUsed .cursor .pol .var .done .remaining
      .sat .bit .val .wBase .bound) B := by
    intro a ha
    apply hidx
    simpa [decodeClauseEvalLoopUsed, threeClauseUsed] using ha
  have hsr := hsep .sat .remaining (by decide)
  have hsc := hsep .sat .cursor (by decide)
  have hsb := hsep .sat .bound (by decide)
  have hsw := hsep .sat .wBase (by decide)
  have hrc := hsep .remaining .cursor (by decide)
  have hbr := hsep .bound .remaining (by decide)
  have hrw := hsep .remaining .wBase (by decide)
  unfold decodeThreeClauseEvalStepAt
  simp only [ProgramBoundedIn, ExprBoundedIn, Expr.eval]
  refine ⟨⟨hidx .remaining (by simp [threeClauseUsed]), h3⟩,
    ⟨⟨hidx .sat (by simp [threeClauseUsed]), Nat.zero_le B⟩, ?_⟩⟩
  set σ1 := (Program.assign (reg .sat) (.const 0)).eval
    ((Program.assign (reg .remaining) (.const 3)).eval σ) with hσ1def
  have hσ1rem : σ1 (reg .remaining) = 3 := by
    rw [hσ1def, eval_assign, Expr.eval,
      writeReg_diff _ (reg .sat) 0 (reg .remaining) hsr.symm,
      eval_assign, Expr.eval, writeReg_same]
  have hσ1cur : σ1 (reg .cursor) = σ (reg .cursor) := by
    rw [hσ1def, eval_assign, Expr.eval,
      writeReg_diff _ (reg .sat) 0 (reg .cursor) hsc.symm, eval_assign, Expr.eval,
      writeReg_diff _ (reg .remaining) 3 (reg .cursor) hrc.symm]
  have hσ1bnd : σ1 (reg .bound) = σ (reg .bound) := by
    rw [hσ1def, eval_assign, Expr.eval,
      writeReg_diff _ (reg .sat) 0 (reg .bound) hsb.symm, eval_assign, Expr.eval,
      writeReg_diff _ (reg .remaining) 3 (reg .bound) hbr]
  have hσ1w : σ1 (reg .wBase) = σ (reg .wBase) := by
    rw [hσ1def, eval_assign, Expr.eval,
      writeReg_diff _ (reg .sat) 0 (reg .wBase) hsw.symm, eval_assign, Expr.eval,
      writeReg_diff _ (reg .remaining) 3 (reg .wBase) hrw.symm]
  exact programBoundedIn_decodeClauseEvalLoopAt_core B 3 reg .cursor .pol .var .done .remaining
    .sat .bit .val .wBase .bound σ1 (.const 3) hsep hloopidx h3 (by simp [Expr.eval])
    (by rw [hσ1rem]) h3 (by rw [hσ1cur, hσ1bnd]; exact hinner)
    (by rw [hσ1w, hσ1bnd]; exact hwbudget)

/-- The ThreeCNF clause step's resource body at a role assignment. -/
@[stage_impl] lemma programBoundedIn_decodeThreeCNFEvalClauseStepAt_core
    (B : ℕ) (reg : ThreeCNFEvalRole → ℕ) (σ : Store)
    (hsep : Separates reg threeStepPairs) (hidx : RegsLe reg threeStepUsed B)
    (hb : threeStepBudgets B (σ (reg .cursor)) (σ (reg .wBase)) (σ (reg .bound))) :
    ProgramBoundedIn B σ
      (decodeThreeCNFEvalClauseStepAt (reg .cursor) (reg .pol) (reg .var) (reg .done)
        (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .cnf)
        (reg .bound)) := by
  have hsep' : Separates reg (decodeClauseEvalLoopPairs .cursor .pol .var .done .remaining
      .sat .bit .val .wBase .bound) := by
    have hsub : decodeClauseEvalLoopPairs .cursor .pol .var .done .remaining .sat .bit .val
        .wBase .bound ⊆ threeStepPairs := by decide
    intro a b hab
    exact hsep a b (hsub hab)
  have hsmall : RegsLe reg threeClauseUsed B := by
    intro a ha
    apply hidx
    simp only [threeClauseUsed, threeStepUsed, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    tauto
  change ProgramBoundedIn B σ
    ((decodeThreeClauseEvalStepAt (reg .cursor) (reg .pol) (reg .var) (reg .done)
      (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .bound)).seq
        (andIntoProg (reg .sat) (reg .cnf)))
  simp only [ProgramBoundedIn]
  exact ⟨programBoundedIn_decodeThreeClauseEvalStepAt_core B reg σ hsep' hsmall hb,
    programBoundedIn_andIntoProg B (reg .sat) (reg .cnf) _
      (hidx .sat (by simp [threeStepUsed])) (hidx .cnf (by simp [threeStepUsed]))⟩

/-- Layout version of the ThreeCNF clause-step resource core: separation and index bounds
come wholesale from the layout. -/
@[stage_impl] lemma programBoundedIn_decodeThreeCNFEvalClauseStepAt_layout
    (R : RegLayout ThreeCNFEvalRole) (B : ℕ) (σ : Store) (hRB : R.top ≤ B + 1)
    (hb : threeStepBudgets B (σ (R.reg .cursor)) (σ (R.reg .wBase)) (σ (R.reg .bound))) :
    ProgramBoundedIn B σ
      (decodeThreeCNFEvalClauseStepAt (R.reg .cursor) (R.reg .pol) (R.reg .var) (R.reg .done)
        (R.reg .remaining) (R.reg .sat) (R.reg .bit) (R.reg .val) (R.reg .wBase) (R.reg .cnf)
        (R.reg .bound)) :=
  programBoundedIn_decodeThreeCNFEvalClauseStepAt_core B R.reg σ
    (R.separates threeStepPairs threeStepPairs_ne) (R.regsLe threeStepUsed hRB) hb

/-- The register pairs the ThreeCNF program's resource proof separates: the clause step's
plus the prefix/loop pairs. -/
def threeProgPairs : List (ThreeCNFEvalRole × ThreeCNFEvalRole) :=
  threeStepPairs ++ [(.cursor, .numVarsSkip), (.numVarsSkip, .done), (.cursor, .outer),
    (.done, .outer), (.outer, .wBase), (.bound, .outer), (.numVarsSkip, .outer),
    (.bound, .numVarsSkip), (.numVarsSkip, .wBase), (.cursor, .cnf), (.bound, .cnf),
    (.cnf, .wBase)]

/-- The roles the ThreeCNF program's resource proof indexes. -/
def threeProgUsed : Set ThreeCNFEvalRole :=
  insert .numVarsSkip (insert .outer threeStepUsed)

lemma threeStepPairs_subset_threeProgPairs : threeStepPairs ⊆ threeProgPairs :=
  List.subset_append_left _ _

lemma threeStepUsed_subset_threeProgUsed : threeStepUsed ⊆ threeProgUsed :=
  (Set.subset_insert _ _).trans (Set.subset_insert _ _)

/-- The pairs of `threeProgPairs` are pairs of distinct roles. -/
lemma threeProgPairs_ne (a b : ThreeCNFEvalRole) (h : (a, b) ∈ threeProgPairs) : a ≠ b := by
  simp only [threeProgPairs, List.mem_append] at h
  rcases h with h | h
  · exact threeStepPairs_ne a b h
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
    all_goals first | decide | nomatch hm

def threeClauseLoopPairs : List (ThreeCNFEvalRole × ThreeCNFEvalRole) :=
  threeStepPairs ++ [(.cursor, .cnf), (.bound, .cnf), (.cnf, .wBase)]

def threeClauseLoopUsed : Set ThreeCNFEvalRole := threeStepUsed ∪ {.outer}

@[stage_impl] lemma decodeThreeCNFEvalClauseLoop_resource_stage (B C W N : ℕ)
    (reg : ThreeCNFEvalRole → ℕ) (hsep : Separates reg threeClauseLoopPairs)
    (hidx : RegsLe reg threeClauseLoopUsed B) (h3 : 3 ≤ B)
    (hw : W + N ≤ B) (hbudget : C + N * (3 * (N + 1)) + 3 * (N + 1) + 1 + N ≤ B) :
    StageSpec B
      (fun τ => τ (reg .wBase) = W ∧ τ (reg .bound) = N ∧ τ (reg .cursor) ≤ C ∧ τ (reg .outer) ≤ N)
      (Program.forN (.reg (reg .outer)) (decodeThreeCNFEvalClauseStepAt (reg .cursor) (reg .pol)
        (reg .var) (reg .done) (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase)
        (reg .cnf) (reg .bound)))
      {r | r = reg .cursor ∨ r = reg .pol ∨ r = reg .var ∨ r = reg .done ∨ r = reg .remaining ∨
        r = reg .sat ∨ r = reg .bit ∨ r = reg .val ∨ r = reg .cnf} (fun _ => True) := by
  have hcp := hsep .cursor .pol (by decide)
  have hcv := hsep .cursor .var (by decide)
  have hcd := hsep .cursor .done (by decide)
  have hbc := hsep .bound .cursor (by decide)
  have hbp := hsep .bound .pol (by decide)
  have hbv := hsep .bound .var (by decide)
  have hbd := hsep .bound .done (by decide)
  have hbr := hsep .bound .remaining (by decide)
  have hck := hsep .cursor .cnf (by decide)
  have hbk := hsep .bound .cnf (by decide)
  have hrc := hsep .remaining .cursor (by decide)
  have hcbit := hsep .cursor .bit (by decide)
  have hcval := hsep .cursor .val (by decide)
  have hcsat := (hsep .sat .cursor (by decide)).symm
  have hbb := hsep .bound .bit (by decide)
  have hbval := hsep .bound .val (by decide)
  have hbs := (hsep .sat .bound (by decide)).symm
  have hcw := hsep .cursor .wBase (by decide)
  have hpw := hsep .pol .wBase (by decide)
  have hvw := hsep .var .wBase (by decide)
  have hdw := hsep .done .wBase (by decide)
  have hrw := hsep .remaining .wBase (by decide)
  have hbw := hsep .bit .wBase (by decide)
  have hvalw := hsep .val .wBase (by decide)
  have hsw := hsep .sat .wBase (by decide)
  have hkw := hsep .cnf .wBase (by decide)
  have hoi := hidx .outer (by simp [threeClauseLoopUsed])
  refine StageSpec.forN_le (N := N)
    (I := fun j τ => τ (reg .bound) = N ∧ τ (reg .wBase) = W ∧
      τ (reg .cursor) ≤ C + j * (3 * (N + 1))) ?_ ?_ ?_ ?_ ?_
  · intro ρ _; show ExprBoundedIn B ρ (Expr.reg (reg .outer)); exact hoi
  · intro ρ hρ; show (Expr.reg (reg .outer)).eval ρ ≤ N
    simpa only [Expr.eval] using hρ.2.2.2
  · intro ρ hρ j _
    obtain ⟨hwρ, hbdρ, hcurρ, _⟩ := hρ
    have hboundτ := (decodeThreeCNFEvalClauseStepAt_loopEval_bound_frame (reg .cursor) (reg .pol)
      (reg .var) (reg .done) (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase)
      (reg .cnf) (reg .bound) j ρ hbr hbs hbc hbp hbv hbd hbb hbval hbk).trans hbdρ
    have hwτ := (decodeThreeCNFEvalClauseStepAt_loopEval_wBase_frame (reg .cursor) (reg .pol)
      (reg .var) (reg .done) (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase)
      (reg .cnf) (reg .bound) j ρ hrw hsw hcw hpw hvw hdw hbw hvalw hkw).trans hwρ
    have hg := decodeThreeCNFEvalClauseStepAt_cursor_le (reg .cursor) (reg .pol) (reg .var)
      (reg .done) (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .cnf)
      (reg .bound) j ρ hcp hcv hcd hrc hcbit hcval hcsat hck hbc hbp hbv hbd hbr hbb hbval hbs hbk
    rw [hbdρ] at hg
    exact ⟨hboundτ, hwτ, by omega⟩
  · refine Program.Avoids.mono (P := fun r => r ≠ reg .cursor ∧ r ≠ reg .pol ∧ r ≠ reg .var ∧
        r ≠ reg .done ∧ r ≠ reg .remaining ∧ r ≠ reg .sat ∧ r ≠ reg .bit ∧ r ≠ reg .val ∧ r ≠ reg .cnf) ?_ ?_
    · exact decodeThreeCNFEvalClauseStepAt_avoids_frame (reg .cursor) (reg .pol) (reg .var) (reg .done)
        (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase) (reg .cnf) (reg .bound)
    · intro r hr
      simp only [Set.mem_ofPred_eq, not_or] at hr
      exact hr
  · intro j _ τ hI
    obtain ⟨hbdτ, hwτ, hcurτ⟩ := hI
    have hjB : j ≤ N := by omega
    have hmb : j * (3 * (N + 1)) ≤ N * (3 * (N + 1)) := Nat.mul_le_mul_right _ hjB
    apply programBoundedIn_decodeThreeCNFEvalClauseStepAt_core B reg τ
    · apply Separates.of_subset hsep
      exact List.subset_append_left _ _
    · apply RegsLe.mono _ hidx
      exact Set.subset_union_left
    · exact ⟨h3, by rw [hwτ, hbdτ]; exact hw, by rw [hbdτ]; omega⟩

/-- The ThreeCNF evaluator's resource composition at a role assignment. -/
@[stage_impl] lemma decodeThreeCNFEvalProgramAt_resource_stage_core
    (B : ℕ) (reg : ThreeCNFEvalRole → ℕ) (σ : Store)
    (hsep : Separates reg threeProgPairs) (hidx : RegsLe reg threeProgUsed B)
    (hb : threeProgramBudgets B (σ (reg .cursor)) (σ (reg .wBase)) (σ (reg .bound))) :
    StageSpec B (decodeThreeCNFEvalResBounds B (reg .cursor) (reg .wBase) (reg .bound) σ)
      (decodeThreeCNFEvalProgramAt (reg .cursor) (reg .pol) (reg .var) (reg .done)
        (reg .outer) (reg .remaining) (reg .sat) (reg .bit) (reg .val) (reg .wBase)
        (reg .cnf) (reg .bound) (reg .numVarsSkip))
      (({reg .done} : Set ℕ) ∪ ({reg .numVarsSkip} ∪
        ({r | r = reg .cursor ∨ r = reg .numVarsSkip ∨ r = reg .done} ∪
          (({reg .done} : Set ℕ) ∪ ({reg .outer} ∪
            ({r | r = reg .cursor ∨ r = reg .outer ∨ r = reg .done} ∪
              {r | r = reg .cursor ∨ r = reg .pol ∨ r = reg .var ∨ r = reg .done ∨
                r = reg .remaining ∨ r = reg .sat ∨ r = reg .bit ∨ r = reg .val ∨
                r = reg .cnf}))))))
      (fun _ => True) := by
  rcases hb with ⟨hwbudget, h3, houterCoarse⟩
  have hci := hidx .cursor (by simp [threeProgUsed, threeStepUsed])
  have hdi := hidx .done (by simp [threeProgUsed, threeStepUsed])
  have hoi := hidx .outer (by simp [threeProgUsed, threeStepUsed])
  have hbi := hidx .bound (by simp [threeProgUsed, threeStepUsed])
  have hnvi := hidx .numVarsSkip (by simp [threeProgUsed, threeStepUsed])
  have hcd := hsep .cursor .done (by decide)
  have hbc := hsep .bound .cursor (by decide)
  have hbd := hsep .bound .done (by decide)
  have hcl := hsep .cursor .numVarsSkip (by decide)
  have hld := hsep .numVarsSkip .done (by decide)
  have hco := hsep .cursor .outer (by decide)
  have hdo := hsep .done .outer (by decide)
  have how := hsep .outer .wBase (by decide)
  have hbo := hsep .bound .outer (by decide)
  have hno := hsep .numVarsSkip .outer (by decide)
  have hbl := hsep .bound .numVarsSkip (by decide)
  have hnw := hsep .numVarsSkip .wBase (by decide)
  have hcw := hsep .cursor .wBase (by decide)
  have hdw := hsep .done .wBase (by decide)
  have hC1 : ReadsOnly (fun a => a ≠ (reg .done))
      (fun ρ => ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .cursor) = σ (reg .cursor)) := by
    intro τ τ' he hτ
    exact ⟨(he (reg .wBase) hdw.symm).trans hτ.1, (he (reg .bound) hbd).trans hτ.2.1,
      (he (reg .cursor) hcd).trans hτ.2.2⟩
  have s1 : StageSpec B
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧
        (ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .cursor) = σ (reg .cursor)))
      (Program.assign (reg .done) (.const 0)) {(reg .done)}
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧
        (ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .cursor) = σ (reg .cursor)) ∧
        ρ (reg .done) = 0) :=
    StageSpec.assign_const_carry (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hdi (by omega) hC1
  have hC2 : ReadsOnly (fun a => a ≠ (reg .numVarsSkip))
      (fun ρ => (ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .cursor) = σ (reg .cursor))
        ∧ ρ (reg .done) = 0) := by
    intro τ τ' he hτ
    exact ⟨⟨(he (reg .wBase) hnw.symm).trans hτ.1.1, (he (reg .bound) hbl).trans hτ.1.2.1,
      (he (reg .cursor) hcl).trans hτ.1.2.2⟩, (he (reg .done) hld.symm).trans hτ.2⟩
  have s2 : StageSpec B
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧
        (ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .cursor) = σ (reg .cursor)) ∧
        ρ (reg .done) = 0)
      (Program.assign (reg .numVarsSkip) (.const 0)) {(reg .numVarsSkip)}
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧ ρ (reg .wBase) = σ (reg .wBase) ∧
        ρ (reg .cursor) ≤ σ (reg .cursor) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .numVarsSkip) = 0) :=
    (StageSpec.assign_const_carry (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hnvi (by omega)
      hC2).weaken (fun _ => id) (fun r => id) (fun ρ hρ => by
      obtain ⟨hvals, hpins, hout⟩ := hρ
      obtain ⟨⟨hw, hb, hc⟩, hdone⟩ := hpins
      exact ⟨hvals, hw, by omega, hb, hout⟩)
  have hC3 : ReadsOnly (fun a => a ≠ (reg .cursor) ∧ a ≠ (reg .numVarsSkip) ∧ a ≠ (reg .done))
      (fun ρ => ρ (reg .wBase) = σ (reg .wBase)) := by
    intro τ τ' he hτ
    exact (he (reg .wBase) ⟨hcw.symm, hnw.symm, hdw.symm⟩).trans hτ
  have hdS : (reg .done) ∉ ({(reg .wBase), (reg .bound), (reg .cursor)} : Set ℕ) := by
    intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h
    · exact hdw h
    · exact hbd.symm h
    · exact hcd.symm h
  have s3 : StageSpec B
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧ ρ (reg .wBase) = σ (reg .wBase) ∧
        ρ (reg .cursor) ≤ σ (reg .cursor) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .numVarsSkip) = 0)
      (decodeNatProgramAt (reg .cursor) (reg .numVarsSkip) (reg .done) (reg .bound))
      {r | r = (reg .cursor) ∨ r = (reg .numVarsSkip) ∨ r = (reg .done)}
      (fun τ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} τ ∧ τ (reg .wBase) = σ (reg .wBase) ∧
        τ (reg .bound) = σ (reg .bound) ∧ τ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧
        τ (reg .numVarsSkip) ≤ 0 + σ (reg .bound)) :=
    StageSpec.decodeUnaryAt (cg := σ (reg .cursor)) (k0 := 0) (lrv := σ (reg .bound))
      (c := (reg .cursor)) (k := (reg .numVarsSkip)) (d := (reg .done)) (lr := (reg .bound))
      (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hcl hcd hld
      ⟨hbc, hbl, hbd⟩ ⟨hci, hnvi, hdi, hbi⟩ hC3 hdS (by omega) (by omega)
  have hC4 : ReadsOnly (fun a => a ≠ (reg .done))
      (fun ρ => ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧
        ρ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧ ρ (reg .numVarsSkip) ≤ 0 + σ (reg .bound)) := by
    intro τ τ' he hτ
    exact ⟨(he (reg .wBase) hdw.symm).trans hτ.1, (he (reg .bound) hbd).trans hτ.2.1,
      by have h1 := he (reg .cursor) hcd; omega,
      by have h1 := he (reg .numVarsSkip) hld; omega⟩
  have s4 : StageSpec B
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧ ρ (reg .wBase) = σ (reg .wBase) ∧
        ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧
        ρ (reg .numVarsSkip) ≤ 0 + σ (reg .bound))
      (Program.assign (reg .done) (.const 0)) {(reg .done)}
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧
        (ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧
          ρ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧ ρ (reg .numVarsSkip) ≤ 0 + σ (reg .bound)) ∧
        ρ (reg .done) = 0) :=
    StageSpec.assign_const_carry (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hdi (by omega) hC4
  have hC5 : ReadsOnly (fun a => a ≠ (reg .outer))
      (fun ρ => (ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧
          ρ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧ ρ (reg .numVarsSkip) ≤ 0 + σ (reg .bound)) ∧
        ρ (reg .done) = 0) := by
    intro τ τ' he hτ
    refine ⟨⟨(he (reg .wBase) how.symm).trans hτ.1.1, (he (reg .bound) hbo).trans hτ.1.2.1,
      by have h1 := he (reg .cursor) hco; omega,
      by have h1 := he (reg .numVarsSkip) hno; omega⟩,
      (he (reg .done) hdo).trans hτ.2⟩
  have s5 : StageSpec B
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧
        (ρ (reg .wBase) = σ (reg .wBase) ∧ ρ (reg .bound) = σ (reg .bound) ∧
          ρ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧ ρ (reg .numVarsSkip) ≤ 0 + σ (reg .bound)) ∧
        ρ (reg .done) = 0)
      (Program.assign (reg .outer) (.const 0)) {(reg .outer)}
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧ ρ (reg .wBase) = σ (reg .wBase) ∧
        ρ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .outer) = 0) :=
    (StageSpec.assign_const_carry (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hoi (by omega)
      hC5).weaken (fun _ => id) (fun r => id) (fun ρ hρ => by
      obtain ⟨hvals, hpins, hout⟩ := hρ
      obtain ⟨⟨hw, hb, hc, hn⟩, hdone⟩ := hpins
      exact ⟨hvals, hw, by omega, hb, hout⟩)
  have hC6 : ReadsOnly (fun a => a ≠ (reg .cursor) ∧ a ≠ (reg .outer) ∧ a ≠ (reg .done))
      (fun ρ => ρ (reg .wBase) = σ (reg .wBase)) := by
    intro τ τ' he hτ
    exact (he (reg .wBase) ⟨hcw.symm, how.symm, hdw.symm⟩).trans hτ
  have s6 : StageSpec B
      (fun ρ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} ρ ∧ ρ (reg .wBase) = σ (reg .wBase) ∧
        ρ (reg .cursor) ≤ σ (reg .cursor) + σ (reg .bound) ∧ ρ (reg .bound) = σ (reg .bound) ∧ ρ (reg .outer) = 0)
      (decodeNatProgramAt (reg .cursor) (reg .outer) (reg .done) (reg .bound))
      {r | r = (reg .cursor) ∨ r = (reg .outer) ∨ r = (reg .done)}
      (fun τ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} τ ∧ τ (reg .wBase) = σ (reg .wBase) ∧
        τ (reg .bound) = σ (reg .bound) ∧ τ (reg .cursor) ≤ (σ (reg .cursor) + σ (reg .bound)) + σ (reg .bound) ∧
        τ (reg .outer) ≤ 0 + σ (reg .bound)) :=
    StageSpec.decodeUnaryAt (cg := σ (reg .cursor) + σ (reg .bound)) (k0 := 0) (lrv := σ (reg .bound))
      (c := (reg .cursor)) (k := (reg .outer)) (d := (reg .done)) (lr := (reg .bound))
      (S := {(reg .wBase), (reg .bound), (reg .cursor)}) hco hcd hdo.symm
      ⟨hbc, hbo, hbd⟩ ⟨hci, hoi, hdi, hbi⟩ hC6 hdS (by omega) (by omega)
  have hsep' : Separates reg threeClauseLoopPairs := by
    have hsub : threeClauseLoopPairs ⊆ threeProgPairs := by decide
    exact Separates.of_subset hsep hsub
  have hidx' : RegsLe reg threeClauseLoopUsed B := by
    apply RegsLe.mono _ hidx
    intro a ha
    simp only [threeClauseLoopUsed, threeProgUsed, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha ⊢
    tauto
  have s7 : StageSpec B
      (fun τ => ValuesLeOn B {(reg .wBase), (reg .bound), (reg .cursor)} τ ∧ τ (reg .wBase) = σ (reg .wBase) ∧
        τ (reg .bound) = σ (reg .bound) ∧ τ (reg .cursor) ≤ (σ (reg .cursor) + σ (reg .bound)) + σ (reg .bound) ∧
        τ (reg .outer) ≤ 0 + σ (reg .bound))
      (Program.forN (.reg (reg .outer))
        (decodeThreeCNFEvalClauseStepAt (reg .cursor) (reg .pol) (reg .var) (reg .done) (reg .remaining) (reg .sat)
          (reg .bit) (reg .val) (reg .wBase) (reg .cnf) (reg .bound)))
      {r | r = (reg .cursor) ∨ r = (reg .pol) ∨ r = (reg .var) ∨ r = (reg .done) ∨ r = (reg .remaining) ∨
        r = (reg .sat) ∨ r = (reg .bit) ∨ r = (reg .val) ∨ r = (reg .cnf)}
      (fun _ => True) := by
    exact (decodeThreeCNFEvalClauseLoop_resource_stage B
      ((σ (reg .cursor) + σ (reg .bound)) + σ (reg .bound)) (σ (reg .wBase))
      (σ (reg .bound)) reg hsep' hidx' h3 hwbudget (by omega)).weaken
        (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩) (fun _ => id) (fun _ => id)
  exact StageSpec.seq s1 (StageSpec.seq s2 (StageSpec.seq s3
    (StageSpec.seq s4 (StageSpec.seq s5 (StageSpec.seq s6 s7)))))
/-- Layout version of the ThreeCNF resource composition core: separation and index bounds
come wholesale from the layout. -/
@[stage_impl] lemma decodeThreeCNFEvalProgramAt_resource_stage_layout
    (R : RegLayout ThreeCNFEvalRole) (B : ℕ) (σ : Store) (hRB : R.top ≤ B + 1)
    (hb : threeProgramBudgets B (σ (R.reg .cursor)) (σ (R.reg .wBase)) (σ (R.reg .bound))) :
    StageSpec B (decodeThreeCNFEvalResBounds B (R.reg .cursor) (R.reg .wBase) (R.reg .bound) σ)
      (decodeThreeCNFEvalProgramAt (R.reg .cursor) (R.reg .pol) (R.reg .var) (R.reg .done)
        (R.reg .outer) (R.reg .remaining) (R.reg .sat) (R.reg .bit) (R.reg .val) (R.reg .wBase)
        (R.reg .cnf) (R.reg .bound) (R.reg .numVarsSkip))
      (({R.reg .done} : Set ℕ) ∪ ({R.reg .numVarsSkip} ∪
        ({r | r = R.reg .cursor ∨ r = R.reg .numVarsSkip ∨ r = R.reg .done} ∪
          (({R.reg .done} : Set ℕ) ∪ ({R.reg .outer} ∪
            ({r | r = R.reg .cursor ∨ r = R.reg .outer ∨ r = R.reg .done} ∪
              {r | r = R.reg .cursor ∨ r = R.reg .pol ∨ r = R.reg .var ∨ r = R.reg .done ∨
                r = R.reg .remaining ∨ r = R.reg .sat ∨ r = R.reg .bit ∨ r = R.reg .val ∨
                r = R.reg .cnf}))))))
      (fun _ => True) :=
  decodeThreeCNFEvalProgramAt_resource_stage_core B R.reg σ
    (R.separates threeProgPairs threeProgPairs_ne) (R.regsLe threeProgUsed hRB) hb

#check_stage_discipline all

end NPComplete.CookLevin

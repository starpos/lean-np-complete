module

meta import NPComplete.Meta.ApiLayer
public import NPComplete.RAMToTM.Generic.Api.CompileExecBounded
public import NPComplete.RAMToTM.Generic.Api.StageSpec

/-!
# Dynamic control cells

The output region's length is known only at run time, so fixed control-cell addresses could
collide with it. Addressing control cell `j` at `σ 0 + j` makes cell `0` the dynamic base.
-/

@[expose] public section

namespace NPComplete.RAMToTM

open NPComplete.BoundedWhile (Program Store Expr eval_assignInd writeReg_same writeReg_diff)

/-- Address expression of control cell `j`: `j` past whatever cell `0` currently
    holds. -/
@[construction_api] def ctlAddr (j : ℕ) : Expr := .add (.reg 0) (.const j)

/-- Value held in control cell `j`. -/
@[construction_api] def ctlCell (j : ℕ) : Expr := .regInd (ctlAddr j)

/-- Write `e` into control cell `j`. -/
@[construction_api] def ctlAssign (j : ℕ) (e : Expr) : Program := .assignInd (ctlAddr j) e

@[construction_api] lemma ctlAddr_eval (j : ℕ) (σ : Store) : (ctlAddr j).eval σ = σ 0 + j := by
  simp [ctlAddr, Expr.eval]

@[construction_api] lemma ctlCell_eval (j : ℕ) (σ : Store) : (ctlCell j).eval σ = σ (σ 0 + j) := by
  simp [ctlCell, Expr.eval, ctlAddr_eval]

@[construction_api] lemma ctlAssign_eval_same (j : ℕ) (e : Expr) (σ : Store) :
    ((ctlAssign j e).eval σ) (σ 0 + j) = e.eval σ := by
  simp [ctlAssign, eval_assignInd, ctlAddr_eval, writeReg_same]

@[construction_api] lemma ctlAssign_eval_diff (j : ℕ) (e : Expr) (σ : Store) (r : ℕ)
    (h : r ≠ σ 0 + j) :
    ((ctlAssign j e).eval σ) r = σ r := by
  simp only [ctlAssign, eval_assignInd, ctlAddr_eval]
  exact writeReg_diff σ (σ 0 + j) (e.eval σ) r h

@[construction_api] lemma ctlAssign_zero (j : ℕ) (e : Expr) (σ : Store) (hj : 1 ≤ j) :
    ((ctlAssign j e).eval σ) 0 = σ 0 :=
  ctlAssign_eval_diff j e σ 0 (by omega)

@[construction_api] lemma scanFree_ctlAssign (j : ℕ) (e : Expr) : ScanFree (ctlAssign j e) := by
  unfold ctlAssign ScanFree; trivial

/-- `ExprBoundedIn` for `ctlAddr j`: the register index `0` and `j` both stay `≤ Bp`, and the
    combined value `σ 0 + j` (the address `ctlCell j` will read from) stays `≤ Bp`. -/
@[construction_api] lemma exprBoundedIn_ctlAddr (Bp j : ℕ) (σ : Store) (hj : j ≤ Bp)
    (hsum : σ 0 + j ≤ Bp) :
    ExprBoundedIn Bp σ (ctlAddr j) := by
  simp only [ctlAddr, ExprBoundedIn, Expr.eval]
  omega

/-- `ExprBoundedIn` for `ctlCell j`: `ctlAddr j`'s own bound, plus its value `σ 0 + j` (the
    address `.regInd` dereferences) staying `≤ Bp`. -/
@[construction_api] lemma exprBoundedIn_ctlCell (Bp j : ℕ) (σ : Store) (hj : j ≤ Bp)
    (hsum : σ 0 + j ≤ Bp) :
    ExprBoundedIn Bp σ (ctlCell j) := by
  simp only [ctlCell, ExprBoundedIn]
  refine ⟨exprBoundedIn_ctlAddr Bp j σ hj hsum, ?_⟩
  rw [ctlAddr_eval]; exact hsum

@[construction_api] lemma programBoundedIn_ctlAssign (B j : ℕ) (σ : Store) (e : Expr)
    (he : ExprBoundedIn B σ e) (hj : j ≤ B) (hsum : σ 0 + j ≤ B) :
    ProgramBoundedIn B σ (ctlAssign j e) := by
  simpa only [ctlAssign, programBoundedIn_assignInd_iff, ctlAddr_eval] using
    (show ExprBoundedIn B σ (ctlAddr j) ∧ ExprBoundedIn B σ e ∧ σ 0 + j ≤ B from
      ⟨exprBoundedIn_ctlAddr B j σ hj hsum, he, hsum⟩)

@[construction_api] lemma ctlAssign_stage (B M j v : ℕ) (e : Expr)
    (hj : 1 ≤ j) (hjB : j ≤ B) (hB : M + j ≤ B) :
    StageSpec B (fun σ => σ 0 = M ∧ e.eval σ = v ∧ ExprBoundedIn B σ e)
      (ctlAssign j e) {M + j} (fun τ => τ 0 = M ∧ τ (M + j) = v) := by
  intro σ ⟨hroot, he, heb⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [hroot] using ctlAssign_zero j e σ hj
  · simpa [hroot, he] using ctlAssign_eval_same j e σ
  · intro r hr
    apply ctlAssign_eval_diff
    simpa [hroot] using hr
  · exact programBoundedIn_ctlAssign B j σ e heb hjB (by simpa [hroot] using hB)

end NPComplete.RAMToTM

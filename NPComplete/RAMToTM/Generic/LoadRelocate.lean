module

public import NPComplete.RAMToTM.Generic.Relocate

/-!
# Generic wide-gap input relocation

A relocation destination with a length-dependent gap lets later RAM-to-TM phases reserve additional
memory without tying the copy mechanism to a particular encoding.
-/

@[expose] public section

namespace NPComplete.RAMToTM

open NPComplete.BoundedWhile (Program Store Expr eval_seq eval_assign
  eval_assignInd eval_forN loopEval loopEval_succ loopEval_zero writeReg_same writeReg_diff)
open NPComplete.BoundedWhile (writeReg cost_seq cost_forN
  loopCost loopCost_le_of_body_le)

/-! ## Layout and structured postconditions -/

def loadRelocControlGap : ℕ := 100
def loadRelocSrcJ : ℕ := relocateSrcJ
def loadRelocDstJ : ℕ := relocateDstJ
def loadRelocLenJ : ℕ := relocateLenJ
def loadRelocBaseJ : ℕ := relocateBaseJ

attribute [local simp] relocateSrcJ relocateDstJ relocateLenJ relocateBaseJ

lemma relocateControlGap_le_loadRelocControlGap :
    relocateControlGap ≤ loadRelocControlGap := by
  decide

lemma relocate_gap_of_loadReloc_gap {N C : ℕ} (hgap : N + loadRelocControlGap ≤ C) :
    N + relocateControlGap ≤ C :=
  le_trans (Nat.add_le_add_left relocateControlGap_le_loadRelocControlGap N) hgap

def loadRelocCtlAddr (j : ℕ) : Expr := .add (.reg 0) (.const j)
def loadRelocCtlCell (j : ℕ) : Expr := .regInd (loadRelocCtlAddr j)
def loadRelocCtlAssign (j : ℕ) (e : Expr) : Program :=
  .assignInd (loadRelocCtlAddr j) e

/-! ## The executable phase -/

def loadRelocStep : Program :=
  .seq
    (.assignInd (loadRelocCtlCell loadRelocDstJ)
      (.regInd (loadRelocCtlCell loadRelocSrcJ)))
    (.seq
      (loadRelocCtlAssign loadRelocSrcJ
        (.add (loadRelocCtlCell loadRelocSrcJ) (.const 1)))
      (loadRelocCtlAssign loadRelocDstJ
        (.add (loadRelocCtlCell loadRelocDstJ) (.const 1))))

/-- The destination base is `2 * N + loadRelocControlGap` (`reg 0` added twice), not `N +
    loadRelocControlGap` as in `relocateSetup` — the structural change that widens the gap. -/
def loadRelocSetup : Program :=
  .seq (loadRelocCtlAssign loadRelocSrcJ (.const 1))
    (.seq (loadRelocCtlAssign loadRelocDstJ
      (.add (.reg 0) (.add (.reg 0) (.const loadRelocControlGap))))
      (.seq (loadRelocCtlAssign loadRelocLenJ (.reg 0))
        (loadRelocCtlAssign loadRelocBaseJ
          (.add (.reg 0) (.add (.reg 0) (.const loadRelocControlGap))))))

def loadRelocProg : Program :=
  .seq loadRelocSetup (.forN (loadRelocCtlCell loadRelocLenJ) loadRelocStep)

lemma loadRelocCtlAddr_eval (j : ℕ) (σ : Store) :
    (loadRelocCtlAddr j).eval σ = σ 0 + j := by
  simp [loadRelocCtlAddr, Expr.eval]

lemma loadRelocCtlCell_eval (j : ℕ) (σ : Store) :
    (loadRelocCtlCell j).eval σ = σ (σ 0 + j) := by
  simp [loadRelocCtlCell, Expr.eval, loadRelocCtlAddr_eval]

lemma loadRelocCtlAssign_eval_same (j : ℕ) (e : Expr) (σ : Store) :
    ((loadRelocCtlAssign j e).eval σ) (σ 0 + j) = e.eval σ := by
  simp [loadRelocCtlAssign, eval_assignInd, loadRelocCtlAddr_eval, writeReg_same]

lemma loadRelocCtlAssign_eval_diff (j : ℕ) (e : Expr) (σ : Store) (r : ℕ)
    (h : r ≠ σ 0 + j) :
    ((loadRelocCtlAssign j e).eval σ) r = σ r := by
  simp only [loadRelocCtlAssign, eval_assignInd, loadRelocCtlAddr_eval]
  exact writeReg_diff σ (σ 0 + j) (e.eval σ) r h

/-- `loadRelocSetup`'s dst/base slots hold `N + (N + loadRelocControlGap)` — the shape the
    Program's `Expr` literally computes (`reg 0` added twice); `= 2 * N + loadRelocControlGap`
    by `omega`, used at the public-facing lemmas below. -/
lemma loadRelocSetup_eval (N : ℕ) (σ : Store) (h0 : σ 0 = N) :
    loadRelocSetup.eval σ =
      fun r => if r = N + loadRelocSrcJ then 1 else
        if r = N + loadRelocDstJ then N + (N + loadRelocControlGap) else
        if r = N + loadRelocLenJ then N else
        if r = N + loadRelocBaseJ then N + (N + loadRelocControlGap) else σ r := by
  funext r
  simp [loadRelocSetup, loadRelocCtlAssign, eval_seq, eval_assignInd,
    loadRelocCtlAddr_eval, Expr.eval, writeReg, loadRelocControlGap, loadRelocSrcJ,
    loadRelocDstJ, loadRelocLenJ, loadRelocBaseJ, h0]
  by_cases h1 : r = N + 1 <;> by_cases h2 : r = N + 2 <;>
    by_cases h3 : r = N + 3 <;> by_cases h4 : r = N + 4 <;> simp_all

def LoadRelocInvariant (σ τ : Store) (N C t : ℕ) : Prop :=
  τ 0 = N ∧
  τ (N + loadRelocSrcJ) = 1 + t ∧
  τ (N + loadRelocDstJ) = C + t ∧
  τ (N + loadRelocLenJ) = N ∧
  τ (N + loadRelocBaseJ) = C ∧
  (∀ q, q < t → τ (C + q) = σ (1 + q)) ∧
  (∀ r, r < N + 1 → τ r = σ r)

lemma loadRelocStep_invariant (σ τ : Store) (N C t : ℕ)
    (hgap : N + loadRelocControlGap ≤ C) (ht : t < N)
    (hInv : LoadRelocInvariant σ τ N C t) :
    LoadRelocInvariant σ (loadRelocStep.eval τ) N C (t + 1) := by
  exact relocateStep_invariant σ τ N C t (relocate_gap_of_loadReloc_gap hgap) ht hInv

lemma loadRelocSetup_invariant (σ : Store) (N : ℕ) (h0 : σ 0 = N) :
    LoadRelocInvariant σ (loadRelocSetup.eval σ) N (N + (N + loadRelocControlGap)) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [loadRelocSetup_eval N σ h0]
    simpa [loadRelocSrcJ, loadRelocDstJ, loadRelocLenJ, loadRelocBaseJ] using h0
  · rw [loadRelocSetup_eval N σ h0]
    simp [loadRelocSrcJ]
  · rw [loadRelocSetup_eval N σ h0]
    simp [loadRelocControlGap, loadRelocSrcJ, loadRelocDstJ]
  · rw [loadRelocSetup_eval N σ h0]
    simp [loadRelocSrcJ, loadRelocDstJ, loadRelocLenJ]
  · rw [loadRelocSetup_eval N σ h0]
    simp [loadRelocControlGap, loadRelocSrcJ, loadRelocDstJ, loadRelocLenJ, loadRelocBaseJ]
  · intro q hq
    omega
  · intro r hr
    rw [loadRelocSetup_eval N σ h0]
    by_cases h1 : r = N + 1 <;> by_cases h2 : r = N + 2 <;>
      by_cases h3 : r = N + 3 <;> by_cases h4 : r = N + 4 <;>
      simp_all [loadRelocSrcJ, loadRelocDstJ, loadRelocLenJ, loadRelocBaseJ]

lemma load_reloc_loop_invariant_from (σ τ : Store) (N C : ℕ)
    (hgap : N + loadRelocControlGap ≤ C)
    (h0 : LoadRelocInvariant σ τ N C 0) :
    ∀ t, t ≤ N → LoadRelocInvariant σ (loopEval loadRelocStep t τ) N C t :=
  fun t ht => NPComplete.BoundedWhile.loopEval_index_inv loadRelocStep N
    (fun t' τ' => LoadRelocInvariant σ τ' N C t')
    (fun _ τ' hm hI => loadRelocStep_invariant σ τ' N C _ hgap hm hI) t τ ht h0

lemma load_reloc_loop_invariant (σ : Store) (N : ℕ) (h0 : σ 0 = N) :
    ∀ t, t ≤ N →
      LoadRelocInvariant σ
        (loopEval loadRelocStep t (loadRelocSetup.eval σ))
        N (N + (N + loadRelocControlGap)) t := by
  intro t ht
  exact load_reloc_loop_invariant_from σ (loadRelocSetup.eval σ) N
    (N + (N + loadRelocControlGap)) (by omega)
    (loadRelocSetup_invariant σ N h0) t ht

lemma loadRelocProg_eval_eq_loop (σ : Store) (N : ℕ) (h0 : σ 0 = N) :
    loadRelocProg.eval σ =
      loopEval loadRelocStep N (loadRelocSetup.eval σ) := by
  have hbound : (loadRelocCtlCell loadRelocLenJ).eval (loadRelocSetup.eval σ) = N := by
    rw [loadRelocCtlCell_eval, loadRelocSetup_eval N σ h0]
    simp [loadRelocSrcJ, loadRelocDstJ, loadRelocLenJ, loadRelocBaseJ, h0]
  unfold loadRelocProg
  rw [eval_seq, eval_forN, hbound]

lemma loadRelocStep_frame (τ : Store) (N C t : ℕ)
    (hgap : N + loadRelocControlGap ≤ C) (ht : t < N)
    (h0 : τ 0 = N)
    (hs : τ (N + loadRelocSrcJ) = 1 + t)
    (hd : τ (N + loadRelocDstJ) = C + t) :
    ∀ r, r < N + 1 ∨ C + N ≤ r → loadRelocStep.eval τ r = τ r := by
  intro r hr
  have hgap' := relocate_gap_of_loadReloc_gap hgap
  have he := relocateStep_apply (τ := τ) hgap' ht h0 hs hd r
  obtain ⟨hsrc, hdst, _, _⟩ := relocate_cells_lt_of_gap hgap'
  simp only [relocateSrcJ, relocateDstJ] at hsrc hdst
  rw [show loadRelocStep = relocateStep from rfl, he]
  split_ifs <;> omega

lemma load_reloc_loop_frame (σ : Store) (N : ℕ) (h0 : σ 0 = N) :
    ∀ t, t ≤ N →
      ∀ r, r < N + 1 ∨ (N + (N + loadRelocControlGap)) + N ≤ r →
        (loopEval loadRelocStep t (loadRelocSetup.eval σ)) r = σ r := by
  have hinit : ∀ r, r < N + 1 ∨ (N + (N + loadRelocControlGap)) + N ≤ r →
      loadRelocSetup.eval σ r = σ r := fun r hr => by
    have hgap : N + relocateControlGap ≤ N + (N + loadRelocControlGap) :=
      relocate_gap_of_loadReloc_gap (by omega)
    obtain ⟨hsrc, hdst, hlen, hbase⟩ := relocate_cells_lt_of_gap hgap
    have hpos : 0 < relocateSrcJ ∧ 0 < relocateDstJ ∧
        0 < relocateLenJ ∧ 0 < relocateBaseJ := by decide
    rw [loadRelocSetup_eval N σ h0]
    have h1 : r ≠ N + loadRelocSrcJ := by change r ≠ N + relocateSrcJ; omega
    have h2 : r ≠ N + loadRelocDstJ := by change r ≠ N + relocateDstJ; omega
    have h3 : r ≠ N + loadRelocLenJ := by change r ≠ N + relocateLenJ; omega
    have h4 : r ≠ N + loadRelocBaseJ := by change r ≠ N + relocateBaseJ; omega
    simp only [h1, h2, h3, h4, ite_false]
  intro t ht
  have key := NPComplete.BoundedWhile.loopEval_index_inv loadRelocStep N
    (fun t' τ => LoadRelocInvariant σ τ N (N + (N + loadRelocControlGap)) t' ∧
      ∀ r, r < N + 1 ∨ (N + (N + loadRelocControlGap)) + N ≤ r → τ r = σ r)
    (fun m τ hm hI => ⟨loadRelocStep_invariant σ τ N _ m (by omega) hm hI.1, fun r hr => by
      rw [loadRelocStep_frame τ N _ m (by omega) hm hI.1.1 hI.1.2.1 hI.1.2.2.1 r hr]
      exact hI.2 r hr⟩) t _ ht ⟨loadRelocSetup_invariant σ N h0, hinit⟩
  exact key.2

/-! ## `ScanFree`: no `scanList`/`lookup` node anywhere in `loadRelocProg`

Callers that compose relocation with later stages under `compiledOperandBound_of_programBoundedIn`
need the input-staging component to be `ScanFree`. -/

lemma scanFree_loadRelocStep : ScanFree loadRelocStep := by
  simp [ScanFree, loadRelocStep, loadRelocCtlAssign]

lemma scanFree_loadRelocSetup : ScanFree loadRelocSetup := by
  simp [ScanFree, loadRelocSetup, loadRelocCtlAssign]

lemma scanFree_loadRelocProg : ScanFree loadRelocProg := by
  simp [ScanFree, loadRelocProg, scanFree_loadRelocSetup, scanFree_loadRelocStep]

/-! ## Access-range certificate

`ProgramBoundedIn` tracks only addresses and intermediate expression values.  The certificate below
is therefore independent of the cost estimate: it assumes the initial length cell and a large
enough bound, but no bound on the input bits or on any other store value. -/

lemma loadRelocCtlAddr_bounded_in (τ : Store) (N B j : ℕ)
    (h0 : τ 0 = N) (hj : N + j ≤ B) :
    ExprBoundedIn B τ (loadRelocCtlAddr j) := by
  simp [ExprBoundedIn, loadRelocCtlAddr, Expr.eval, h0]
  omega

lemma loadRelocCtlCell_bounded_in (τ : Store) (N B j : ℕ)
    (h0 : τ 0 = N) (hj : N + j ≤ B) :
    ExprBoundedIn B τ (loadRelocCtlCell j) := by
  refine ⟨loadRelocCtlAddr_bounded_in τ N B j h0 hj, ?_⟩
  simpa [loadRelocCtlAddr_eval, h0] using hj

lemma loadRelocCtlAssign_bounded_in (τ : Store) (N B j : ℕ) (e : Expr)
    (h0 : τ 0 = N) (he : ExprBoundedIn B τ e) (hj : N + j ≤ B) :
    ProgramBoundedIn B τ (loadRelocCtlAssign j e) := by
  change ExprBoundedIn B τ (loadRelocCtlAddr j) ∧
    ExprBoundedIn B τ e ∧ (loadRelocCtlAddr j).eval τ ≤ B
  exact ⟨loadRelocCtlAddr_bounded_in τ N B j h0 hj, he, by
    simpa [loadRelocCtlAddr_eval, h0] using hj⟩

/-- Note `loadRelocCtlAddr loadRelocControlGap = .add (.reg 0) (.const loadRelocControlGap)`, so
    the doubled destination `.add (.reg 0) (loadRelocCtlAddr loadRelocControlGap)` is bounded via
    `loadRelocCtlAddr_bounded_in` directly rather than needing a bespoke sub-proof. -/
lemma loadRelocSetup_programBoundedIn (σ : Store) (N B : ℕ)
    (h0 : σ 0 = N) (hB : N + (N + loadRelocControlGap) + N ≤ B) :
    ProgramBoundedIn B σ loadRelocSetup := by
  have hgap : N + relocateControlGap ≤ B := relocate_gap_of_loadReloc_gap (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := relocate_cells_lt_of_gap hgap
  have hN1 : N + loadRelocSrcJ ≤ B := by change N + relocateSrcJ ≤ B; omega
  have hN2 : N + loadRelocDstJ ≤ B := by change N + relocateDstJ ≤ B; omega
  have hN3 : N + loadRelocLenJ ≤ B := by change N + relocateLenJ ≤ B; omega
  have hN4 : N + loadRelocBaseJ ≤ B := by change N + relocateBaseJ ≤ B; omega
  have he1 : ExprBoundedIn B σ (.const 1) := by simp [ExprBoundedIn]; omega
  have hp1 := loadRelocCtlAssign_bounded_in σ N B loadRelocSrcJ (.const 1) h0 he1 hN1
  let σ1 := (loadRelocCtlAssign loadRelocSrcJ (.const 1)).eval σ
  have h01 : σ1 0 = N := by
    dsimp [σ1]
    simp [loadRelocCtlAssign, loadRelocCtlAddr, loadRelocSrcJ, Expr.eval,
      writeReg, h0]
  have hNgap : N + loadRelocControlGap ≤ B := by omega
  have he2 : ExprBoundedIn B σ1 (.add (.reg 0) (.add (.reg 0) (.const loadRelocControlGap))) := by
    refine ⟨by simp [ExprBoundedIn], loadRelocCtlAddr_bounded_in σ1 N B loadRelocControlGap h01
      hNgap, ?_⟩
    simp only [Expr.eval, h01]
    omega
  have hp2 := loadRelocCtlAssign_bounded_in σ1 N B loadRelocDstJ
    (.add (.reg 0) (.add (.reg 0) (.const loadRelocControlGap))) h01 he2 hN2
  let σ2 := (loadRelocCtlAssign loadRelocDstJ
    (.add (.reg 0) (.add (.reg 0) (.const loadRelocControlGap)))).eval σ1
  have h02 : σ2 0 = N := by
    dsimp [σ2]
    simp [loadRelocCtlAssign, loadRelocCtlAddr, loadRelocDstJ, Expr.eval,
      writeReg, h01]
  have he3 : ExprBoundedIn B σ2 (.reg 0) := by
    simp [ExprBoundedIn]
  have hp3 := loadRelocCtlAssign_bounded_in σ2 N B loadRelocLenJ (.reg 0) h02 he3 hN3
  let σ3 := (loadRelocCtlAssign loadRelocLenJ (.reg 0)).eval σ2
  have h03 : σ3 0 = N := by
    dsimp [σ3]
    simp [loadRelocCtlAssign, loadRelocCtlAddr, loadRelocLenJ, Expr.eval,
      writeReg, h02]
  have he4 : ExprBoundedIn B σ3 (.add (.reg 0) (.add (.reg 0) (.const loadRelocControlGap))) := by
    refine ⟨by simp [ExprBoundedIn], loadRelocCtlAddr_bounded_in σ3 N B loadRelocControlGap h03
      hNgap, ?_⟩
    simp only [Expr.eval, h03]
    omega
  have hp4 := loadRelocCtlAssign_bounded_in σ3 N B loadRelocBaseJ
    (.add (.reg 0) (.add (.reg 0) (.const loadRelocControlGap))) h03 he4 hN4
  unfold loadRelocSetup
  exact ⟨hp1, ⟨hp2, ⟨hp3, hp4⟩⟩⟩

lemma loadRelocStep_programBoundedIn (τ : Store) (N C t B : ℕ)
    (h0 : τ 0 = N) (hs : τ (N + loadRelocSrcJ) = 1 + t)
    (hd : τ (N + loadRelocDstJ) = C + t)
    (hgap : N + loadRelocControlGap ≤ C) (ht : t < N)
    (hB : C + N ≤ B) :
    ProgramBoundedIn B τ loadRelocStep := by
  have hs' : τ (N + relocateSrcJ) = 1 + t := by simpa [relocateSrcJ, loadRelocSrcJ] using hs
  have hd' : τ (N + relocateDstJ) = C + t := by simpa [relocateDstJ, loadRelocDstJ] using hd
  have hg' : N + relocateControlGap ≤ C := relocate_gap_of_loadReloc_gap hgap
  simpa [loadRelocStep, relocateStep, loadRelocCtlCell, relocateCtlCell,
    loadRelocCtlAddr, relocateCtlAddr, loadRelocCtlAssign, relocateCtlAssign,
    loadRelocSrcJ, relocateSrcJ, loadRelocDstJ, relocateDstJ] using
      relocateStep_programBoundedIn τ N C t B h0 hs' hd' hg' ht hB

lemma loadRelocProg_programBoundedIn (σ : Store) (N B : ℕ)
    (h0 : σ 0 = N)
    (hB : N + (N + loadRelocControlGap) + N ≤ B) :
    ProgramBoundedIn B σ loadRelocProg := by
  have hsetup := loadRelocSetup_programBoundedIn σ N B h0 hB
  have hbody : ∀ m' < N,
      ProgramBoundedIn B (loopEval loadRelocStep m' (loadRelocSetup.eval σ)) loadRelocStep := by
    intro m' hm'
    have hInv := load_reloc_loop_invariant σ N h0 m' (by omega)
    exact loadRelocStep_programBoundedIn _ N (N + (N + loadRelocControlGap)) m' B
      hInv.1 hInv.2.1 hInv.2.2.1 (by omega) hm' hB
  unfold loadRelocProg
  have hsetup0 : (loadRelocSetup.eval σ) 0 = N := by
    rw [loadRelocSetup_eval N σ h0]
    simp [loadRelocSrcJ, loadRelocDstJ, loadRelocLenJ, loadRelocBaseJ, h0]
  have hlen : ExprBoundedIn B (loadRelocSetup.eval σ)
      (loadRelocCtlCell loadRelocLenJ) := by
    have hgap : N + relocateControlGap ≤ B := relocate_gap_of_loadReloc_gap (by omega)
    have hlen := (relocate_cells_lt_of_gap hgap).2.2.1
    exact loadRelocCtlCell_bounded_in (loadRelocSetup.eval σ) N B loadRelocLenJ hsetup0
      (by change N + relocateLenJ ≤ B; omega)
  change ProgramBoundedIn B σ loadRelocSetup ∧
    ProgramBoundedIn B (loadRelocSetup.eval σ)
      (.forN (loadRelocCtlCell loadRelocLenJ) loadRelocStep)
  have hbound : (loadRelocCtlCell loadRelocLenJ).eval (loadRelocSetup.eval σ) = N := by
    rw [loadRelocCtlCell_eval, hsetup0, loadRelocSetup_eval N σ h0]
    simp [loadRelocSrcJ, loadRelocDstJ, loadRelocLenJ]
  exact ⟨hsetup, ⟨hlen, by simpa [hbound] using hbody⟩⟩

end NPComplete.RAMToTM

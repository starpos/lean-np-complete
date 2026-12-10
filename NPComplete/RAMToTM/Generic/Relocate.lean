module

public import NPComplete.BitEncoding
public import NPComplete.RAMToTM.Generic.BitDecode
public import NPComplete.RAMToTM.Generic.ForwardCopy
public import NPComplete.RAMToTM.Generic.Emit.CanonicalStoreFinalize
public import NPComplete.RAMToTM.Generic.Api.CompileExecBounded
public import NPComplete.RAMToTM.Generic.Api.BoundedWhileDecider

/-!
# Generic runtime relocation of a bit input

This phase is shared by RAM-to-TM constructions that need to move an input into a separated
region while preserving the low cells for a later phase.
-/

@[expose] public section

namespace NPComplete.RAMToTM

open NPComplete.BoundedWhile (Program Store Expr eval_seq eval_assign
  eval_assignInd eval_forN loopEval loopEval_succ loopEval_zero writeReg_same writeReg_diff)
open NPComplete.BoundedWhile (writeReg cost_seq cost_forN
  loopCost loopCost_le_of_body_le)
open NPComplete.BitEncoding (Bits)

/-! ## Layout and structured postconditions -/

def relocateControlGap : ℕ := 100
def relocateSrcJ : ℕ := 1
def relocateDstJ : ℕ := 2
def relocateLenJ : ℕ := 3
def relocateBaseJ : ℕ := 4

def relocateCtlAddr (j : ℕ) : Expr := .add (.reg 0) (.const j)
def relocateCtlCell (j : ℕ) : Expr := .regInd (relocateCtlAddr j)
def relocateCtlAssign (j : ℕ) (e : Expr) : Program :=
  .assignInd (relocateCtlAddr j) e

/- The two-sided frame below is deliberately not a claim that the original input may be
   discarded.  The eventual finalize phase must cover the original `[1, N]` region either by
   overwriting it in the output window or by including it in its zeroing range; a function-wide
   canonical-store equality cannot justify destruction merely because decoding has finished. -/

/-! ## The executable phase -/

def relocateStep : Program :=
  .seq
    (.assignInd (relocateCtlCell relocateDstJ)
      (.regInd (relocateCtlCell relocateSrcJ)))
    (.seq
      (relocateCtlAssign relocateSrcJ
        (.add (relocateCtlCell relocateSrcJ) (.const 1)))
      (relocateCtlAssign relocateDstJ
        (.add (relocateCtlCell relocateDstJ) (.const 1))))

def relocateSetup : Program :=
  .seq (relocateCtlAssign relocateSrcJ (.const 1))
    (.seq (relocateCtlAssign relocateDstJ
      (.add (.reg 0) (.const relocateControlGap)))
      (.seq (relocateCtlAssign relocateLenJ (.reg 0))
        (relocateCtlAssign relocateBaseJ
          (.add (.reg 0) (.const relocateControlGap)))))

def relocateProg : Program :=
  .seq relocateSetup (.forN (relocateCtlCell relocateLenJ) relocateStep)

lemma relocateBaseJ_lt_relocateControlGap : relocateBaseJ < relocateControlGap := by
  decide

lemma relocate_ctl_lt_of_gap {N C : ℕ} (hgap : N + relocateControlGap ≤ C) :
    N + relocateBaseJ < C :=
  lt_of_lt_of_le (Nat.add_lt_add_left relocateBaseJ_lt_relocateControlGap N) hgap

lemma relocate_cells_lt_of_gap {N C : ℕ} (hgap : N + relocateControlGap ≤ C) :
    N + relocateSrcJ < C ∧ N + relocateDstJ < C ∧
    N + relocateLenJ < C ∧ N + relocateBaseJ < C := by
  have h : relocateSrcJ < relocateControlGap ∧ relocateDstJ < relocateControlGap ∧
      relocateLenJ < relocateControlGap ∧ relocateBaseJ < relocateControlGap := by decide
  omega

lemma relocateCtlAddr_eval (j : ℕ) (σ : Store) :
    (relocateCtlAddr j).eval σ = σ 0 + j := by
  simp [relocateCtlAddr, Expr.eval]

lemma relocateCtlCell_eval (j : ℕ) (σ : Store) :
    (relocateCtlCell j).eval σ = σ (σ 0 + j) := by
  simp [relocateCtlCell, Expr.eval, relocateCtlAddr_eval]

lemma relocateCtlAssign_eval_same (j : ℕ) (e : Expr) (σ : Store) :
    ((relocateCtlAssign j e).eval σ) (σ 0 + j) = e.eval σ := by
  simp [relocateCtlAssign, eval_assignInd, relocateCtlAddr_eval, writeReg_same]

lemma relocateCtlAssign_eval_diff (j : ℕ) (e : Expr) (σ : Store) (r : ℕ)
    (h : r ≠ σ 0 + j) :
    ((relocateCtlAssign j e).eval σ) r = σ r := by
  simp only [relocateCtlAssign, eval_assignInd, relocateCtlAddr_eval]
  exact writeReg_diff σ (σ 0 + j) (e.eval σ) r h

lemma relocateSetup_eval (N : ℕ) (σ : Store) (h0 : σ 0 = N) :
    relocateSetup.eval σ =
      fun r => if r = N + relocateSrcJ then 1 else
        if r = N + relocateDstJ then N + relocateControlGap else
        if r = N + relocateLenJ then N else
        if r = N + relocateBaseJ then N + relocateControlGap else σ r := by
  funext r
  simp [relocateSetup, relocateCtlAssign, eval_seq, eval_assignInd,
    relocateCtlAddr_eval, Expr.eval, writeReg, relocateControlGap, relocateSrcJ,
    relocateDstJ, relocateLenJ, relocateBaseJ, h0]
  by_cases h1 : r = N + 1 <;> by_cases h2 : r = N + 2 <;>
    by_cases h3 : r = N + 3 <;> by_cases h4 : r = N + 4 <;> simp_all

lemma relocateStep_eval (N C t : ℕ) (τ : Store)
    (h0 : τ 0 = N)
    (hs : τ (N + relocateSrcJ) = 1 + t)
    (hd : τ (N + relocateDstJ) = C + t)
    (hgap : N + relocateControlGap ≤ C) :
    relocateStep.eval τ =
      writeReg (writeReg (writeReg τ (C + t) (τ (1 + t)))
        (N + relocateSrcJ) (2 + t)) (N + relocateDstJ) (C + t + 1) := by
  obtain ⟨hsrc, hdst, _, _⟩ := relocate_cells_lt_of_gap hgap
  have h0d : 0 ≠ C + t := by omega
  have hsd : N + relocateSrcJ ≠ C + t := by omega
  have hdd : N + relocateDstJ ≠ C + t := by omega
  simp [relocateSrcJ, relocateDstJ] at hs hd hsd hdd
  simp [relocateStep, relocateCtlAssign, relocateCtlCell, relocateCtlAddr,
    eval_seq, eval_assignInd, Expr.eval, writeReg, h0, hs, hd, h0d,
    hsd, hdd, relocateSrcJ, relocateDstJ]
  congr 1; simp [Nat.add_left_comm, Nat.add_comm]

def RelocateInvariant (σ τ : Store) (N C t : ℕ) : Prop :=
  τ 0 = N ∧
  τ (N + relocateSrcJ) = 1 + t ∧
  τ (N + relocateDstJ) = C + t ∧
  τ (N + relocateLenJ) = N ∧
  τ (N + relocateBaseJ) = C ∧
  (∀ q, q < t → τ (C + q) = σ (1 + q)) ∧
  (∀ r, r < N + 1 → τ r = σ r)

lemma relocateStep_eq : relocateStep = forwardCopyStep 0 1 2 := rfl

lemma relocateStep_layout {N C t : ℕ} (hgap : N + relocateControlGap ≤ C) (ht : t < N) :
    ForwardCopyLoopLayout 0 1 2 N (1 + t) (C + t) 1 := by
  simp only [relocateControlGap] at hgap
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma relocateStep_apply {N C t : ℕ} {τ : Store} (hgap : N + relocateControlGap ≤ C)
    (ht : t < N) (h0 : τ 0 = N) (hs : τ (N + relocateSrcJ) = 1 + t)
    (hd : τ (N + relocateDstJ) = C + t) (r : ℕ) :
    relocateStep.eval τ r = if r = N + 2 then C + t + 1 else
      if r = N + 1 then 1 + t + 1 else if r = C + t then τ (1 + t) else τ r := by
  have hI : ForwardCopyLoopInv 0 1 2 N (1 + t) (C + t) τ 0 τ :=
    forwardCopyLoopInv_zero h0 hs hd
  simpa [relocateStep_eq] using forwardCopyLoopStep_apply (relocateStep_layout hgap ht) hI
    Nat.one_pos r

lemma relocateStep_invariant (σ τ : Store) (N C t : ℕ)
    (hgap : N + relocateControlGap ≤ C) (ht : t < N)
    (hInv : RelocateInvariant σ τ N C t) :
    RelocateInvariant σ (relocateStep.eval τ) N C (t + 1) := by
  obtain ⟨h0, hs, hd, hlen, hbase, hc, hlow⟩ := hInv
  have he := relocateStep_apply hgap ht h0 hs hd
  obtain ⟨hsrc, hdst, hlen', hbase'⟩ := relocate_cells_lt_of_gap hgap
  simp only [RelocateInvariant, relocateSrcJ, relocateDstJ, relocateLenJ,
    relocateBaseJ] at hlen hbase hsrc hdst hlen' hbase' ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q hq => ?_, fun r hr => ?_⟩
  · rw [he]; split_ifs <;> first | omega | contradiction
  · rw [he]; split_ifs <;> omega
  · rw [he]; split_ifs <;> omega
  · rw [he]; split_ifs <;> omega
  · rw [he]; split_ifs <;> omega
  · rw [he]; split_ifs with h1 h2 h3
    · omega
    · omega
    · have : q = t := by omega
      subst this; exact hlow _ (by omega)
    · exact hc q (by omega)
  · rw [he]; split_ifs <;> first | omega | exact hlow r hr

lemma relocateSetup_invariant (σ : Store) (N : ℕ) (h0 : σ 0 = N) :
    RelocateInvariant σ (relocateSetup.eval σ) N (N + relocateControlGap) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [relocateSetup_eval N σ h0]
    simpa [relocateSrcJ, relocateDstJ, relocateLenJ, relocateBaseJ] using h0
  · rw [relocateSetup_eval N σ h0]
    simp [relocateSrcJ]
  · rw [relocateSetup_eval N σ h0]
    simp [relocateControlGap, relocateSrcJ, relocateDstJ]
  · rw [relocateSetup_eval N σ h0]
    simp [relocateSrcJ, relocateDstJ, relocateLenJ]
  · rw [relocateSetup_eval N σ h0]
    simp [relocateControlGap, relocateSrcJ, relocateDstJ, relocateLenJ, relocateBaseJ]
  · intro q hq
    omega
  · intro r hr
    rw [relocateSetup_eval N σ h0]
    by_cases h1 : r = N + 1 <;> by_cases h2 : r = N + 2 <;>
      by_cases h3 : r = N + 3 <;> by_cases h4 : r = N + 4 <;>
      simp_all [relocateSrcJ, relocateDstJ, relocateLenJ, relocateBaseJ]

lemma relocate_loop_invariant_from (σ τ : Store) (N C : ℕ)
    (hgap : N + relocateControlGap ≤ C)
    (h0 : RelocateInvariant σ τ N C 0) :
    ∀ t, t ≤ N → RelocateInvariant σ (loopEval relocateStep t τ) N C t :=
  fun t ht => NPComplete.BoundedWhile.loopEval_index_inv relocateStep N
    (fun t' τ' => RelocateInvariant σ τ' N C t')
    (fun _ τ' hm hI => relocateStep_invariant σ τ' N C _ hgap hm hI) t τ ht h0

lemma relocate_loop_invariant (σ : Store) (N : ℕ) (h0 : σ 0 = N) :
    ∀ t, t ≤ N →
      RelocateInvariant σ
        (loopEval relocateStep t (relocateSetup.eval σ))
        N (N + relocateControlGap) t := by
  intro t ht
  exact relocate_loop_invariant_from σ (relocateSetup.eval σ) N
    (N + relocateControlGap) (by omega)
    (relocateSetup_invariant σ N h0) t ht

lemma relocateProg_eval_eq_loop (σ : Store) (N : ℕ) (h0 : σ 0 = N) :
    relocateProg.eval σ =
      loopEval relocateStep N (relocateSetup.eval σ) := by
  have hbound : (relocateCtlCell relocateLenJ).eval (relocateSetup.eval σ) = N := by
    rw [relocateCtlCell_eval, relocateSetup_eval N σ h0]
    simp [relocateSrcJ, relocateDstJ, relocateLenJ, relocateBaseJ, h0]
  unfold relocateProg
  rw [eval_seq, eval_forN, hbound]

/-! ## Access-range certificate

`ProgramBoundedIn` tracks only addresses and intermediate expression values.  The certificate below
is therefore independent of the cost estimate: it assumes the initial length cell and a large
enough bound, but no bound on the input bits or on any other store value. -/

lemma relocateCtlAddr_exprBoundedIn (τ : Store) (N B j : ℕ)
    (h0 : τ 0 = N) (hj : N + j ≤ B) :
    ExprBoundedIn B τ (relocateCtlAddr j) := by
  simp [ExprBoundedIn, relocateCtlAddr, Expr.eval, h0]
  omega

lemma relocateCtlCell_exprBoundedIn (τ : Store) (N B j : ℕ)
    (h0 : τ 0 = N) (hj : N + j ≤ B) :
    ExprBoundedIn B τ (relocateCtlCell j) := by
  refine ⟨relocateCtlAddr_exprBoundedIn τ N B j h0 hj, ?_⟩
  simpa [relocateCtlAddr_eval, h0] using hj

lemma relocateCtlAssign_programBoundedIn (τ : Store) (N B j : ℕ) (e : Expr)
    (h0 : τ 0 = N) (he : ExprBoundedIn B τ e) (hj : N + j ≤ B) :
    ProgramBoundedIn B τ (relocateCtlAssign j e) := by
  change ExprBoundedIn B τ (relocateCtlAddr j) ∧
    ExprBoundedIn B τ e ∧ (relocateCtlAddr j).eval τ ≤ B
  exact ⟨relocateCtlAddr_exprBoundedIn τ N B j h0 hj, he, by
    simpa [relocateCtlAddr_eval, h0] using hj⟩

lemma relocateSetup_programBoundedIn (σ : Store) (N B : ℕ)
    (h0 : σ 0 = N) (hB : N + relocateControlGap + N ≤ B) :
    ProgramBoundedIn B σ relocateSetup := by
  have hgap : N + relocateControlGap ≤ B := by omega
  obtain ⟨hlt1, hlt2, hlt3, hlt4⟩ := relocate_cells_lt_of_gap hgap
  have hN1 : N + relocateSrcJ ≤ B := by omega
  have hN2 : N + relocateDstJ ≤ B := by omega
  have hN3 : N + relocateLenJ ≤ B := by omega
  have hN4 : N + relocateBaseJ ≤ B := by omega
  have he1 : ExprBoundedIn B σ (.const 1) := by simp [ExprBoundedIn]; omega
  have hp1 := relocateCtlAssign_programBoundedIn σ N B relocateSrcJ (.const 1) h0 he1 hN1
  let σ1 := (relocateCtlAssign relocateSrcJ (.const 1)).eval σ
  have h01 : σ1 0 = N := by
    dsimp [σ1]
    simp [relocateCtlAssign, relocateCtlAddr, relocateSrcJ, Expr.eval, writeReg, h0]
  have he2 : ExprBoundedIn B σ1 (.add (.reg 0) (.const relocateControlGap)) := by
    simp [ExprBoundedIn, Expr.eval, h01]
    omega
  have hp2 := relocateCtlAssign_programBoundedIn σ1 N B relocateDstJ
    (.add (.reg 0) (.const relocateControlGap)) h01 he2 hN2
  let σ2 := (relocateCtlAssign relocateDstJ
    (.add (.reg 0) (.const relocateControlGap))).eval σ1
  have h02 : σ2 0 = N := by
    dsimp [σ2]
    simp [relocateCtlAssign, relocateCtlAddr, relocateDstJ, Expr.eval, writeReg, h01]
  have he3 : ExprBoundedIn B σ2 (.reg 0) := by
    simp [ExprBoundedIn]
  have hp3 := relocateCtlAssign_programBoundedIn σ2 N B relocateLenJ (.reg 0) h02 he3 hN3
  let σ3 := (relocateCtlAssign relocateLenJ (.reg 0)).eval σ2
  have h03 : σ3 0 = N := by
    dsimp [σ3]
    simp [relocateCtlAssign, relocateCtlAddr, relocateLenJ, Expr.eval, writeReg, h02]
  have he4 : ExprBoundedIn B σ3 (.add (.reg 0) (.const relocateControlGap)) := by
    simp [ExprBoundedIn, Expr.eval, h03]
    omega
  have hp4 := relocateCtlAssign_programBoundedIn σ3 N B relocateBaseJ
    (.add (.reg 0) (.const relocateControlGap)) h03 he4 hN4
  unfold relocateSetup
  exact ⟨hp1, ⟨hp2, ⟨hp3, hp4⟩⟩⟩

lemma relocateStep_programBoundedIn (τ : Store) (N C t B : ℕ)
    (h0 : τ 0 = N) (hs : τ (N + relocateSrcJ) = 1 + t)
    (hd : τ (N + relocateDstJ) = C + t)
    (hgap : N + relocateControlGap ≤ C) (ht : t < N)
    (hB : C + N ≤ B) :
    ProgramBoundedIn B τ relocateStep := by
  obtain ⟨hs', hd', _, _⟩ := relocate_cells_lt_of_gap hgap
  simp only [relocateSrcJ, relocateDstJ] at hs' hd'
  exact forwardCopyLoopStep_bounded (relocateStep_layout hgap ht)
    (forwardCopyLoopInv_zero h0 hs hd) Nat.one_pos (Nat.zero_le _) (show N + 1 ≤ B by omega)
    (show N + 2 ≤ B by omega) (show 1 + t + 1 ≤ B by omega) (show C + t + 1 ≤ B by omega)

lemma relocateProg_programBoundedIn (σ : Store) (N B : ℕ)
    (h0 : σ 0 = N)
    (hB : N + relocateControlGap + N ≤ B) :
    ProgramBoundedIn B σ relocateProg := by
  have hsetup := relocateSetup_programBoundedIn σ N B h0 hB
  have hbody : ∀ m' < N,
      ProgramBoundedIn B (loopEval relocateStep m' (relocateSetup.eval σ)) relocateStep := by
    intro m' hm'
    have hInv := relocate_loop_invariant σ N h0 m' (by omega)
    exact relocateStep_programBoundedIn _ N (N + relocateControlGap) m' B
      hInv.1 hInv.2.1 hInv.2.2.1 (by omega) hm' hB
  unfold relocateProg
  have hsetup0 : (relocateSetup.eval σ) 0 = N := by
    rw [relocateSetup_eval N σ h0]
    simp [relocateSrcJ, relocateDstJ, relocateLenJ, relocateBaseJ, h0]
  have hlen : ExprBoundedIn B (relocateSetup.eval σ)
      (relocateCtlCell relocateLenJ) := by
    have hlt := (relocate_cells_lt_of_gap (show N + relocateControlGap ≤ B by omega)).2.2.1
    exact relocateCtlCell_exprBoundedIn (relocateSetup.eval σ) N B relocateLenJ hsetup0
      (by omega)
  change ProgramBoundedIn B σ relocateSetup ∧
    ProgramBoundedIn B (relocateSetup.eval σ)
      (.forN (relocateCtlCell relocateLenJ) relocateStep)
  have hbound : (relocateCtlCell relocateLenJ).eval (relocateSetup.eval σ) = N := by
    rw [relocateCtlCell_eval, hsetup0, relocateSetup_eval N σ h0]
    simp [relocateSrcJ, relocateDstJ, relocateLenJ]
  exact ⟨hsetup, ⟨hlen, by simpa [hbound] using hbody⟩⟩

/-! ## Bit-vector relocation contract -/

def RelocateInput (σ : Store) (bits : Bits) : Prop :=
  σ 0 = bits.length ∧ BitsFrom σ 1 bits

def RelocatePost (σ : Store) (bits : Bits) : Prop :=
  σ 0 = bits.length ∧
  BitsFrom σ (bits.length + relocateControlGap) bits ∧
  σ (bits.length + relocateSrcJ) = bits.length + 1 ∧
  σ (bits.length + relocateDstJ) =
    bits.length + relocateControlGap + bits.length ∧
  σ (bits.length + relocateLenJ) = bits.length ∧
  σ (bits.length + relocateBaseJ) =
    bits.length + relocateControlGap

lemma relocateProg_output (σ : Store) (bits : Bits)
    (hin : RelocateInput σ bits) :
    ∀ t, t < bits.length →
      (relocateProg.eval σ) (bits.length + relocateControlGap + t) = σ (1 + t) := by
  intro t ht
  have h0 := hin.1
  have hInv := relocate_loop_invariant σ bits.length h0 bits.length le_rfl
  rw [relocateProg_eval_eq_loop σ bits.length h0]
  exact hInv.2.2.2.2.2.1 t ht

lemma relocateProg_final_state (σ : Store) (bits : Bits)
    (hin : RelocateInput σ bits) :
    (relocateProg.eval σ) 0 = bits.length ∧
    (relocateProg.eval σ) (bits.length + relocateSrcJ) =
      bits.length + 1 ∧
    (relocateProg.eval σ) (bits.length + relocateDstJ) =
      bits.length + relocateControlGap + bits.length ∧
    (relocateProg.eval σ) (bits.length + relocateLenJ) =
      bits.length ∧
    (relocateProg.eval σ) (bits.length + relocateBaseJ) =
      bits.length + relocateControlGap := by
  have hInv := relocate_loop_invariant σ bits.length hin.1 bits.length le_rfl
  rw [relocateProg_eval_eq_loop σ bits.length hin.1]
  exact ⟨hInv.1, by simpa [Nat.add_comm] using hInv.2.1,
    hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1⟩

lemma relocateProg_output_bits (σ : Store) (bits : Bits)
    (hin : RelocateInput σ bits) :
    BitsFrom (relocateProg.eval σ) (bits.length + relocateControlGap) bits := by
  intro i hi
  rw [relocateProg_output σ bits hin i hi]
  exact hin.2 i hi

lemma relocateProg_correct (σ : Store) (bits : Bits)
    (hin : RelocateInput σ bits) :
    RelocatePost (relocateProg.eval σ) bits := by
  have hs := relocateProg_final_state σ bits hin
  refine ⟨hs.1, relocateProg_output_bits σ bits hin, hs.2.1, hs.2.2.1,
    hs.2.2.2.1, hs.2.2.2.2⟩

end NPComplete.RAMToTM

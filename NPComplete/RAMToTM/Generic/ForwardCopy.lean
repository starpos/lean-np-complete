module

meta import NPComplete.Meta.ApiLayer
meta import NPComplete.Meta.StageDiscipline
public import NPComplete.RAMToTM.Generic.BitDecode
public import NPComplete.BoundedWhile.WritesIn
public import NPComplete.BoundedWhile.RegLayout

/-!
# Parameterized forward copying

Moving an input to a higher address leaves room for fixed control registers without imposing a
fixed destination layout on the caller. The destination is evaluated before scratch is written.
-/

@[expose] public section

namespace NPComplete.RAMToTM

open NPComplete.BoundedWhile

/-- Copy `src .. src + σ lr` to the address computed at entry by `dst`. -/
@[stage_raw_ctor] def forwardCopyProg (src lr a b : ℕ) (dst : Expr) : Program :=
  let s : Expr := .add (.reg lr) (.const a)
  let d : Expr := .add (.reg lr) (.const b)
  let step : Program :=
    .seq (.assignInd (.regInd d) (.regInd (.regInd s)))
      (.seq (.assignInd s (.add (.regInd s) (.const 1)))
        (.assignInd d (.add (.regInd d) (.const 1))))
  .seq (.assignInd d dst)
    (.seq (.assignInd s (.const src)) (.forN (.reg lr) step))

/-- The source and scratch are disjoint and lie strictly below the destination. -/
@[construction_api] def ForwardCopyLayout (src lr a b N D : ℕ) : Prop :=
  0 < src ∧ src ≤ a ∧ src ≤ b ∧ a ≠ b ∧
    N + a ≠ lr ∧ N + b ≠ lr ∧ max (N + a) (N + b) < D ∧ lr < D

lemma scanFree_forwardCopyProg (src lr a b : ℕ) (dst : Expr) :
    ScanFree (forwardCopyProg src lr a b dst) := by
  simp [forwardCopyProg, ScanFree]

def forwardCopyStep (lr a b : ℕ) : Program :=
  let s : Expr := .add (.reg lr) (.const a)
  let d : Expr := .add (.reg lr) (.const b)
  .seq (.assignInd (.regInd d) (.regInd (.regInd s)))
    (.seq (.assignInd s (.add (.regInd s) (.const 1)))
      (.assignInd d (.add (.regInd d) (.const 1))))

/-- Placement of an initialised copy loop that copies `K` cells from `Ico S (S + K)` to
`Ico C (C + K)`, with cursor cells `N + a` and `N + b` and length register `lr`.  The cursors are
distinct and avoid `lr` and both windows; `lr` avoids the destination window but may lie in the
source window, since the loop only reads it; the destination window is either above the source
window or starts no higher than `S`, so every source cell is read before it can be overwritten. -/
@[construction_api, stage_boundary] def ForwardCopyLoopLayout (lr a b N S C K : ℕ) : Prop :=
  a ≠ b ∧ N + a ≠ lr ∧ N + b ≠ lr ∧ (lr < C ∨ C + K ≤ lr) ∧
    (N + a < C ∨ C + K ≤ N + a) ∧ (N + b < C ∨ C + K ≤ N + b) ∧
    (N + a < S ∨ S + K ≤ N + a) ∧ (N + b < S ∨ S + K ≤ N + b) ∧ (S + K ≤ C ∨ C ≤ S)

def ForwardCopyLoopInv (lr a b N S C : ℕ) (σ : Store) (m : ℕ) (τ : Store) : Prop :=
  τ lr = N ∧ τ (N + a) = S + m ∧ τ (N + b) = C + m ∧
    (∀ r, r ≠ N + a → r ≠ N + b → (r < C ∨ C + m ≤ r) → τ r = σ r) ∧
    ∀ i < m, τ (C + i) = σ (S + i)

lemma ForwardCopyLoopLayout.ne {lr a b N S C K : ℕ} (hl : ForwardCopyLoopLayout lr a b N S C K)
    {i : ℕ} (hi : i < K) :
    C + i ≠ lr ∧ C + i ≠ N + a ∧ C + i ≠ N + b ∧ S + i ≠ N + a ∧ S + i ≠ N + b ∧
      (S + i < C ∨ C + i ≤ S + i) := by
  obtain ⟨hab, hla, hlb, hlC, haC, hbC, haS, hbS, hSC⟩ := hl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma ForwardCopyLayout.loopLayout {src lr a b N D : ℕ} (hl : ForwardCopyLayout src lr a b N D) :
    ForwardCopyLoopLayout lr a b N src D N := by
  obtain ⟨hs, ha, hb, hab, hla, hlb, hD, hlr⟩ := hl
  rw [max_lt_iff] at hD
  exact ⟨hab, hla, hlb, Or.inl hlr, Or.inl hD.1, Or.inl hD.2, Or.inr (by omega),
    Or.inr (by omega), Or.inl (by omega)⟩

lemma forwardCopyLoopStep_apply {lr a b N S C K m : ℕ} {σ τ : Store}
    (hl : ForwardCopyLoopLayout lr a b N S C K) (hI : ForwardCopyLoopInv lr a b N S C σ m τ)
    (hm : m < K) (r : ℕ) :
    (forwardCopyStep lr a b).eval τ r = if r = N + b then C + m + 1 else
      if r = N + a then S + m + 1 else if r = C + m then σ (S + m) else τ r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl.ne hm
  obtain ⟨hab, hla, hlb, -⟩ := hl
  obtain ⟨h0, ha, hb, hf, -⟩ := hI
  have hsrc : τ (S + m) = σ (S + m) := hf _ h4 h5 h6
  have e1 : lr ≠ C + m := Ne.symm h1
  simp only [forwardCopyStep, eval_seq, eval_assignInd, Expr.eval, writeReg, h0, ha, hb, hsrc, e1,
    ite_false]
  split_ifs <;> omega

lemma forwardCopyLoopInv_step {lr a b N S C K m : ℕ} {σ τ : Store}
    (hl : ForwardCopyLoopLayout lr a b N S C K) (hI : ForwardCopyLoopInv lr a b N S C σ m τ)
    (hm : m < K) :
    ForwardCopyLoopInv lr a b N S C σ (m + 1) ((forwardCopyStep lr a b).eval τ) := by
  have he := forwardCopyLoopStep_apply hl hI hm
  have hne : ∀ i < K, C + i ≠ lr ∧ C + i ≠ N + a ∧ C + i ≠ N + b := fun i hi =>
    let h := hl.ne hi; ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨hab, hla, hlb, -⟩ := hl
  obtain ⟨h0, ha, hb, hf, hc⟩ := hI
  have hm' := hne m hm
  refine ⟨?_, ?_, ?_, fun r hra hrb hr => ?_, fun i hi => ?_⟩
  · rw [he]; split_ifs <;> omega
  · rw [he]; split_ifs <;> omega
  · rw [he]; split_ifs <;> omega
  · rw [he]; split_ifs <;> first | omega | exact hf r hra hrb (by omega)
  · have hi' := hne i (by omega)
    rw [he]; by_cases him : i = m
    · subst i; simp only [hm'.2.2, hm'.2.1, ite_false, ite_true]
    · simp only [hi'.2.2, hi'.2.1, show C + i ≠ C + m by omega, ite_false]
      exact hc i (by omega)

lemma forwardCopyLoopInv_zero {lr a b N S C : ℕ} {σ : Store} (h0 : σ lr = N) (hs : σ (N + a) = S)
    (hd : σ (N + b) = C) : ForwardCopyLoopInv lr a b N S C σ 0 σ :=
  ⟨h0, by simpa using hs, by simpa using hd, fun _ _ _ _ => rfl, fun _ h => absurd h (by omega)⟩

lemma forwardCopyLoopInv_final {lr a b N S C K : ℕ} {countE : Expr} {σ : Store}
    (hl : ForwardCopyLoopLayout lr a b N S C K) (h0 : σ lr = N) (hs : σ (N + a) = S)
    (hd : σ (N + b) = C) (hK : countE.eval σ = K) :
    ForwardCopyLoopInv lr a b N S C σ K ((Program.forN countE (forwardCopyStep lr a b)).eval σ) := by
  rw [eval_forN, hK]
  exact loopEval_index_inv (forwardCopyStep lr a b) K (ForwardCopyLoopInv lr a b N S C σ)
    (fun _ _ hm hi => forwardCopyLoopInv_step hl hi hm) K σ le_rfl
    (forwardCopyLoopInv_zero h0 hs hd)

lemma forwardCopyLoopStep_writesIn {lr a b N S C K m : ℕ} {σ τ : Store}
    (hl : ForwardCopyLoopLayout lr a b N S C K) (hI : ForwardCopyLoopInv lr a b N S C σ m τ)
    (hm : m < K) :
    WritesIn (fun r => r = N + a ∨ r = N + b ∨ C ≤ r ∧ r < C + K) (forwardCopyStep lr a b) τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl.ne hm
  obtain ⟨hab, hla, hlb, -⟩ := hl
  obtain ⟨h0, ha, hb, hf, hc⟩ := hI
  simp only [forwardCopyStep, WritesIn, eval_assignInd, Expr.eval, writeReg, h0, ha, hb]
  simp only [h2, ne_comm.mp hla, ite_false, ha, Ne.symm h2, Ne.symm h1]
  exact ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), Or.inl trivial, Or.inr (Or.inl trivial)⟩

lemma forwardCopyLoopStep_bounded {lr a b N S C K m B : ℕ} {σ τ : Store}
    (hl : ForwardCopyLoopLayout lr a b N S C K) (hI : ForwardCopyLoopInv lr a b N S C σ m τ)
    (hm : m < K) (hlB : lr ≤ B) (haB : N + a ≤ B) (hbB : N + b ≤ B) (hSB : S + K ≤ B)
    (hCB : C + K ≤ B) : ProgramBoundedIn B τ (forwardCopyStep lr a b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl.ne hm
  obtain ⟨hab, hla, hlb, -⟩ := hl
  obtain ⟨h0, ha, hb, hf, hc⟩ := hI
  simp only [forwardCopyStep, ProgramBoundedIn, ExprBoundedIn, Expr.eval, eval_assignInd,
    writeReg, h0, ha, hb]
  simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, ne_comm.mp hla, show N + b ≠ N + a by omega,
    ite_false, ha, hb]
  omega

/-! ### Initialised copy loop

The loop alone: the two cursor cells already hold the source and destination addresses and the
caller supplies the iteration count as an expression.  The destination address `C` is a ghost value,
so a caller whose setup differs from `forwardCopyProgL` reuses the same contract. -/

variable {Role : Type} {R : RegLayout Role}

/-- `countE` iterations of the copy step, with both cursor cells already initialised. -/
@[construction_api, stage_boundary] def forwardCopyLoopL (R : RegLayout Role) (lr : Role)
    (a b : ℕ) (countE : Expr) : Program :=
  .forN countE (forwardCopyStep (R.reg lr) a b)

@[construction_api, stage_contract] lemma scanFree_forwardCopyLoopL (lr : Role) (a b : ℕ)
    (countE : Expr) : ScanFree (forwardCopyLoopL R lr a b countE) := by
  simp [forwardCopyLoopL, forwardCopyStep, ScanFree]

/-- Cell values of the copy and the final values of the two cursors. -/
@[construction_api, stage_contract] lemma forwardCopyLoopL_correct (lr : Role) (a b : ℕ)
    (countE : Expr) (σ : Store) (N S C K : ℕ) (hN : σ (R.reg lr) = N) (hs : σ (N + a) = S)
    (hd : σ (N + b) = C) (hK : countE.eval σ = K)
    (hl : ForwardCopyLoopLayout (R.reg lr) a b N S C K) :
    let τ := (forwardCopyLoopL R lr a b countE).eval σ
    (∀ i < K, τ (C + i) = σ (S + i)) ∧ τ (N + a) = S + K ∧ τ (N + b) = C + K := by
  have h := forwardCopyLoopInv_final hl hN hs hd hK
  exact ⟨h.2.2.2.2, h.2.1, h.2.2.1⟩

/-- Everything except the two cursor cells and `Ico C (C + K)` is unchanged. -/
@[construction_api, stage_contract] lemma forwardCopyLoopL_frame (lr : Role) (a b : ℕ)
    (countE : Expr) (σ : Store) (N S C K : ℕ) (hN : σ (R.reg lr) = N) (hs : σ (N + a) = S)
    (hd : σ (N + b) = C) (hK : countE.eval σ = K)
    (hl : ForwardCopyLoopLayout (R.reg lr) a b N S C K) (r : ℕ)
    (ha : r ≠ N + a) (hb : r ≠ N + b) (hr : r < C ∨ C + K ≤ r) :
    (forwardCopyLoopL R lr a b countE).eval σ r = σ r :=
  (forwardCopyLoopInv_final hl hN hs hd hK).2.2.2.1 r ha hb hr

@[construction_api, stage_contract] lemma forwardCopyLoopL_writesIn (lr : Role) (a b : ℕ)
    (countE : Expr) (σ : Store) (N S C K : ℕ) (hN : σ (R.reg lr) = N) (hs : σ (N + a) = S)
    (hd : σ (N + b) = C) (hK : countE.eval σ = K)
    (hl : ForwardCopyLoopLayout (R.reg lr) a b N S C K) :
    WritesIn (fun r => r = N + a ∨ r = N + b ∨ C ≤ r ∧ r < C + K)
      (forwardCopyLoopL R lr a b countE) σ :=
  by
  apply WritesIn.forN_of_indexed (ForwardCopyLoopInv (R.reg lr) a b N S C σ)
    (forwardCopyLoopInv_zero hN hs hd)
  intro m τ hm hI
  rw [hK] at hm
  exact ⟨forwardCopyLoopStep_writesIn hl hI hm, forwardCopyLoopInv_step hl hI hm⟩

/-- Boundedness needs no hypothesis on the stored bits. -/
@[construction_api, stage_contract] lemma forwardCopyLoopL_programBoundedIn (lr : Role)
    (a b : ℕ) (countE : Expr) (σ : Store) (N S C K B : ℕ) (hN : σ (R.reg lr) = N)
    (hs : σ (N + a) = S) (hd : σ (N + b) = C) (hK : countE.eval σ = K)
    (hl : ForwardCopyLoopLayout (R.reg lr) a b N S C K) (hcnt : ExprBoundedIn B σ countE)
    (hlB : R.reg lr ≤ B) (haB : N + a ≤ B) (hbB : N + b ≤ B) (hSB : S + K ≤ B)
    (hCB : C + K ≤ B) : ProgramBoundedIn B σ (forwardCopyLoopL R lr a b countE) :=
by
  apply programBoundedIn_forN_of_indexed B σ countE _ (ForwardCopyLoopInv (R.reg lr) a b N S C σ)
    (forwardCopyLoopInv_zero hN hs hd) _ _ hcnt
  · intro m hm τ hI
    rw [hK] at hm
    exact forwardCopyLoopInv_step hl hI hm
  · intro m hm hI
    rw [hK] at hm
    exact forwardCopyLoopStep_bounded hl hI hm hlB haB hbB hSB hCB


/-! ### The program with its setup

The setup writes the two cursors and `forwardCopyProg` is the setup followed by the loop, so
its contract is the loop's contract on a layout with the one role `lr`. -/

/-- The layout with the single role `lr`. -/
def forwardCopySingleLayout (lr : ℕ) : RegLayout Unit :=
  ⟨lr + 1, ⟨fun _ => ⟨lr, Nat.lt_succ_self lr⟩, fun _ _ _ => rfl⟩⟩

/-- The store after the two setup assignments. -/
def forwardCopyInit (src lr a b : ℕ) (dst : Expr) (σ : Store) : Store :=
  writeReg (writeReg σ (σ lr + b) (dst.eval σ)) (σ lr + a) src

lemma forwardCopyInit_cursors {src lr a b : ℕ} {dst : Expr} {σ : Store}
    (hl : ForwardCopyLayout src lr a b (σ lr) (dst.eval σ)) :
    forwardCopyInit src lr a b dst σ lr = σ lr ∧
      forwardCopyInit src lr a b dst σ (σ lr + a) = src ∧
      forwardCopyInit src lr a b dst σ (σ lr + b) = dst.eval σ := by
  obtain ⟨hs, ha, hb, hab, hla, hlb, hD, hlr⟩ := hl
  simp only [forwardCopyInit]
  refine ⟨?_, ?_, ?_⟩
  · rw [writeReg_diff _ _ _ _ (Ne.symm hla), writeReg_diff _ _ _ _ (Ne.symm hlb)]
  · simp
  · rw [writeReg_diff _ _ _ _ (by omega), writeReg_same]

lemma forwardCopyInit_of_ne {src lr a b : ℕ} {dst : Expr} {σ : Store} {r : ℕ}
    (ha : r ≠ σ lr + a) (hb : r ≠ σ lr + b) : forwardCopyInit src lr a b dst σ r = σ r := by
  rw [forwardCopyInit, writeReg_diff _ _ _ _ ha, writeReg_diff _ _ _ _ hb]

lemma forwardCopyProg_eval {src lr a b : ℕ} {dst : Expr} {σ : Store}
    (hl : ForwardCopyLayout src lr a b (σ lr) (dst.eval σ)) :
    (forwardCopyProg src lr a b dst).eval σ =
      (forwardCopyLoopL (forwardCopySingleLayout lr) () a b (.reg lr)).eval
        (forwardCopyInit src lr a b dst σ) := by
  have hm : writeReg σ (σ lr + b) (dst.eval σ) lr = σ lr :=
    writeReg_diff _ _ _ _ (Ne.symm hl.2.2.2.2.2.1)
  simp only [forwardCopyProg, eval_seq, eval_assignInd, Expr.eval, hm, forwardCopyInit]
  rfl

/-- The two setup writes and the loop: `WritesIn` and `ProgramBoundedIn` of `forwardCopyProg`
reduce to those of the loop at the initialised store. -/
lemma forwardCopyProg_writesIn (src lr a b : ℕ) (dst : Expr) (σ : Store)
    (hl : ForwardCopyLayout src lr a b (σ lr) (dst.eval σ)) :
    WritesIn (fun r => r = σ lr + a ∨ r = σ lr + b ∨
      dst.eval σ ≤ r ∧ r < dst.eval σ + σ lr) (forwardCopyProg src lr a b dst) σ := by
  obtain ⟨h0, h1, h2⟩ := forwardCopyInit_cursors hl
  have hm : writeReg σ (σ lr + b) (dst.eval σ) lr = σ lr :=
    writeReg_diff _ _ _ _ (Ne.symm hl.2.2.2.2.2.1)
  refine ⟨Or.inr (Or.inl rfl), Or.inl ?_, ?_⟩
  · simp only [eval_assignInd, Expr.eval, hm]
  · simp only [eval_assignInd, Expr.eval, hm]
    exact forwardCopyLoopL_writesIn (R := forwardCopySingleLayout lr) () a b (.reg lr) _ (σ lr)
      src (dst.eval σ) (σ lr) h0 h1 h2 h0 hl.loopLayout

lemma forwardCopyProg_frame (src lr a b : ℕ) (dst : Expr) (σ : Store)
    (hl : ForwardCopyLayout src lr a b (σ lr) (dst.eval σ)) (r : ℕ)
    (ha : r ≠ σ lr + a) (hb : r ≠ σ lr + b)
    (hr : r < dst.eval σ ∨ dst.eval σ + σ lr ≤ r) :
    (forwardCopyProg src lr a b dst).eval σ r = σ r := by
  apply WritesIn.eval_frame _ _ (forwardCopyProg_writesIn src lr a b dst σ hl)
  intro h
  rcases h with h | h | ⟨h1, h2⟩
  · exact ha h
  · exact hb h
  · omega

lemma forwardCopyProg_correct (src lr a b : ℕ) (dst : Expr)
    (σ : Store) (bits : NPComplete.BitEncoding.Bits) (hlen : σ lr = bits.length)
    (hlayout : ForwardCopyLayout src lr a b bits.length (dst.eval σ))
    (hbits : BitsFrom σ src bits) :
    let τ := (forwardCopyProg src lr a b dst).eval σ
    BitsFrom τ (dst.eval σ) bits ∧
      (∀ i < bits.length, τ (src + i) = σ (src + i)) ∧ τ 0 = σ 0 := by
  have hl : ForwardCopyLayout src lr a b (σ lr) (dst.eval σ) := by rw [hlen]; exact hlayout
  obtain ⟨h0, h1, h2⟩ := forwardCopyInit_cursors hl
  have hc := forwardCopyLoopL_correct (R := forwardCopySingleLayout lr) () a b (.reg lr) _
    (σ lr) src (dst.eval σ) (σ lr) h0 h1 h2 h0 hl.loopLayout
  obtain ⟨hs, ha, hb, hab, hla, hlb, hD, hlr⟩ := hlayout
  rw [max_lt_iff] at hD
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [forwardCopyProg_eval hl]
    rw [hc.1 i (by omega), forwardCopyInit_of_ne (by omega) (by omega)]
    exact hbits i hi
  · exact forwardCopyProg_frame src lr a b dst σ hl _ (by omega) (by omega) (Or.inl (by omega))
  · exact forwardCopyProg_frame src lr a b dst σ hl _ (by omega) (by omega) (Or.inl (by omega))

lemma forwardCopyProg_programBoundedIn (src lr a b B : ℕ)
    (dst : Expr) (σ : Store) (hl : ForwardCopyLayout src lr a b (σ lr) (dst.eval σ))
    (hdst : ExprBoundedIn B σ dst) (hB : max lr (dst.eval σ + σ lr) ≤ B) :
    ProgramBoundedIn B σ (forwardCopyProg src lr a b dst) := by
  obtain ⟨h0, h1, h2⟩ := forwardCopyInit_cursors hl
  have hl' := hl
  obtain ⟨hs, ha, hb, hab, hla, hlb, hD, hlr⟩ := hl
  rw [max_lt_iff] at hD
  rw [max_le_iff] at hB
  have hm : writeReg σ (σ lr + b) (dst.eval σ) lr = σ lr :=
    writeReg_diff _ _ _ _ (Ne.symm hlb)
  refine ⟨?_, ?_, ?_⟩
  · simp only [ProgramBoundedIn, ExprBoundedIn, Expr.eval]
    exact ⟨⟨by omega, by omega, by omega⟩, hdst, by omega⟩
  · simp only [ProgramBoundedIn, ExprBoundedIn, eval_assignInd, Expr.eval, hm]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  · simp only [eval_assignInd, Expr.eval, hm]
    exact forwardCopyLoopL_programBoundedIn (R := forwardCopySingleLayout lr) () a b (.reg lr) _
      (σ lr) src (dst.eval σ) (σ lr) B h0 h1 h2 h0 hl'.loopLayout
      (by simp only [ExprBoundedIn]; omega) (show lr ≤ B by omega) (by omega) (by omega)
      (by omega) (by omega)

lemma forwardCopyProg_correct_bitInputStore
    (bits : NPComplete.BitEncoding.Bits) (dst : Expr)
    (hgap : bits.length + 2 < dst.eval (bitInputStore bits)) :
    let σ := bitInputStore bits
    let τ := (forwardCopyProg 1 0 1 2 dst).eval σ
    BitsFrom τ (dst.eval σ) bits ∧ ∀ r ≤ bits.length, τ r = σ r := by
  have hl : ForwardCopyLayout 1 0 1 2 bits.length (dst.eval (bitInputStore bits)) := by
    simp only [ForwardCopyLayout, max_lt_iff]
    omega
  have hc := forwardCopyProg_correct 1 0 1 2 dst (bitInputStore bits) bits
    (bitInputStore_zero bits) hl (bits_from_bitInputStore bits)
  refine ⟨hc.1, fun r hr => ?_⟩
  have hf := forwardCopyProg_frame 1 0 1 2 dst (bitInputStore bits)
    (by simpa only [bitInputStore_zero] using hl) r
  apply hf <;> simp only [bitInputStore_zero] <;> omega

lemma forwardCopyProg_programBoundedIn_bitInputStore
    (bits : NPComplete.BitEncoding.Bits) (dst : Expr) (B : ℕ)
    (hgap : bits.length + 2 < dst.eval (bitInputStore bits))
    (hdst : ExprBoundedIn B (bitInputStore bits) dst)
    (hB : dst.eval (bitInputStore bits) + bits.length ≤ B) :
    ProgramBoundedIn B (bitInputStore bits) (forwardCopyProg 1 0 1 2 dst) := by
  apply forwardCopyProg_programBoundedIn 1 0 1 2 B dst (bitInputStore bits)
  · simp only [ForwardCopyLayout, bitInputStore_zero, max_lt_iff]
    omega
  · exact hdst
  · simp only [bitInputStore_zero, max_eq_right (Nat.zero_le _)]
    exact hB

/-! ### Layout wrapper

`forwardCopyProgL` is the layout-role version of `forwardCopyProg`: the length register `lr` is a
role of a layout, the source and the scratch offsets stay data.  The lemmas restate the contract of
the raw constructor in those roles.  The `bitInputStore` specializations are raw-store lemmas and
stay with the implementation. -/

/-- The layout-role version of `forwardCopyProg`: `lr` is a role of `R`. -/
@[construction_api, stage_boundary] def forwardCopyProgL {Role : Type} (R : RegLayout Role)
    (src : ℕ) (lr : Role) (a b : ℕ) (dst : Expr) : Program :=
  forwardCopyProg src (R.reg lr) a b dst

@[construction_api, stage_contract] lemma scanFree_forwardCopyProgL (src : ℕ) (lr : Role)
    (a b : ℕ) (dst : Expr) :
    ScanFree (forwardCopyProgL R src lr a b dst) :=
  scanFree_forwardCopyProg src (R.reg lr) a b dst

@[construction_api, stage_contract] lemma forwardCopyProgL_writesIn (src : ℕ) (lr : Role)
    (a b : ℕ) (dst : Expr) (σ : Store)
    (hl : ForwardCopyLayout src (R.reg lr) a b (σ (R.reg lr)) (dst.eval σ)) :
    WritesIn (fun r => r = σ (R.reg lr) + a ∨ r = σ (R.reg lr) + b ∨
      dst.eval σ ≤ r ∧ r < dst.eval σ + σ (R.reg lr)) (forwardCopyProgL R src lr a b dst) σ :=
  forwardCopyProg_writesIn src (R.reg lr) a b dst σ hl

@[construction_api, stage_contract] lemma forwardCopyProgL_frame (src : ℕ) (lr : Role)
    (a b : ℕ) (dst : Expr) (σ : Store)
    (hl : ForwardCopyLayout src (R.reg lr) a b (σ (R.reg lr)) (dst.eval σ)) (r : ℕ)
    (ha : r ≠ σ (R.reg lr) + a) (hb : r ≠ σ (R.reg lr) + b)
    (hr : r < dst.eval σ ∨ dst.eval σ + σ (R.reg lr) ≤ r) :
    (forwardCopyProgL R src lr a b dst).eval σ r = σ r :=
  forwardCopyProg_frame src (R.reg lr) a b dst σ hl r ha hb hr

@[construction_api, stage_contract] lemma forwardCopyProgL_correct (src : ℕ) (lr : Role)
    (a b : ℕ) (dst : Expr) (σ : Store) (bits : NPComplete.BitEncoding.Bits)
    (hlen : σ (R.reg lr) = bits.length)
    (hlayout : ForwardCopyLayout src (R.reg lr) a b bits.length (dst.eval σ))
    (hbits : BitsFrom σ src bits) :
    let τ := (forwardCopyProgL R src lr a b dst).eval σ
    BitsFrom τ (dst.eval σ) bits ∧
      (∀ i < bits.length, τ (src + i) = σ (src + i)) ∧ τ 0 = σ 0 :=
  forwardCopyProg_correct src (R.reg lr) a b dst σ bits hlen hlayout hbits

@[construction_api, stage_contract] lemma forwardCopyProgL_programBoundedIn (src : ℕ) (lr : Role)
    (a b B : ℕ) (dst : Expr) (σ : Store)
    (hl : ForwardCopyLayout src (R.reg lr) a b (σ (R.reg lr)) (dst.eval σ))
    (hdst : ExprBoundedIn B σ dst)
    (hB : max (R.reg lr) (dst.eval σ + σ (R.reg lr)) ≤ B) :
    ProgramBoundedIn B σ (forwardCopyProgL R src lr a b dst) :=
  forwardCopyProg_programBoundedIn src (R.reg lr) a b B dst σ hl hdst hB

end NPComplete.RAMToTM

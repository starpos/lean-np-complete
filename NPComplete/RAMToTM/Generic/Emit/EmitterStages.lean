module

public import NPComplete.RAMToTM.Generic.Emit.CanonicalStoreFinalizeBody
public import NPComplete.RAMToTM.Generic.Api.StageSpec
public import NPComplete.RAMToTM.Generic.BitDecode
meta import NPComplete.Meta.ApiLayer

/-!
# Stage contracts for the output emitters and the finalize phase

These contracts let clients compose emitters using `StageSpec.seq` and establish the input
store equation required by `seqDecider`, without exposing the intermediate layouts.
-/

@[expose] public section

open NPComplete.BoundedWhile NPComplete.BitEncoding

namespace NPComplete.RAMToTM

@[construction_api] lemma emitNatProg_stage (B M c n curJ tmpJ : ℕ) (e : Expr)
    (hcur : 1 ≤ curJ) (htmp : 1 ≤ tmpJ) (hne : curJ ≠ tmpJ)
    (hc : 1 ≤ c) (hsep : c + n < M + curJ) (hB : M + max curJ tmpJ ≤ B) :
    StageSpec B (fun σ => σ 0 = M ∧ σ (M + curJ) = c ∧
        e.eval σ = n ∧ ExprBoundedIn B σ e)
      (emitNatProg curJ tmpJ e) (Set.Ico c (c + n + 1) ∪ {M + curJ, M + tmpJ})
      (fun τ => τ 0 = M ∧ τ (M + curJ) = c + n + 1 ∧ BitsFrom τ c (encodeNat n)) := by
  intro σ ⟨hroot, hcursor, he, heb⟩
  have hsep' : c + e.eval σ < M + curJ := by omega
  have hcurB : M + curJ ≤ B := (Nat.add_le_add_left (le_max_left _ _) _).trans hB
  have htmpB : M + tmpJ ≤ B := (Nat.add_le_add_left (le_max_right _ _) _).trans hB
  obtain ⟨hbits, hnext, hframe, hzero⟩ :=
    emitNatProg_eval_state curJ tmpJ M c e σ hcur htmp hne hroot hcursor hc hsep'
  rw [he] at hbits hnext hframe
  refine ⟨⟨hzero, hnext, ?_⟩, ?_, ?_⟩
  · intro i hi
    simpa only [List.getD_eq_getElem _ false hi] using hbits i hi
  · intro r hr
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, not_and_or, not_le, not_lt] at hr
    exact hframe r hr.2.1 hr.2.2 hr.1
  · exact programBoundedIn_emitNatProg B curJ tmpJ M c e σ hcur htmp hne hroot hcursor hc
      hsep' heb (by omega) (by omega) hcurB htmpB (by omega)

@[construction_api] lemma scanFree_emitNatProg (curJ tmpJ : ℕ) (e : Expr) :
    ScanFree (emitNatProg curJ tmpJ e) := by
  simp [ScanFree, emitNatProg, ctlAssign, emitBitProg]

@[construction_api] lemma BitsFrom.of_sameOff {σ τ : Store} {c : ℕ} {bs : Bits} {W : Set ℕ}
    (hb : BitsFrom σ c bs) (hf : SameOff (· ∈ W) σ τ)
    (hd : Disjoint (Set.Ico c (c + bs.length)) W) : BitsFrom τ c bs := by
  intro i hi
  rw [hf _ (fun hw => hd.le_bot ⟨⟨by omega, by omega⟩, hw⟩)]
  exact hb i hi

lemma emitter_append_step (B M c p curJ : ℕ) (body : Program) (old new : Bits)
    (ctl : Set ℕ) (P Q : Store → Prop) (hp : p = c + old.length)
    (hroom : p ≤ M) (hbody : StageSpec B
      (fun σ => σ 0 = M ∧ σ (M + curJ) = p ∧ P σ)
      body (Set.Ico p (p + new.length) ∪ ctl)
      (fun τ => τ 0 = M ∧ τ (M + curJ) = p + new.length ∧ BitsFrom τ p new ∧ Q τ))
    (hctl : ∀ r ∈ ctl, M ≤ r) :
    StageSpec B (fun σ => σ 0 = M ∧ σ (M + curJ) = p ∧ BitsFrom σ c old ∧ P σ)
      body (Set.Ico p (p + new.length) ∪ ctl)
      (fun τ => τ 0 = M ∧ τ (M + curJ) = p + new.length ∧ BitsFrom τ c (old ++ new) ∧ Q τ) := by
  intro σ ⟨h0, hcur, hbits, hi⟩
  obtain ⟨⟨h0', hcur', hbits', hi'⟩, hf, hb⟩ := hbody σ ⟨h0, hcur, hi⟩
  have hkeep : BitsFrom (body.eval σ) c old := by
    apply bitsFrom_of_eq_on _ hbits
    intro i hi
    have hlt : c + i < p := by rw [hp]; omega
    apply hf
    rintro (hr | hr)
    · exact (Nat.not_le_of_lt hlt) hr.1
    · have := hctl _ hr
      omega
  exact ⟨⟨h0', hcur', hkeep.append (hp ▸ hbits'), hi'⟩, hf, hb⟩

lemma bitsFrom_keep_before (c p q z : ℕ) (ctl : Set ℕ) (old : Bits) (σ τ : Store)
    (hp : p = c + old.length) (hpq : p ≤ q) (hd : Disjoint (Set.Ico c q) ctl)
    (hb : BitsFrom σ c old) (hf : SameOff (· ∈ (Set.Ico p z ∪ ctl)) σ τ) :
    BitsFrom τ c old := by
  apply hb.of_sameOff hf
  apply Set.disjoint_left.mpr
  intro r hr hw
  have hlo := hr.1
  have hhi := hr.2
  rcases hw with hw | hw
  · exact (Nat.not_le_of_lt (by omega)) hw.1
  · exact (Set.disjoint_left.mp hd) ⟨hlo, by omega⟩ hw

@[construction_api] lemma emitListProg_stage (B M c n curJ tmpJ cntJ : ℕ)
    (body : Program) (f : ℕ → Bits) (Inv : ℕ → Store → Prop) (C : Finset ℕ) :
  let xs := fun m => (List.range m).flatMap f
  let pos := fun m => c + n + 1 + (xs m).length
  let ctl := (fun j : ℕ => M + j) '' (↑C : Set ℕ)
  let headW : Set ℕ := Set.Ico c (c + n + 1) ∪ {M + curJ, M + tmpJ}
  1 ≤ curJ → 1 ≤ tmpJ → curJ ≠ tmpJ → cntJ ≠ curJ → cntJ ≠ tmpJ →
  1 ≤ c → c + n + 1 ≤ M + cntJ → pos n ≤ M + curJ →
  Disjoint (Set.Ico c (pos n)) ctl → M + max (max curJ tmpJ) cntJ ≤ B →
  ReadsOnly (fun r => r ∉ headW) (Inv 0) →
  (∀ m < n, pos m + (f m).length ≤ pos n → StageSpec B
    (fun σ => σ 0 = M ∧ σ (M + curJ) = pos m ∧ Inv m σ)
    body (Set.Ico (pos m) (pos m + (f m).length) ∪ ctl)
    (fun τ => τ 0 = M ∧ τ (M + curJ) = pos m + (f m).length ∧
      BitsFrom τ (pos m) (f m) ∧ Inv (m + 1) τ)) →
  StageSpec B
    (fun σ => σ 0 = M ∧ σ (M + curJ) = c ∧ σ (M + cntJ) = n ∧ Inv 0 σ)
    (emitListProg curJ tmpJ cntJ body)
    (Set.Ico c (pos n) ∪ ({M + curJ, M + tmpJ} ∪ ctl))
    (fun τ => τ 0 = M ∧ τ (M + curJ) = pos n ∧
      BitsFrom τ c (encodeNat n ++ xs n) ∧ Inv n τ) := by
  intro xs pos ctl headW hcur htmp hct hcc hcnt hc hcntRoom hroom hdisj hB hInv hbody
  let pref := fun m => encodeNat n ++ xs m
  let I := fun m τ => τ 0 = M ∧ τ (M + curJ) = pos m ∧ BitsFrom τ c (pref m) ∧ Inv m τ
  let Wj := fun m => Set.Ico (pos m) (pos m + (f m).length) ∪ ctl
  let W := Set.Ico c (pos n) ∪ ctl
  have hnext (m : ℕ) : xs (m + 1) = xs m ++ f m := by
    simp [xs, List.range_succ, List.flatMap_append]
  have hpref (m : ℕ) : pos m = c + (pref m).length := by
    simp [pref, pos, encodeNat_length, Nat.add_assoc]
  have hpos0 : pos 0 = c + n + 1 := by simp [pos, xs]
  have hstart : c + n + 1 ≤ pos n := by
    change c + n + 1 ≤ c + n + 1 + (xs n).length
    omega
  have hcurB : M + max curJ tmpJ ≤ B := by omega
  have hcntB : M + cntJ ≤ B := by omega
  have heval (σ : Store) (h0 : σ 0 = M) (hcntσ : σ (M + cntJ) = n) :
      (ctlCell cntJ).eval σ = n := by rw [ctlCell_eval, h0, hcntσ]
  have heb (σ : Store) (h0 : σ 0 = M) : ExprBoundedIn B σ (ctlCell cntJ) :=
    exprBoundedIn_ctlCell B cntJ σ (by omega) (by rwa [h0])
  have hcntW : M + cntJ ∉ headW := by
    simp [headW, Set.mem_Ico, hcc, hcnt]
    omega
  have hhead := emitNatProg_stage B M c n curJ tmpJ (ctlCell cntJ) hcur htmp hct hc
    (by omega) hcurB
  have hhead' : StageSpec B
      (fun σ => σ 0 = M ∧ σ (M + curJ) = c ∧ σ (M + cntJ) = n ∧ Inv 0 σ)
      (emitNatProg curJ tmpJ (ctlCell cntJ)) headW
      (fun τ => I 0 τ ∧ τ (M + cntJ) = n) := by
    intro σ ⟨h0, hcursor, hcntσ, hi⟩
    obtain ⟨⟨h0', hcursor', hbits⟩, hf, hb⟩ :=
      hhead σ ⟨h0, hcursor, heval σ h0 hcntσ, heb σ h0⟩
    refine ⟨⟨⟨h0', hpos0 ▸ hcursor', ?_, hInv σ _ hf hi⟩, (hf _ hcntW).trans hcntσ⟩, hf, hb⟩
    simpa [pref, xs] using hbits
  have hcurEq (m : ℕ) : pos (m + 1) = pos m + (f m).length := by
    simp [pos, hnext, Nat.add_assoc]
  have hbound (m : ℕ) (hm : m < n) : pos m + (f m).length ≤ pos n := by
    rw [← hcurEq]
    have hsplit := flatMap_range_length_split f n (m + 1) (by omega)
    change (xs (m + 1)).length + _ = (xs n).length at hsplit
    dsimp [pos]
    omega
  have hstep (m : ℕ) (hm : m < n) : StageSpec B (I m) body (Wj m) (I (m + 1)) := by
    intro σ ⟨h0, hcursor, hbits, hi⟩
    obtain ⟨⟨h0', hcursor', hbits', hi'⟩, hf, hb⟩ :=
      hbody m hm (hbound m hm) σ ⟨h0, hcursor, hi⟩
    have hkeep := bitsFrom_keep_before c (pos m) (pos n) _ ctl (pref m) σ _ (hpref m)
      (by have := hbound m hm; omega) hdisj hbits hf
    refine ⟨⟨h0', ?_, ?_, hi'⟩, hf, hb⟩
    · simpa [hcurEq] using hcursor'
    · simpa [pref, hnext, List.append_assoc] using hkeep.append ((hpref m) ▸ hbits')
  have hsub (m : ℕ) (hm : m < n) : Wj m ⊆ W := by
    intro r hr
    rcases hr with hr | hr
    · left
      have hlo := hr.1
      have hhi := hr.2
      have hpm := hpref m
      have hbm := hbound m hm
      exact ⟨by omega, by omega⟩
    · exact Or.inr hr
  have hloop := StageSpec.forN (B := B) (n := ctlCell cntJ)
    (P := fun τ => I 0 τ ∧ τ (M + cntJ) = n) (W := W)
    (fun σ h => heval σ h.1.1 h.2) (fun σ h => heb σ h.1.1) (fun _ h => h.1) hstep hsub
  unfold emitListProg
  refine (hhead'.seq hloop).weaken (fun _ h => h) ?_ (fun _ h => h)
  intro r hr
  rcases hr with (hr | hr) | (hr | hr)
  · exact Or.inl ⟨hr.1, by have := hr.2; omega⟩
  · exact Or.inr (Or.inl hr)
  · exact Or.inl hr
  · exact Or.inr (Or.inr hr)

@[construction_api] lemma scanFree_emitListProg (curJ tmpJ cntJ : ℕ) (body : Program)
    (hbody : ScanFree body) : ScanFree (emitListProg curJ tmpJ cntJ body) :=
  ⟨scanFree_emitNatProg curJ tmpJ _, hbody⟩

lemma finalizePivotProg_eval_eq (M L T curJ topJ baseJ lenJ k : ℕ) (σ : Store)
    (hc : 1 ≤ curJ) (ht : 1 ≤ topJ) (hb : 1 ≤ baseJ) (hl : 1 ≤ lenJ)
    (hbs : L + baseJ ≤ M) (hls : L + lenJ ≤ M)
    (h0 : σ 0 = M) (hcur : σ (M + curJ) = L + 1) (htop : σ (M + topJ) = T) :
    (finalizePivotProg curJ topJ baseJ lenJ k).eval σ =
      writeReg (writeReg (writeReg σ (L + baseJ) (L + k + 1))
        (L + lenJ) (T - (L + k + 1))) 0 L := by
  let s₁ := writeReg σ (L + baseJ) (L + k + 1)
  let s₂ := writeReg s₁ (L + lenJ) (T - (L + k + 1))
  have hfirst : (Program.assignInd (.add (ctlCell curJ) (.const (baseJ - 1)))
      (.add (ctlCell curJ) (.const k))).eval σ = s₁ := by
    simp only [eval_assignInd, Expr.eval, ctlCell_eval, h0, hcur, s₁]
    congr 1 <;> omega
  have h1root : s₁ 0 = M := (writeReg_diff _ _ _ _ (by omega)).trans h0
  have h1cur : s₁ (M + curJ) = L + 1 := (writeReg_diff _ _ _ _ (by omega)).trans hcur
  have h1top : s₁ (M + topJ) = T := (writeReg_diff _ _ _ _ (by omega)).trans htop
  have hsecond : (Program.assignInd (.add (ctlCell curJ) (.const (lenJ - 1)))
      (.sub (ctlCell topJ) (.add (ctlCell curJ) (.const k)))).eval s₁ = s₂ := by
    simp only [eval_assignInd, Expr.eval, ctlCell_eval, h1root, h1cur, h1top, s₂]
    rw [show L + 1 + (lenJ - 1) = L + lenJ by omega,
      show L + 1 + k = L + k + 1 by omega]
  have h2root : s₂ 0 = M := (writeReg_diff _ _ _ _ (by omega)).trans h1root
  have h2cur : s₂ (M + curJ) = L + 1 := (writeReg_diff _ _ _ _ (by omega)).trans h1cur
  simp only [finalizePivotProg, eval_seq, hfirst, hsecond, eval_assign, Expr.eval, ctlCell_eval,
    h2root, h2cur, Nat.add_sub_cancel]
  rfl

@[construction_api] lemma finalizeProg_stage (B M M' T curJ topJ baseJ lenJ zeroCurJ k : ℕ)
    (bits : Bits) :
  M' = bits.length → M' + max baseJ lenJ ≤ M → M' + k + 1 ≤ T → T ≤ B →
  M + max curJ topJ ≤ B →
  1 ≤ curJ → 1 ≤ topJ →
  1 ≤ baseJ → baseJ ≤ k → 1 ≤ lenJ → lenJ ≤ k →
  1 ≤ zeroCurJ → zeroCurJ ≤ k →
  baseJ ≠ lenJ → baseJ ≠ zeroCurJ → lenJ ≠ zeroCurJ →
  StageSpec B
    (fun σ => σ 0 = M ∧ σ (M + curJ) = M' + 1 ∧ σ (M + topJ) = T ∧
      BitsFrom σ 1 bits ∧ (∀ r, T ≤ r → σ r = 0))
    (finalizeProg curJ topJ baseJ lenJ zeroCurJ k)
    ({0} ∪ Set.Ico (M' + 1) T)
    (fun τ => τ = bitInputStore bits) := by
  intro hL hLM hLT hTB hBM hc ht hb hbk hl hlk hz hzk hbl hbz hlz σ
    ⟨h0, hcur, htop, hbits, hAbove⟩
  let pivot := finalizePivotProg curJ topJ baseJ lenJ k
  let s := pivot.eval σ
  let len := T - (M' + k + 1)
  have hlen : M' + k + 1 + len = T := by dsimp [len]; omega
  have hp : s = writeReg (writeReg (writeReg σ (M' + baseJ) (M' + k + 1))
      (M' + lenJ) len) 0 M' :=
    finalizePivotProg_eval_eq M M' T curJ topJ baseJ lenJ k σ hc ht hb hl
      (by omega) (by omega) h0 hcur htop
  have hp0 : s 0 = M' := by rw [hp, writeReg_same]
  have hpb : s (M' + baseJ) = M' + k + 1 := by
    rw [hp, writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega), writeReg_same]
  have hpl : s (M' + lenJ) = len := by
    rw [hp, writeReg_diff _ _ _ _ (by omega), writeReg_same]
  have hpf (r : ℕ) (hr : r ≠ 0) (hr' : r ≤ M' ∨ T ≤ r) : s r = σ r := by
    rw [hp, writeReg_diff _ _ _ _ hr, writeReg_diff _ _ _ _ (by omega),
      writeReg_diff _ _ _ _ (by omega)]
  have hpbits (i : ℕ) (hi : i < bits.length) :
      s (i + 1) = if bits.getD i false then 1 else 0 := by
    rw [hpf _ (by omega) (Or.inl (by omega)), List.getD_eq_getElem _ false hi, Nat.add_comm i 1]
    exact hbits i hi
  have hEq : (finalizeProg curJ topJ baseJ lenJ zeroCurJ k).eval σ = bitInputStore bits := by
    rw [finalizeProg, eval_seq]
    exact finalizeCleanupProg_eq_bitInputStore baseJ lenJ zeroCurJ k M' (T - 1) len bits s
      hz hbz hlz hbk hzk hp0 hL hpbits hpb hpl (by omega)
      (fun r hr => (hpf _ (by omega) (Or.inr (by omega))).trans (hAbove _ (by omega)))
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    intro r hr
    have hr0 : r ≠ 0 := fun h => hr (Or.inl h)
    by_cases hlt : r ≤ M'
    · have hridx : r - 1 < bits.length := by omega
      have haddr : 1 + (r - 1) = r := by omega
      have h := (bits_from_bitInputStore bits (r - 1) hridx).trans (hbits _ hridx).symm
      rwa [haddr] at h
    · have hrT : T ≤ r := by
        by_contra! h
        exact hr (Or.inr ⟨by omega, h⟩)
      rw [hAbove _ hrT]
      exact bitInputStore_eq_zero_of_ge_inputEnd bits r (by omega)
  · refine ⟨?_, ?_⟩
    · exact programBoundedIn_finalizePivotProg B curJ topJ baseJ lenJ k M M' (T - 1) σ
        hc ht hb hl (by omega) (by omega) h0 hcur (by convert htop using 1; omega)
        (by omega) (by omega) (by omega) (by omega)
    · exact programBoundedIn_finalizeCleanupProg B baseJ lenJ zeroCurJ k M' (M' + k + 1) len s
        hz hbz hlz hp0 hpb hpl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)

@[construction_api] lemma scanFree_finalizeProg (curJ topJ baseJ lenJ zeroCurJ k : ℕ) :
    ScanFree (finalizeProg curJ topJ baseJ lenJ zeroCurJ k) :=
  ⟨scanFree_finalizePivotProg curJ topJ baseJ lenJ k,
    scanFree_finalizeCleanupProg baseJ lenJ zeroCurJ k⟩

end NPComplete.RAMToTM

module

public import NPComplete.RAMToTM.Generic.Emit.CanonicalStoreFinalizeBody
public import NPComplete.RAMToTM.Generic.Api.StageSpec
public import NPComplete.RAMToTM.Generic.Api.CountedLoop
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

lemma emitList_header_state (curJ tmpJ cntJ M c n : ℕ) (σ : Store)
    (hc1 : 1 ≤ curJ) (hc2 : 1 ≤ tmpJ) (hct : curJ ≠ tmpJ)
    (hcc : cntJ ≠ curJ) (hcnt2 : cntJ ≠ tmpJ)
    (hM : σ 0 = M) (hcur : σ (M + curJ) = c) (hc : 1 ≤ c)
    (hcnt : σ (M + cntJ) = n) (hsepCnt : c + n + 1 ≤ M + cntJ)
    (hsepCur : c + n + 1 ≤ M + curJ) :
    let τ := (emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ
    τ 0 = M ∧ τ (M + curJ) = c + n + 1 ∧ (ctlCell cntJ).eval τ = n ∧
      BitsFrom τ c (encodeNat n) ∧
      (∀ r, r ≠ M + curJ → r ≠ M + tmpJ → (r < c ∨ c + n + 1 ≤ r) → τ r = σ r) := by
  have heval : (ctlCell cntJ).eval σ = n := by rw [ctlCell_eval, hM, hcnt]
  obtain ⟨hbits, hcursor, hframe, h0⟩ := emitNatProg_eval_state curJ tmpJ M c (ctlCell cntJ)
    σ hc1 hc2 hct hM hcur hc (by omega)
  rw [heval] at hbits hcursor hframe
  dsimp only
  refine ⟨h0, hcursor, ?_, ?_, hframe⟩
  · rw [ctlCell_eval, h0, hframe _ (by omega) (by omega) (Or.inr hsepCnt), hcnt]
  · intro i hi
    simpa only [List.getD_eq_getElem _ false hi] using hbits i hi

lemma emitList_eval_eq (curJ tmpJ cntJ n : ℕ) (body : Program) (σ : Store)
    (hcount : (ctlCell cntJ).eval ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ) = n) :
    (emitListProg curJ tmpJ cntJ body).eval σ =
      loopEval body n ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ) := by
  rw [emitListProg, eval_seq, eval_forN, hcount]

lemma emitList_pos_succ (c n m : ℕ) (f : ℕ → Bits) :
    c + n + 1 + ((List.range (m + 1)).flatMap f).length =
      c + n + 1 + ((List.range m).flatMap f).length + (f m).length := by
  simp [List.range_succ, List.flatMap_append, Nat.add_assoc]

lemma emitList_pos_le (c n m : ℕ) (f : ℕ → Bits) (hm : m ≤ n) :
    c + n + 1 + ((List.range m).flatMap f).length ≤
      c + n + 1 + ((List.range n).flatMap f).length := by
  have hsplit := flatMap_range_length_split f n m hm
  omega

@[construction_api] lemma emitListProg_eval_state_from_header (curJ tmpJ cntJ M c n : ℕ) (body : Program)
    (f : ℕ → Bits) (Inv : ℕ → Store → Prop) (σ : Store) :
    let pos := fun m => c + n + 1 + ((List.range m).flatMap f).length
    1 ≤ curJ → 1 ≤ tmpJ → curJ ≠ tmpJ → cntJ ≠ curJ → cntJ ≠ tmpJ →
    σ 0 = M → σ (M + curJ) = c → 1 ≤ c → σ (M + cntJ) = n →
    c + n + 1 ≤ M + cntJ → pos n ≤ M + curJ →
    (∀ m < n, ∀ τ, Inv m τ → τ 0 = M → τ (M + curJ) = pos m →
      BitsFrom (body.eval τ) (pos m) (f m) ∧
      (body.eval τ) (M + curJ) = pos (m + 1) ∧ (body.eval τ) 0 = M ∧
      (∀ r, c ≤ r → r < pos m → (body.eval τ) r = τ r) ∧ Inv (m + 1) (body.eval τ)) →
    Inv 0 ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ) →
    BitsFrom ((emitListProg curJ tmpJ cntJ body).eval σ) c
      (encodeNat n ++ (List.range n).flatMap f) ∧
    ((emitListProg curJ tmpJ cntJ body).eval σ) (M + curJ) = pos n ∧
    ((emitListProg curJ tmpJ cntJ body).eval σ) 0 = M ∧
    Inv n ((emitListProg curJ tmpJ cntJ body).eval σ) := by
  intro pos hc1 hc2 hct hcc hcnt2 hM hcur hc hcnt hsepCnt hsep hbody hInv0
  let pref := fun m => encodeNat n ++ (List.range m).flatMap f
  let I := fun m τ => BitsFrom τ c (pref m) ∧ τ (M + curJ) = pos m ∧ τ 0 = M ∧ Inv m τ
  have hstart : c + n + 1 ≤ pos n := by dsimp [pos]; omega
  obtain ⟨h0, hcursor, hn, hb, _⟩ := emitList_header_state curJ tmpJ cntJ M c n σ
    hc1 hc2 hct hcc hcnt2 hM hcur hc hcnt hsepCnt (hstart.trans hsep)
  have hinit : I 0 ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ) :=
    ⟨by simpa [pref] using hb, by simpa [pos] using hcursor, h0, hInv0⟩
  have hpref (m : ℕ) : c + (pref m).length = pos m := by
    simp [pref, pos, encodeNat_length, Nat.add_assoc]
  have hstep (m : ℕ) (hm : m < n) (τ : Store) (hi : I m τ) : I (m + 1) (body.eval τ) := by
    obtain ⟨hbits, hcur, h0, hInv⟩ := hi
    obtain ⟨hnew, hcur', h0', hf, hInv'⟩ := hbody m hm τ hInv h0 hcur
    have hkeep : BitsFrom (body.eval τ) c (pref m) :=
      bitsFrom_of_eq_on (fun i hi => hf (c + i) (by omega) (by have := hpref m; omega)) hbits
    have happ := hkeep.append ((hpref m).symm ▸ hnew)
    exact ⟨by simpa [pref, List.range_succ, List.flatMap_append, List.append_assoc] using happ,
      hcur', h0', hInv'⟩
  rw [emitList_eval_eq _ _ _ _ _ _ hn]
  exact loopEval_indexed body n I _ hinit hstep n le_rfl

@[construction_api] lemma emitListProg_frame_two_sided_from_header (curJ tmpJ cntJ M c n : ℕ) (body : Program)
    (width : ℕ → ℕ) (Inv : ℕ → Store → Prop) (Ctl : ℕ → Prop) (σ : Store) :
    let pos := fun m => c + n + 1 + ((List.range m).map width).sum
    1 ≤ curJ → 1 ≤ tmpJ → curJ ≠ tmpJ → cntJ ≠ curJ → cntJ ≠ tmpJ →
    σ 0 = M → σ (M + curJ) = c → 1 ≤ c → σ (M + cntJ) = n →
    c + n + 1 ≤ M + cntJ → c + n + 1 ≤ M + curJ →
    Ctl (M + curJ) → Ctl (M + tmpJ) →
    (∀ m < n, ∀ τ, Inv m τ → τ 0 = M → τ (M + curJ) = pos m →
      (body.eval τ) (M + curJ) = pos (m + 1) ∧ (body.eval τ) 0 = M ∧
      (∀ r, ¬ Ctl r → (r < pos m ∨ pos (m + 1) ≤ r) → (body.eval τ) r = τ r) ∧
      Inv (m + 1) (body.eval τ)) →
    Inv 0 ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ) →
    ∀ r, ¬ Ctl r → (r < c ∨ pos n ≤ r) → ((emitListProg curJ tmpJ cntJ body).eval σ) r = σ r := by
  intro pos hc1 hc2 hct hcc hcnt2 hM hcur hc hcnt hsepCnt hsep hCtlCur hCtlTmp hbody hInv0
  let I := fun m τ => τ (M + curJ) = pos m ∧ τ 0 = M ∧ Inv m τ ∧
    ∀ r, ¬ Ctl r → (r < c ∨ pos n ≤ r) → τ r = σ r
  obtain ⟨h0, hcursor, hn, _, hframe⟩ := emitList_header_state curJ tmpJ cntJ M c n σ
    hc1 hc2 hct hcc hcnt2 hM hcur hc hcnt hsepCnt hsep
  have hstart (m : ℕ) : c + n + 1 ≤ pos m := by dsimp [pos]; omega
  have hmono : Monotone pos := by
    apply monotone_nat_of_le_succ
    intro m
    simp [pos, List.range_succ]
  have hle (m : ℕ) (hm : m ≤ n) : pos m ≤ pos n := hmono hm
  have hinit : I 0 ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ) := by
    refine ⟨by simpa [pos] using hcursor, h0, hInv0, ?_⟩
    intro r hr hr'
    exact hframe r (fun he => hr (he ▸ hCtlCur)) (fun he => hr (he ▸ hCtlTmp))
      (hr'.imp id ((hstart n).trans ·))
  have hstep (m : ℕ) (hm : m < n) (τ : Store) (hi : I m τ) : I (m + 1) (body.eval τ) := by
    obtain ⟨hcur, h0, hInv, hkeep⟩ := hi
    obtain ⟨hcur', h0', hf, hInv'⟩ := hbody m hm τ hInv h0 hcur
    refine ⟨hcur', h0', hInv', ?_⟩
    intro r hr hr'
    have hwindow : r < pos m ∨ pos (m + 1) ≤ r :=
      hr'.imp (fun h => by have := hstart m; omega) ((hle (m + 1) hm).trans ·)
    exact (hf r hr hwindow).trans (hkeep r hr hr')
  rw [emitList_eval_eq _ _ _ _ _ _ hn]
  exact (loopEval_indexed body n I _ hinit hstep n le_rfl).2.2.2

@[construction_api] lemma programBoundedIn_emitListProg_from_header (B curJ tmpJ cntJ M c n : ℕ) (body : Program)
    (Inv : ℕ → Store → Prop) (σ : Store)
    (hc1 : 1 ≤ curJ) (hc2 : 1 ≤ tmpJ) (hct : curJ ≠ tmpJ)
    (hcc : cntJ ≠ curJ) (hcnt2 : cntJ ≠ tmpJ)
    (hM : σ 0 = M) (hcur : σ (M + curJ) = c) (hc : 1 ≤ c) (hcnt : σ (M + cntJ) = n)
    (hsepCnt : c + n + 1 ≤ M + cntJ) (hsepCur : c + n + 1 ≤ M + curJ)
    (hB : M + max (max curJ tmpJ) cntJ ≤ B)
    (hbody : ∀ m, m < n → ∀ τ, Inv m τ → τ 0 = M →
      Inv (m + 1) (body.eval τ) ∧ (body.eval τ) 0 = M ∧ ProgramBoundedIn B τ body)
    (hInv0 : Inv 0 ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ)) :
    ProgramBoundedIn B σ (emitListProg curJ tmpJ cntJ body) := by
  obtain ⟨h0, _, hn, _, _⟩ := emitList_header_state curJ tmpJ cntJ M c n σ
    hc1 hc2 hct hcc hcnt2 hM hcur hc hcnt hsepCnt hsepCur
  have hcountBound (τ : Store) (hτ : τ 0 = M) : ExprBoundedIn B τ (ctlCell cntJ) :=
    exprBoundedIn_ctlCell B cntJ τ (by omega) (by omega)
  have hhead := emitNatProg_stage B M c n curJ tmpJ (ctlCell cntJ) hc1 hc2 hct hc
    (by omega) (by omega)
  have hheadBound := (hhead σ ⟨hM, hcur, by rw [ctlCell_eval, hM, hcnt], hcountBound σ hM⟩).2.2
  rw [emitListProg, programBoundedIn_seq_iff]
  refine ⟨hheadBound, ?_⟩
  rw [programBoundedIn_forN_iff]
  refine ⟨hcountBound _ h0, ?_⟩
  rw [hn]
  exact programBoundedIn_loopEval_of_indexed_inv M body Inv B n hbody n 0 (by omega) _ hInv0 h0

lemma list_flatMap_length (f : ℕ → Bits) (xs : List ℕ) :
    (xs.flatMap f).length = (xs.map fun i => (f i).length).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [ih]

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
  intro xs pos ctl headW hc1 hc2 hct hcc hcnt2 hc hsepCnt hsep hd hB hreads hbody σ
    ⟨hM, hcur, hcnt, hInv⟩
  let Inv' := fun m τ => τ (M + curJ) = pos m ∧ Inv m τ
  let Ctl := fun r => (r = M + curJ ∨ r = M + tmpJ) ∨ r ∈ ctl
  have hstart : c + n + 1 ≤ pos n := by dsimp [pos]; omega
  have hhead := emitNatProg_stage B M c n curJ tmpJ (ctlCell cntJ) hc1 hc2 hct hc
    (by omega) (by omega)
  obtain ⟨⟨_, hcursor, _⟩, hheadframe, _⟩ := hhead σ
    ⟨hM, hcur, by rw [ctlCell_eval, hM, hcnt], exprBoundedIn_ctlCell _ _ _ (by omega) (by omega)⟩
  have hInv0 : Inv 0 ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ) :=
    hreads σ _ hheadframe hInv
  have hInv0' : Inv' 0 ((emitNatProg curJ tmpJ (ctlCell cntJ)).eval σ) :=
    ⟨by simpa [pos, xs] using hcursor, hInv0⟩
  have hs (m : ℕ) : pos (m + 1) = pos m + (f m).length := emitList_pos_succ c n m f
  have hle (m : ℕ) (hm : m ≤ n) : pos m ≤ pos n := emitList_pos_le c n m f hm
  have hstep (m : ℕ) (hm : m < n) (τ : Store) (h0 : τ 0 = M)
      (hi : Inv' m τ) :
      Inv' (m + 1) (body.eval τ) ∧ (body.eval τ) 0 = M ∧ BitsFrom (body.eval τ) (pos m) (f m) ∧
        SameOff (· ∈ Set.Ico (pos m) (pos (m + 1)) ∪ ctl) τ (body.eval τ) ∧
        ProgramBoundedIn B τ body := by
    have hb : pos m + (f m).length ≤ pos n := by rw [← hs]; exact hle (m + 1) hm
    obtain ⟨⟨h0', hcur', hbits, hi'⟩, hf, hB'⟩ := hbody m hm hb τ ⟨h0, hi.1, hi.2⟩
    rw [← hs] at hf hcur'
    exact ⟨⟨hcur', hi'⟩, h0', hbits, hf, hB'⟩
  have evalSpecs := emitListProg_eval_state_from_header curJ tmpJ cntJ M c n body f Inv σ
    hc1 hc2 hct hcc hcnt2 hM hcur hc hcnt hsepCnt hsep ?_ hInv0
  · obtain ⟨hbits, hcur', h0', hi'⟩ := evalSpecs
    refine ⟨⟨h0', hcur', hbits, hi'⟩, ?_, ?_⟩
    · have hf := emitListProg_frame_two_sided_from_header curJ tmpJ cntJ M c n body
        (fun i => (f i).length) Inv Ctl σ hc1 hc2 hct hcc hcnt2 hM hcur hc hcnt hsepCnt
        (hstart.trans hsep) (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
      simp only [← list_flatMap_length] at hf
      have frame := hf (fun m hm τ hmInv h0 hc' => ?_) hInv0
      · intro r hr
        have hCtlNot : ¬ Ctl r := by
          intro hC
          exact hr (Or.inr (by simpa [Ctl] using hC))
        have hw : r < c ∨ pos n ≤ r := by
          by_contra! h
          exact hr (Or.inl ⟨h.1, h.2⟩)
        exact frame r hCtlNot hw
      · obtain ⟨⟨hCur', hInv'⟩, h0', _, hframe, _⟩ := hstep m hm τ h0 ⟨hc', hmInv⟩
        refine ⟨hCur', h0', ?_, hInv'⟩
        intro r hr hw
        change r < pos m ∨ pos (m + 1) ≤ r at hw
        apply hframe r
        rintro (⟨hlo, hhi⟩ | hctl)
        · omega
        · exact hr (Or.inr hctl)
    · exact programBoundedIn_emitListProg_from_header B curJ tmpJ cntJ M c n body Inv' σ
        hc1 hc2 hct hcc hcnt2 hM hcur hc hcnt hsepCnt (hstart.trans hsep) hB
        (fun m hm τ hi h0 => let h := hstep m hm τ h0 hi; ⟨h.1, h.2.1, h.2.2.2.2⟩) hInv0'
  · intro m hm τ hi h0 hc'
    obtain ⟨⟨hCur', hInv'⟩, h0', hbits, hframe, _⟩ := hstep m hm τ h0 ⟨hc', hi⟩
    refine ⟨hbits, hCur', h0', ?_, hInv'⟩
    intro r hcR hlt
    apply hframe r
    rintro (hw | hctl)
    · exact (Nat.not_le_of_lt hlt) hw.1
    · exact Set.disjoint_left.mp hd ⟨hcR, lt_of_lt_of_le hlt (hle m hm.le)⟩ hctl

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

@[construction_api] lemma programBoundedIn_finalizeProg_from_header
    (B M L T curJ topJ baseJ lenJ zeroCurJ k : ℕ) (σ : Store)
    (hLM : L + max baseJ lenJ ≤ M) (hLT : L + k + 1 ≤ T) (hTB : T ≤ B)
    (hMB : M + max curJ topJ ≤ B)
    (hc : 1 ≤ curJ) (ht : 1 ≤ topJ)
    (hb : 1 ≤ baseJ) (hbk : baseJ ≤ k) (hl : 1 ≤ lenJ) (hlk : lenJ ≤ k)
    (hz : 1 ≤ zeroCurJ) (hzk : zeroCurJ ≤ k)
    (hbl : baseJ ≠ lenJ) (hbz : baseJ ≠ zeroCurJ) (hlz : lenJ ≠ zeroCurJ)
    (h0 : σ 0 = M) (hcur : σ (M + curJ) = L + 1) (htop : σ (M + topJ) = T) :
    ProgramBoundedIn B σ (finalizeProg curJ topJ baseJ lenJ zeroCurJ k) := by
  let s := (finalizePivotProg curJ topJ baseJ lenJ k).eval σ
  let len := T - (L + k + 1)
  have hp : s = writeReg (writeReg (writeReg σ (L + baseJ) (L + k + 1))
      (L + lenJ) len) 0 L :=
    finalizePivotProg_eval_eq M L T curJ topJ baseJ lenJ k σ hc ht hb hl
      (by omega) (by omega) h0 hcur htop
  have hp0 : s 0 = L := by rw [hp, writeReg_same]
  have hpb : s (L + baseJ) = L + k + 1 := by
    rw [hp, writeReg_diff _ _ _ _ (by omega), writeReg_diff _ _ _ _ (by omega), writeReg_same]
  have hpl : s (L + lenJ) = len := by
    rw [hp, writeReg_diff _ _ _ _ (by omega), writeReg_same]
  refine ⟨?_, ?_⟩
  · exact programBoundedIn_finalizePivotProg B curJ topJ baseJ lenJ k M L (T - 1) σ
      hc ht hb hl (by omega) (by omega) h0 hcur (by convert htop using 1; omega)
      (by omega) (by omega) (by omega) (by omega)
  · exact programBoundedIn_finalizeCleanupProg B baseJ lenJ zeroCurJ k L (L + k + 1) len s
      hz hbz hlz hp0 hpb hpl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)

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
  · exact programBoundedIn_finalizeProg_from_header B M M' T curJ topJ baseJ lenJ zeroCurJ k σ
      hLM hLT hTB hBM hc ht hb hbk hl hlk hz hzk hbl hbz hlz h0 hcur htop

@[construction_api] lemma scanFree_finalizeProg (curJ topJ baseJ lenJ zeroCurJ k : ℕ) :
    ScanFree (finalizeProg curJ topJ baseJ lenJ zeroCurJ k) :=
  ⟨scanFree_finalizePivotProg curJ topJ baseJ lenJ k,
    scanFree_finalizeCleanupProg baseJ lenJ zeroCurJ k⟩

end NPComplete.RAMToTM

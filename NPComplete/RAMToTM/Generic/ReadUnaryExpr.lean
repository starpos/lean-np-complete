module

meta import NPComplete.Meta.ApiLayer
meta import NPComplete.Meta.StageDiscipline
public import NPComplete.RAMToTM.Generic.BitDecode
public import NPComplete.RAMToTM.Generic.Api.ResStages
public import NPComplete.RAMToTM.Generic.Api.SameOff

/-!
# Initialised unary read with an expression bound

A stage that reads a length-prefixed number often knows its scan bound only as an expression over
the store (for example a stored size plus a constant), not as a register.  `readUnaryProgAtExprL`
keeps the initialisation of `readUnaryProgAtL` and takes the bound as an `Expr`.  The bound is
evaluated after the counter and the done flag are cleared, so the hypotheses on it are stated for
every store that agrees with the entry store off those two registers; a caller never has to name
the cleared store.
-/

@[expose] public section

namespace NPComplete.RAMToTM

open NPComplete.BoundedWhile (Program Store Expr writeReg eval_seq eval_assign RegLayout
  writeReg_same writeReg_diff)
open NPComplete.BitEncoding (Bits encodeNat encodeNat_length)

/-- Clear `k` and `d`, then scan unary data at the cursor `c` with the bound `boundE`. -/
@[stage_raw_ctor] def readUnaryProgAtE (c k d : ℕ) (boundE : Expr) : Program :=
  .seq (.assign k (.const 0)) (.seq (.assign d (.const 0)) (decodeUnaryProgAt c k d boundE))

lemma readUnaryProgAtE_init_eq (σ : Store) (k d r : ℕ) (hk : r ≠ k) (hd : r ≠ d) :
    writeReg (writeReg σ k 0) d 0 r = σ r := by
  rw [writeReg_diff _ _ _ _ hd, writeReg_diff _ _ _ _ hk]

lemma readUnaryProgAtE_sameOff (σ : Store) (k d : ℕ) :
    SameOff (fun r => r = k ∨ r = d) σ (writeReg (writeReg σ k 0) d 0) :=
  fun r hr => readUnaryProgAtE_init_eq σ k d r (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h))

lemma scanFree_readUnaryProgAtE (c k d : ℕ) (boundE : Expr) :
    ScanFree (readUnaryProgAtE c k d boundE) := by
  simp [readUnaryProgAtE, ScanFree, scanFree_decodeUnaryProgAt]

lemma readUnaryProgAtE_avoids {c k d : ℕ} {boundE : Expr} {P : ℕ → Prop}
    (hc : ¬ P c) (hk : ¬ P k) (hd : ¬ P d) : (readUnaryProgAtE c k d boundE).Avoids P := by
  simp [readUnaryProgAtE, Program.Avoids, decodeUnaryProgAt, decodeUnaryStep, hc, hk, hd]

lemma readUnaryProgAtE_frame (c k d r : ℕ) (boundE : Expr) (σ : Store)
    (hc : r ≠ c) (hk : r ≠ k) (hd : r ≠ d) : (readUnaryProgAtE c k d boundE).eval σ r = σ r :=
  (readUnaryProgAtE_avoids (P := fun x => x = r) (boundE := boundE)
    (fun h => hc h.symm) (fun h => hk h.symm) (fun h => hd h.symm)).eval_frame σ rfl

lemma readUnaryProgAtE_correct {c k d b n : ℕ} {rest : Bits} {σ : Store} {boundE : Expr}
    (hcb : c < b) (hkb : k < b) (hdb : d < b) (hck : c ≠ k) (hcd : c ≠ d) (hkd : k ≠ d)
    (hbE : ∀ τ, SameOff (fun r => r = k ∨ r = d) σ τ → n + 1 ≤ boundE.eval τ)
    (hc : σ c = b) (hbits : BitsFrom σ b (encodeNat n ++ rest)) :
    (readUnaryProgAtE c k d boundE).eval σ c = b + n + 1 ∧
    (readUnaryProgAtE c k d boundE).eval σ k = n ∧
    (readUnaryProgAtE c k d boundE).eval σ d = 1 ∧
    ∀ r, r ≠ c → r ≠ k → r ≠ d → (readUnaryProgAtE c k d boundE).eval σ r = σ r := by
  have hrun := decodeUnaryProgAt_correct_append c k d hck hcd hkd n _ b 0
    (writeReg (writeReg σ k 0) d 0) boundE rest rfl (hbE _ (readUnaryProgAtE_sameOff σ k d))
    hcb hkb hdb (by rw [readUnaryProgAtE_init_eq _ _ _ _ hck hcd, hc])
    (by simp [writeReg_diff _ _ _ _ hkd]) (by simp)
    (bitsFrom_of_eq_on (fun i _ => readUnaryProgAtE_init_eq _ _ _ _ (by omega) (by omega)) hbits)
  simp only [readUnaryProgAtE, eval_seq, eval_assign, Expr.eval]
  refine ⟨hrun.1, by simpa using hrun.2.1, hrun.2.2.1, fun r h1 h2 h3 => ?_⟩
  rw [hrun.2.2.2 r h1 h2 h3, readUnaryProgAtE_init_eq _ _ _ _ h2 h3]

lemma readUnaryProgAtE_frame_rest {c k d b n : ℕ} {rest : Bits} {σ : Store} {boundE : Expr}
    (hcb : c < b) (hkb : k < b) (hdb : d < b) (hbits : BitsFrom σ b (encodeNat n ++ rest)) :
    (∀ r, b ≤ r → (readUnaryProgAtE c k d boundE).eval σ r = σ r) ∧
      BitsFrom ((readUnaryProgAtE c k d boundE).eval σ) (b + n + 1) rest := by
  have hf : ∀ r, b ≤ r → (readUnaryProgAtE c k d boundE).eval σ r = σ r :=
    fun r hr => readUnaryProgAtE_frame c k d r boundE σ (by omega) (by omega) (by omega)
  refine ⟨hf, bitsFrom_of_eq_on (fun i _ => hf _ (by omega)) ?_⟩
  simpa [encodeNat_length, Nat.add_assoc] using (bitsFrom_append σ b (encodeNat n) rest hbits).2

lemma readUnaryProgAtE_bounded_budget {c k d B : ℕ} {σ : Store} {boundE : Expr}
    (hck : c ≠ k) (hcd : c ≠ d) (hkd : k ≠ d) (hidx : c ≤ B ∧ k ≤ B ∧ d ≤ B)
    (hbE : ∀ τ, SameOff (fun r => r = k ∨ r = d) σ τ →
      ExprBoundedIn B τ boundE ∧ σ c + boundE.eval τ ≤ B) :
    ProgramBoundedIn B σ (readUnaryProgAtE c k d boundE) := by
  have h := hbE _ (readUnaryProgAtE_sameOff σ k d)
  have hp := programBoundedIn_decodeUnaryProgAt_of_exprBudget B c k d boundE
    (writeReg (writeReg σ k 0) d 0) hck hcd hkd hidx h.1
    (by rw [readUnaryProgAtE_init_eq _ _ _ _ hck hcd]; exact h.2)
    (by rw [writeReg_diff _ _ _ _ hkd, writeReg_same]; omega)
  exact ⟨⟨hidx.2.1, by simp [ExprBoundedIn]⟩, ⟨hidx.2.2, by simp [ExprBoundedIn]⟩,
    by simpa [eval_assign, Expr.eval] using hp⟩

/-! ### Layout wrapper

`readUnaryProgAtExprL` is `readUnaryProgAtL` with an `Expr` bound in place of the bound register;
the registers are roles of a layout and the contract lemmas restate the raw ones on those roles. -/

/-- The layout-role version of an initialised unary read whose scan bound is the expression
`boundE`, evaluated once the counter `k` and the done flag `d` are cleared. -/
@[construction_api, stage_boundary] def readUnaryProgAtExprL {Role : Type} (R : RegLayout Role)
    (c k d : Role) (boundE : Expr) : Program :=
  readUnaryProgAtE (R.reg c) (R.reg k) (R.reg d) boundE

variable {Role : Type} {R : RegLayout Role}

@[construction_api, stage_contract] lemma scanFree_readUnaryProgAtExprL (c k d : Role)
    (boundE : Expr) : ScanFree (readUnaryProgAtExprL R c k d boundE) :=
  scanFree_readUnaryProgAtE (R.reg c) (R.reg k) (R.reg d) boundE

@[construction_api, stage_contract] lemma readUnaryProgAtExprL_avoids {c k d : Role}
    {boundE : Expr} {P : ℕ → Prop} (hc : ¬ P (R.reg c)) (hk : ¬ P (R.reg k))
    (hd : ¬ P (R.reg d)) : (readUnaryProgAtExprL R c k d boundE).Avoids P :=
  readUnaryProgAtE_avoids hc hk hd

@[construction_api, stage_contract] lemma readUnaryProgAtExprL_frame (c k d : Role)
    (boundE : Expr) (r : ℕ) (σ : Store) (hc : r ≠ R.reg c) (hk : r ≠ R.reg k)
    (hd : r ≠ R.reg d) : (readUnaryProgAtExprL R c k d boundE).eval σ r = σ r :=
  readUnaryProgAtE_frame (R.reg c) (R.reg k) (R.reg d) r boundE σ hc hk hd

/-- The scan bound is only required to cover the length of the number, for every store that
agrees with the entry store off the two registers the read initialises. -/
@[construction_api, stage_contract] lemma readUnaryProgAtExprL_correct {c k d : Role}
    {boundE : Expr} {b n : ℕ} {rest : Bits} {σ : Store}
    (hcb : R.reg c < b) (hkb : R.reg k < b) (hdb : R.reg d < b)
    (hck : c ≠ k) (hcd : c ≠ d) (hkd : k ≠ d)
    (hbE : ∀ τ, SameOff (fun r => r = R.reg k ∨ r = R.reg d) σ τ → n + 1 ≤ boundE.eval τ)
    (hc : σ (R.reg c) = b) (hbits : BitsFrom σ b (encodeNat n ++ rest)) :
    (readUnaryProgAtExprL R c k d boundE).eval σ (R.reg c) = b + n + 1 ∧
    (readUnaryProgAtExprL R c k d boundE).eval σ (R.reg k) = n ∧
    (readUnaryProgAtExprL R c k d boundE).eval σ (R.reg d) = 1 ∧
    ∀ r, r ≠ R.reg c → r ≠ R.reg k → r ≠ R.reg d →
      (readUnaryProgAtExprL R c k d boundE).eval σ r = σ r :=
  readUnaryProgAtE_correct hcb hkb hdb (R.reg_ne hck) (R.reg_ne hcd) (R.reg_ne hkd) hbE hc hbits

@[construction_api, stage_contract] lemma readUnaryProgAtExprL_frame_rest {c k d : Role}
    {boundE : Expr} {b n : ℕ} {rest : Bits} {σ : Store}
    (hcb : R.reg c < b) (hkb : R.reg k < b) (hdb : R.reg d < b)
    (hbits : BitsFrom σ b (encodeNat n ++ rest)) :
    (∀ r, b ≤ r → (readUnaryProgAtExprL R c k d boundE).eval σ r = σ r) ∧
      BitsFrom ((readUnaryProgAtExprL R c k d boundE).eval σ) (b + n + 1) rest :=
  readUnaryProgAtE_frame_rest hcb hkb hdb hbits

/-- Budget form: the bound expression is within `B` and the cursor plus the scan bound fits in
`B`, for every store that agrees with the entry store off the two initialised registers. -/
@[construction_api, stage_contract] lemma readUnaryProgAtExprL_bounded_budget {c k d : Role}
    {boundE : Expr} {B : ℕ} {σ : Store}
    (hck : c ≠ k) (hcd : c ≠ d) (hkd : k ≠ d)
    (hidx : R.reg c ≤ B ∧ R.reg k ≤ B ∧ R.reg d ≤ B)
    (hbE : ∀ τ, SameOff (fun r => r = R.reg k ∨ r = R.reg d) σ τ →
      ExprBoundedIn B τ boundE ∧ σ (R.reg c) + boundE.eval τ ≤ B) :
    ProgramBoundedIn B σ (readUnaryProgAtExprL R c k d boundE) :=
  readUnaryProgAtE_bounded_budget (R.reg_ne hck) (R.reg_ne hcd) (R.reg_ne hkd) hidx hbE

end NPComplete.RAMToTM

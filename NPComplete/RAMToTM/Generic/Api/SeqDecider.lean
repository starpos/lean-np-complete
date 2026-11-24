module

meta import NPComplete.Meta.ApiLayer
public import NPComplete.RAMToTM.Generic.Api.OperandBoundOfBounded
public import NPComplete.RAMToTM.Generic.Api.CompiledOperandBoundTransfer

/-!
# Sequencing bounded-WHILE deciders

A program that produces a canonical target input can be composed with an existing decider
without re-proving the decider's operand bounds or converting either stage to a TM first.
-/

@[expose] public section

namespace NPComplete.RAMToTM

open NPComplete.BoundedWhile NPComplete.BitEncoding NPComplete.BitCostRAM

lemma seqDecider_input_le (bits : Bits) (B : ℕ) (hB : 1 ≤ B) (hlen : bits.length ≤ B) :
    StoreValuesLe B (bitInputStore bits) := by
  intro i
  cases i with
  | zero => simpa only [bitInputStore_zero] using hlen
  | succ i =>
    by_cases hi : i < bits.length
    · rw [bitInputStore_succ_of_lt bits i hi]
      split <;> omega
    · rw [bitInputStore_eq_zero_of_ge_inputEnd bits (i + 1) (by omega)]
      exact Nat.zero_le _

lemma seqDecider_power_mono (n a b C : ℕ) (ha : a ≤ C) (hb : b ≤ C) :
    a * (n + 1) ^ b ≤ C * (n + 1) ^ C :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_right (by omega) hb)

lemma seqDecider_power_comp (n m c a : ℕ) (hm : m ≤ c * (n + 1) ^ c) :
    a * (m + 1) ^ a ≤ (a * (c + 1) ^ a) * (n + 1) ^ (c * a) := by
  have hb : 1 ≤ (n + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  have h : m + 1 ≤ (c + 1) * (n + 1) ^ c := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hm hb
  calc
    a * (m + 1) ^ a ≤ a * ((c + 1) * (n + 1) ^ c) ^ a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [mul_pow, Nat.pow_mul, Nat.mul_assoc]

def seqDecider_cost_certificate (c a : ℕ) :
    {C : ℕ // ∀ {n m u v : ℕ}, m ≤ c * (n + 1) ^ c →
      u ≤ c * (n + 1) ^ c → v ≤ a * (m + 1) ^ a → u + v ≤ C * (n + 1) ^ C} := by
  let A := a * (c + 1) ^ a
  let C := max (c + A) (c * a)
  have hc : c ≤ C := (Nat.le_add_right _ _).trans (le_max_left _ _)
  refine ⟨C, fun {n m u v} hm hu hv => ?_⟩
  have hbase : 0 < n + 1 := by omega
  have h1 := hu.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hbase hc))
  have h2 := (hv.trans (seqDecider_power_comp n m c a hm)).trans
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hbase (le_max_right (c + A) _)))
  calc
    u + v ≤ c * (n + 1) ^ C + A * (n + 1) ^ C := Nat.add_le_add h1 h2
    _ = (c + A) * (n + 1) ^ C := (Nat.add_mul ..).symm
    _ ≤ C * (n + 1) ^ C := Nat.mul_le_mul_right _ (le_max_left _ _)

def seqDecider_width_certificate (c k a : ℕ) :
    {K : ℕ // ∀ {n m u v : ℕ}, m ≤ c * (n + 1) ^ c →
      u ≤ k * (n + 1) ^ k → v ≤ a * (m + 1) ^ a → max u v ≤ K * (n + 1) ^ K} := by
  let K := max k (max (a * (c + 1) ^ a) (c * a))
  refine ⟨K, fun {n m u v} hm hu hv => max_le ?_ ?_⟩
  · exact hu.trans (seqDecider_power_mono n k k K (le_max_left _ _) (le_max_left _ _))
  · exact (hv.trans (seqDecider_power_comp n m c a hm)).trans
      (seqDecider_power_mono n _ _ K
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))

lemma seqDecider_operand_bound (p q : Program) (a b : Bits) (B W : ℕ)
    (hB : 1 ≤ B) (hσ : StoreValuesLe B (bitInputStore a))
    (hp : ProgramBoundedIn B (bitInputStore a) p) (hsf : ScanFree p)
    (hentry : p.eval (bitInputStore a) = bitInputStore b)
    (hq : CompiledOperandBound q b W) :
    CompiledOperandBound (p.seq q) a (max (bitLen B) W) := by
  let r := compiledInputRAM (p.seq q) a
  have hprogram : r.program = compile p 0 0 ++ compile q (codeLenP p) 0 := by
    simp [r, compiledInputRAM, compile]
  have hseg : SegmentAt r.program 0 (compile p 0 0 ++ compile q (codeLenP p) 0) := by
    rw [hprogram]
    exact segmentAt_self _
  have hin : RegsMemLe B r := by
    refine ⟨?_, hσ⟩
    intro i
    simp [r, compiledInputRAM, emptyBank]
  obtain ⟨j, hpc, hmem, _, hprog, htrace⟩ :=
    compile_exec_bounded p 0 B hB r hseg.append_left hin hp hsf
  have hpc' : (run j r).pc = codeLenP p := by simpa [r, compiledInputRAM] using hpc
  have hseg' : SegmentAt (run j r).program (run j r).pc
      (compile q (run j r).pc 0) := by
    rw [hprog, hpc']
    simpa only [compile_length, zero_add] using hseg.append_right
  have hend : (run j r).program.length ≤ (run j r).pc + codeLenP q := by
    rw [hprog, hpc', hprogram, List.length_append, compile_length, compile_length]
  have hmem' : (run j r).mem = bitInputStore b := hmem.trans hentry
  have htail := compiledOperandBound_transfer q b W hq (run j r) hmem' hseg' hend
  intro _ _ t _
  change DynamicOperandsLe (max (bitLen B) W) (run t r)
  rcases Nat.lt_or_ge t j with ht | ht
  · exact (htrace t (Nat.le_of_lt ht)).dynamic_operands_le (le_max_left _ _)
  · rw [show t = j + (t - j) by omega, run_add]
    exact (htail (t - j)).mono (le_max_right _ _)

/-- Sequence a scan-free producer of a canonical input with a decider for the target promise. -/
@[construction_api] def seqDecider {α β : Type} (enc₁ : α → Bits) (enc₂ : β → Bits)
    (D₁ L₁ : α → Prop) (D₂ L₂ : β → Prop) (f : α → β)
    (p : Program) (d : BoundedWhileDecider enc₂ D₂ L₂) (c k : ℕ)
    (hsf : ScanFree p)
    (hfirst : ∀ x, D₁ x → ∃ B, 1 ≤ B ∧ (enc₁ x).length ≤ B ∧
      ProgramBoundedIn B (bitInputStore (enc₁ x)) p ∧
      BitCostRAM.bitLen B ≤ k * ((enc₁ x).length + 1) ^ k)
    (hcost : ∀ x, D₁ x → p.cost (bitInputStore (enc₁ x)) ≤ c * ((enc₁ x).length + 1) ^ c)
    (hentry : ∀ x, D₁ x → p.eval (bitInputStore (enc₁ x)) = bitInputStore (enc₂ (f x)))
    (hdom : ∀ x, D₁ x → D₂ (f x))
    (hlen : ∀ x, D₁ x → (enc₂ (f x)).length ≤ c * ((enc₁ x).length + 1) ^ c)
    (hc : ∀ x, D₁ x → (L₂ (f x) ↔ L₁ x)) :
    BoundedWhileDecider enc₁ D₁ L₁ := by
  let C := seqDecider_cost_certificate c d.c
  let K := seqDecider_width_certificate c k d.bit_c
  refine ⟨p.seq d.p, d.outReg, C.val, ?_, ?_, K.val, ?_⟩
  · intro x hx
    rw [eval_seq, hentry x hx]
    exact (d.correct (f x) (hdom x hx)).trans (hc x hx)
  · intro x hx
    rw [cost_seq, hentry x hx]
    exact C.property (hlen x hx) (hcost x hx) (d.cost_le (f x) (hdom x hx))
  · intro x hx
    obtain ⟨B, hB, hlenB, hp, hW₁⟩ := hfirst x hx
    obtain ⟨W, hW₂, hq⟩ := d.compiled_operands_le (f x) (hdom x hx)
    refine ⟨max (bitLen B) W, K.property (hlen x hx) hW₁ hW₂, ?_⟩
    exact seqDecider_operand_bound p d.p (enc₁ x) (enc₂ (f x)) B W hB
      (seqDecider_input_le _ _ hB hlenB) hp hsf (hentry x hx) hq

end NPComplete.RAMToTM

module

public import NPComplete

/-! Exercise the composition entry point without any compiler-level imports. -/

@[expose] public section

namespace NPComplete.Test

open NPComplete.RAMToTM NPComplete.BoundedWhile
open NPComplete.BitEncoding (Bits)
open NPComplete.BitCostRAM (bitLen bitLen_le_succ)

def seqExampleDecider : BoundedWhileDecider (fun x : Bits => x) (fun _ => True)
    (fun bits => bitInputStore bits 1 = 1) where
  p := Program.skip
  outReg := 1
  c := 1
  correct := fun _ _ => by simp
  cost_le := fun _ _ => by simp
  bit_c := 2
  compiled_operands_le := fun bits _ => by
    refine ⟨bitLen (bits.length + 1), ?_, compiledOperandBound_of_programBoundedIn Program.skip bits
      (bits.length + 1) (by omega) ?_ trivial trivial⟩
    · have h := bitLen_le_succ (bits.length + 1)
      nlinarith [Nat.zero_le bits.length]
    · intro i
      cases i with
      | zero => simp [bitInputStore]
      | succ i => simp only [bitInputStore]; split <;> omega

def seqExample : BoundedWhileDecider (fun x : Bits => x) (fun _ => True)
    (fun bits => bitInputStore bits 1 = 1) :=
  seqDecider (fun x => x) (fun x => x) (fun _ => True) _ (fun _ => True) _ (fun x => x)
    Program.skip seqExampleDecider 1 2 trivial
    (fun bits _ => by
      refine ⟨bits.length + 1, by omega, by omega, trivial, ?_⟩
      have h := bitLen_le_succ (bits.length + 1)
      nlinarith [Nat.zero_le bits.length])
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => trivial)
    (fun _ _ => by simp) (fun _ _ => Iff.rfl)

example : seqExample.p = Program.skip.seq seqExampleDecider.p := rfl
example : seqExample.outReg = 1 := rfl

example : (seqExample.p.eval (bitInputStore [true])) seqExample.outReg = 1 := by
  simp [seqExample, seqDecider, seqExampleDecider, bitInputStore]

example : (seqExample.p.eval (bitInputStore [])) seqExample.outReg ≠ 1 := by
  simp [seqExample, seqDecider, seqExampleDecider, bitInputStore]

end NPComplete.Test

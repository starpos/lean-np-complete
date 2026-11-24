module

public import NPComplete.RAMToTM.Generic.Api.CompileExecTwoRun
public import NPComplete.RAMToTM.Generic.Api.BoundedWhileDecider

/-!
# Transferring a standalone `CompiledOperandBound` into an embedded run

`compile_exec_tworun` (`CompileExecTwoRun.lean`) is a "two-run register-correspondence" companion
to `compile_exec` (`BoundedWhileRefinement.lean`) transporting a `DynamicOperandsLe` fact between
two runs of the same compiled code that agree on `.mem` but may disagree arbitrarily on
`.regs`/`.pc`. The lemmas below use it to carry a *standalone* `CompiledOperandBound` —
established on the clean-register run `compiledInputRAM p bits`, e.g. from a decider witness's
own field — to an *embedded* run of the same compiled code `p` that starts from a possibly-dirty
register state, as long as both runs share `.mem` and `p`'s own segment sits right where the
embedded run currently is.

Every `.seq`-composed program glues several phases' compiled code end to end, and each phase needs
its own operand bound carried across in this way. The *last* phase in a chain is special: once it
finishes, the run has nowhere left to go, so it halts and the bound holds trivially forever after
(`compiledOperandBound_transfer`). Every *earlier* phase is not: once it finishes, the run keeps
executing into the next phase's code, so no halting argument is available there, and the caller
only ever needs the bound up to that phase's own local completion step, handing the remainder off
to the next phase's own transfer (`compiledOperandBound_transfer_prefix`). The prefix version makes
no assumption about what does or does not follow `p`, so `compiledOperandBound_transfer` is a
direct corollary of it: run the prefix version to `p`'s local completion step `k`, then use `hend`
(`p`'s segment sits at the very end of the program) to show step `k` is already halted, extending
the bound past `k` for free.
-/

@[expose] public section

namespace NPComplete.RAMToTM


open NPComplete.BoundedWhile (Program eval_seq cost_seq)
open NPComplete.BitEncoding (Bits)
open NPComplete.BitCostRAM

/-- Transfers a *standalone* `CompiledOperandBound`, established on the clean-register run
    `compiledInputRAM p bits`, to an *embedded* run of the same compiled code `p` that starts from
    a possibly-dirty register state — as long as it shares `.mem` with the standalone input and
    `p`'s segment sits right where the embedded run currently is (`hseg1`). The bound only reaches
    `p`'s own local completion step `k`: `p` may be an earlier phase in a `.seq` chain, so the run
    keeps going past `k` into whatever follows, and this lemma makes no claim there. Combines
    `compile_exec_tworun`'s per-step `DynOpAgree` trace (valid up to its own completion witness
    `k1`) with `compile_exec`'s cost-bounded completion witness `K` on the standalone side: below
    `K`, `hbound` applies directly; between `K` and `k1`, the standalone run has already halted
    (`run_halted`), where `DynamicOperandsLe` is trivially `True`. -/
lemma compiledOperandBound_transfer_prefix (p : Program) (bits : Bits) (W : ℕ)
    (hbound : CompiledOperandBound p bits W)
    (r1 : RAM) (hmem : r1.mem = bitInputStore bits)
    (hseg1 : SegmentAt r1.program r1.pc (compile p r1.pc 0)) :
    ∃ k, (run k r1).pc = r1.pc + codeLenP p ∧
      (run k r1).mem = Program.eval p (bitInputStore bits) ∧
      (run k r1).program = r1.program ∧
      ∀ m, m < k → DynamicOperandsLe W (run m r1) := by
  set r2 : RAM := compiledInputRAM p bits with hr2def
  have hr2pc : r2.pc = 0 := rfl
  have hr2prog : r2.program = compile p 0 0 := rfl
  have hr2mem : r2.mem = bitInputStore bits := rfl
  have hmem2 : r1.mem = r2.mem := by rw [hmem, hr2mem]
  have hseg2 : SegmentAt r2.program r2.pc (compile p r2.pc 0) := by
    rw [hr2pc]; exact segmentAt_self _
  obtain ⟨k1, hpc1a, hpc1b, hmem1a, hmem1b, hfr1a, hfr1b, hprog1a, hprog1b, hdyn⟩ :=
    compile_exec_tworun p 0 r1 r2 hmem2 hseg1 hseg2
  obtain ⟨K, hKpc, hKmem, hKfr, hKprog, hKcost⟩ := compile_exec p 0 r2 hseg2
  have hK8 : K ≤ 8 * p.cost (bitInputStore bits) := by
    have h1 : K + 3 ≤ 8 * p.cost r2.mem := hKcost
    rw [hr2mem] at h1; omega
  have hKhalt : (run K r2).current = Instruction.halt := by
    have hklen : (run K r2).program.length ≤ (run K r2).pc := by
      rw [hKprog, hKpc, hr2prog, hr2pc]; simp [compile_length]
    rw [current_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hklen]
    simp
  refine ⟨k1, hpc1a, ?_, hprog1a, fun m hm => ?_⟩
  · rw [hmem1a, hmem]
  · rcases Nat.lt_or_ge m K with hm1 | hm1
    · have hd := hdyn m hm
      exact (hd.dynamicOperandsLe_iff W).mpr (hbound K hK8 m hm1)
    · have hrun2 : run m r2 = run K r2 := by
        obtain ⟨d, hd⟩ : ∃ d, m = K + d := ⟨m - K, by omega⟩
        rw [hd, run_add, run_halted _ hKhalt]
      have hd := hdyn m hm
      have hdle : DynamicOperandsLe W (run m r2) := by
        rw [hrun2]; unfold DynamicOperandsLe; rw [hKhalt]; trivial
      exact (hd.dynamicOperandsLe_iff W).mpr hdle

/-- The *tail* case of `compiledOperandBound_transfer_prefix`: when `p`'s segment sits at the very
    end of the embedded run's program (`hend`), the run halts once `p` finishes, so the bound
    extends from `compiledOperandBound_transfer_prefix`'s "up to `p`'s local completion step" reach
    to *every* step, unconditionally — past that step the run is a `step`-fixed point
    (`run_halted`), where `DynamicOperandsLe` holds trivially. -/
lemma compiledOperandBound_transfer (p : Program) (bits : Bits) (W : ℕ)
    (hbound : CompiledOperandBound p bits W)
    (r1 : RAM) (hmem : r1.mem = bitInputStore bits)
    (hseg1 : SegmentAt r1.program r1.pc (compile p r1.pc 0))
    (hend : r1.program.length ≤ r1.pc + codeLenP p) :
    ∀ m, DynamicOperandsLe W (run m r1) := by
  obtain ⟨k, hpck, _hmemk, hprogk, hdynlt⟩ :=
    compiledOperandBound_transfer_prefix p bits W hbound r1 hmem hseg1
  have hkhalt : (run k r1).current = Instruction.halt := by
    have hklen : (run k r1).program.length ≤ (run k r1).pc := by
      rw [hprogk, hpck]; exact hend
    rw [current_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hklen]
    simp
  intro m
  rcases Nat.lt_or_ge m k with hm | hm
  · exact hdynlt m hm
  · have hrun : run m r1 = run k r1 := by
      obtain ⟨d, hd⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
      rw [hd, run_add, run_halted _ hkhalt]
    rw [hrun]; unfold DynamicOperandsLe; rw [hkhalt]; trivial

end NPComplete.RAMToTM

module

public import NPComplete.RAMToTM.Generic.Api.CompileExecBounded

/-!
# Cross-run companions for compiled programs

`compileExpr_exec_bounded` (`CompileExecBounded.lean`) shows a compiled block keeps a *uniform*
value bound `RegsMemLe B` when its start already has one. That companion cannot help transport
a bound established for one *specific* standalone run (clean registers) to a *different* run of
the same compiled code embedded later in a `.seq` chain, starting from whatever (bounded, but
otherwise unrelated) register state the
preceding phase happened to leave behind. What is needed instead is a *cross-run* companion: given
two runs that agree on `.mem` but may disagree arbitrarily on `.regs`, do they reach the same
step count and the same per-step `DynamicOperandsLe` verdict?

This module answers that question at the leaf (`compileExpr`) level, mirroring
`compileExpr_exec`'s own induction but carrying two parallel `RAM` states instead of one.
`compileExpr` never writes `.mem` and always overwrites every scratch register it uses before
reading it (`BoundedWhileRefinement.lean`'s module docstring: every DSL cell lives in `.mem`,
`.regs` is purely a temporary compiler scratch) — so its trace of touched register *values*, at
every step, is a pure function of `.mem` alone. `DynOpAgree` packages that per-step invariant
directly (the two-run analogue of `DynamicOperandsLe`: same current instruction, same `.mem`, and
equal values on whichever registers that instruction reads), and `compileExpr_exec_tworun`
establishes it across all eight `Expr` constructors by reusing `exec_bin_tworun` — the two-run
analogue of `compile_exec`'s own `exec_bin` combinator — for the five binary operators.
-/

@[expose] public section

namespace NPComplete.RAMToTM


open NPComplete.BitCostRAM
open NPComplete.BoundedWhile

/-- The RAM and bounded-WHILE packages expose the same bank through distinct type names. -/
abbrev bankAsStore (b : Bank) : Store := fun r => b r

/-- Two `RAM` states agree, at their current step, on whatever operand(s) the current instruction
    actually reads — the two-run analogue of `DynamicOperandsLe`. Unlike the file's first draft,
    this does *not* require `r1.current = r2.current` on the nose: jump/branch instructions
    (`Instruction.jump`, `.branchIfLt`, `.branchIfNZ`) embed an absolute `pc`-relative target as a
    compile-time literal, so the exact same compiled code placed at two different `pc`s produces
    two syntactically different instructions at a branch/jump site even though every register they
    read still agrees. `DynOpAgree` instead asks for the same *instruction shape* (constructor plus
    every non-target argument) with matching operand values, leaving jump/branch targets
    unconstrained — this is exactly what `DynamicOperandsLe` itself needs, since its own match on
    `.current` never inspects a target argument (`| .jump _ => True`, `| .branchIfNZ rs _ => ...`
    with the target elided). -/
def DynOpAgree (r1 r2 : RAM) : Prop :=
  r1.mem = r2.mem ∧
  match r1.current with
  | Instruction.loadImm rd n => r2.current = Instruction.loadImm rd n
  | Instruction.move rd rs => r2.current = Instruction.move rd rs ∧ r1.regs rs = r2.regs rs
  | Instruction.load rd ra => r2.current = Instruction.load rd ra ∧ r1.regs ra = r2.regs ra
  | Instruction.store rs ra =>
      r2.current = Instruction.store rs ra ∧ r1.regs ra = r2.regs ra ∧ r1.regs rs = r2.regs rs
  | Instruction.add rd rs rt =>
      r2.current = Instruction.add rd rs rt ∧ r1.regs rs = r2.regs rs ∧ r1.regs rt = r2.regs rt
  | Instruction.sub rd rs rt =>
      r2.current = Instruction.sub rd rs rt ∧ r1.regs rs = r2.regs rs ∧ r1.regs rt = r2.regs rt
  | Instruction.mul rd rs rt =>
      r2.current = Instruction.mul rd rs rt ∧ r1.regs rs = r2.regs rs ∧ r1.regs rt = r2.regs rt
  | Instruction.setIfLt rd rs rt =>
      r2.current = Instruction.setIfLt rd rs rt ∧ r1.regs rs = r2.regs rs ∧ r1.regs rt = r2.regs rt
  | Instruction.setIfEq rd rs rt =>
      r2.current = Instruction.setIfEq rd rs rt ∧ r1.regs rs = r2.regs rs ∧ r1.regs rt = r2.regs rt
  | Instruction.branchIfLt rs rt _ =>
      (∃ t2, r2.current = Instruction.branchIfLt rs rt t2) ∧
        r1.regs rs = r2.regs rs ∧ r1.regs rt = r2.regs rt
  | Instruction.branchIfNZ rs _ =>
      (∃ t2, r2.current = Instruction.branchIfNZ rs t2) ∧ r1.regs rs = r2.regs rs
  | Instruction.jump _ => ∃ t2, r2.current = Instruction.jump t2
  | Instruction.halt => r2.current = Instruction.halt

/-- Shape-and-operand agreement is strictly stronger than any `DynamicOperandsLe W` verdict: it
    transfers that verdict between the two runs for every threshold `W` at once, precisely because
    `DynamicOperandsLe` itself never inspects a jump/branch target. -/
lemma DynOpAgree.dynamicOperandsLe_iff {r1 r2 : RAM} (h : DynOpAgree r1 r2) (W : ℕ) :
    DynamicOperandsLe W r1 ↔ DynamicOperandsLe W r2 := by
  obtain ⟨hmem, hop⟩ := h
  cases hc1 : r1.current with
  | loadImm rd n =>
      simp only [hc1] at hop
      simp [DynamicOperandsLe, hc1, hop]
  | move rd rs =>
      simp only [hc1] at hop
      obtain ⟨hcur2, hval⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hval]
  | load rd ra =>
      simp only [hc1] at hop
      obtain ⟨hcur2, hval⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hval, hmem]
  | store rs ra =>
      simp only [hc1] at hop
      obtain ⟨hcur2, hv1, hv2⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hv1, hv2]
  | add rd rs rt =>
      simp only [hc1] at hop
      obtain ⟨hcur2, hv1, hv2⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hv1, hv2]
  | sub rd rs rt =>
      simp only [hc1] at hop
      obtain ⟨hcur2, hv1, hv2⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hv1, hv2]
  | mul rd rs rt =>
      simp only [hc1] at hop
      obtain ⟨hcur2, hv1, hv2⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hv1, hv2]
  | setIfLt rd rs rt =>
      simp only [hc1] at hop
      obtain ⟨hcur2, hv1, hv2⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hv1, hv2]
  | setIfEq rd rs rt =>
      simp only [hc1] at hop
      obtain ⟨hcur2, hv1, hv2⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hv1, hv2]
  | branchIfLt rs rt tgt =>
      simp only [hc1] at hop
      obtain ⟨⟨t2, hcur2⟩, hv1, hv2⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hv1, hv2]
  | branchIfNZ rs tgt =>
      simp only [hc1] at hop
      obtain ⟨⟨t2, hcur2⟩, hv1⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2, hv1]
  | jump tgt =>
      simp only [hc1] at hop
      obtain ⟨t2, hcur2⟩ := hop
      simp [DynamicOperandsLe, hc1, hcur2]
  | halt =>
      simp only [hc1] at hop
      simp [DynamicOperandsLe, hc1, hop]

/-- `exec_bin`'s two-run companion: given a shared-`k` two-run certificate for each of the two
    operand blocks (with per-step `DynOpAgree`), and that `opI` is one of the five binary
    instructions reading exactly `(sb, sb+1)`, the composed block also reaches a shared `k` with
    per-step `DynOpAgree` throughout. Mirrors `exec_bin`'s own case split (`c1`'s prefix, `c2`'s
    middle range via `run_add`, the final op instruction) run twice in parallel. -/
lemma exec_bin_tworun (c1 c2 : List Instruction) (opI : Instruction) (dst sb : ℕ)
    (r1 r2 : RAM) (v1 v2 : ℕ) (g : ℕ → ℕ → ℕ)
    (hmem : r1.mem = r2.mem)
    (hseg1 : SegmentAt r1.program r1.pc (c1 ++ c2 ++ [opI]))
    (hseg2 : SegmentAt r2.program r2.pc (c1 ++ c2 ++ [opI]))
    (h1 : ∃ k, (run k r1).pc = r1.pc + c1.length ∧ (run k r2).pc = r2.pc + c1.length ∧
        (run k r1).regs sb = v1 ∧ (run k r2).regs sb = v1 ∧
        (run k r1).mem = r1.mem ∧ (run k r2).mem = r2.mem ∧
        (∀ x, x < sb + 2 → x ≠ sb → (run k r1).regs x = r1.regs x) ∧
        (∀ x, x < sb + 2 → x ≠ sb → (run k r2).regs x = r2.regs x) ∧
        (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
        ∀ j < k, DynOpAgree (run j r1) (run j r2))
    (h2 : ∀ s1 s2 : RAM, s1.mem = r1.mem → s2.mem = r2.mem →
        SegmentAt s1.program s1.pc c2 → SegmentAt s2.program s2.pc c2 →
        ∃ k, (run k s1).pc = s1.pc + c2.length ∧ (run k s2).pc = s2.pc + c2.length ∧
        (run k s1).regs (sb + 1) = v2 ∧ (run k s2).regs (sb + 1) = v2 ∧
        (run k s1).mem = s1.mem ∧ (run k s2).mem = s2.mem ∧
        (∀ x, x < sb + 2 → x ≠ sb + 1 → (run k s1).regs x = s1.regs x) ∧
        (∀ x, x < sb + 2 → x ≠ sb + 1 → (run k s2).regs x = s2.regs x) ∧
        (run k s1).program = s1.program ∧ (run k s2).program = s2.program ∧
        ∀ j < k, DynOpAgree (run j s1) (run j s2))
    (hop : ∀ rr : RAM, rr.current = opI →
        (step rr).regs dst = g (rr.regs sb) (rr.regs (sb + 1)) ∧
        (step rr).pc = rr.pc + 1 ∧ (step rr).mem = rr.mem ∧ (step rr).program = rr.program ∧
        ∀ y, y ≠ dst → (step rr).regs y = rr.regs y)
    (hOpKind : opI = Instruction.add dst sb (sb + 1) ∨ opI = Instruction.sub dst sb (sb + 1) ∨
        opI = Instruction.mul dst sb (sb + 1) ∨ opI = Instruction.setIfLt dst sb (sb + 1) ∨
        opI = Instruction.setIfEq dst sb (sb + 1)) :
    ∃ k, (run k r1).pc = r1.pc + (c1 ++ c2 ++ [opI]).length ∧
        (run k r2).pc = r2.pc + (c1 ++ c2 ++ [opI]).length ∧
        (run k r1).regs dst = g v1 v2 ∧ (run k r2).regs dst = g v1 v2 ∧
        (run k r1).mem = r1.mem ∧ (run k r2).mem = r2.mem ∧
        (∀ x, x < sb → x ≠ dst → (run k r1).regs x = r1.regs x) ∧
        (∀ x, x < sb → x ≠ dst → (run k r2).regs x = r2.regs x) ∧
        (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
        ∀ j < k, DynOpAgree (run j r1) (run j r2) := by
  obtain ⟨k1, hpc1a, hpc1b, hrsb1a, hrsb1b, hmem1a, hmem1b, hfr1a, hfr1b, hprog1a, hprog1b, hdyn1⟩ := h1
  rw [List.append_assoc] at hseg1 hseg2
  have segc2_1 : SegmentAt r1.program (r1.pc + c1.length) c2 := hseg1.append_right.append_left
  have segc2_2 : SegmentAt r2.program (r2.pc + c1.length) c2 := hseg2.append_right.append_left
  have segop_1 : SegmentAt r1.program (r1.pc + c1.length + c2.length) [opI] :=
    hseg1.append_right.append_right
  have segop_2 : SegmentAt r2.program (r2.pc + c1.length + c2.length) [opI] :=
    hseg2.append_right.append_right
  have segc2_1' : SegmentAt (run k1 r1).program (run k1 r1).pc c2 := by
    rw [hprog1a, hpc1a]; exact segc2_1
  have segc2_2' : SegmentAt (run k1 r2).program (run k1 r2).pc c2 := by
    rw [hprog1b, hpc1b]; exact segc2_2
  obtain ⟨k2, hpc2a, hpc2b, hrsb2a, hrsb2b, hmem2a, hmem2b, hfr2a, hfr2b, hprog2a, hprog2b, hdyn2⟩ :=
    h2 (run k1 r1) (run k1 r2) hmem1a hmem1b segc2_1' segc2_2'
  have hr2pc_a : (run k2 (run k1 r1)).pc = r1.pc + c1.length + c2.length := by rw [hpc2a, hpc1a]
  have hr2pc_b : (run k2 (run k1 r2)).pc = r2.pc + c1.length + c2.length := by rw [hpc2b, hpc1b]
  have hr2prog_a : (run k2 (run k1 r1)).program = r1.program := by rw [hprog2a, hprog1a]
  have hr2prog_b : (run k2 (run k1 r2)).program = r2.program := by rw [hprog2b, hprog1b]
  have hcurop_a : (run k2 (run k1 r1)).current = opI := by
    have hs : SegmentAt (run k2 (run k1 r1)).program (run k2 (run k1 r1)).pc [opI] := by
      rw [hr2prog_a, hr2pc_a]; exact segop_1
    have := current_of_segment 0 hs (by simp) (run k2 (run k1 r1)) rfl rfl; simpa using this
  have hcurop_b : (run k2 (run k1 r2)).current = opI := by
    have hs : SegmentAt (run k2 (run k1 r2)).program (run k2 (run k1 r2)).pc [opI] := by
      rw [hr2prog_b, hr2pc_b]; exact segop_2
    have := current_of_segment 0 hs (by simp) (run k2 (run k1 r2)) rfl rfl; simpa using this
  obtain ⟨hopr_a, hoppc_a, hopmem_a, hopprog_a, hopfr_a⟩ := hop (run k2 (run k1 r1)) hcurop_a
  obtain ⟨hopr_b, hoppc_b, hopmem_b, hopprog_b, hopfr_b⟩ := hop (run k2 (run k1 r2)) hcurop_b
  have hrun_a : run (k1 + k2 + 1) r1 = step (run k2 (run k1 r1)) := by
    rw [show k1 + k2 + 1 = k1 + (k2 + 1) by omega, run_add, run_add]; rfl
  have hrun_b : run (k1 + k2 + 1) r2 = step (run k2 (run k1 r2)) := by
    rw [show k1 + k2 + 1 = k1 + (k2 + 1) by omega, run_add, run_add]; rfl
  have hrunmid_a : ∀ m, m ≤ k2 → run (k1 + m) r1 = run m (run k1 r1) := fun m _ => run_add k1 m r1
  have hrunmid_b : ∀ m, m ≤ k2 → run (k1 + m) r2 = run m (run k1 r2) := fun m _ => run_add k1 m r2
  have hv1_a : (run k2 (run k1 r1)).regs sb = v1 := by
    rw [hfr2a sb (by omega) (by omega)]; exact hrsb1a
  have hv1_b : (run k2 (run k1 r2)).regs sb = v1 := by
    rw [hfr2b sb (by omega) (by omega)]; exact hrsb1b
  refine ⟨k1 + k2 + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun_a, hoppc_a, hr2pc_a]
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [hrun_b, hoppc_b, hr2pc_b]
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [hrun_a, hopr_a, hv1_a, hrsb2a]
  · rw [hrun_b, hopr_b, hv1_b, hrsb2b]
  · rw [hrun_a, hopmem_a, hmem2a, hmem1a]
  · rw [hrun_b, hopmem_b, hmem2b, hmem1b]
  · intro x hx hxd
    rw [hrun_a, hopfr_a x hxd, hfr2a x (by omega) (by omega), hfr1a x (by omega) (by omega)]
  · intro x hx hxd
    rw [hrun_b, hopfr_b x hxd, hfr2b x (by omega) (by omega), hfr1b x (by omega) (by omega)]
  · rw [hrun_a, hopprog_a, hr2prog_a]
  · rw [hrun_b, hopprog_b, hr2prog_b]
  · intro j hj
    rcases Nat.lt_or_ge j k1 with hj1 | hj1
    · exact hdyn1 j hj1
    rcases Nat.lt_or_ge j (k1 + k2) with hj2 | hj2
    · obtain ⟨m, hm⟩ : ∃ m, j = k1 + m := ⟨j - k1, by omega⟩
      rw [hm, hrunmid_a m (by omega), hrunmid_b m (by omega)]
      exact hdyn2 m (by omega)
    · have hjeq : j = k1 + k2 := by omega
      subst hjeq
      rw [run_add, run_add]
      refine ⟨by rw [hmem2a, hmem1a, hmem2b, hmem1b, hmem], ?_⟩
      rw [hcurop_a]
      rcases hOpKind with h | h | h | h | h <;>
        simp only [h] <;>
        exact ⟨hcurop_b.trans h, by rw [hv1_a, hv1_b], by rw [hrsb2a, hrsb2b]⟩

/-- At the expression level, `compileExpr`'s compiled block reaches the same
    step count and the same per-step `DynOpAgree` trace from two runs that differ arbitrarily in
    their starting registers (dirty vs. clean), as long as they share the same `.mem` and each
    places the same compiled code at its own `pc`. Mirrors `compileExpr_exec`'s own induction,
    replacing the single-run endpoint bookkeeping with a shared step count and cross-run
    `DynOpAgree` at every step; the five binary constructors delegate to `exec_bin_tworun`. -/
lemma compileExpr_exec_tworun (e : Expr) (dst sb : ℕ) (hconv : dst < sb)
    (r1 r2 : RAM) (hmem : r1.mem = r2.mem)
    (hseg1 : SegmentAt r1.program r1.pc (compileExpr e dst sb))
    (hseg2 : SegmentAt r2.program r2.pc (compileExpr e dst sb)) :
    ∃ k : ℕ,
      (run k r1).pc = r1.pc + (compileExpr e dst sb).length ∧
      (run k r2).pc = r2.pc + (compileExpr e dst sb).length ∧
      (run k r1).regs dst = e.eval r1.mem ∧ (run k r2).regs dst = e.eval r2.mem ∧
      (run k r1).mem = r1.mem ∧ (run k r2).mem = r2.mem ∧
      (∀ x, x < sb → x ≠ dst → (run k r1).regs x = r1.regs x) ∧
      (∀ x, x < sb → x ≠ dst → (run k r2).regs x = r2.regs x) ∧
      (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
      ∀ j < k, DynOpAgree (run j r1) (run j r2) := by
  induction e generalizing dst sb r1 r2 with
  | const n =>
    simp only [compileExpr, Expr.eval] at hseg1 hseg2 ⊢
    have hcur1 : r1.current = Instruction.loadImm dst n := by
      have := current_of_segment 0 hseg1 (by simp) r1 rfl rfl; simpa using this
    have hcur2 : r2.current = Instruction.loadImm dst n := by
      have := current_of_segment 0 hseg2 (by simp) r2 rfl rfl; simpa using this
    obtain ⟨hr1, hp1, hm1, hpr1, hf1⟩ := step_loadImm r1 dst n hcur1
    obtain ⟨hr2, hp2, hm2, hpr2, hf2⟩ := step_loadImm r2 dst n hcur2
    refine ⟨1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show run 1 r1 = step r1 from rfl, hp1]; simp
    · rw [show run 1 r2 = step r2 from rfl, hp2]; simp
    · rw [show run 1 r1 = step r1 from rfl, hr1]
    · rw [show run 1 r2 = step r2 from rfl, hr2]
    · rw [show run 1 r1 = step r1 from rfl, hm1]
    · rw [show run 1 r2 = step r2 from rfl, hm2]
    · intro x _ hxd; rw [show run 1 r1 = step r1 from rfl]; exact hf1 x hxd
    · intro x _ hxd; rw [show run 1 r2 = step r2 from rfl]; exact hf2 x hxd
    · rw [show run 1 r1 = step r1 from rfl, hpr1]
    · rw [show run 1 r2 = step r2 from rfl, hpr2]
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [run_zero]
      refine ⟨hmem, ?_⟩
      simp only [hcur1]; exact hcur2
  | reg r0 =>
    simp only [compileExpr, Expr.eval] at hseg1 hseg2 ⊢
    have hcur0_1 : r1.current = Instruction.loadImm sb r0 := by
      have := current_of_segment 0 hseg1 (by simp) r1 rfl rfl; simpa using this
    have hcur0_2 : r2.current = Instruction.loadImm sb r0 := by
      have := current_of_segment 0 hseg2 (by simp) r2 rfl rfl; simpa using this
    obtain ⟨e0regs1, e0pc1, e0mem1, e0prog1, e0fr1⟩ := step_loadImm r1 sb r0 hcur0_1
    obtain ⟨e0regs2, e0pc2, e0mem2, e0prog2, e0fr2⟩ := step_loadImm r2 sb r0 hcur0_2
    have hcur1_1 : (step r1).current = Instruction.load dst sb := by
      have := current_of_segment 1 hseg1 (by simp) (step r1) e0pc1 e0prog1; simpa using this
    have hcur1_2 : (step r2).current = Instruction.load dst sb := by
      have := current_of_segment 1 hseg2 (by simp) (step r2) e0pc2 e0prog2; simpa using this
    obtain ⟨e1regs1, e1pc1, e1mem1, e1prog1, e1fr1⟩ := step_load (step r1) dst sb hcur1_1
    obtain ⟨e1regs2, e1pc2, e1mem2, e1prog2, e1fr2⟩ := step_load (step r2) dst sb hcur1_2
    have hrun2_1 : run 2 r1 = step (step r1) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, run_add]; rfl
    have hrun2_2 : run 2 r2 = step (step r2) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, run_add]; rfl
    refine ⟨2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun2_1, e1pc1, e0pc1]; simp
    · rw [hrun2_2, e1pc2, e0pc2]; simp
    · rw [hrun2_1, e1regs1, e0mem1, e0regs1]
    · rw [hrun2_2, e1regs2, e0mem2, e0regs2]
    · rw [hrun2_1, e1mem1, e0mem1]
    · rw [hrun2_2, e1mem2, e0mem2]
    · intro x _ hxd; rw [hrun2_1, e1fr1 x hxd, e0fr1 x (by omega)]
    · intro x _ hxd; rw [hrun2_2, e1fr2 x hxd, e0fr2 x (by omega)]
    · rw [hrun2_1, e1prog1, e0prog1]
    · rw [hrun2_2, e1prog2, e0prog2]
    · intro j hj
      interval_cases j
      · simp only [run_zero]
        refine ⟨hmem, ?_⟩
        simp only [hcur0_1]; exact hcur0_2
      · rw [show run 1 r1 = step r1 from rfl, show run 1 r2 = step r2 from rfl]
        refine ⟨by rw [e0mem1, e0mem2, hmem], ?_⟩
        simp only [hcur1_1]
        exact ⟨hcur1_2, by rw [e0regs1, e0regs2]⟩
  | regInd e ih =>
    simp only [compileExpr, Expr.eval] at hseg1 hseg2 ⊢
    obtain ⟨k1, hpc1a, hpc1b, hrd1a, hrd1b, hmem1a, hmem1b, hfr1a, hfr1b, hprog1a, hprog1b, hdyn1⟩ :=
      ih dst sb hconv r1 r2 hmem hseg1.append_left hseg2.append_left
    have hcurop_a : (run k1 r1).current = Instruction.load dst dst := by
      have hs : SegmentAt (run k1 r1).program (run k1 r1).pc [Instruction.load dst dst] := by
        rw [hprog1a, hpc1a]; exact hseg1.append_right
      have := current_of_segment 0 hs (by simp) (run k1 r1) rfl rfl; simpa using this
    have hcurop_b : (run k1 r2).current = Instruction.load dst dst := by
      have hs : SegmentAt (run k1 r2).program (run k1 r2).pc [Instruction.load dst dst] := by
        rw [hprog1b, hpc1b]; exact hseg2.append_right
      have := current_of_segment 0 hs (by simp) (run k1 r2) rfl rfl; simpa using this
    obtain ⟨eR_a, eP_a, eM_a, ePr_a, eF_a⟩ := step_load (run k1 r1) dst dst hcurop_a
    obtain ⟨eR_b, eP_b, eM_b, ePr_b, eF_b⟩ := step_load (run k1 r2) dst dst hcurop_b
    have hrun_a : run (k1 + 1) r1 = step (run k1 r1) := by rw [run_add]; rfl
    have hrun_b : run (k1 + 1) r2 = step (run k1 r2) := by rw [run_add]; rfl
    refine ⟨k1 + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun_a, eP_a, hpc1a]; simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hrun_b, eP_b, hpc1b]; simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hrun_a, eR_a, hmem1a, hrd1a]
    · rw [hrun_b, eR_b, hmem1b, hrd1b]
    · rw [hrun_a, eM_a, hmem1a]
    · rw [hrun_b, eM_b, hmem1b]
    · intro x hx hxd; rw [hrun_a, eF_a x hxd, hfr1a x hx hxd]
    · intro x hx hxd; rw [hrun_b, eF_b x hxd, hfr1b x hx hxd]
    · rw [hrun_a, ePr_a, hprog1a]
    · rw [hrun_b, ePr_b, hprog1b]
    · intro j hj
      rcases Nat.lt_or_ge j k1 with hj1 | hj1
      · exact hdyn1 j hj1
      · have hjeq : j = k1 := by omega
        subst hjeq
        refine ⟨by rw [hmem1a, hmem1b, hmem], ?_⟩
        simp only [hcurop_a]
        exact ⟨hcurop_b, by rw [hrd1a, hrd1b, hmem]⟩
  | add e1 e2 ih1 ih2 =>
    simp only [compileExpr, Expr.eval] at hseg1 hseg2 ⊢
    obtain ⟨k, a, b, c, d, ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩ :=
      exec_bin_tworun _ _ _ dst sb r1 r2 (e1.eval r1.mem) (e2.eval r1.mem) (· + ·) hmem hseg1 hseg2
        (by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih1 sb (sb + 2) (by omega) r1 r2 hmem hseg1.append_left.append_left
              hseg2.append_left.append_left
          refine ⟨k, x1, x2, x3, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          rw [x4, hmem])
        (fun s1 s2 hm1 hm2 hs1 hs2 => by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih2 (sb + 1) (sb + 2) (by omega) s1 s2 (by rw [hm1, hm2, hmem]) hs1 hs2
          refine ⟨k, x1, x2, ?_, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          · rw [x3, hm1]
          · rw [x4, hm2, ← hmem])
        (fun rr hc => ⟨by simp [step, hc], by simp [step, hc], by simp [step, hc],
          by simp [step, hc], fun y hy => by simp only [step, hc]; exact bankWrite_diff _ _ _ _ hy⟩)
        (Or.inl rfl)
    exact ⟨k, a, b, c, by rw [d, hmem], ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩
  | sub e1 e2 ih1 ih2 =>
    simp only [compileExpr, Expr.eval] at hseg1 hseg2 ⊢
    obtain ⟨k, a, b, c, d, ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩ :=
      exec_bin_tworun _ _ _ dst sb r1 r2 (e1.eval r1.mem) (e2.eval r1.mem) (· - ·) hmem hseg1 hseg2
        (by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih1 sb (sb + 2) (by omega) r1 r2 hmem hseg1.append_left.append_left
              hseg2.append_left.append_left
          refine ⟨k, x1, x2, x3, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          rw [x4, hmem])
        (fun s1 s2 hm1 hm2 hs1 hs2 => by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih2 (sb + 1) (sb + 2) (by omega) s1 s2 (by rw [hm1, hm2, hmem]) hs1 hs2
          refine ⟨k, x1, x2, ?_, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          · rw [x3, hm1]
          · rw [x4, hm2, ← hmem])
        (fun rr hc => ⟨by simp [step, hc], by simp [step, hc], by simp [step, hc],
          by simp [step, hc], fun y hy => by simp only [step, hc]; exact bankWrite_diff _ _ _ _ hy⟩)
        (Or.inr (Or.inl rfl))
    exact ⟨k, a, b, c, by rw [d, hmem], ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩
  | mul e1 e2 ih1 ih2 =>
    simp only [compileExpr, Expr.eval] at hseg1 hseg2 ⊢
    obtain ⟨k, a, b, c, d, ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩ :=
      exec_bin_tworun _ _ _ dst sb r1 r2 (e1.eval r1.mem) (e2.eval r1.mem) (· * ·) hmem hseg1 hseg2
        (by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih1 sb (sb + 2) (by omega) r1 r2 hmem hseg1.append_left.append_left
              hseg2.append_left.append_left
          refine ⟨k, x1, x2, x3, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          rw [x4, hmem])
        (fun s1 s2 hm1 hm2 hs1 hs2 => by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih2 (sb + 1) (sb + 2) (by omega) s1 s2 (by rw [hm1, hm2, hmem]) hs1 hs2
          refine ⟨k, x1, x2, ?_, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          · rw [x3, hm1]
          · rw [x4, hm2, ← hmem])
        (fun rr hc => ⟨by simp [step, hc], by simp [step, hc], by simp [step, hc],
          by simp [step, hc], fun y hy => by simp only [step, hc]; exact bankWrite_diff _ _ _ _ hy⟩)
        (Or.inr (Or.inr (Or.inl rfl)))
    exact ⟨k, a, b, c, by rw [d, hmem], ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩
  | lt e1 e2 ih1 ih2 =>
    simp only [compileExpr, Expr.eval] at hseg1 hseg2 ⊢
    obtain ⟨k, a, b, c, d, ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩ :=
      exec_bin_tworun _ _ _ dst sb r1 r2 (e1.eval r1.mem) (e2.eval r1.mem)
        (fun a b => if a < b then 1 else 0) hmem hseg1 hseg2
        (by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih1 sb (sb + 2) (by omega) r1 r2 hmem hseg1.append_left.append_left
              hseg2.append_left.append_left
          refine ⟨k, x1, x2, x3, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          rw [x4, hmem])
        (fun s1 s2 hm1 hm2 hs1 hs2 => by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih2 (sb + 1) (sb + 2) (by omega) s1 s2 (by rw [hm1, hm2, hmem]) hs1 hs2
          refine ⟨k, x1, x2, ?_, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          · rw [x3, hm1]
          · rw [x4, hm2, ← hmem])
        (fun rr hc => ⟨by simp [step, hc], by simp [step, hc], by simp [step, hc],
          by simp [step, hc], fun y hy => by simp only [step, hc]; exact bankWrite_diff _ _ _ _ hy⟩)
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    exact ⟨k, a, b, c, by rw [d, hmem], ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩
  | eq e1 e2 ih1 ih2 =>
    simp only [compileExpr, Expr.eval] at hseg1 hseg2 ⊢
    obtain ⟨k, a, b, c, d, ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩ :=
      exec_bin_tworun _ _ _ dst sb r1 r2 (e1.eval r1.mem) (e2.eval r1.mem)
        (fun a b => if a = b then 1 else 0) hmem hseg1 hseg2
        (by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih1 sb (sb + 2) (by omega) r1 r2 hmem hseg1.append_left.append_left
              hseg2.append_left.append_left
          refine ⟨k, x1, x2, x3, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          rw [x4, hmem])
        (fun s1 s2 hm1 hm2 hs1 hs2 => by
          obtain ⟨k, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
            ih2 (sb + 1) (sb + 2) (by omega) s1 s2 (by rw [hm1, hm2, hmem]) hs1 hs2
          refine ⟨k, x1, x2, ?_, ?_, x5, x6, x7, x8, x9, x10, x11⟩
          · rw [x3, hm1]
          · rw [x4, hm2, ← hmem])
        (fun rr hc => ⟨by simp [step, hc], by simp [step, hc], by simp [step, hc],
          by simp [step, hc], fun y hy => by simp only [step, hc]; exact bankWrite_diff _ _ _ _ hy⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    exact ⟨k, a, b, c, by rw [d, hmem], ee1, ee2, ff1, ff2, gg1, gg2, hdyn⟩

/-- One iteration of the compiled `.forN` loop body (branch check, body,
    counter increment, loop back), threaded through two runs that agree on `.mem` and on the
    counter register `sb` at entry but may otherwise disagree on `.regs`. The counter/bound/
    increment registers (`sb`, `sb+1`, `sb+2`) are read only after the loop's own prologue and the
    previous iteration's own increment have written them, never from whatever the two runs'
    registers held before the loop started — the same overwrite-before-read discipline
    `compileExpr_exec_tworun` relies on, extended past `compileExpr`'s straight-line code to a
    loop whose jump targets are themselves compile-time literals (never register-indirect), so the
    two runs' branch decisions and jump destinations coincide too. Mirrors `forN_loop`'s own single
    iteration, generic in an already-established two-run certificate for the body (`ihbody_tworun`,
    the same shape `compile_exec_tworun`'s `.forN` case will eventually supply). -/
lemma forN_loop_iter_tworun (body : Program) (sb p1 p2 bound : ℕ)
    (ihbody_tworun : ∀ (r1 r2 : RAM), r1.mem = r2.mem →
      SegmentAt r1.program r1.pc (compile body r1.pc (sb + 3)) →
      SegmentAt r2.program r2.pc (compile body r2.pc (sb + 3)) →
      ∃ k, (run k r1).pc = r1.pc + codeLenP body ∧ (run k r2).pc = r2.pc + codeLenP body ∧
           (run k r1).mem = Program.eval body r1.mem ∧ (run k r2).mem = Program.eval body r2.mem ∧
           (∀ x, x < sb + 3 → (run k r1).regs x = r1.regs x) ∧
           (∀ x, x < sb + 3 → (run k r2).regs x = r2.regs x) ∧
           (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
           ∀ j < k, DynOpAgree (run j r1) (run j r2))
    (s1 s2 : RAM) (hmem : s1.mem = s2.mem)
    (hseg1 : SegmentAt s1.program (p1 + 2)
        ([Instruction.branchIfLt sb (sb + 1) (p1 + 4),
          Instruction.jump (p1 + codeLenP body + 6)] ++
         compile body (p1 + 4) (sb + 3) ++
         [Instruction.add sb sb (sb + 2), Instruction.jump (p1 + 2)]))
    (hseg2 : SegmentAt s2.program (p2 + 2)
        ([Instruction.branchIfLt sb (sb + 1) (p2 + 4),
          Instruction.jump (p2 + codeLenP body + 6)] ++
         compile body (p2 + 4) (sb + 3) ++
         [Instruction.add sb sb (sb + 2), Instruction.jump (p2 + 2)]))
    (hpc1 : s1.pc = p1 + 2) (hpc2 : s2.pc = p2 + 2)
    (hbound1 : s1.regs (sb + 1) = bound) (hbound2 : s2.regs (sb + 1) = bound)
    (hone1 : s1.regs (sb + 2) = 1) (hone2 : s2.regs (sb + 2) = 1)
    (hsb : s1.regs sb = s2.regs sb) (hlt1 : s1.regs sb < bound) (hlt2 : s2.regs sb < bound) :
    ∃ k, (run k s1).pc = p1 + 2 ∧ (run k s2).pc = p2 + 2 ∧
         (run k s1).mem = Program.eval body s1.mem ∧ (run k s2).mem = Program.eval body s2.mem ∧
         (run k s1).regs sb = s1.regs sb + 1 ∧ (run k s2).regs sb = s2.regs sb + 1 ∧
         (run k s1).regs (sb + 1) = bound ∧ (run k s2).regs (sb + 1) = bound ∧
         (run k s1).regs (sb + 2) = 1 ∧ (run k s2).regs (sb + 2) = 1 ∧
         (∀ x, x < sb → (run k s1).regs x = s1.regs x) ∧
         (∀ x, x < sb → (run k s2).regs x = s2.regs x) ∧
         (run k s1).program = s1.program ∧ (run k s2).program = s2.program ∧
         ∀ j < k, DynOpAgree (run j s1) (run j s2) := by
  have hcur0_1 : s1.current = Instruction.branchIfLt sb (sb + 1) (p1 + 4) := by
    rw [current_eq_getD, hpc1]
    simpa using segment_getD hseg1.append_left.append_left (show (0:ℕ) < 2 from by omega)
  have hcur0_2 : s2.current = Instruction.branchIfLt sb (sb + 1) (p2 + 4) := by
    rw [current_eq_getD, hpc2]
    simpa using segment_getD hseg2.append_left.append_left (show (0:ℕ) < 2 from by omega)
  obtain ⟨brPc1, brMem1, brRegs1, brProg1⟩ := step_branchIfLt s1 sb (sb + 1) _ hcur0_1
  obtain ⟨brPc2, brMem2, brRegs2, brProg2⟩ := step_branchIfLt s2 sb (sb + 1) _ hcur0_2
  have hbrpc1 : (step s1).pc = p1 + 4 := by rw [brPc1, hbound1]; simp [hlt1]
  have hbrpc2 : (step s2).pc = p2 + 4 := by rw [brPc2, hbound2]; simp [hlt2]
  have segBody1 : SegmentAt (step s1).program (step s1).pc (compile body (step s1).pc (sb + 3)) := by
    rw [brProg1, hbrpc1]; simpa using hseg1.append_left.append_right
  have segBody2 : SegmentAt (step s2).program (step s2).pc (compile body (step s2).pc (sb + 3)) := by
    rw [brProg2, hbrpc2]; simpa using hseg2.append_left.append_right
  have hstepmem : (step s1).mem = (step s2).mem := by rw [brMem1, brMem2, hmem]
  obtain ⟨kb, bpc1, bpc2, bmem1, bmem2, bfr1, bfr2, bprog1, bprog2, bdyn⟩ :=
    ihbody_tworun (step s1) (step s2) hstepmem segBody1 segBody2
  have haddpc1 : (run kb (step s1)).pc = p1 + 4 + codeLenP body := by rw [bpc1, hbrpc1]
  have haddpc2 : (run kb (step s2)).pc = p2 + 4 + codeLenP body := by rw [bpc2, hbrpc2]
  have haddprog1 : (run kb (step s1)).program = s1.program := by rw [bprog1, brProg1]
  have haddprog2 : (run kb (step s2)).program = s2.program := by rw [bprog2, brProg2]
  have segAdd1 : SegmentAt (run kb (step s1)).program (run kb (step s1)).pc
      [Instruction.add sb sb (sb + 2), Instruction.jump (p1 + 2)] := by
    rw [haddprog1, haddpc1]
    have hb := hseg1.append_right
    simp only [List.length_append, List.length_cons, List.length_nil, compile_length] at hb
    rw [show p1 + 4 + codeLenP body = p1 + 2 + (2 + codeLenP body) from by omega]
    exact hb
  have segAdd2 : SegmentAt (run kb (step s2)).program (run kb (step s2)).pc
      [Instruction.add sb sb (sb + 2), Instruction.jump (p2 + 2)] := by
    rw [haddprog2, haddpc2]
    have hb := hseg2.append_right
    simp only [List.length_append, List.length_cons, List.length_nil, compile_length] at hb
    rw [show p2 + 4 + codeLenP body = p2 + 2 + (2 + codeLenP body) from by omega]
    exact hb
  have hcurAdd1 : (run kb (step s1)).current = Instruction.add sb sb (sb + 2) := by
    have := current_of_segment 0 segAdd1 (by simp) (run kb (step s1)) rfl rfl; simpa using this
  have hcurAdd2 : (run kb (step s2)).current = Instruction.add sb sb (sb + 2) := by
    have := current_of_segment 0 segAdd2 (by simp) (run kb (step s2)) rfl rfl; simpa using this
  obtain ⟨addRegs1, addPc1, addMem1, addProg1, addFr1⟩ :=
    step_add (run kb (step s1)) sb sb (sb + 2) hcurAdd1
  obtain ⟨addRegs2, addPc2, addMem2, addProg2, addFr2⟩ :=
    step_add (run kb (step s2)) sb sb (sb + 2) hcurAdd2
  have hcurJb1 : (step (run kb (step s1))).current = Instruction.jump (p1 + 2) := by
    have := current_of_segment 1 segAdd1 (by simp) (step (run kb (step s1))) addPc1 addProg1
    simpa using this
  have hcurJb2 : (step (run kb (step s2))).current = Instruction.jump (p2 + 2) := by
    have := current_of_segment 1 segAdd2 (by simp) (step (run kb (step s2))) addPc2 addProg2
    simpa using this
  obtain ⟨jbPc1, jbMem1, jbRegs1, jbProg1⟩ := step_jump (step (run kb (step s1))) _ hcurJb1
  obtain ⟨jbPc2, jbMem2, jbRegs2, jbProg2⟩ := step_jump (step (run kb (step s2))) _ hcurJb2
  have hisb1 : (run kb (step s1)).regs sb = s1.regs sb := by rw [bfr1 sb (by omega), brRegs1]
  have hisb2 : (run kb (step s2)).regs sb = s2.regs sb := by rw [bfr2 sb (by omega), brRegs2]
  have hone1' : (run kb (step s1)).regs (sb + 2) = 1 := by
    rw [bfr1 (sb + 2) (by omega), brRegs1, hone1]
  have hone2' : (run kb (step s2)).regs (sb + 2) = 1 := by
    rw [bfr2 (sb + 2) (by omega), brRegs2, hone2]
  have hs2pc1 : (step (step (run kb (step s1)))).pc = p1 + 2 := jbPc1
  have hs2pc2 : (step (step (run kb (step s2)))).pc = p2 + 2 := jbPc2
  have hs2prog1 : (step (step (run kb (step s1)))).program = s1.program := by
    rw [jbProg1, addProg1, haddprog1]
  have hs2prog2 : (step (step (run kb (step s2)))).program = s2.program := by
    rw [jbProg2, addProg2, haddprog2]
  have hs2sb1 : (step (step (run kb (step s1)))).regs sb = s1.regs sb + 1 := by
    rw [jbRegs1, addRegs1, hisb1, hone1']
  have hs2sb2 : (step (step (run kb (step s2)))).regs sb = s2.regs sb + 1 := by
    rw [jbRegs2, addRegs2, hisb2, hone2']
  have hs2b1_1 : (step (step (run kb (step s1)))).regs (sb + 1) = bound := by
    rw [jbRegs1, addFr1 (sb + 1) (by omega), bfr1 (sb + 1) (by omega), brRegs1, hbound1]
  have hs2b1_2 : (step (step (run kb (step s2)))).regs (sb + 1) = bound := by
    rw [jbRegs2, addFr2 (sb + 1) (by omega), bfr2 (sb + 1) (by omega), brRegs2, hbound2]
  have hs2b2_1 : (step (step (run kb (step s1)))).regs (sb + 2) = 1 := by
    rw [jbRegs1, addFr1 (sb + 2) (by omega), hone1']
  have hs2b2_2 : (step (step (run kb (step s2)))).regs (sb + 2) = 1 := by
    rw [jbRegs2, addFr2 (sb + 2) (by omega), hone2']
  have hs2mem1 : (step (step (run kb (step s1)))).mem = Program.eval body s1.mem := by
    rw [jbMem1, addMem1, bmem1, brMem1]
  have hs2mem2 : (step (step (run kb (step s2)))).mem = Program.eval body s2.mem := by
    rw [jbMem2, addMem2, bmem2, brMem2]
  have hs2fr1 : ∀ x, x < sb → (step (step (run kb (step s1)))).regs x = s1.regs x := by
    intro x hx; rw [jbRegs1, addFr1 x (by omega), bfr1 x (by omega), brRegs1]
  have hs2fr2 : ∀ x, x < sb → (step (step (run kb (step s2)))).regs x = s2.regs x := by
    intro x hx; rw [jbRegs2, addFr2 x (by omega), bfr2 x (by omega), brRegs2]
  have hrunmid1 : ∀ i, run (1 + i) s1 = run i (step s1) := fun i => run_add 1 i s1
  have hrunmid2 : ∀ i, run (1 + i) s2 = run i (step s2) := fun i => run_add 1 i s2
  have hkb3_1 : run (kb + 3) s1 = step (step (run kb (step s1))) := by
    rw [show kb + 3 = kb + 1 + 1 + 1 from by omega, run_succ_right, run_succ_right, run_succ]
  have hkb3_2 : run (kb + 3) s2 = step (step (run kb (step s2))) := by
    rw [show kb + 3 = kb + 1 + 1 + 1 from by omega, run_succ_right, run_succ_right, run_succ]
  refine ⟨kb + 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hkb3_1]; exact hs2pc1
  · rw [hkb3_2]; exact hs2pc2
  · rw [hkb3_1]; exact hs2mem1
  · rw [hkb3_2]; exact hs2mem2
  · rw [hkb3_1]; exact hs2sb1
  · rw [hkb3_2]; exact hs2sb2
  · rw [hkb3_1]; exact hs2b1_1
  · rw [hkb3_2]; exact hs2b1_2
  · rw [hkb3_1]; exact hs2b2_1
  · rw [hkb3_2]; exact hs2b2_2
  · rw [hkb3_1]; exact hs2fr1
  · rw [hkb3_2]; exact hs2fr2
  · rw [hkb3_1]; exact hs2prog1
  · rw [hkb3_2]; exact hs2prog2
  · intro j hj
    rcases Nat.lt_or_ge j 1 with hj0 | hj0
    · have : j = 0 := by omega
      subst this
      simp only [run_zero]
      refine ⟨hmem, ?_⟩
      simp only [hcur0_1]
      exact ⟨⟨p2 + 4, hcur0_2⟩, hsb, by rw [hbound1, hbound2]⟩
    rcases Nat.lt_or_ge j (1 + kb) with hj1 | hj1
    · obtain ⟨i, hieq⟩ : ∃ i, j = 1 + i := ⟨j - 1, by omega⟩
      rw [hieq, hrunmid1 i, hrunmid2 i]
      exact bdyn i (by omega)
    rcases Nat.lt_or_ge j (1 + kb + 1) with hj2 | hj2
    · have hjeq : j = 1 + kb := by omega
      subst hjeq
      rw [hrunmid1 kb, hrunmid2 kb]
      refine ⟨by rw [bmem1, bmem2, hstepmem], ?_⟩
      simp only [hcurAdd1]
      exact ⟨hcurAdd2, by rw [hisb1, hisb2]; exact hsb, by rw [hone1', hone2']⟩
    · have hjeq : j = 1 + kb + 1 := by omega
      subst hjeq
      rw [show 1 + kb + 1 = 1 + (kb + 1) from by omega, hrunmid1 (kb + 1), hrunmid2 (kb + 1),
        show run (kb + 1) (step s1) = step (run kb (step s1)) from run_succ_right kb (step s1),
        show run (kb + 1) (step s2) = step (run kb (step s2)) from run_succ_right kb (step s2)]
      refine ⟨by rw [addMem1, addMem2, bmem1, bmem2, hstepmem], ?_⟩
      simp only [hcurJb1]
      exact ⟨p2 + 2, hcurJb2⟩

/-- A two-run companion to `forN_loop`. The compiled `.forN` loop reaches
    the same step count and the same per-step `DynOpAgree` trace from two runs that start with
    arbitrary (possibly differently dirty) registers outside `sb..sb+2`, given they share `.mem`
    and the loop's own counter/bound/increment registers (which they always do at loop entry: both
    come from the same compiled prologue, `compileExpr_exec_tworun` for the bound expression plus
    two `loadImm` literals). Built from `forN_loop_iter_tworun` by induction on the remaining
    iteration count, mirroring `forN_loop`'s own induction on `m`. -/
lemma forN_loop_tworun (body : Program) (sb p1 p2 bound : ℕ)
    (ihbody_tworun : ∀ (r1 r2 : RAM), r1.mem = r2.mem →
      SegmentAt r1.program r1.pc (compile body r1.pc (sb + 3)) →
      SegmentAt r2.program r2.pc (compile body r2.pc (sb + 3)) →
      ∃ k, (run k r1).pc = r1.pc + codeLenP body ∧ (run k r2).pc = r2.pc + codeLenP body ∧
           (run k r1).mem = Program.eval body r1.mem ∧ (run k r2).mem = Program.eval body r2.mem ∧
           (∀ x, x < sb + 3 → (run k r1).regs x = r1.regs x) ∧
           (∀ x, x < sb + 3 → (run k r2).regs x = r2.regs x) ∧
           (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
           ∀ j < k, DynOpAgree (run j r1) (run j r2)) :
    ∀ (m : ℕ) (s1 s2 : RAM), s1.mem = s2.mem →
      SegmentAt s1.program (p1 + 2)
        ([Instruction.branchIfLt sb (sb + 1) (p1 + 4),
          Instruction.jump (p1 + codeLenP body + 6)] ++
         compile body (p1 + 4) (sb + 3) ++
         [Instruction.add sb sb (sb + 2), Instruction.jump (p1 + 2)]) →
      SegmentAt s2.program (p2 + 2)
        ([Instruction.branchIfLt sb (sb + 1) (p2 + 4),
          Instruction.jump (p2 + codeLenP body + 6)] ++
         compile body (p2 + 4) (sb + 3) ++
         [Instruction.add sb sb (sb + 2), Instruction.jump (p2 + 2)]) →
      s1.pc = p1 + 2 → s2.pc = p2 + 2 →
      s1.regs (sb + 1) = bound → s2.regs (sb + 1) = bound →
      s1.regs (sb + 2) = 1 → s2.regs (sb + 2) = 1 →
      s1.regs sb + m = bound → s2.regs sb + m = bound →
      ∃ k, (run k s1).pc = p1 + codeLenP body + 6 ∧
           (run k s2).pc = p2 + codeLenP body + 6 ∧
           (run k s1).mem = loopEval body m s1.mem ∧ (run k s2).mem = loopEval body m s2.mem ∧
           (∀ x, x < sb → (run k s1).regs x = s1.regs x) ∧
           (∀ x, x < sb → (run k s2).regs x = s2.regs x) ∧
           (run k s1).program = s1.program ∧ (run k s2).program = s2.program ∧
           ∀ j < k, DynOpAgree (run j s1) (run j s2) := by
  intro m
  induction m with
  | zero =>
    intro s1 s2 hmem hseg1 hseg2 hpc1 hpc2 hbound1 hbound2 hone1 hone2 hi1 hi2
    have hisb1 : s1.regs sb = bound := by omega
    have hisb2 : s2.regs sb = bound := by omega
    have hcur0_1 : s1.current = Instruction.branchIfLt sb (sb + 1) (p1 + 4) := by
      rw [current_eq_getD, hpc1]
      simpa using segment_getD hseg1.append_left.append_left (show (0:ℕ) < 2 from by omega)
    have hcur0_2 : s2.current = Instruction.branchIfLt sb (sb + 1) (p2 + 4) := by
      rw [current_eq_getD, hpc2]
      simpa using segment_getD hseg2.append_left.append_left (show (0:ℕ) < 2 from by omega)
    obtain ⟨brPc1, brMem1, brRegs1, brProg1⟩ := step_branchIfLt s1 sb (sb + 1) _ hcur0_1
    obtain ⟨brPc2, brMem2, brRegs2, brProg2⟩ := step_branchIfLt s2 sb (sb + 1) _ hcur0_2
    have hbrpc1 : (step s1).pc = p1 + 3 := by rw [brPc1, hisb1, hbound1]; simp [hpc1]
    have hbrpc2 : (step s2).pc = p2 + 3 := by rw [brPc2, hisb2, hbound2]; simp [hpc2]
    have hcurJ1 : (step s1).current = Instruction.jump (p1 + codeLenP body + 6) := by
      rw [current_eq_getD, brProg1, hbrpc1]
      simpa using segment_getD hseg1.append_left.append_left (show (1:ℕ) < 2 from by omega)
    have hcurJ2 : (step s2).current = Instruction.jump (p2 + codeLenP body + 6) := by
      rw [current_eq_getD, brProg2, hbrpc2]
      simpa using segment_getD hseg2.append_left.append_left (show (1:ℕ) < 2 from by omega)
    obtain ⟨jPc1, jMem1, jRegs1, jProg1⟩ := step_jump (step s1) _ hcurJ1
    obtain ⟨jPc2, jMem2, jRegs2, jProg2⟩ := step_jump (step s2) _ hcurJ2
    refine ⟨2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show run 2 s1 = step (step s1) from rfl, jPc1]
    · rw [show run 2 s2 = step (step s2) from rfl, jPc2]
    · rw [show run 2 s1 = step (step s1) from rfl, jMem1, brMem1]
      change bankAsStore s1.mem = loopEval body 0 (bankAsStore s1.mem)
      simp only [loopEval_zero]
    · rw [show run 2 s2 = step (step s2) from rfl, jMem2, brMem2]
      change bankAsStore s2.mem = loopEval body 0 (bankAsStore s2.mem)
      simp only [loopEval_zero]
    · intro x _; rw [show run 2 s1 = step (step s1) from rfl, jRegs1, brRegs1]
    · intro x _; rw [show run 2 s2 = step (step s2) from rfl, jRegs2, brRegs2]
    · rw [show run 2 s1 = step (step s1) from rfl, jProg1, brProg1]
    · rw [show run 2 s2 = step (step s2) from rfl, jProg2, brProg2]
    · intro j hj
      interval_cases j
      · simp only [run_zero]
        refine ⟨hmem, ?_⟩
        simp only [hcur0_1]
        exact ⟨⟨p2 + 4, hcur0_2⟩, by rw [hisb1, hisb2], by rw [hbound1, hbound2]⟩
      · rw [show run 1 s1 = step s1 from rfl, show run 1 s2 = step s2 from rfl]
        refine ⟨by rw [brMem1, brMem2, hmem], ?_⟩
        simp only [hcurJ1]
        exact ⟨p2 + codeLenP body + 6, hcurJ2⟩
  | succ m ih =>
    intro s1 s2 hmem hseg1 hseg2 hpc1 hpc2 hbound1 hbound2 hone1 hone2 hi1 hi2
    have hsb : s1.regs sb = s2.regs sb := by omega
    have hlt1 : s1.regs sb < bound := by omega
    have hlt2 : s2.regs sb < bound := by omega
    obtain ⟨k1, pc1, pc2, mem1, mem2, sb1, sb2, b1_1, b1_2, b2_1, b2_2, fr1, fr2, prog1, prog2,
        dyn1⟩ :=
      forN_loop_iter_tworun body sb p1 p2 bound ihbody_tworun s1 s2 hmem hseg1 hseg2 hpc1 hpc2
        hbound1 hbound2 hone1 hone2 hsb hlt1 hlt2
    have hseg1' : SegmentAt (run k1 s1).program (p1 + 2)
        ([Instruction.branchIfLt sb (sb + 1) (p1 + 4),
          Instruction.jump (p1 + codeLenP body + 6)] ++
         compile body (p1 + 4) (sb + 3) ++
         [Instruction.add sb sb (sb + 2), Instruction.jump (p1 + 2)]) := by
      rw [prog1]; exact hseg1
    have hseg2' : SegmentAt (run k1 s2).program (p2 + 2)
        ([Instruction.branchIfLt sb (sb + 1) (p2 + 4),
          Instruction.jump (p2 + codeLenP body + 6)] ++
         compile body (p2 + 4) (sb + 3) ++
         [Instruction.add sb sb (sb + 2), Instruction.jump (p2 + 2)]) := by
      rw [prog2]; exact hseg2
    obtain ⟨kt, tpc1, tpc2, tmem1, tmem2, tfr1, tfr2, tprog1, tprog2, tdyn⟩ :=
      ih (run k1 s1) (run k1 s2) (by rw [mem1, mem2, hmem]) hseg1' hseg2' pc1 pc2 b1_1 b1_2 b2_1
        b2_2 (by rw [sb1]; omega) (by rw [sb2]; omega)
    have hrun1 : run (k1 + kt) s1 = run kt (run k1 s1) := run_add k1 kt s1
    have hrun2 : run (k1 + kt) s2 = run kt (run k1 s2) := run_add k1 kt s2
    refine ⟨k1 + kt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun1, tpc1]
    · rw [hrun2, tpc2]
    · rw [hrun1, tmem1, mem1]
      change loopEval body m (body.eval (bankAsStore s1.mem)) =
        loopEval body (m + 1) (bankAsStore s1.mem)
      rw [loopEval_succ]
    · rw [hrun2, tmem2, mem2]
      change loopEval body m (body.eval (bankAsStore s2.mem)) =
        loopEval body (m + 1) (bankAsStore s2.mem)
      rw [loopEval_succ]
    · intro x hx; rw [hrun1, tfr1 x hx, fr1 x hx]
    · intro x hx; rw [hrun2, tfr2 x hx, fr2 x hx]
    · rw [hrun1, tprog1, prog1]
    · rw [hrun2, tprog2, prog2]
    · intro j hj
      rcases Nat.lt_or_ge j k1 with hj1 | hj1
      · exact dyn1 j hj1
      · obtain ⟨i, hieq⟩ : ∃ i, j = k1 + i := ⟨j - k1, by omega⟩
        rw [hieq, run_add k1 i s1, run_add k1 i s2]
        exact tdyn i (by omega)

/-- A two-run companion to `compile_exec`'s `.seq` case,
    — the exact scenario created by a `.seq` phase boundary. `compile (p1.seq p2) pc sb`
    places `p2`'s compiled block *right after* `p1`'s, reusing the same scratch base `sb`; nothing
    resets or relocates `p1`'s leftover scratch registers first. This is precisely "the second
    phase starts from whatever (dirty) register state the first phase's own compiled block leaves
    behind". It transports cleanly here because `ih2` (`p2`'s own two-run companion, supplied
    generically — by structural induction when `compile_exec_tworun` is assembled, or as a
    standalone-run witness for an opaque transducer phase) makes no assumption whatsoever on the incoming
    `.regs`, only on `.mem` — so applying it to `(run k1 r1, run k1 r2)` needs nothing beyond
    `p1`'s own two-run endpoint agreeing on `.mem` (`Program.eval p1 r1.mem = Program.eval p1
    r2.mem`, immediate from `hmem`). No new machinery beyond `run_add` bookkeeping and a two-way
    `DynOpAgree` case split (`exec_bin_tworun`'s own pattern, minus the trailing op instruction
    `.seq` has none of). -/
lemma seq_exec_tworun (p1 p2 : Program) (sb : ℕ)
    (ih1 : ∀ (r1 r2 : RAM), r1.mem = r2.mem →
        SegmentAt r1.program r1.pc (compile p1 r1.pc sb) →
        SegmentAt r2.program r2.pc (compile p1 r2.pc sb) →
        ∃ k, (run k r1).pc = r1.pc + codeLenP p1 ∧ (run k r2).pc = r2.pc + codeLenP p1 ∧
             (run k r1).mem = Program.eval p1 r1.mem ∧ (run k r2).mem = Program.eval p1 r2.mem ∧
             (∀ x, x < sb → (run k r1).regs x = r1.regs x) ∧
             (∀ x, x < sb → (run k r2).regs x = r2.regs x) ∧
             (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
             ∀ j < k, DynOpAgree (run j r1) (run j r2))
    (ih2 : ∀ (r1 r2 : RAM), r1.mem = r2.mem →
        SegmentAt r1.program r1.pc (compile p2 r1.pc sb) →
        SegmentAt r2.program r2.pc (compile p2 r2.pc sb) →
        ∃ k, (run k r1).pc = r1.pc + codeLenP p2 ∧ (run k r2).pc = r2.pc + codeLenP p2 ∧
             (run k r1).mem = Program.eval p2 r1.mem ∧ (run k r2).mem = Program.eval p2 r2.mem ∧
             (∀ x, x < sb → (run k r1).regs x = r1.regs x) ∧
             (∀ x, x < sb → (run k r2).regs x = r2.regs x) ∧
             (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
             ∀ j < k, DynOpAgree (run j r1) (run j r2))
    (r1 r2 : RAM) (hmem : r1.mem = r2.mem)
    (hseg1 : SegmentAt r1.program r1.pc (compile (Program.seq p1 p2) r1.pc sb))
    (hseg2 : SegmentAt r2.program r2.pc (compile (Program.seq p1 p2) r2.pc sb)) :
    ∃ k, (run k r1).pc = r1.pc + codeLenP (Program.seq p1 p2) ∧
         (run k r2).pc = r2.pc + codeLenP (Program.seq p1 p2) ∧
         (run k r1).mem = Program.eval (Program.seq p1 p2) r1.mem ∧
         (run k r2).mem = Program.eval (Program.seq p1 p2) r2.mem ∧
         (∀ x, x < sb → (run k r1).regs x = r1.regs x) ∧
         (∀ x, x < sb → (run k r2).regs x = r2.regs x) ∧
         (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
         ∀ j < k, DynOpAgree (run j r1) (run j r2) := by
  simp only [compile, codeLenP] at hseg1 hseg2 ⊢
  obtain ⟨k1, pc1a, pc1b, mem1a, mem1b, fr1a, fr1b, prog1a, prog1b, dyn1⟩ :=
    ih1 r1 r2 hmem hseg1.append_left hseg2.append_left
  have hseg1' : SegmentAt (run k1 r1).program (run k1 r1).pc (compile p2 (run k1 r1).pc sb) := by
    rw [prog1a, pc1a]
    have h := hseg1.append_right
    rw [compile_length] at h
    exact h
  have hseg2' : SegmentAt (run k1 r2).program (run k1 r2).pc (compile p2 (run k1 r2).pc sb) := by
    rw [prog1b, pc1b]
    have h := hseg2.append_right
    rw [compile_length] at h
    exact h
  have hmem' : (run k1 r1).mem = (run k1 r2).mem := by rw [mem1a, mem1b, hmem]
  obtain ⟨k2, pc2a, pc2b, mem2a, mem2b, fr2a, fr2b, prog2a, prog2b, dyn2⟩ :=
    ih2 (run k1 r1) (run k1 r2) hmem' hseg1' hseg2'
  have hrun1 : run (k1 + k2) r1 = run k2 (run k1 r1) := run_add k1 k2 r1
  have hrun2 : run (k1 + k2) r2 = run k2 (run k1 r2) := run_add k1 k2 r2
  refine ⟨k1 + k2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun1, pc2a, pc1a]; omega
  · rw [hrun2, pc2b, pc1b]; omega
  · rw [hrun1, mem2a, mem1a]
    change p2.eval (p1.eval (bankAsStore r1.mem)) =
      (p1.seq p2).eval (bankAsStore r1.mem)
    rw [eval_seq]
  · rw [hrun2, mem2b, mem1b]
    change p2.eval (p1.eval (bankAsStore r2.mem)) =
      (p1.seq p2).eval (bankAsStore r2.mem)
    rw [eval_seq]
  · intro x hx; rw [hrun1, fr2a x hx, fr1a x hx]
  · intro x hx; rw [hrun2, fr2b x hx, fr1b x hx]
  · rw [hrun1, prog2a, prog1a]
  · rw [hrun2, prog2b, prog1b]
  · intro j hj
    rcases Nat.lt_or_ge j k1 with hj1 | hj1
    · exact dyn1 j hj1
    · obtain ⟨i, hieq⟩ : ∃ i, j = k1 + i := ⟨j - k1, by omega⟩
      rw [hieq, run_add k1 i r1, run_add k1 i r2]
      exact dyn2 i (by omega)

/-- A two-run companion to `compileScanList_exec`. `scanList`'s unrolling
    is straight-line code (no jump/branch), so — unlike `forN` — the two runs' `pc`s never need a
    shared anchor: each element writes `mem r ← x` via the same literal constants `r`/`x` on both
    sides (hence trivially `DynOpAgree`-equal, no register-value assumption needed from the
    caller), then defers to `ihbody_tworun` for the body and to the induction hypothesis for the
    tail. Mirrors `compileScanList_exec`'s own induction, doubled. -/
lemma compileScanList_exec_tworun (body : Program) (r sb : ℕ)
    (ihbody_tworun : ∀ (sb' : ℕ) (r1 r2 : RAM), r1.mem = r2.mem →
      SegmentAt r1.program r1.pc (compile body r1.pc sb') →
      SegmentAt r2.program r2.pc (compile body r2.pc sb') →
      ∃ k, (run k r1).pc = r1.pc + codeLenP body ∧ (run k r2).pc = r2.pc + codeLenP body ∧
           (run k r1).mem = Program.eval body r1.mem ∧ (run k r2).mem = Program.eval body r2.mem ∧
           (∀ x, x < sb' → (run k r1).regs x = r1.regs x) ∧
           (∀ x, x < sb' → (run k r2).regs x = r2.regs x) ∧
           (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
           ∀ j < k, DynOpAgree (run j r1) (run j r2)) :
    ∀ (xs : List ℕ) (r1 r2 : RAM), r1.mem = r2.mem →
      SegmentAt r1.program r1.pc (compileScanList xs r body r1.pc sb) →
      SegmentAt r2.program r2.pc (compileScanList xs r body r2.pc sb) →
      ∃ k, (run k r1).pc = r1.pc + xs.length * (3 + codeLenP body) ∧
           (run k r2).pc = r2.pc + xs.length * (3 + codeLenP body) ∧
           (run k r1).mem = scanListEval body xs r r1.mem ∧
           (run k r2).mem = scanListEval body xs r r2.mem ∧
           (∀ x, x < sb → (run k r1).regs x = r1.regs x) ∧
           (∀ x, x < sb → (run k r2).regs x = r2.regs x) ∧
           (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
           ∀ j < k, DynOpAgree (run j r1) (run j r2) := by
  intro xs
  induction xs with
  | nil =>
      intro r1 r2 _ _ _
      exact ⟨0, by simp, by simp,
        by
          simp only [run_zero]
          change bankAsStore r1.mem = scanListEval body [] r (bankAsStore r1.mem)
          simp only [scanListEval_nil],
        by
          simp only [run_zero]
          change bankAsStore r2.mem = scanListEval body [] r (bankAsStore r2.mem)
          simp only [scanListEval_nil],
        fun x _ => rfl, fun x _ => rfl, rfl, rfl,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons x tail ih =>
      intro r1 r2 hmem hseg1 hseg2
      simp only [compileScanList] at hseg1 hseg2
      rw [List.append_assoc] at hseg1 hseg2
      have segW1 : SegmentAt r1.program r1.pc
          [Instruction.loadImm sb r, Instruction.loadImm (sb + 1) x,
           Instruction.store (sb + 1) sb] := hseg1.append_left
      have segW2 : SegmentAt r2.program r2.pc
          [Instruction.loadImm sb r, Instruction.loadImm (sb + 1) x,
           Instruction.store (sb + 1) sb] := hseg2.append_left
      have hc0_1 : r1.current = Instruction.loadImm sb r := by
        have := current_of_segment 0 segW1 (by simp) r1 rfl rfl; simpa using this
      have hc0_2 : r2.current = Instruction.loadImm sb r := by
        have := current_of_segment 0 segW2 (by simp) r2 rfl rfl; simpa using this
      obtain ⟨w0regs1, w0pc1, w0mem1, w0prog1, w0fr1⟩ := step_loadImm r1 sb r hc0_1
      obtain ⟨w0regs2, w0pc2, w0mem2, w0prog2, w0fr2⟩ := step_loadImm r2 sb r hc0_2
      have hc1_1 : (step r1).current = Instruction.loadImm (sb + 1) x := by
        have := current_of_segment 1 segW1 (by simp) (step r1) w0pc1 w0prog1; simpa using this
      have hc1_2 : (step r2).current = Instruction.loadImm (sb + 1) x := by
        have := current_of_segment 1 segW2 (by simp) (step r2) w0pc2 w0prog2; simpa using this
      obtain ⟨w1regs1, w1pc1, w1mem1, w1prog1, w1fr1⟩ := step_loadImm (step r1) (sb + 1) x hc1_1
      obtain ⟨w1regs2, w1pc2, w1mem2, w1prog2, w1fr2⟩ := step_loadImm (step r2) (sb + 1) x hc1_2
      have hpc2_1 : (step (step r1)).pc = r1.pc + 2 := by rw [w1pc1, w0pc1]
      have hpc2_2 : (step (step r2)).pc = r2.pc + 2 := by rw [w1pc2, w0pc2]
      have hprog2_1 : (step (step r1)).program = r1.program := by rw [w1prog1, w0prog1]
      have hprog2_2 : (step (step r2)).program = r2.program := by rw [w1prog2, w0prog2]
      have hc2_1 : (step (step r1)).current = Instruction.store (sb + 1) sb := by
        have := current_of_segment 2 segW1 (by simp) (step (step r1)) hpc2_1 hprog2_1
        simpa using this
      have hc2_2 : (step (step r2)).current = Instruction.store (sb + 1) sb := by
        have := current_of_segment 2 segW2 (by simp) (step (step r2)) hpc2_2 hprog2_2
        simpa using this
      obtain ⟨w2mem1, w2pc1, w2regs1, w2prog1⟩ := step_store (step (step r1)) (sb + 1) sb hc2_1
      obtain ⟨w2mem2, w2pc2, w2regs2, w2prog2⟩ := step_store (step (step r2)) (sb + 1) sb hc2_2
      have hstep3_1 : run 3 r1 = step (step (step r1)) := rfl
      have hstep3_2 : run 3 r2 = step (step (step r2)) := rfl
      have h3pc1 : (run 3 r1).pc = r1.pc + 3 := by rw [hstep3_1, w2pc1, w1pc1, w0pc1]
      have h3pc2 : (run 3 r2).pc = r2.pc + 3 := by rw [hstep3_2, w2pc2, w1pc2, w0pc2]
      have h3prog1 : (run 3 r1).program = r1.program := by
        rw [hstep3_1, w2prog1, w1prog1, w0prog1]
      have h3prog2 : (run 3 r2).program = r2.program := by
        rw [hstep3_2, w2prog2, w1prog2, w0prog2]
      have h3mem1 : (run 3 r1).mem = writeReg r1.mem r x := by
        rw [hstep3_1, w2mem1, w1regs1, w1fr1 sb (by omega), w0regs1, w1mem1, w0mem1,
          bankWrite_eq_writeReg]
      have h3mem2 : (run 3 r2).mem = writeReg r2.mem r x := by
        rw [hstep3_2, w2mem2, w1regs2, w1fr2 sb (by omega), w0regs2, w1mem2, w0mem2,
          bankWrite_eq_writeReg]
      have h3fr1 : ∀ y, y < sb → (run 3 r1).regs y = r1.regs y := by
        intro y hy; rw [hstep3_1, w2regs1, w1fr1 y (by omega), w0fr1 y (by omega)]
      have h3fr2 : ∀ y, y < sb → (run 3 r2).regs y = r2.regs y := by
        intro y hy; rw [hstep3_2, w2regs2, w1fr2 y (by omega), w0fr2 y (by omega)]
      have hmem3 : (run 3 r1).mem = (run 3 r2).mem := by rw [h3mem1, h3mem2, hmem]
      have segB1 : SegmentAt (run 3 r1).program (run 3 r1).pc
          (compile body (run 3 r1).pc (sb + 2)) := by
        rw [h3prog1, h3pc1]; simpa using hseg1.append_right.append_left
      have segB2 : SegmentAt (run 3 r2).program (run 3 r2).pc
          (compile body (run 3 r2).pc (sb + 2)) := by
        rw [h3prog2, h3pc2]; simpa using hseg2.append_right.append_left
      obtain ⟨kb, bpc1, bpc2, bmem1, bmem2, bfr1, bfr2, bprog1, bprog2, bdyn⟩ :=
        ihbody_tworun (sb + 2) (run 3 r1) (run 3 r2) hmem3 segB1 segB2
      have segT1 : SegmentAt (run kb (run 3 r1)).program (run kb (run 3 r1)).pc
          (compileScanList tail r body (run kb (run 3 r1)).pc sb) := by
        rw [bprog1, h3prog1, bpc1, h3pc1]
        have hT := hseg1.append_right.append_right
        rw [compile_length] at hT; simpa using hT
      have segT2 : SegmentAt (run kb (run 3 r2)).program (run kb (run 3 r2)).pc
          (compileScanList tail r body (run kb (run 3 r2)).pc sb) := by
        rw [bprog2, h3prog2, bpc2, h3pc2]
        have hT := hseg2.append_right.append_right
        rw [compile_length] at hT; simpa using hT
      obtain ⟨kt, tpc1, tpc2, tmem1, tmem2, tfr1, tfr2, tprog1, tprog2, tdyn⟩ :=
        ih (run kb (run 3 r1)) (run kb (run 3 r2)) (by rw [bmem1, bmem2, hmem3]) segT1 segT2
      have hrun1 : run (3 + kb + kt) r1 = run kt (run kb (run 3 r1)) := by rw [run_add, run_add]
      have hrun2 : run (3 + kb + kt) r2 = run kt (run kb (run 3 r2)) := by rw [run_add, run_add]
      refine ⟨3 + kb + kt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun1, tpc1, bpc1, h3pc1]; simp only [List.length_cons]; rw [Nat.succ_mul]; omega
      · rw [hrun2, tpc2, bpc2, h3pc2]; simp only [List.length_cons]; rw [Nat.succ_mul]; omega
      · rw [hrun1, tmem1, bmem1, h3mem1]
        change scanListEval body tail r (body.eval (writeReg (bankAsStore r1.mem) r x)) =
          scanListEval body (x :: tail) r (bankAsStore r1.mem)
        rw [scanListEval_cons]
      · rw [hrun2, tmem2, bmem2, h3mem2]
        change scanListEval body tail r (body.eval (writeReg (bankAsStore r2.mem) r x)) =
          scanListEval body (x :: tail) r (bankAsStore r2.mem)
        rw [scanListEval_cons]
      · intro y hy; rw [hrun1, tfr1 y hy, bfr1 y (by omega), h3fr1 y hy]
      · intro y hy; rw [hrun2, tfr2 y hy, bfr2 y (by omega), h3fr2 y hy]
      · rw [hrun1, tprog1, bprog1, h3prog1]
      · rw [hrun2, tprog2, bprog2, h3prog2]
      · intro j hj
        rcases Nat.lt_or_ge j 3 with hj0 | hj0
        · interval_cases j
          · simp only [run_zero]
            refine ⟨hmem, ?_⟩
            simp only [hc0_1]; exact hc0_2
          · rw [show run 1 r1 = step r1 from rfl, show run 1 r2 = step r2 from rfl]
            refine ⟨by rw [w0mem1, w0mem2, hmem], ?_⟩
            simp only [hc1_1]; exact hc1_2
          · rw [show run 2 r1 = step (step r1) from rfl, show run 2 r2 = step (step r2) from rfl]
            refine ⟨by rw [w1mem1, w1mem2, w0mem1, w0mem2, hmem], ?_⟩
            simp only [hc2_1]
            exact ⟨hc2_2, by rw [w1fr1 sb (by omega), w1fr2 sb (by omega), w0regs1, w0regs2],
              by rw [w1regs1, w1regs2]⟩
        rcases Nat.lt_or_ge j (3 + kb) with hj1 | hj1
        · obtain ⟨i, hieq⟩ : ∃ i, j = 3 + i := ⟨j - 3, by omega⟩
          rw [hieq, show run (3 + i) r1 = run i (run 3 r1) from run_add 3 i r1,
            show run (3 + i) r2 = run i (run 3 r2) from run_add 3 i r2]
          exact bdyn i (by omega)
        · obtain ⟨i, hieq⟩ : ∃ i, j = 3 + kb + i := ⟨j - (3 + kb), by omega⟩
          rw [hieq,
            show run (3 + kb + i) r1 = run i (run kb (run 3 r1)) from by
              rw [show 3 + kb + i = 3 + (kb + i) from by omega, run_add, run_add],
            show run (3 + kb + i) r2 = run i (run kb (run 3 r2)) from by
              rw [show 3 + kb + i = 3 + (kb + i) from by omega, run_add, run_add]]
          exact tdyn i (by omega)

/-- A two-run companion to `compileLookupIters_exec`. Each pair's compiled
    block reads `keyReg` (never writes it) and branches on `regs keyReg = k`; since `keyReg` here
    always holds `.mem kReg` from the caller's shared-`.mem` prologue, the two runs' `regs keyReg`
    values agree (`hkeyeq`, threaded as an invariant since nothing in this block ever writes
    `keyReg`) and hence decide the branch identically — even though the branch/jump *targets*
    themselves are the pc-dependent literals `r1.pc+4`/`r2.pc+4` etc. that `DynOpAgree`'s
    existential leaves unconstrained. A single `by_cases` on that shared decision (bundled into
    `hp5`) drives both runs' four-step trace at once. -/
lemma compileLookupIters_exec_tworun (keyReg resReg sb : ℕ)
    (hkey : keyReg < sb + 3) (hres : resReg < sb + 3) (hkr : keyReg ≠ resReg) :
    ∀ (ps : List (ℕ × ℕ)) (r1 r2 : RAM), r1.mem = r2.mem →
      r1.regs keyReg = r2.regs keyReg →
      SegmentAt r1.program r1.pc (compileLookupIters ps keyReg resReg sb r1.pc) →
      SegmentAt r2.program r2.pc (compileLookupIters ps keyReg resReg sb r2.pc) →
      ∃ k, (run k r1).pc = r1.pc + 5 * ps.length ∧ (run k r2).pc = r2.pc + 5 * ps.length ∧
           (run k r1).mem = r1.mem ∧ (run k r2).mem = r2.mem ∧
           (run k r1).regs resReg = lookupFold ps (r1.regs keyReg) (r1.regs resReg) ∧
           (run k r2).regs resReg = lookupFold ps (r2.regs keyReg) (r2.regs resReg) ∧
           (∀ y, y < sb + 3 → y ≠ resReg → (run k r1).regs y = r1.regs y) ∧
           (∀ y, y < sb + 3 → y ≠ resReg → (run k r2).regs y = r2.regs y) ∧
           (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
           ∀ j < k, DynOpAgree (run j r1) (run j r2) := by
  intro ps
  induction ps with
  | nil =>
      intro r1 r2 _ _ _ _
      exact ⟨0, by simp, by simp, rfl, rfl, rfl, rfl, fun y _ _ => rfl, fun y _ _ => rfl, rfl, rfl,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons p rest ih =>
      intro r1 r2 hmem hkeyeq hseg1 hseg2
      obtain ⟨k, v⟩ := p
      simp only [compileLookupIters] at hseg1 hseg2
      have segPair1 : SegmentAt r1.program r1.pc
          [Instruction.loadImm (sb + 3) k, Instruction.setIfEq (sb + 4) keyReg (sb + 3),
           Instruction.branchIfNZ (sb + 4) (r1.pc + 4), Instruction.jump (r1.pc + 5),
           Instruction.loadImm resReg v] := hseg1.append_left
      have segPair2 : SegmentAt r2.program r2.pc
          [Instruction.loadImm (sb + 3) k, Instruction.setIfEq (sb + 4) keyReg (sb + 3),
           Instruction.branchIfNZ (sb + 4) (r2.pc + 4), Instruction.jump (r2.pc + 5),
           Instruction.loadImm resReg v] := hseg2.append_left
      have hc0_1 : r1.current = Instruction.loadImm (sb + 3) k := by
        have := current_of_segment 0 segPair1 (by simp) r1 rfl rfl; simpa using this
      have hc0_2 : r2.current = Instruction.loadImm (sb + 3) k := by
        have := current_of_segment 0 segPair2 (by simp) r2 rfl rfl; simpa using this
      obtain ⟨s0regs1, s0pc1, s0mem1, s0prog1, s0fr1⟩ := step_loadImm r1 (sb + 3) k hc0_1
      obtain ⟨s0regs2, s0pc2, s0mem2, s0prog2, s0fr2⟩ := step_loadImm r2 (sb + 3) k hc0_2
      have hc1_1 : (step r1).current = Instruction.setIfEq (sb + 4) keyReg (sb + 3) := by
        have := current_of_segment 1 segPair1 (by simp) (step r1) s0pc1 s0prog1; simpa using this
      have hc1_2 : (step r2).current = Instruction.setIfEq (sb + 4) keyReg (sb + 3) := by
        have := current_of_segment 1 segPair2 (by simp) (step r2) s0pc2 s0prog2; simpa using this
      obtain ⟨s1regs1, s1pc1, s1mem1, s1prog1, s1fr1⟩ :=
        step_setIfEq (step r1) (sb + 4) keyReg (sb + 3) hc1_1
      obtain ⟨s1regs2, s1pc2, s1mem2, s1prog2, s1fr2⟩ :=
        step_setIfEq (step r2) (sb + 4) keyReg (sb + 3) hc1_2
      have hflag1 : (step (step r1)).regs (sb + 4) = (if r1.regs keyReg = k then 1 else 0) := by
        rw [s1regs1, s0fr1 keyReg (by omega), s0regs1]
      have hflag2 : (step (step r2)).regs (sb + 4) = (if r2.regs keyReg = k then 1 else 0) := by
        rw [s1regs2, s0fr2 keyReg (by omega), s0regs2]
      have hp2pc1 : (step (step r1)).pc = r1.pc + 2 := by rw [s1pc1, s0pc1]
      have hp2pc2 : (step (step r2)).pc = r2.pc + 2 := by rw [s1pc2, s0pc2]
      have hp2prog1 : (step (step r1)).program = r1.program := by rw [s1prog1, s0prog1]
      have hp2prog2 : (step (step r2)).program = r2.program := by rw [s1prog2, s0prog2]
      have hc2_1 : (step (step r1)).current = Instruction.branchIfNZ (sb + 4) (r1.pc + 4) := by
        have := current_of_segment 2 segPair1 (by simp) (step (step r1)) hp2pc1 hp2prog1
        simpa using this
      have hc2_2 : (step (step r2)).current = Instruction.branchIfNZ (sb + 4) (r2.pc + 4) := by
        have := current_of_segment 2 segPair2 (by simp) (step (step r2)) hp2pc2 hp2prog2
        simpa using this
      obtain ⟨brPc1, brMem1, brRegs1, brProg1⟩ :=
        step_branchIfNZ (step (step r1)) (sb + 4) (r1.pc + 4) hc2_1
      obtain ⟨brPc2, brMem2, brRegs2, brProg2⟩ :=
        step_branchIfNZ (step (step r2)) (sb + 4) (r2.pc + 4) hc2_2
      have s3mem1 : (step (step (step r1))).mem = r1.mem := by rw [brMem1, s1mem1, s0mem1]
      have s3mem2 : (step (step (step r2))).mem = r2.mem := by rw [brMem2, s1mem2, s0mem2]
      have s3prog1 : (step (step (step r1))).program = r1.program := by
        rw [brProg1, s1prog1, s0prog1]
      have s3prog2 : (step (step (step r2))).program = r2.program := by
        rw [brProg2, s1prog2, s0prog2]
      have s3res1 : (step (step (step r1))).regs resReg = r1.regs resReg := by
        rw [brRegs1, s1fr1 resReg (by omega), s0fr1 resReg (by omega)]
      have s3res2 : (step (step (step r2))).regs resReg = r2.regs resReg := by
        rw [brRegs2, s1fr2 resReg (by omega), s0fr2 resReg (by omega)]
      have s3fr1 : ∀ y, y < sb + 3 → y ≠ resReg → (step (step (step r1))).regs y = r1.regs y := by
        intro y hy hyr; rw [brRegs1, s1fr1 y (by omega), s0fr1 y (by omega)]
      have s3fr2 : ∀ y, y < sb + 3 → y ≠ resReg → (step (step (step r2))).regs y = r2.regs y := by
        intro y hy hyr; rw [brRegs2, s1fr2 y (by omega), s0fr2 y (by omega)]
      have hp5 : (run 4 r1).pc = r1.pc + 5 ∧ (run 4 r2).pc = r2.pc + 5 ∧
          (run 4 r1).mem = r1.mem ∧ (run 4 r2).mem = r2.mem ∧
          (run 4 r1).regs resReg = (if r1.regs keyReg = k then v else r1.regs resReg) ∧
          (run 4 r2).regs resReg = (if r2.regs keyReg = k then v else r2.regs resReg) ∧
          (∀ y, y < sb + 3 → y ≠ resReg → (run 4 r1).regs y = r1.regs y) ∧
          (∀ y, y < sb + 3 → y ≠ resReg → (run 4 r2).regs y = r2.regs y) ∧
          (run 4 r1).program = r1.program ∧ (run 4 r2).program = r2.program ∧
          ∀ j < 4, DynOpAgree (run j r1) (run j r2) := by
        have hrun4_1 : run 4 r1 = step (step (step (step r1))) := rfl
        have hrun4_2 : run 4 r2 = step (step (step (step r2))) := rfl
        by_cases hkk : r1.regs keyReg = k
        · have hkk2 : r2.regs keyReg = k := hkeyeq.symm.trans hkk
          have hflag1' : (step (step r1)).regs (sb + 4) = 1 := by rw [hflag1, ite_eq_left hkk]
          have hflag2' : (step (step r2)).regs (sb + 4) = 1 := by rw [hflag2, ite_eq_left hkk2]
          have hs3pc1 : (step (step (step r1))).pc = r1.pc + 4 := by rw [brPc1, hflag1']; simp
          have hs3pc2 : (step (step (step r2))).pc = r2.pc + 4 := by rw [brPc2, hflag2']; simp
          have hc4_1 : (step (step (step r1))).current = Instruction.loadImm resReg v := by
            have := current_of_segment 4 segPair1 (by simp) (step (step (step r1))) hs3pc1 s3prog1
            simpa using this
          have hc4_2 : (step (step (step r2))).current = Instruction.loadImm resReg v := by
            have := current_of_segment 4 segPair2 (by simp) (step (step (step r2))) hs3pc2 s3prog2
            simpa using this
          obtain ⟨w4regs1, w4pc1, w4mem1, w4prog1, w4fr1⟩ :=
            step_loadImm (step (step (step r1))) resReg v hc4_1
          obtain ⟨w4regs2, w4pc2, w4mem2, w4prog2, w4fr2⟩ :=
            step_loadImm (step (step (step r2))) resReg v hc4_2
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hrun4_1, w4pc1, hs3pc1]
          · rw [hrun4_2, w4pc2, hs3pc2]
          · rw [hrun4_1, w4mem1, s3mem1]
          · rw [hrun4_2, w4mem2, s3mem2]
          · rw [hrun4_1, w4regs1, ite_eq_left hkk]
          · rw [hrun4_2, w4regs2, ite_eq_left hkk2]
          · intro y hy hyr; rw [hrun4_1, w4fr1 y hyr, s3fr1 y hy hyr]
          · intro y hy hyr; rw [hrun4_2, w4fr2 y hyr, s3fr2 y hy hyr]
          · rw [hrun4_1, w4prog1, s3prog1]
          · rw [hrun4_2, w4prog2, s3prog2]
          · intro j hj
            interval_cases j
            · simp only [run_zero]
              refine ⟨hmem, ?_⟩; simp only [hc0_1]; exact hc0_2
            · rw [show run 1 r1 = step r1 from rfl, show run 1 r2 = step r2 from rfl]
              refine ⟨by rw [s0mem1, s0mem2, hmem], ?_⟩
              simp only [hc1_1]
              exact ⟨hc1_2, by rw [s0fr1 keyReg (by omega), s0fr2 keyReg (by omega)]; exact hkeyeq,
                by rw [s0regs1, s0regs2]⟩
            · rw [show run 2 r1 = step (step r1) from rfl, show run 2 r2 = step (step r2) from rfl]
              refine ⟨by rw [s1mem1, s1mem2, s0mem1, s0mem2, hmem], ?_⟩
              simp only [hc2_1]
              exact ⟨⟨r2.pc + 4, hc2_2⟩, by rw [hflag1, hflag2, hkeyeq]⟩
            · rw [show run 3 r1 = step (step (step r1)) from rfl,
                show run 3 r2 = step (step (step r2)) from rfl]
              refine ⟨by rw [s3mem1, s3mem2, hmem], ?_⟩
              simp only [hc4_1]; exact hc4_2
        · have hkk2 : r2.regs keyReg ≠ k := fun h => hkk (hkeyeq.trans h)
          have hflag1' : (step (step r1)).regs (sb + 4) = 0 := by rw [hflag1, ite_eq_right hkk]
          have hflag2' : (step (step r2)).regs (sb + 4) = 0 := by rw [hflag2, ite_eq_right hkk2]
          have hs3pc1 : (step (step (step r1))).pc = r1.pc + 2 + 1 := by
            rw [brPc1, hflag1', hp2pc1]; simp
          have hs3pc2 : (step (step (step r2))).pc = r2.pc + 2 + 1 := by
            rw [brPc2, hflag2', hp2pc2]; simp
          have hc3_1 : (step (step (step r1))).current = Instruction.jump (r1.pc + 5) := by
            have := current_of_segment 3 segPair1 (by simp) (step (step (step r1))) hs3pc1 s3prog1
            simpa using this
          have hc3_2 : (step (step (step r2))).current = Instruction.jump (r2.pc + 5) := by
            have := current_of_segment 3 segPair2 (by simp) (step (step (step r2))) hs3pc2 s3prog2
            simpa using this
          obtain ⟨j3pc1, j3mem1, j3regs1, j3prog1⟩ := step_jump (step (step (step r1))) _ hc3_1
          obtain ⟨j3pc2, j3mem2, j3regs2, j3prog2⟩ := step_jump (step (step (step r2))) _ hc3_2
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hrun4_1, j3pc1]
          · rw [hrun4_2, j3pc2]
          · rw [hrun4_1, j3mem1, s3mem1]
          · rw [hrun4_2, j3mem2, s3mem2]
          · rw [hrun4_1, j3regs1, s3res1, ite_eq_right hkk]
          · rw [hrun4_2, j3regs2, s3res2, ite_eq_right hkk2]
          · intro y hy hyr; rw [hrun4_1, j3regs1, s3fr1 y hy hyr]
          · intro y hy hyr; rw [hrun4_2, j3regs2, s3fr2 y hy hyr]
          · rw [hrun4_1, j3prog1, s3prog1]
          · rw [hrun4_2, j3prog2, s3prog2]
          · intro j hj
            interval_cases j
            · simp only [run_zero]
              refine ⟨hmem, ?_⟩; simp only [hc0_1]; exact hc0_2
            · rw [show run 1 r1 = step r1 from rfl, show run 1 r2 = step r2 from rfl]
              refine ⟨by rw [s0mem1, s0mem2, hmem], ?_⟩
              simp only [hc1_1]
              exact ⟨hc1_2, by rw [s0fr1 keyReg (by omega), s0fr2 keyReg (by omega)]; exact hkeyeq,
                by rw [s0regs1, s0regs2]⟩
            · rw [show run 2 r1 = step (step r1) from rfl, show run 2 r2 = step (step r2) from rfl]
              refine ⟨by rw [s1mem1, s1mem2, s0mem1, s0mem2, hmem], ?_⟩
              simp only [hc2_1]
              exact ⟨⟨r2.pc + 4, hc2_2⟩, by rw [hflag1, hflag2, hkeyeq]⟩
            · rw [show run 3 r1 = step (step (step r1)) from rfl,
                show run 3 r2 = step (step (step r2)) from rfl]
              refine ⟨by rw [s3mem1, s3mem2, hmem], ?_⟩
              simp only [hc3_1]; exact ⟨r2.pc + 5, hc3_2⟩
      obtain ⟨hp5pc1, hp5pc2, hp5mem1, hp5mem2, hp5res1, hp5res2, hp5fr1, hp5fr2, hp5prog1,
          hp5prog2, hp5dyn⟩ := hp5
      have segRest1 : SegmentAt (run 4 r1).program (run 4 r1).pc
          (compileLookupIters rest keyReg resReg sb (run 4 r1).pc) := by
        rw [hp5prog1, hp5pc1]; simpa using hseg1.append_right
      have segRest2 : SegmentAt (run 4 r2).program (run 4 r2).pc
          (compileLookupIters rest keyReg resReg sb (run 4 r2).pc) := by
        rw [hp5prog2, hp5pc2]; simpa using hseg2.append_right
      have hmem4 : (run 4 r1).mem = (run 4 r2).mem := by rw [hp5mem1, hp5mem2, hmem]
      have hkeyeq4 : (run 4 r1).regs keyReg = (run 4 r2).regs keyReg := by
        rw [hp5fr1 keyReg (by omega) hkr, hp5fr2 keyReg (by omega) hkr]; exact hkeyeq
      obtain ⟨kr, rpc1, rpc2, rmem1, rmem2, rres1, rres2, rfr1, rfr2, rprog1, rprog2, rdyn⟩ :=
        ih (run 4 r1) (run 4 r2) hmem4 hkeyeq4 segRest1 segRest2
      have hrun1 : run (4 + kr) r1 = run kr (run 4 r1) := run_add 4 kr r1
      have hrun2 : run (4 + kr) r2 = run kr (run 4 r2) := run_add 4 kr r2
      refine ⟨4 + kr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun1, rpc1, hp5pc1]; simp only [List.length_cons]; rw [Nat.mul_succ]; omega
      · rw [hrun2, rpc2, hp5pc2]; simp only [List.length_cons]; rw [Nat.mul_succ]; omega
      · rw [hrun1, rmem1, hp5mem1]
      · rw [hrun2, rmem2, hp5mem2]
      · rw [hrun1, rres1, hp5fr1 keyReg (by omega) hkr, hp5res1]; simp only [lookupFold]
      · rw [hrun2, rres2, hp5fr2 keyReg (by omega) hkr, hp5res2]; simp only [lookupFold]
      · intro y hy hyr; rw [hrun1, rfr1 y hy hyr, hp5fr1 y hy hyr]
      · intro y hy hyr; rw [hrun2, rfr2 y hy hyr, hp5fr2 y hy hyr]
      · rw [hrun1, rprog1, hp5prog1]
      · rw [hrun2, rprog2, hp5prog2]
      · intro j hj
        rcases Nat.lt_or_ge j 4 with hj0 | hj0
        · exact hp5dyn j hj0
        · obtain ⟨i, hieq⟩ : ∃ i, j = 4 + i := ⟨j - 4, by omega⟩
          rw [hieq, show run (4 + i) r1 = run i (run 4 r1) from run_add 4 i r1,
            show run (4 + i) r2 = run i (run 4 r2) from run_add 4 i r2]
          exact rdyn i (by omega)

/-- The two-run companion to `compile_exec` itself, obtained by
    structural induction on `p`. `.seq` delegates entirely to `seq_exec_tworun` (applying the
    induction hypotheses at the outer `sb`); `.forN`/`.scanList`/`.lookup` delegate their loop
    core to `forN_loop_tworun`/`compileScanList_exec_tworun`/`compileLookupIters_exec_tworun`,
    doubling only the straight-line prologue/epilogue bookkeeping around each; `.assign`/
    `.assignInd`/`.ifNZ` double `compile_exec`'s own bookkeeping directly. No cost accounting
    (`k + 3 ≤ 8 * cost`) is carried, unlike `compile_exec` — this companion is Phase B's transfer
    vehicle for `DynamicOperandsLe`, not the runtime-cost bound, which the standalone-run witness
    already supplies for the compiled block being embedded. -/
lemma compile_exec_tworun : ∀ (p : Program) (sb : ℕ) (r1 r2 : RAM), r1.mem = r2.mem →
    SegmentAt r1.program r1.pc (compile p r1.pc sb) →
    SegmentAt r2.program r2.pc (compile p r2.pc sb) →
    ∃ k, (run k r1).pc = r1.pc + codeLenP p ∧ (run k r2).pc = r2.pc + codeLenP p ∧
         (run k r1).mem = Program.eval p r1.mem ∧ (run k r2).mem = Program.eval p r2.mem ∧
         (∀ x, x < sb → (run k r1).regs x = r1.regs x) ∧
         (∀ x, x < sb → (run k r2).regs x = r2.regs x) ∧
         (run k r1).program = r1.program ∧ (run k r2).program = r2.program ∧
         ∀ j < k, DynOpAgree (run j r1) (run j r2) := by
  intro p
  induction p with
  | skip =>
      intro sb r1 r2 hmem _ _
      exact ⟨0, by simp [codeLenP], by simp [codeLenP],
        by
          simp only [run_zero]
          change bankAsStore r1.mem = Program.skip.eval (bankAsStore r1.mem)
          simp only [eval_skip],
        by
          simp only [run_zero]
          change bankAsStore r2.mem = Program.skip.eval (bankAsStore r2.mem)
          simp only [eval_skip],
        fun x _ => rfl, fun x _ => rfl, rfl, rfl,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | assign r e =>
      intro sb r1 r2 hmem hseg1 hseg2
      simp only [compile] at hseg1 hseg2
      obtain ⟨k1, pc1a, pc1b, rd1a, rd1b, mem1a, mem1b, fr1a, fr1b, prog1a, prog1b, dyn1⟩ :=
        compileExpr_exec_tworun e sb (sb + 1) (by omega) r1 r2 hmem hseg1.append_left
          hseg2.append_left
      have segtail1 : SegmentAt (run k1 r1).program (run k1 r1).pc
          [Instruction.loadImm (sb + 1) r, Instruction.store sb (sb + 1)] := by
        rw [prog1a, pc1a]; exact hseg1.append_right
      have segtail2 : SegmentAt (run k1 r2).program (run k1 r2).pc
          [Instruction.loadImm (sb + 1) r, Instruction.store sb (sb + 1)] := by
        rw [prog1b, pc1b]; exact hseg2.append_right
      have hcur0_1 : (run k1 r1).current = Instruction.loadImm (sb + 1) r := by
        have := current_of_segment 0 segtail1 (by simp) (run k1 r1) rfl rfl; simpa using this
      have hcur0_2 : (run k1 r2).current = Instruction.loadImm (sb + 1) r := by
        have := current_of_segment 0 segtail2 (by simp) (run k1 r2) rfl rfl; simpa using this
      obtain ⟨l0regs1, l0pc1, l0mem1, l0prog1, l0fr1⟩ := step_loadImm (run k1 r1) (sb + 1) r hcur0_1
      obtain ⟨l0regs2, l0pc2, l0mem2, l0prog2, l0fr2⟩ := step_loadImm (run k1 r2) (sb + 1) r hcur0_2
      have hcur1_1 : (step (run k1 r1)).current = Instruction.store sb (sb + 1) := by
        have := current_of_segment 1 segtail1 (by simp) (step (run k1 r1)) l0pc1 l0prog1
        simpa using this
      have hcur1_2 : (step (run k1 r2)).current = Instruction.store sb (sb + 1) := by
        have := current_of_segment 1 segtail2 (by simp) (step (run k1 r2)) l0pc2 l0prog2
        simpa using this
      obtain ⟨s1mem1, s1pc1, s1regs1, s1prog1⟩ := step_store (step (run k1 r1)) sb (sb + 1) hcur1_1
      obtain ⟨s1mem2, s1pc2, s1regs2, s1prog2⟩ := step_store (step (run k1 r2)) sb (sb + 1) hcur1_2
      have hrun1 : run (k1 + 2) r1 = step (step (run k1 r1)) := by
        rw [show k1 + 2 = k1 + 1 + 1 from rfl, run_succ_right, run_succ_right]
      have hrun2 : run (k1 + 2) r2 = step (step (run k1 r2)) := by
        rw [show k1 + 2 = k1 + 1 + 1 from rfl, run_succ_right, run_succ_right]
      refine ⟨k1 + 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun1, s1pc1, l0pc1, pc1a, compileExpr_length]; simp only [codeLenP]; omega
      · rw [hrun2, s1pc2, l0pc2, pc1b, compileExpr_length]; simp only [codeLenP]; omega
      · rw [hrun1, s1mem1, l0regs1, l0fr1 sb (by omega), rd1a, l0mem1, mem1a,
          bankWrite_eq_writeReg]
        change writeReg (bankAsStore r1.mem) r (e.eval (bankAsStore r1.mem)) =
          (Program.assign r e).eval (bankAsStore r1.mem)
        rw [eval_assign]
      · rw [hrun2, s1mem2, l0regs2, l0fr2 sb (by omega), rd1b, l0mem2, mem1b,
          bankWrite_eq_writeReg]
        change writeReg (bankAsStore r2.mem) r (e.eval (bankAsStore r2.mem)) =
          (Program.assign r e).eval (bankAsStore r2.mem)
        rw [eval_assign]
      · intro x hx; rw [hrun1, s1regs1, l0fr1 x (by omega)]; exact fr1a x (by omega) (by omega)
      · intro x hx; rw [hrun2, s1regs2, l0fr2 x (by omega)]; exact fr1b x (by omega) (by omega)
      · rw [hrun1, s1prog1, l0prog1, prog1a]
      · rw [hrun2, s1prog2, l0prog2, prog1b]
      · intro j hj
        rcases Nat.lt_or_ge j k1 with hj1 | hj1
        · exact dyn1 j hj1
        rcases Nat.lt_or_ge j (k1 + 1) with hj2 | hj2
        · have hjeq : j = k1 := by omega
          subst hjeq
          refine ⟨by rw [mem1a, mem1b, hmem], ?_⟩
          simp only [hcur0_1]; exact hcur0_2
        · have hjeq : j = k1 + 1 := by omega
          subst hjeq
          rw [show run (k1 + 1) r1 = step (run k1 r1) from run_succ_right k1 r1,
            show run (k1 + 1) r2 = step (run k1 r2) from run_succ_right k1 r2]
          refine ⟨by rw [l0mem1, l0mem2, mem1a, mem1b, hmem], ?_⟩
          simp only [hcur1_1]
          exact ⟨hcur1_2, by rw [l0regs1, l0regs2],
            by rw [l0fr1 sb (by omega), l0fr2 sb (by omega), rd1a, rd1b, hmem]⟩
  | assignInd eA eV =>
      intro sb r1 r2 hmem hseg1 hseg2
      simp only [compile] at hseg1 hseg2
      rw [List.append_assoc] at hseg1 hseg2
      obtain ⟨k1, pc1a, pc1b, rdA1, rdA2, mem1a, mem1b, fr1a, fr1b, prog1a, prog1b, dyn1⟩ :=
        compileExpr_exec_tworun eA sb (sb + 2) (by omega) r1 r2 hmem hseg1.append_left
          hseg2.append_left
      have segB1 : SegmentAt (run k1 r1).program (run k1 r1).pc
          (compileExpr eV (sb + 1) (sb + 2)) := by
        rw [prog1a, pc1a]; exact hseg1.append_right.append_left
      have segB2 : SegmentAt (run k1 r2).program (run k1 r2).pc
          (compileExpr eV (sb + 1) (sb + 2)) := by
        rw [prog1b, pc1b]; exact hseg2.append_right.append_left
      obtain ⟨k2, pc2a, pc2b, rdV1, rdV2, mem2a, mem2b, fr2a, fr2b, prog2a, prog2b, dyn2⟩ :=
        compileExpr_exec_tworun eV (sb + 1) (sb + 2) (by omega) (run k1 r1) (run k1 r2)
          (by rw [mem1a, mem1b, hmem]) segB1 segB2
      have segS1 : SegmentAt (run k2 (run k1 r1)).program (run k2 (run k1 r1)).pc
          [Instruction.store (sb + 1) sb] := by
        rw [prog2a, prog1a, pc2a, pc1a]; exact hseg1.append_right.append_right
      have segS2 : SegmentAt (run k2 (run k1 r2)).program (run k2 (run k1 r2)).pc
          [Instruction.store (sb + 1) sb] := by
        rw [prog2b, prog1b, pc2b, pc1b]; exact hseg2.append_right.append_right
      have hcurS1 : (run k2 (run k1 r1)).current = Instruction.store (sb + 1) sb := by
        have := current_of_segment 0 segS1 (by simp) (run k2 (run k1 r1)) rfl rfl; simpa using this
      have hcurS2 : (run k2 (run k1 r2)).current = Instruction.store (sb + 1) sb := by
        have := current_of_segment 0 segS2 (by simp) (run k2 (run k1 r2)) rfl rfl; simpa using this
      obtain ⟨sMem1, sPc1, sRegs1, sProg1⟩ :=
        step_store (run k2 (run k1 r1)) (sb + 1) sb hcurS1
      obtain ⟨sMem2, sPc2, sRegs2, sProg2⟩ :=
        step_store (run k2 (run k1 r2)) (sb + 1) sb hcurS2
      have hrun1 : run (k1 + k2 + 1) r1 = step (run k2 (run k1 r1)) := by
        rw [show k1 + k2 + 1 = k1 + (k2 + 1) from by omega, run_add, run_succ_right]
      have hrun2 : run (k1 + k2 + 1) r2 = step (run k2 (run k1 r2)) := by
        rw [show k1 + k2 + 1 = k1 + (k2 + 1) from by omega, run_add, run_succ_right]
      refine ⟨k1 + k2 + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun1, sPc1, pc2a, pc1a, compileExpr_length, compileExpr_length]
        simp only [codeLenP]; omega
      · rw [hrun2, sPc2, pc2b, pc1b, compileExpr_length, compileExpr_length]
        simp only [codeLenP]; omega
      · rw [hrun1, sMem1, fr2a sb (by omega) (by omega), rdA1, rdV1, mem2a, mem1a,
          bankWrite_eq_writeReg]
        change writeReg (bankAsStore r1.mem) (eA.eval (bankAsStore r1.mem))
          (eV.eval (bankAsStore r1.mem)) =
          (Program.assignInd eA eV).eval (bankAsStore r1.mem)
        rw [eval_assignInd]
      · rw [hrun2, sMem2, fr2b sb (by omega) (by omega), rdA2, rdV2, mem2b, mem1b,
          bankWrite_eq_writeReg]
        change writeReg (bankAsStore r2.mem) (eA.eval (bankAsStore r2.mem))
          (eV.eval (bankAsStore r2.mem)) =
          (Program.assignInd eA eV).eval (bankAsStore r2.mem)
        rw [eval_assignInd]
      · intro x hx; rw [hrun1, sRegs1, fr2a x (by omega) (by omega)]
        exact fr1a x (by omega) (by omega)
      · intro x hx; rw [hrun2, sRegs2, fr2b x (by omega) (by omega)]
        exact fr1b x (by omega) (by omega)
      · rw [hrun1, sProg1, prog2a, prog1a]
      · rw [hrun2, sProg2, prog2b, prog1b]
      · intro j hj
        rcases Nat.lt_or_ge j k1 with hj1 | hj1
        · exact dyn1 j hj1
        rcases Nat.lt_or_ge j (k1 + k2) with hj2 | hj2
        · obtain ⟨i, hieq⟩ : ∃ i, j = k1 + i := ⟨j - k1, by omega⟩
          rw [hieq, run_add k1 i r1, run_add k1 i r2]
          exact dyn2 i (by omega)
        · have hjeq : j = k1 + k2 := by omega
          subst hjeq
          rw [run_add, run_add]
          refine ⟨by rw [mem2a, mem2b, mem1a, mem1b, hmem], ?_⟩
          simp only [hcurS1]
          exact ⟨hcurS2, by rw [fr2a sb (by omega) (by omega), fr2b sb (by omega) (by omega),
              rdA1, rdA2, hmem],
            by rw [rdV1, rdV2, mem1a, mem1b, hmem]⟩
  | seq p1 p2 ih1 ih2 =>
      intro sb r1 r2 hmem hseg1 hseg2
      exact seq_exec_tworun p1 p2 sb (ih1 sb) (ih2 sb) r1 r2 hmem hseg1 hseg2
  | forN n body ihbody =>
      intro sb r1 r2 hmem hseg1 hseg2
      simp only [compile] at hseg1 hseg2
      obtain ⟨k1, pc1a, pc1b, rd1a, rd1b, mem1a, mem1b, fr1a, fr1b, prog1a, prog1b, dyn1⟩ :=
        compileExpr_exec_tworun n (sb + 1) (sb + 3) (by omega) r1 r2 hmem
          hseg1.append_left.append_left hseg2.append_left.append_left
      have seg2_1 : SegmentAt (run k1 r1).program (run k1 r1).pc
          [Instruction.loadImm sb 0, Instruction.loadImm (sb + 2) 1] := by
        rw [prog1a, pc1a]; exact hseg1.append_left.append_right
      have seg2_2 : SegmentAt (run k1 r2).program (run k1 r2).pc
          [Instruction.loadImm sb 0, Instruction.loadImm (sb + 2) 1] := by
        rw [prog1b, pc1b]; exact hseg2.append_left.append_right
      have hcurL0_1 : (run k1 r1).current = Instruction.loadImm sb 0 := by
        have := current_of_segment 0 seg2_1 (by simp) (run k1 r1) rfl rfl; simpa using this
      have hcurL0_2 : (run k1 r2).current = Instruction.loadImm sb 0 := by
        have := current_of_segment 0 seg2_2 (by simp) (run k1 r2) rfl rfl; simpa using this
      obtain ⟨l0regs1, l0pc1, l0mem1, l0prog1, l0fr1⟩ := step_loadImm (run k1 r1) sb 0 hcurL0_1
      obtain ⟨l0regs2, l0pc2, l0mem2, l0prog2, l0fr2⟩ := step_loadImm (run k1 r2) sb 0 hcurL0_2
      have hcurL1_1 : (step (run k1 r1)).current = Instruction.loadImm (sb + 2) 1 := by
        have := current_of_segment 1 seg2_1 (by simp) (step (run k1 r1)) l0pc1 l0prog1
        simpa using this
      have hcurL1_2 : (step (run k1 r2)).current = Instruction.loadImm (sb + 2) 1 := by
        have := current_of_segment 1 seg2_2 (by simp) (step (run k1 r2)) l0pc2 l0prog2
        simpa using this
      obtain ⟨l1regs1, l1pc1, l1mem1, l1prog1, l1fr1⟩ :=
        step_loadImm (step (run k1 r1)) (sb + 2) 1 hcurL1_1
      obtain ⟨l1regs2, l1pc2, l1mem2, l1prog2, l1fr2⟩ :=
        step_loadImm (step (run k1 r2)) (sb + 2) 1 hcurL1_2
      have hsL1 : run (k1 + 2) r1 = step (step (run k1 r1)) := by
        rw [show k1 + 2 = k1 + 1 + 1 from rfl, run_succ_right, run_succ_right]
      have hsL2 : run (k1 + 2) r2 = step (step (run k1 r2)) := by
        rw [show k1 + 2 = k1 + 1 + 1 from rfl, run_succ_right, run_succ_right]
      have hsLpc1 : (step (step (run k1 r1))).pc = r1.pc + codeLenE n + 2 := by
        rw [l1pc1, l0pc1, pc1a, compileExpr_length]
      have hsLpc2 : (step (step (run k1 r2))).pc = r2.pc + codeLenE n + 2 := by
        rw [l1pc2, l0pc2, pc1b, compileExpr_length]
      have hsLprog1 : (step (step (run k1 r1))).program = r1.program := by
        rw [l1prog1, l0prog1, prog1a]
      have hsLprog2 : (step (step (run k1 r2))).program = r2.program := by
        rw [l1prog2, l0prog2, prog1b]
      have hsLmem1 : (step (step (run k1 r1))).mem = r1.mem := by rw [l1mem1, l0mem1, mem1a]
      have hsLmem2 : (step (step (run k1 r2))).mem = r2.mem := by rw [l1mem2, l0mem2, mem1b]
      have hsLsb0_1 : (step (step (run k1 r1))).regs sb = 0 := by rw [l1fr1 sb (by omega), l0regs1]
      have hsLsb0_2 : (step (step (run k1 r2))).regs sb = 0 := by rw [l1fr2 sb (by omega), l0regs2]
      have hsLb1_1 : (step (step (run k1 r1))).regs (sb + 1) = n.eval r1.mem := by
        rw [l1fr1 (sb + 1) (by omega), l0fr1 (sb + 1) (by omega), rd1a]
      have hsLb1_2 : (step (step (run k1 r2))).regs (sb + 1) = n.eval r2.mem := by
        rw [l1fr2 (sb + 1) (by omega), l0fr2 (sb + 1) (by omega), rd1b]
      have hsLfr1 : ∀ x, x < sb → (step (step (run k1 r1))).regs x = r1.regs x := by
        intro x hx; rw [l1fr1 x (by omega), l0fr1 x (by omega), fr1a x (by omega) (by omega)]
      have hsLfr2 : ∀ x, x < sb → (step (step (run k1 r2))).regs x = r2.regs x := by
        intro x hx; rw [l1fr2 x (by omega), l0fr2 x (by omega), fr1b x (by omega) (by omega)]
      have hsegL1 : SegmentAt (step (step (run k1 r1))).program (r1.pc + codeLenE n + 2)
          ([Instruction.branchIfLt sb (sb + 1) (r1.pc + codeLenE n + 4),
            Instruction.jump (r1.pc + codeLenE n + codeLenP body + 6)] ++
           compile body (r1.pc + codeLenE n + 4) (sb + 3) ++
           [Instruction.add sb sb (sb + 2), Instruction.jump (r1.pc + codeLenE n + 2)]) := by
        rw [hsLprog1]
        have hb := hseg1.append_right
        simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length] at hb
        rw [show r1.pc + codeLenE n + 2 = r1.pc + (codeLenE n + 2) from by omega]; exact hb
      have hsegL2 : SegmentAt (step (step (run k1 r2))).program (r2.pc + codeLenE n + 2)
          ([Instruction.branchIfLt sb (sb + 1) (r2.pc + codeLenE n + 4),
            Instruction.jump (r2.pc + codeLenE n + codeLenP body + 6)] ++
           compile body (r2.pc + codeLenE n + 4) (sb + 3) ++
           [Instruction.add sb sb (sb + 2), Instruction.jump (r2.pc + codeLenE n + 2)]) := by
        rw [hsLprog2]
        have hb := hseg2.append_right
        simp only [List.length_append, List.length_cons, List.length_nil, compileExpr_length] at hb
        rw [show r2.pc + codeLenE n + 2 = r2.pc + (codeLenE n + 2) from by omega]; exact hb
      obtain ⟨kL, Lpc1, Lpc2, Lmem1, Lmem2, Lfr1, Lfr2, Lprog1, Lprog2, Ldyn⟩ :=
        forN_loop_tworun body sb (r1.pc + codeLenE n) (r2.pc + codeLenE n) (n.eval r1.mem)
          (ihbody (sb + 3)) (n.eval r1.mem) (step (step (run k1 r1))) (step (step (run k1 r2)))
          (by rw [hsLmem1, hsLmem2, hmem]) hsegL1 hsegL2 hsLpc1 hsLpc2 hsLb1_1
          (by rw [hsLb1_2, hmem]) l1regs1 l1regs2
          (by rw [hsLsb0_1]; omega) (by rw [hsLsb0_2]; omega)
      have hrunTot1 : run (k1 + 2 + kL) r1 = run kL (step (step (run k1 r1))) := by
        rw [run_add, hsL1]
      have hrunTot2 : run (k1 + 2 + kL) r2 = run kL (step (step (run k1 r2))) := by
        rw [run_add, hsL2]
      refine ⟨k1 + 2 + kL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrunTot1, Lpc1]; simp only [codeLenP]; omega
      · rw [hrunTot2, Lpc2]; simp only [codeLenP]; omega
      · rw [hrunTot1, Lmem1, hsLmem1]
        change loopEval body (n.eval (bankAsStore r1.mem)) (bankAsStore r1.mem) =
          (Program.forN n body).eval (bankAsStore r1.mem)
        rw [eval_forN]
      · rw [hrunTot2, Lmem2, hmem, hsLmem2]
        change loopEval body (n.eval (bankAsStore r2.mem)) (bankAsStore r2.mem) =
          (Program.forN n body).eval (bankAsStore r2.mem)
        rw [eval_forN]
      · intro x hx; rw [hrunTot1, Lfr1 x hx, hsLfr1 x hx]
      · intro x hx; rw [hrunTot2, Lfr2 x hx, hsLfr2 x hx]
      · rw [hrunTot1, Lprog1, hsLprog1]
      · rw [hrunTot2, Lprog2, hsLprog2]
      · intro j hj
        rcases Nat.lt_or_ge j k1 with hj1 | hj1
        · exact dyn1 j hj1
        rcases Nat.lt_or_ge j (k1 + 2) with hj2 | hj2
        · rcases Nat.lt_or_ge j (k1 + 1) with hj3 | hj3
          · have hjeq : j = k1 := by omega
            subst hjeq
            refine ⟨by rw [mem1a, mem1b, hmem], ?_⟩
            simp only [hcurL0_1]; exact hcurL0_2
          · have hjeq : j = k1 + 1 := by omega
            subst hjeq
            rw [show run (k1 + 1) r1 = step (run k1 r1) from run_succ_right k1 r1,
              show run (k1 + 1) r2 = step (run k1 r2) from run_succ_right k1 r2]
            refine ⟨by rw [l0mem1, l0mem2, mem1a, mem1b, hmem], ?_⟩
            simp only [hcurL1_1]; exact hcurL1_2
        · obtain ⟨i, hieq⟩ : ∃ i, j = k1 + 2 + i := ⟨j - (k1 + 2), by omega⟩
          rw [hieq, run_add (k1 + 2) i r1, hsL1, run_add (k1 + 2) i r2, hsL2]
          exact Ldyn i (by omega)
  | scanList xs r body ihbody =>
      intro sb r1 r2 hmem hseg1 hseg2
      simp only [compile] at hseg1 hseg2
      obtain ⟨k, pc1, pc2, mem1, mem2, fr1, fr2, prog1, prog2, dyn⟩ :=
        compileScanList_exec_tworun body r sb ihbody xs r1 r2 hmem hseg1 hseg2
      exact ⟨k, by rw [pc1]; simp only [codeLenP], by rw [pc2]; simp only [codeLenP],
        by
          rw [mem1]
          change scanListEval body xs r (bankAsStore r1.mem) =
            (Program.scanList xs r body).eval (bankAsStore r1.mem)
          rw [eval_scanList],
        by
          rw [mem2]
          change scanListEval body xs r (bankAsStore r2.mem) =
            (Program.scanList xs r body).eval (bankAsStore r2.mem)
          rw [eval_scanList],
        fr1, fr2, prog1, prog2, dyn⟩
  | lookup pairs kReg vReg =>
      intro sb r1 r2 hmem hseg1 hseg2
      simp only [compile] at hseg1 hseg2
      have seg3_1 : SegmentAt r1.program r1.pc
          [Instruction.loadImm sb kReg, Instruction.load (sb + 1) sb,
           Instruction.loadImm (sb + 2) 0] := hseg1.append_left.append_left
      have seg3_2 : SegmentAt r2.program r2.pc
          [Instruction.loadImm sb kReg, Instruction.load (sb + 1) sb,
           Instruction.loadImm (sb + 2) 0] := hseg2.append_left.append_left
      have hc0_1 : r1.current = Instruction.loadImm sb kReg := by
        have := current_of_segment 0 seg3_1 (by simp) r1 rfl rfl; simpa using this
      have hc0_2 : r2.current = Instruction.loadImm sb kReg := by
        have := current_of_segment 0 seg3_2 (by simp) r2 rfl rfl; simpa using this
      obtain ⟨p0regs1, p0pc1, p0mem1, p0prog1, p0fr1⟩ := step_loadImm r1 sb kReg hc0_1
      obtain ⟨p0regs2, p0pc2, p0mem2, p0prog2, p0fr2⟩ := step_loadImm r2 sb kReg hc0_2
      have hc1_1 : (step r1).current = Instruction.load (sb + 1) sb := by
        have := current_of_segment 1 seg3_1 (by simp) (step r1) p0pc1 p0prog1; simpa using this
      have hc1_2 : (step r2).current = Instruction.load (sb + 1) sb := by
        have := current_of_segment 1 seg3_2 (by simp) (step r2) p0pc2 p0prog2; simpa using this
      obtain ⟨p1regs1, p1pc1, p1mem1, p1prog1, p1fr1⟩ := step_load (step r1) (sb + 1) sb hc1_1
      obtain ⟨p1regs2, p1pc2, p1mem2, p1prog2, p1fr2⟩ := step_load (step r2) (sb + 1) sb hc1_2
      have hp2pc1 : (step (step r1)).pc = r1.pc + 2 := by rw [p1pc1, p0pc1]
      have hp2pc2 : (step (step r2)).pc = r2.pc + 2 := by rw [p1pc2, p0pc2]
      have hp2prog1 : (step (step r1)).program = r1.program := by rw [p1prog1, p0prog1]
      have hp2prog2 : (step (step r2)).program = r2.program := by rw [p1prog2, p0prog2]
      have hc2_1 : (step (step r1)).current = Instruction.loadImm (sb + 2) 0 := by
        have := current_of_segment 2 seg3_1 (by simp) (step (step r1)) hp2pc1 hp2prog1
        simpa using this
      have hc2_2 : (step (step r2)).current = Instruction.loadImm (sb + 2) 0 := by
        have := current_of_segment 2 seg3_2 (by simp) (step (step r2)) hp2pc2 hp2prog2
        simpa using this
      obtain ⟨p2regs1, p2pc1, p2mem1, p2prog1, p2fr1⟩ :=
        step_loadImm (step (step r1)) (sb + 2) 0 hc2_1
      obtain ⟨p2regs2, p2pc2, p2mem2, p2prog2, p2fr2⟩ :=
        step_loadImm (step (step r2)) (sb + 2) 0 hc2_2
      have hstep3_1 : run 3 r1 = step (step (step r1)) := rfl
      have hstep3_2 : run 3 r2 = step (step (step r2)) := rfl
      have hMpc1 : (run 3 r1).pc = r1.pc + 3 := by rw [hstep3_1, p2pc1, p1pc1, p0pc1]
      have hMpc2 : (run 3 r2).pc = r2.pc + 3 := by rw [hstep3_2, p2pc2, p1pc2, p0pc2]
      have hMprog1 : (run 3 r1).program = r1.program := by rw [hstep3_1, p2prog1, p1prog1, p0prog1]
      have hMprog2 : (run 3 r2).program = r2.program := by rw [hstep3_2, p2prog2, p1prog2, p0prog2]
      have hMmem1 : (run 3 r1).mem = r1.mem := by rw [hstep3_1, p2mem1, p1mem1, p0mem1]
      have hMmem2 : (run 3 r2).mem = r2.mem := by rw [hstep3_2, p2mem2, p1mem2, p0mem2]
      have hMkey1 : (run 3 r1).regs (sb + 1) = r1.mem kReg := by
        rw [hstep3_1, p2fr1 (sb + 1) (by omega), p1regs1, p0mem1, p0regs1]
      have hMkey2 : (run 3 r2).regs (sb + 1) = r2.mem kReg := by
        rw [hstep3_2, p2fr2 (sb + 1) (by omega), p1regs2, p0mem2, p0regs2]
      have hMres0_1 : (run 3 r1).regs (sb + 2) = 0 := by rw [hstep3_1, p2regs1]
      have hMres0_2 : (run 3 r2).regs (sb + 2) = 0 := by rw [hstep3_2, p2regs2]
      have hMfr1 : ∀ x, x < sb → (run 3 r1).regs x = r1.regs x := by
        intro x hx; rw [hstep3_1, p2fr1 x (by omega), p1fr1 x (by omega), p0fr1 x (by omega)]
      have hMfr2 : ∀ x, x < sb → (run 3 r2).regs x = r2.regs x := by
        intro x hx; rw [hstep3_2, p2fr2 x (by omega), p1fr2 x (by omega), p0fr2 x (by omega)]
      have hMkeyeq : (run 3 r1).regs (sb + 1) = (run 3 r2).regs (sb + 1) := by
        rw [hMkey1, hMkey2, hmem]
      have segLookup1 : SegmentAt (run 3 r1).program (run 3 r1).pc
          (compileLookupIters pairs.reverse (sb + 1) (sb + 2) sb (run 3 r1).pc) := by
        rw [hMprog1, hMpc1]; simpa using hseg1.append_left.append_right
      have segLookup2 : SegmentAt (run 3 r2).program (run 3 r2).pc
          (compileLookupIters pairs.reverse (sb + 1) (sb + 2) sb (run 3 r2).pc) := by
        rw [hMprog2, hMpc2]; simpa using hseg2.append_left.append_right
      obtain ⟨kI, Ipc1, Ipc2, Imem1, Imem2, Ires1, Ires2, Ifr1, Ifr2, Iprog1, Iprog2, Idyn⟩ :=
        compileLookupIters_exec_tworun (sb + 1) (sb + 2) sb (by omega) (by omega) (by omega)
          pairs.reverse (run 3 r1) (run 3 r2) (by rw [hMmem1, hMmem2, hmem]) hMkeyeq
          segLookup1 segLookup2
      have segLast1 : SegmentAt (run kI (run 3 r1)).program (run kI (run 3 r1)).pc
          [Instruction.loadImm sb vReg, Instruction.store (sb + 2) sb] := by
        rw [Iprog1, hMprog1, Ipc1, hMpc1]
        have hb := hseg1.append_right
        simp only [List.length_append, List.length_cons, List.length_nil,
          compileLookupIters_length] at hb
        rw [show r1.pc + 3 + 5 * pairs.reverse.length
          = r1.pc + (3 + 5 * pairs.reverse.length) from by omega]
        exact hb
      have segLast2 : SegmentAt (run kI (run 3 r2)).program (run kI (run 3 r2)).pc
          [Instruction.loadImm sb vReg, Instruction.store (sb + 2) sb] := by
        rw [Iprog2, hMprog2, Ipc2, hMpc2]
        have hb := hseg2.append_right
        simp only [List.length_append, List.length_cons, List.length_nil,
          compileLookupIters_length] at hb
        rw [show r2.pc + 3 + 5 * pairs.reverse.length
          = r2.pc + (3 + 5 * pairs.reverse.length) from by omega]
        exact hb
      have hcL0_1 : (run kI (run 3 r1)).current = Instruction.loadImm sb vReg := by
        have := current_of_segment 0 segLast1 (by simp) (run kI (run 3 r1)) rfl rfl
        simpa using this
      have hcL0_2 : (run kI (run 3 r2)).current = Instruction.loadImm sb vReg := by
        have := current_of_segment 0 segLast2 (by simp) (run kI (run 3 r2)) rfl rfl
        simpa using this
      obtain ⟨L0regs1, L0pc1, L0mem1, L0prog1, L0fr1⟩ :=
        step_loadImm (run kI (run 3 r1)) sb vReg hcL0_1
      obtain ⟨L0regs2, L0pc2, L0mem2, L0prog2, L0fr2⟩ :=
        step_loadImm (run kI (run 3 r2)) sb vReg hcL0_2
      have hcL1_1 : (step (run kI (run 3 r1))).current = Instruction.store (sb + 2) sb := by
        have := current_of_segment 1 segLast1 (by simp) (step (run kI (run 3 r1))) L0pc1 L0prog1
        simpa using this
      have hcL1_2 : (step (run kI (run 3 r2))).current = Instruction.store (sb + 2) sb := by
        have := current_of_segment 1 segLast2 (by simp) (step (run kI (run 3 r2))) L0pc2 L0prog2
        simpa using this
      obtain ⟨L1mem1, L1pc1, L1regs1, L1prog1⟩ :=
        step_store (step (run kI (run 3 r1))) (sb + 2) sb hcL1_1
      obtain ⟨L1mem2, L1pc2, L1regs2, L1prog2⟩ :=
        step_store (step (run kI (run 3 r2))) (sb + 2) sb hcL1_2
      have hrunTot1 : run (3 + kI + 2) r1 = step (step (run kI (run 3 r1))) := by
        rw [show 3 + kI + 2 = 3 + kI + 1 + 1 from by omega, run_succ_right, run_succ_right, run_add]
      have hrunTot2 : run (3 + kI + 2) r2 = step (step (run kI (run 3 r2))) := by
        rw [show 3 + kI + 2 = 3 + kI + 1 + 1 from by omega, run_succ_right, run_succ_right, run_add]
      refine ⟨3 + kI + 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrunTot1, L1pc1, L0pc1, Ipc1, hMpc1, List.length_reverse]; simp only [codeLenP]; omega
      · rw [hrunTot2, L1pc2, L0pc2, Ipc2, hMpc2, List.length_reverse]; simp only [codeLenP]; omega
      · rw [hrunTot1, L1mem1, L0regs1, L0fr1 (sb + 2) (by omega), Ires1, hMkey1, hMres0_1,
          lookupFold_reverse, L0mem1, Imem1, hMmem1, bankWrite_eq_writeReg]
        change writeReg (bankAsStore r1.mem) vReg (findVal pairs (bankAsStore r1.mem kReg)) =
          (Program.lookup pairs kReg vReg).eval (bankAsStore r1.mem)
        rw [eval_lookup]
      · rw [hrunTot2, L1mem2, L0regs2, L0fr2 (sb + 2) (by omega), Ires2, hMkey2, hMres0_2,
          lookupFold_reverse, L0mem2, Imem2, hMmem2, bankWrite_eq_writeReg]
        change writeReg (bankAsStore r2.mem) vReg (findVal pairs (bankAsStore r2.mem kReg)) =
          (Program.lookup pairs kReg vReg).eval (bankAsStore r2.mem)
        rw [eval_lookup]
      · intro x hx
        rw [hrunTot1, L1regs1, L0fr1 x (by omega), Ifr1 x (by omega) (by omega), hMfr1 x hx]
      · intro x hx
        rw [hrunTot2, L1regs2, L0fr2 x (by omega), Ifr2 x (by omega) (by omega), hMfr2 x hx]
      · rw [hrunTot1, L1prog1, L0prog1, Iprog1, hMprog1]
      · rw [hrunTot2, L1prog2, L0prog2, Iprog2, hMprog2]
      · intro j hj
        rcases Nat.lt_or_ge j 3 with hj0 | hj0
        · interval_cases j
          · simp only [run_zero]
            refine ⟨hmem, ?_⟩; simp only [hc0_1]; exact hc0_2
          · rw [show run 1 r1 = step r1 from rfl, show run 1 r2 = step r2 from rfl]
            refine ⟨by rw [p0mem1, p0mem2, hmem], ?_⟩
            simp only [hc1_1]
            exact ⟨hc1_2, by rw [p0regs1, p0regs2]⟩
          · rw [show run 2 r1 = step (step r1) from rfl, show run 2 r2 = step (step r2) from rfl]
            refine ⟨by rw [p1mem1, p1mem2, p0mem1, p0mem2, hmem], ?_⟩
            simp only [hc2_1]; exact hc2_2
        rcases Nat.lt_or_ge j (3 + kI) with hj1 | hj1
        · obtain ⟨i, hieq⟩ : ∃ i, j = 3 + i := ⟨j - 3, by omega⟩
          rw [hieq, run_add 3 i r1, run_add 3 i r2]
          exact Idyn i (by omega)
        rcases Nat.lt_or_ge j (3 + kI + 1) with hj2 | hj2
        · have hjeq : j = 3 + kI := by omega
          subst hjeq
          rw [run_add 3 kI r1, run_add 3 kI r2]
          refine ⟨by rw [Imem1, Imem2, hMmem1, hMmem2, hmem], ?_⟩
          simp only [hcL0_1]; exact hcL0_2
        · have hjeq : j = 3 + (kI + 1) := by omega
          subst hjeq
          rw [run_add 3 (kI + 1) r1, run_add 3 (kI + 1) r2,
            show run (kI + 1) (run 3 r1) = step (run kI (run 3 r1)) from
              run_succ_right kI (run 3 r1),
            show run (kI + 1) (run 3 r2) = step (run kI (run 3 r2)) from
              run_succ_right kI (run 3 r2)]
          refine ⟨by rw [L0mem1, L0mem2, Imem1, Imem2, hMmem1, hMmem2, hmem], ?_⟩
          simp only [hcL1_1]
          exact ⟨hcL1_2, by rw [L0regs1, L0regs2],
            by rw [L0fr1 (sb + 2) (by omega), L0fr2 (sb + 2) (by omega), Ires1, Ires2, hMkey1,
              hMkey2, hMres0_1, hMres0_2, hmem]⟩

  | ifNZ e t f iht ihf =>
      intro sb r1 r2 hmem hseg1 hseg2
      simp only [compile] at hseg1 hseg2
      simp only [List.append_assoc] at hseg1 hseg2
      obtain ⟨k1, pc1a, pc1b, rd1a, rd1b, mem1a, mem1b, fr1a, fr1b, prog1a, prog1b, dyn1⟩ :=
        compileExpr_exec_tworun e sb (sb + 1) (by omega) r1 r2 hmem hseg1.append_left
          hseg2.append_left
      have segBr1 : SegmentAt (run k1 r1).program (run k1 r1).pc
          [Instruction.branchIfNZ sb (r1.pc + codeLenE e + codeLenP f + 2)] := by
        rw [prog1a, pc1a]; exact hseg1.append_right.append_left
      have segBr2 : SegmentAt (run k1 r2).program (run k1 r2).pc
          [Instruction.branchIfNZ sb (r2.pc + codeLenE e + codeLenP f + 2)] := by
        rw [prog1b, pc1b]; exact hseg2.append_right.append_left
      have hcurBr1 : (run k1 r1).current =
          Instruction.branchIfNZ sb (r1.pc + codeLenE e + codeLenP f + 2) := by
        have := current_of_segment 0 segBr1 (by simp) (run k1 r1) rfl rfl; simpa using this
      have hcurBr2 : (run k1 r2).current =
          Instruction.branchIfNZ sb (r2.pc + codeLenE e + codeLenP f + 2) := by
        have := current_of_segment 0 segBr2 (by simp) (run k1 r2) rfl rfl; simpa using this
      obtain ⟨brPc1, brMem1, brRegs1, brProg1⟩ := step_branchIfNZ (run k1 r1) sb _ hcurBr1
      obtain ⟨brPc2, brMem2, brRegs2, brProg2⟩ := step_branchIfNZ (run k1 r2) sb _ hcurBr2
      have hbrpc1 : (run k1 r1).pc = r1.pc + codeLenE e := by rw [pc1a, compileExpr_length]
      have hbrpc2 : (run k1 r2).pc = r2.pc + codeLenE e := by rw [pc1b, compileExpr_length]
      have hprogbr1 : (step (run k1 r1)).program = r1.program := by rw [brProg1, prog1a]
      have hprogbr2 : (step (run k1 r2)).program = r2.program := by rw [brProg2, prog1b]
      have hmembr1 : (step (run k1 r1)).mem = r1.mem := by rw [brMem1, mem1a]
      have hmembr2 : (step (run k1 r2)).mem = r2.mem := by rw [brMem2, mem1b]
      have hrd2 : e.eval r1.mem = e.eval r2.mem := by rw [hmem]
      by_cases hc : e.eval r1.mem = 0
      · have hbrpc0_1 : (step (run k1 r1)).pc = r1.pc + codeLenE e + 1 := by
          rw [brPc1, rd1a, hbrpc1]; simp [hc]
        have hbrpc0_2 : (step (run k1 r2)).pc = r2.pc + codeLenE e + 1 := by
          rw [brPc2, rd1b, hbrpc2]; simp [hc, ← hrd2]
        have segF1 : SegmentAt (step (run k1 r1)).program (step (run k1 r1)).pc
            (compile f (step (run k1 r1)).pc (sb + 1)) := by
          rw [hprogbr1, hbrpc0_1]
          simpa [compileExpr_length] using hseg1.append_right.append_right.append_left
        have segF2 : SegmentAt (step (run k1 r2)).program (step (run k1 r2)).pc
            (compile f (step (run k1 r2)).pc (sb + 1)) := by
          rw [hprogbr2, hbrpc0_2]
          simpa [compileExpr_length] using hseg2.append_right.append_right.append_left
        obtain ⟨kf, fpc1, fpc2, fmem1, fmem2, ffr1, ffr2, fprog1, fprog2, fdyn⟩ :=
          ihf (sb + 1) (step (run k1 r1)) (step (run k1 r2))
            (by rw [hmembr1, hmembr2, hmem]) segF1 segF2
        have segJ1 : SegmentAt (run kf (step (run k1 r1))).program (run kf (step (run k1 r1))).pc
            [Instruction.jump (r1.pc + codeLenE e + codeLenP f + codeLenP t + 2)] := by
          rw [fprog1, hprogbr1, fpc1, hbrpc0_1]
          simpa [compileExpr_length, compile_length] using
            hseg1.append_right.append_right.append_right.append_left
        have segJ2 : SegmentAt (run kf (step (run k1 r2))).program (run kf (step (run k1 r2))).pc
            [Instruction.jump (r2.pc + codeLenE e + codeLenP f + codeLenP t + 2)] := by
          rw [fprog2, hprogbr2, fpc2, hbrpc0_2]
          simpa [compileExpr_length, compile_length] using
            hseg2.append_right.append_right.append_right.append_left
        have hcurJ1 : (run kf (step (run k1 r1))).current =
            Instruction.jump (r1.pc + codeLenE e + codeLenP f + codeLenP t + 2) := by
          have := current_of_segment 0 segJ1 (by simp) (run kf (step (run k1 r1))) rfl rfl
          simpa using this
        have hcurJ2 : (run kf (step (run k1 r2))).current =
            Instruction.jump (r2.pc + codeLenE e + codeLenP f + codeLenP t + 2) := by
          have := current_of_segment 0 segJ2 (by simp) (run kf (step (run k1 r2))) rfl rfl
          simpa using this
        obtain ⟨jPc1, jMem1, jRegs1, jProg1⟩ := step_jump (run kf (step (run k1 r1))) _ hcurJ1
        obtain ⟨jPc2, jMem2, jRegs2, jProg2⟩ := step_jump (run kf (step (run k1 r2))) _ hcurJ2
        have hrunElse1 : run (k1 + kf + 2) r1 = step (run kf (step (run k1 r1))) := by
          rw [show k1 + kf + 2 = (k1 + 1) + kf + 1 from by omega, run_succ_right, run_add,
            run_succ_right]
        have hrunElse2 : run (k1 + kf + 2) r2 = step (run kf (step (run k1 r2))) := by
          rw [show k1 + kf + 2 = (k1 + 1) + kf + 1 from by omega, run_succ_right, run_add,
            run_succ_right]
        refine ⟨k1 + kf + 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrunElse1, jPc1]; simp only [codeLenP]; omega
        · rw [hrunElse2, jPc2]; simp only [codeLenP]; omega
        · rw [hrunElse1, jMem1, fmem1, hmembr1]
          change f.eval (bankAsStore r1.mem) = (Program.ifNZ e t f).eval (bankAsStore r1.mem)
          rw [eval_ifNZ]
          simp [hc]
        · rw [hrunElse2, jMem2, fmem2, hmembr2]
          change f.eval (bankAsStore r2.mem) = (Program.ifNZ e t f).eval (bankAsStore r2.mem)
          rw [eval_ifNZ]
          simp [hc, ← hrd2]
        · intro x hx
          rw [hrunElse1, jRegs1, ffr1 x (by omega), brRegs1]; exact fr1a x (by omega) (by omega)
        · intro x hx
          rw [hrunElse2, jRegs2, ffr2 x (by omega), brRegs2]; exact fr1b x (by omega) (by omega)
        · rw [hrunElse1, jProg1, fprog1, hprogbr1]
        · rw [hrunElse2, jProg2, fprog2, hprogbr2]
        · intro j hj
          rcases Nat.lt_or_ge j k1 with hj1 | hj1
          · exact dyn1 j hj1
          rcases Nat.lt_or_ge j (k1 + 1) with hj2 | hj2
          · have hjeq : j = k1 := by omega
            subst hjeq
            refine ⟨by rw [mem1a, mem1b, hmem], ?_⟩
            simp only [hcurBr1]
            exact ⟨⟨r2.pc + codeLenE e + codeLenP f + 2, hcurBr2⟩, by rw [rd1a, rd1b, hmem]⟩
          rcases Nat.lt_or_ge j (k1 + 1 + kf) with hj3 | hj3
          · obtain ⟨i, hieq⟩ : ∃ i, j = k1 + 1 + i := ⟨j - (k1 + 1), by omega⟩
            rw [hieq, run_add (k1 + 1) i r1, run_succ_right k1 r1,
              run_add (k1 + 1) i r2, run_succ_right k1 r2]
            exact fdyn i (by omega)
          · have hjeq : j = k1 + 1 + kf := by omega
            subst hjeq
            rw [run_add (k1 + 1) kf r1, run_succ_right k1 r1,
              run_add (k1 + 1) kf r2, run_succ_right k1 r2]
            refine ⟨by rw [fmem1, fmem2, hmembr1, hmembr2, hmem], ?_⟩
            simp only [hcurJ1]
            exact ⟨r2.pc + codeLenE e + codeLenP f + codeLenP t + 2, hcurJ2⟩
      · have hbrpc1_1 : (step (run k1 r1)).pc = r1.pc + codeLenE e + codeLenP f + 2 := by
          rw [brPc1, rd1a]; simp [hc]
        have hbrpc1_2 : (step (run k1 r2)).pc = r2.pc + codeLenE e + codeLenP f + 2 := by
          rw [brPc2, rd1b]; simp [hc, ← hrd2]
        have segT1 : SegmentAt (step (run k1 r1)).program (step (run k1 r1)).pc
            (compile t (step (run k1 r1)).pc (sb + 1)) := by
          have h := hseg1.append_right.append_right.append_right.append_right
          rw [compileExpr_length, compile_length] at h
          simp only [List.length_cons, List.length_nil] at h
          rw [show r1.pc + codeLenE e + 1 + codeLenP f + 1
            = r1.pc + codeLenE e + codeLenP f + 2 from by omega] at h
          rw [hprogbr1, hbrpc1_1]; exact h
        have segT2 : SegmentAt (step (run k1 r2)).program (step (run k1 r2)).pc
            (compile t (step (run k1 r2)).pc (sb + 1)) := by
          have h := hseg2.append_right.append_right.append_right.append_right
          rw [compileExpr_length, compile_length] at h
          simp only [List.length_cons, List.length_nil] at h
          rw [show r2.pc + codeLenE e + 1 + codeLenP f + 1
            = r2.pc + codeLenE e + codeLenP f + 2 from by omega] at h
          rw [hprogbr2, hbrpc1_2]; exact h
        obtain ⟨kt, tpc1, tpc2, tmem1, tmem2, tfr1, tfr2, tprog1, tprog2, tdyn⟩ :=
          iht (sb + 1) (step (run k1 r1)) (step (run k1 r2))
            (by rw [hmembr1, hmembr2, hmem]) segT1 segT2
        have hrunThen1 : run (k1 + kt + 1) r1 = run kt (step (run k1 r1)) := by
          rw [show k1 + kt + 1 = (k1 + 1) + kt from by omega, run_add, run_succ_right]
        have hrunThen2 : run (k1 + kt + 1) r2 = run kt (step (run k1 r2)) := by
          rw [show k1 + kt + 1 = (k1 + 1) + kt from by omega, run_add, run_succ_right]
        refine ⟨k1 + kt + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrunThen1, tpc1, hbrpc1_1]; simp only [codeLenP]; omega
        · rw [hrunThen2, tpc2, hbrpc1_2]; simp only [codeLenP]; omega
        · rw [hrunThen1, tmem1, hmembr1]
          change t.eval (bankAsStore r1.mem) = (Program.ifNZ e t f).eval (bankAsStore r1.mem)
          rw [eval_ifNZ]
          simp [hc]
        · rw [hrunThen2, tmem2, hmembr2]
          change t.eval (bankAsStore r2.mem) = (Program.ifNZ e t f).eval (bankAsStore r2.mem)
          rw [eval_ifNZ]
          simp [hc, ← hrd2]
        · intro x hx; rw [hrunThen1, tfr1 x (by omega), brRegs1]
          exact fr1a x (by omega) (by omega)
        · intro x hx; rw [hrunThen2, tfr2 x (by omega), brRegs2]
          exact fr1b x (by omega) (by omega)
        · rw [hrunThen1, tprog1, hprogbr1]
        · rw [hrunThen2, tprog2, hprogbr2]
        · intro j hj
          rcases Nat.lt_or_ge j k1 with hj1 | hj1
          · exact dyn1 j hj1
          rcases Nat.lt_or_ge j (k1 + 1) with hj2 | hj2
          · have hjeq : j = k1 := by omega
            subst hjeq
            refine ⟨by rw [mem1a, mem1b, hmem], ?_⟩
            simp only [hcurBr1]
            exact ⟨⟨r2.pc + codeLenE e + codeLenP f + 2, hcurBr2⟩, by rw [rd1a, rd1b, hmem]⟩
          · obtain ⟨i, hieq⟩ : ∃ i, j = k1 + 1 + i := ⟨j - (k1 + 1), by omega⟩
            rw [hieq, run_add (k1 + 1) i r1, run_succ_right k1 r1,
              run_add (k1 + 1) i r2, run_succ_right k1 r2]
            exact tdyn i (by omega)

end NPComplete.RAMToTM

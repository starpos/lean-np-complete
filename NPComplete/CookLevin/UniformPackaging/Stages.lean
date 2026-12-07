module

meta import NPComplete.Meta.ApiLayer
meta import NPComplete.Meta.StageDiscipline
meta import NPComplete.Meta.StageDisciplineCheck
public import NPComplete.CookLevin.UniformPackaging.DispatchAssembly
public import NPComplete.BoundedWhile.RegLayout
public import NPComplete.RAMToTM.Generic.Api.LayoutSpec

/-!
# The uniform producer's role layout and one outer-iteration stage contract

The producer's register roles are named once here so that distinctness and index bounds
follow from one placement instead of being re-derived in every statement.  The writer
control cells are addressed as offsets past the arena cell, not as registers, so they are
kept out of the role type and modelled by `UniformWriterOffset` instead.

The stage contract of one outer iteration body bundles what callers previously assembled
by hand: the clause-boundary entry state, the reserved write region (every cell at or
below the writer control ceiling), the boundary state after the step, and the resource
bound.  The raw lemmas underneath are unchanged; this module packages them.
-/

@[expose] public section

namespace NPComplete.CookLevin

open NPComplete.RAMToTM
open NPComplete.BoundedWhile
  (Program Store Expr eval_seq eval_assign writeReg writeReg_diff)
open NPComplete.BoundedWhile (RegLayout LayoutFact Separates RegsLe)
open NPComplete.SAT
open NPComplete.BitEncoding (Bits encodeList encodeNat encodeNat_length)

stage_default boundary

/-! ## Writer offsets

`uctCurJ` and `uctTmpJ` are offsets into the control cells at `arena + j`, addressed by
`ctlCell`/`ctlAssign`, not absolute registers.  They are deliberately absent from
`UniformProducerRole`; the type below marks the offset reading. -/

/-- A writer control offset past whatever cell `0` holds. -/
abbrev UniformWriterOffset := ℕ

/-- Writer cursor cell offset. -/
def uctCurJOffset : UniformWriterOffset := uctCurJ

/-- Writer temporary cell offset. -/
def uctTmpJOffset : UniformWriterOffset := uctTmpJ

@[stage_layout] lemma uctCurJOffset_eq : uctCurJOffset = uctCurJ := rfl
@[stage_layout] lemma uctTmpJOffset_eq : uctTmpJOffset = uctTmpJ := rfl

/-! ## Register roles and the standard placement

Every `uct*` register constant of the producer gets one role; the standard placement
reproduces the numbered instantiation exactly, so the equations below bridge the two
spellings.  Scratch registers the emitter resets at each clause boundary are ordinary
roles: the reserved write region covers the whole low register file, so growing the
scratch list does not change the stage contract. -/

/-- Register roles of the uniform producer. -/
@[stage_layout] inductive UniformProducerRole where
  | bound | cursor | pol | var | done | outer | remaining | max | length | fresh | count
  | tmp | inputBase | pol2 | var2 | pol3 | var3 | posPol | negPol | carryPol | carryVal
  | outBase | outLen | savedBound | seen
  deriving DecidableEq

namespace UniformProducerRole

@[stage_layout] def list : List UniformProducerRole :=
  [.bound, .cursor, .pol, .var, .done, .outer, .remaining, .max, .length, .fresh, .count,
    .tmp, .inputBase, .pol2, .var2, .pol3, .var3, .posPol, .negPol, .carryPol, .carryVal,
    .outBase, .outLen, .savedBound, .seen]

@[stage_layout] lemma mem_list (role : UniformProducerRole) : role ∈ list := by
  cases role <;> simp [list]

end UniformProducerRole

/-- The placement used by the standard instantiation. -/
@[stage_layout] def uniformStdReg : UniformProducerRole → Fin 25
  | .bound => ⟨uctBoundReg, by decide⟩
  | .cursor => ⟨uctCursorReg, by decide⟩
  | .pol => ⟨uctPolReg, by decide⟩
  | .var => ⟨uctVarReg, by decide⟩
  | .done => ⟨uctDoneReg, by decide⟩
  | .outer => ⟨uctOuterReg, by decide⟩
  | .remaining => ⟨uctRemainingReg, by decide⟩
  | .max => ⟨uctMaxReg, by decide⟩
  | .length => ⟨uctLengthReg, by decide⟩
  | .fresh => ⟨uctFreshReg, by decide⟩
  | .count => ⟨uctCountReg, by decide⟩
  | .tmp => ⟨uctTmpReg, by decide⟩
  | .inputBase => ⟨uctInputBaseReg, by decide⟩
  | .pol2 => ⟨uctPol2Reg, by decide⟩
  | .var2 => ⟨uctVar2Reg, by decide⟩
  | .pol3 => ⟨uctPol3Reg, by decide⟩
  | .var3 => ⟨uctVar3Reg, by decide⟩
  | .posPol => ⟨uctPosPolReg, by decide⟩
  | .negPol => ⟨uctNegPolReg, by decide⟩
  | .carryPol => ⟨uctCarryPolReg, by decide⟩
  | .carryVal => ⟨uctCarryValReg, by decide⟩
  | .outBase => ⟨uctOutBaseReg, by decide⟩
  | .outLen => ⟨uctOutLenReg, by decide⟩
  | .savedBound => ⟨uctSavedBoundReg, by decide⟩
  | .seen => ⟨uctSeenReg, by decide⟩

@[stage_layout] lemma uniformStdReg_injective : Function.Injective uniformStdReg :=
  RegLayout.pairwise_ne_injective UniformProducerRole.mem_list (by decide)

@[stage_layout] def uniformStdLayout : RegLayout UniformProducerRole := ⟨25, ⟨uniformStdReg, uniformStdReg_injective⟩⟩

@[stage_layout] lemma uniformStdLayout_top : uniformStdLayout.top = 25 := rfl

@[stage_layout] lemma uniformStdLayout_reg_bound : uniformStdLayout.reg .bound = uctBoundReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_cursor : uniformStdLayout.reg .cursor = uctCursorReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_pol : uniformStdLayout.reg .pol = uctPolReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_var : uniformStdLayout.reg .var = uctVarReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_done : uniformStdLayout.reg .done = uctDoneReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_outer : uniformStdLayout.reg .outer = uctOuterReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_remaining : uniformStdLayout.reg .remaining = uctRemainingReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_max : uniformStdLayout.reg .max = uctMaxReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_length : uniformStdLayout.reg .length = uctLengthReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_fresh : uniformStdLayout.reg .fresh = uctFreshReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_count : uniformStdLayout.reg .count = uctCountReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_tmp : uniformStdLayout.reg .tmp = uctTmpReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_inputBase : uniformStdLayout.reg .inputBase = uctInputBaseReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_pol2 : uniformStdLayout.reg .pol2 = uctPol2Reg := rfl
@[stage_layout] lemma uniformStdLayout_reg_var2 : uniformStdLayout.reg .var2 = uctVar2Reg := rfl
@[stage_layout] lemma uniformStdLayout_reg_pol3 : uniformStdLayout.reg .pol3 = uctPol3Reg := rfl
@[stage_layout] lemma uniformStdLayout_reg_var3 : uniformStdLayout.reg .var3 = uctVar3Reg := rfl
@[stage_layout] lemma uniformStdLayout_reg_posPol : uniformStdLayout.reg .posPol = uctPosPolReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_negPol : uniformStdLayout.reg .negPol = uctNegPolReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_carryPol : uniformStdLayout.reg .carryPol = uctCarryPolReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_carryVal : uniformStdLayout.reg .carryVal = uctCarryValReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_outBase : uniformStdLayout.reg .outBase = uctOutBaseReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_outLen : uniformStdLayout.reg .outLen = uctOutLenReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_savedBound : uniformStdLayout.reg .savedBound = uctSavedBoundReg := rfl
@[stage_layout] lemma uniformStdLayout_reg_seen : uniformStdLayout.reg .seen = uctSeenReg := rfl

/-! ## The reserved write region of the clause-boundary scratch reset

The reset zeroes the scratch registers and the canonical polarity pair; as new scratch
registers appear they land in the free gap below the input window.  The reservation
therefore contains the whole gap, so growing the scratch list changes neither this
footprint nor the frame and zero-tail facts derived from it. -/

/-- The scratch roles the clause-boundary reset zeroes. -/
@[stage_boundary] def uniformEmitScratchResetRoles : Finset UniformProducerRole :=
  { .pol, .var, .done, .length, .remaining, .pol2, .var2, .pol3, .var3, .carryPol,
    .carryVal }

/-- The reserved write region of the clause-boundary scratch reset: the scratch roles, the
canonical polarity pair, and the free gap below the input window. -/
@[stage_boundary] def uniformEmitScratchResetFoot (R : RegLayout UniformProducerRole) :
    RegLayout.Foot R :=
  ⟨uniformEmitScratchResetRoles ∪ { .posPol, .negPol }, Set.Ico R.top uniformStartNat,
    fun _ ha => ha.1⟩

/-- The low-level reservation of the scratch reset is the denotation of its footprint. -/
@[stage_boundary] lemma uniformEmitScratchResetFoot_denote :
    (uniformEmitScratchResetFoot uniformStdLayout).denote =
      uniformEmitScratchResetReserved := by
  have himg : ((uniformEmitScratchResetFoot uniformStdLayout).regs.image
      uniformStdLayout.reg : Finset ℕ) =
      (uniformEmitScratchRegs.toFinset ∪ {uctPosPolReg, uctNegPolReg}).filter (· < 25) := by
    decide
  ext r
  have hregs : (∃ role ∈ (uniformEmitScratchResetFoot uniformStdLayout).regs,
      uniformStdLayout.reg role = r) ↔
      (r ∈ uniformEmitScratchRegs ∨ r = uctPosPolReg ∨ r = uctNegPolReg) ∧ r < 25 := by
    rw [← Finset.mem_image, himg]
    simp [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert]
    intro _
    exact ⟨fun h => h.elim (fun e => Or.inr (Or.inl e))
        (fun h' => h'.elim (fun e => Or.inr (Or.inr e)) Or.inl),
      fun h => h.elim (fun e => Or.inr (Or.inr e))
        (fun h' => h'.elim Or.inl (fun e => Or.inr (Or.inl e)))⟩
  rw [RegLayout.Foot.mem_denote, hregs]
  have hgap : r ∈ (uniformEmitScratchResetFoot uniformStdLayout).mem ↔
      25 ≤ r ∧ r < uniformStartNat := by
    simp [uniformEmitScratchResetFoot, uniformStdLayout_top, Set.mem_Ico]
  rw [hgap]
  have hmem_iff : r ∈ uniformEmitScratchResetReserved ↔
      (r ∈ uniformEmitScratchRegs ∨ r = uctPosPolReg ∨ r = uctNegPolReg) ∨
        (25 ≤ r ∧ r < uniformStartNat) := by
    simp [uniformEmitScratchResetReserved, or_assoc]
  rw [hmem_iff]
  have hlt : r ∈ uniformEmitScratchRegs → r < uniformStartNat :=
    uniformEmitScratchRegs_mem_lt_start r
  constructor
  · rintro (⟨ha, _⟩ | hg)
    · exact Or.inl ha
    · exact Or.inr hg
  · rintro (ha | hg)
    · rcases ha with hm | heq | heq
      · by_cases h : r < 25
        · exact Or.inl ⟨Or.inl hm, h⟩
        · exact Or.inr ⟨by omega, hlt hm⟩
      · subst heq
        exact Or.inl ⟨Or.inr (Or.inl rfl), by decide⟩
      · subst heq
        exact Or.inl ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact Or.inr hg

/-! ## The reserved write region of one outer iteration body

The body writes low registers, the writer window and the two control cells; everything at
or above the writer temporary cell address `M + uctTmpJ + 1` is preserved.  The
reservation covers the whole low register file (all roles below the layout top plus the
gap up to the writer ceiling), so an extra scratch register stays inside the contract. -/

/-- The register roles one outer iteration body may write: the whole low register file. -/
@[stage_boundary] def uniformEmitIterBodyRegs : Finset UniformProducerRole :=
  { .bound, .cursor, .pol, .var, .done, .outer, .remaining, .max, .length, .fresh, .count,
    .tmp, .inputBase, .pol2, .var2, .pol3, .var3, .posPol, .negPol, .carryPol, .carryVal,
    .outBase, .outLen, .savedBound, .seen }

/-- Every cell at or below the writer control ceiling `M + uctTmpJ`. -/
@[stage_boundary] def uniformEmitIterBodyFoot (R : RegLayout UniformProducerRole) (N : ℕ) :
    RegLayout.Foot R :=
  ⟨uniformEmitIterBodyRegs, Set.Ico R.top (uniformMNat N + uctTmpJ + 1), fun _ ha => ha.1⟩

/-- The reserved region is exactly the low cells at or below `M + uctTmpJ`. -/
@[stage_boundary] lemma uniformEmitIterBodyFoot_denote (N : ℕ) :
    (uniformEmitIterBodyFoot uniformStdLayout N).denote = Set.Iic (uniformMNat N + uctTmpJ) := by
  have hceil : 25 ≤ uniformMNat N + uctTmpJ := by
    simp [uniformMNat, uniformStartNat, uniformSlackNat, relocateControlGap, uctTmpJ]
    omega
  have hex : ∀ r, r < 25 → ∃ role, uniformStdLayout.reg role = r := by
    intro r hr
    interval_cases r
    all_goals first
      | exact ⟨.bound, rfl⟩ | exact ⟨.cursor, rfl⟩ | exact ⟨.pol, rfl⟩ | exact ⟨.var, rfl⟩
      | exact ⟨.done, rfl⟩ | exact ⟨.outer, rfl⟩ | exact ⟨.remaining, rfl⟩ | exact ⟨.max, rfl⟩
      | exact ⟨.length, rfl⟩ | exact ⟨.fresh, rfl⟩ | exact ⟨.count, rfl⟩ | exact ⟨.tmp, rfl⟩
      | exact ⟨.inputBase, rfl⟩ | exact ⟨.pol2, rfl⟩ | exact ⟨.var2, rfl⟩ | exact ⟨.pol3, rfl⟩
      | exact ⟨.var3, rfl⟩ | exact ⟨.posPol, rfl⟩ | exact ⟨.negPol, rfl⟩
      | exact ⟨.carryPol, rfl⟩ | exact ⟨.carryVal, rfl⟩ | exact ⟨.outBase, rfl⟩
      | exact ⟨.outLen, rfl⟩ | exact ⟨.savedBound, rfl⟩ | exact ⟨.seen, rfl⟩
  ext r
  simp only [uniformEmitIterBodyFoot, RegLayout.Foot.mem_denote, Set.mem_Ico, Set.mem_Iic]
  constructor
  · intro h
    rcases h with ⟨role, _, he⟩ | hmem
    · have hlt := uniformStdLayout.reg_lt_top role
      have htop := uniformStdLayout_top
      omega
    · omega
  · intro h
    by_cases hr : r < 25
    · obtain ⟨role, he⟩ := hex r hr
      refine Or.inl ⟨role, ?_, he⟩
      cases role <;> simp [uniformEmitIterBodyRegs]
    · right
      have htop := uniformStdLayout_top
      omega

/-! ## One outer iteration body as a bundled stage -/

/-- The decoded cells of one iteration's input window hold only `0`/`1` after the length
decode.  A predicate def so that boundary statements need not name the raw program. -/
@[stage_boundary] def uniformEmitIterCellsLeOne (R : RegLayout UniformProducerRole)
    (N : ℕ) (c : Clause) (addr : ℕ) (σ : Store) : Prop :=
  ∀ i, addr + c.lits.length + 1 ≤ i →
    i < addr + c.lits.length + 1 + 2 + 2 * N →
    (decodeNatProgramAtL R.reg .cursor .length .done .savedBound).eval
      (uniformEmitScratchResetProg.eval σ) i ≤ 1

/-- Entry state of one outer iteration: the clause-boundary relation, the saved bound and
the global store bound at the tight envelope. -/
@[stage_boundary] def uniformEmitIterEntry (N : ℕ) (c : Clause) (cs : List Clause)
    (tail pref : Bits) (addr base : ℕ) (σ : Store) : Prop :=
  CNFEmitRel (uniformMNat N) uctCurJ uctTmpJ uniformStartNat
    uctCursorReg uctPolReg uctVarReg uctDoneReg uctLengthReg uctRemainingReg
    uctPol2Reg uctVar2Reg uctPol3Reg uctVar3Reg uctPosPolReg uctNegPolReg
    uctCarryPolReg uctCarryValReg uctFreshReg uctOuterReg N N base
    (c :: cs) tail pref addr σ ∧
  σ uctSavedBoundReg = N ∧
  StoreValuesLe (uniformEmitTightEnvelope N) σ

/-- Exit state of one outer iteration: the boundary relation one clause on, with the same
saved bound. -/
@[stage_boundary] def uniformEmitIterExit (N : ℕ) (c : Clause) (cs : List Clause)
    (tail pref : Bits) (addr base : ℕ) (σ : Store) : Prop :=
  CNFEmitRel (uniformMNat N) uctCurJ uctTmpJ uniformStartNat
    uctCursorReg uctPolReg uctVarReg uctDoneReg uctLengthReg uctRemainingReg
    uctPol2Reg uctVar2Reg uctPol3Reg uctVar3Reg uctPosPolReg uctNegPolReg
    uctCarryPolReg uctCarryValReg uctFreshReg uctOuterReg N N
    (clauseToThree base c.lits).2 cs tail
    (pref ++ encodeThreeClausesPayload (clauseToThree base c.lits).1)
    (addr + (encodeList encodeLiteral c.lits).length) σ ∧
  σ uctSavedBoundReg = N

/-- One outer iteration body as a bundled stage: from a clause-boundary entry the body
reaches the next boundary, writes only inside the reserved low region, and is bounded by
the dispatch envelope.  The window premises are numeric budgets, like the
`..._stage_of_bounds` contracts of the evaluator. -/
@[stage_contract] lemma uniformEmitIterBody_stage_of_cnfEmitRel
    (N inputEnd : ℕ) (c : Clause) (cs : List Clause) (tail pref : Bits) (addr base : ℕ)
    (hwin : SplitTailEmitWindow inputEnd (base + c.lits.length) base c.lits
      ((cs.map encodeClause).flatten ++ tail) (addr + c.lits.length + 1))
    (hinputEnd : inputEnd ≤ uniformEmitLongValueEnvelope N)
    (hend : inputEnd + 2 + 2 * N ≤ uniformEmitLongValueEnvelope N)
    (hwr : uniformStartNat + pref.length + N + N + base + 6 <
      uniformMNat N + uctCurJ) :
    LayoutSpec uniformStdLayout (uniformEmitDispatchEnvelope N)
      (fun σ => uniformEmitIterEntry N c cs tail pref addr base σ ∧
        uniformEmitIterCellsLeOne uniformStdLayout N c addr σ)
      uniformEmitIterBody
      (uniformEmitIterBodyFoot uniformStdLayout N)
      (uniformEmitIterExit N c cs tail pref addr base) := by
  intro σ hP
  obtain ⟨⟨hrel, hb, hσ⟩, hcell⟩ := hP
  have hbounded := programBoundedIn_uniformEmitIterBody_of_cnfEmitRel N inputEnd c cs tail
    pref addr base σ hrel hb hσ hcell hwin hinputEnd hend hwr
  obtain ⟨τ, hτ, hrelτ, hbτ⟩ := uniformEmitIterBody_eval_of_rel N c cs tail pref addr base σ
    hrel hb
  subst τ
  have hframe := uniformEmitIterBody_eval_frame_of_rel N c cs tail pref addr base σ hrel hb
  refine ⟨⟨hrelτ, hbτ⟩, ?_, hbounded⟩
  intro r hr
  have hgt : uniformMNat N + uctTmpJ < r := by
    have hden := uniformEmitIterBodyFoot_denote N
    have hnotin : r ∉ (uniformEmitIterBodyFoot uniformStdLayout N).denote := hr
    rw [hden] at hnotin
    simpa [Set.mem_Iic] using hnotin
  obtain ⟨τ', hτeq, _, _, hhi⟩ := hframe
  rw [hτeq]
  exact hhi r hgt

#check_stage_discipline all

end NPComplete.CookLevin

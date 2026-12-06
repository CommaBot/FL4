import L4vRefX64.Rel.State
import L4vRefX64.Spec.MachineMonad

namespace L4vRefX64.Rel

open L4vRefX64.Prim
open L4vRefX64.Spec
open Fl4Spec
open Classical

noncomputable section

theorem mrel_ignoreFailure {σH σL : Type} [Nonempty σH] {Rs : σH → σL → Prop}
    {mH : HolNonDet σH Unit} {mL : NonDet σL Unit}
    (hm : MRel Rs Eq mH mL) :
    MRel Rs Eq (MachineMonad.ignore_failure mH) (Fl4Spec.ignoreFailure mL) := by
  intro sH sL hs
  obtain ⟨_, h1, h2⟩ := hm sH sL hs
  have hempty : (mH sH).1 = ∅ ↔ (mL sL).1 = ∅ := by
    constructor
    · intro hH; ext ⟨aL, sL'⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro hmL; obtain ⟨aH, sH', hmH, _, _⟩ := h2 aL sL' hmL; rw [hH] at hmH; exact hmH
    · intro hL; ext ⟨aH, sH'⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro hmH; obtain ⟨aL, sL', hmL, _, _⟩ := h1 aH sH' hmH; rw [hL] at hmL; exact hmL
  by_cases hH : (mH sH).1 = ∅
  · have hL : (mL sL).1 = ∅ := hempty.mp hH
    have heqH : MachineMonad.ignore_failure mH sH = ({((), sH)}, false) := by
      unfold MachineMonad.ignore_failure
      simp [hH, holIf_eq, holEq_eq_true, HolCompleteLattice.holBot, holInsert_eq]
    have heqL : Fl4Spec.ignoreFailure mL sL = ({((), sL)}, False) := by
      unfold Fl4Spec.ignoreFailure; simp [hL]
    rw [heqH, heqL]
    refine ⟨by simp, ?_, ?_⟩
    · intro aH sH' hm; simp at hm; exact ⟨(), sL, by simp, rfl, hm ▸ hs⟩
    · intro aL sL' hm; simp at hm; exact ⟨(), sH, by simp, rfl, hm ▸ hs⟩
  · have hL : (mL sL).1 ≠ ∅ := fun h => hH (hempty.mpr h)
    have heqH : MachineMonad.ignore_failure mH sH = ((mH sH).1, false) := by
      unfold MachineMonad.ignore_failure
      simp [hH, holIf_eq, holEq_eq_true, HolCompleteLattice.holBot]
    have heqL : Fl4Spec.ignoreFailure mL sL = ((mL sL).1, False) := by
      unfold Fl4Spec.ignoreFailure; simp [hL]
    rw [heqH, heqL]
    exact ⟨by simp, h1, h2⟩

theorem mrel_machineRestLift
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : HolNonDet MachineTypes.machine_state_rest αH}
    {fL : MachineRestMonad αL}
    (hf : MRel RestRel Ra fH fL) :
    MRel (MachineStateRel RestRel) Ra
      (MachineMonad.machine_rest_lift fH) (Fl4Spec.machineRestLift fL) := by
  unfold MachineMonad.machine_rest_lift Fl4Spec.machineRestLift
  refine mrel_bind (mrel_gets fun msH msL hms => hms.rest_rel) ?_
  intro mrH mrL hmr
  obtain ⟨hfail, h1, h2⟩ := hf mrH mrL hmr
  refine mrel_bind (mrel_selectF (Ra := ProdRel Ra RestRel) hfail ⟨?_, ?_⟩) ?_
  · rintro ⟨aH, mrH'⟩ hmH
    obtain ⟨aL, mrL', hmL, ha, hr'⟩ := h1 aH mrH' hmH
    exact ⟨(aL, mrL'), hmL, ha, hr'⟩
  · rintro ⟨aL, mrL'⟩ hmL
    obtain ⟨aH, mrH', hmH, ha, hr'⟩ := h2 aL mrL' hmL
    exact ⟨(aH, mrH'), hmH, ha, hr'⟩
  · rintro ⟨aH, mrH'⟩ ⟨aL, mrL'⟩ ⟨ha, hmr'⟩
    simp only [holCaseProd_eq]
    refine mrel_kbind (mrel_modify fun msH msL hms => ?_) (mrel_return ha)
    exact { hms with rest_rel := hmr' }

theorem mrel_machineOpLift
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {fH : HolNonDet MachineTypes.machine_state_rest Unit}
    {fL : MachineRestMonad Unit}
    (hf : MRel RestRel Eq fH fL) :
    MRel (MachineStateRel RestRel) Eq
      (MachineMonad.machine_op_lift fH) (Fl4Spec.machineOpLift fL) := by
  unfold MachineMonad.machine_op_lift Fl4Spec.machineOpLift
  exact mrel_machineRestLift (mrel_ignoreFailure hf)

theorem mrel_doMachineOp
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {ZH ZL αH αL : Type} [Nonempty ZH] [Nonempty αH]
    {ExstRel : ZH → ZL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet MachineTypes.machine_state αH}
    {mL : MachineMonad αL}
    (hm : MRel (MachineStateRel RestRel) Ra mH mL) :
    MRel (StateRel RestRel ExstRel) Ra
      (Structures_A.do_machine_op mH) (Fl4Spec.doMachineOp mL) := by
  unfold Structures_A.do_machine_op Fl4Spec.doMachineOp
  refine mrel_bind (mrel_gets fun sH sL hs => hs.machineState_rel) ?_
  intro msH msL hms
  obtain ⟨hfail, h1, h2⟩ := hm msH msL hms
  refine mrel_bind (mrel_selectF (Ra := ProdRel Ra (MachineStateRel RestRel)) hfail ⟨?_, ?_⟩) ?_
  · rintro ⟨aH, msH'⟩ hmH
    obtain ⟨aL, msL', hmL, ha, hms'⟩ := h1 aH msH' hmH
    exact ⟨(aL, msL'), hmL, ha, hms'⟩
  · rintro ⟨aL, msL'⟩ hmL
    obtain ⟨aH, msH', hmH, ha, hms'⟩ := h2 aL msL' hmL
    exact ⟨(aH, msH'), hmH, ha, hms'⟩
  · rintro ⟨aH, msH'⟩ ⟨aL, msL'⟩ ⟨ha, hms'⟩
    simp only [holCaseProd_eq]
    refine mrel_kbind (mrel_modify fun sH sL hs => ?_) (mrel_return ha)
    exact { hs with machineState_rel := hms' }


end

end L4vRefX64.Rel

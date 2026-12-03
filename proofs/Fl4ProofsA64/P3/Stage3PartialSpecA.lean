/-
P3 (aarch64, A64-P3 Stage-3 integration; queue item 1): **spec frame of the partial-invocation successor pieces**.
`fl4ChargeBudget c false` (the timeout-disabled charge of `mcs_preemption_point`) keeps `SchedFrameA`
(`P3/SpecFrameCalcA`); the `consumedTime := 0` reset of the inactive branch is a record update off the frame fields.
Pure spec statements. No premise; new module.
-/
import Fl4ProofsA64.P3.SpecFrameSchedA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

instance (p : ObjRef) : SPresInst (refillResetRr (Z := Unit) p) := ⟨by unfold refillResetRr; spres⟩

instance (c : Ticks) (p : ObjRef) : SPresInst (fl4ChargeHead (Z := Unit) p c) := ⟨by unfold fl4ChargeHead; spres⟩

theorem fl4EndTimeslice_false_presA : SPresA (fl4EndTimeslice (Z := Unit) false) := by
  unfold fl4EndTimeslice
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  spres

instance (c : Ticks) : SPresInst (fl4ChargeBudget (Z := Unit) c false) :=
  ⟨by
    unfold fl4ChargeBudget
    have := fl4EndTimeslice_false_presA
    haveI : SPresInst (fl4EndTimeslice (Z := Unit) false) := ⟨this⟩
    spres⟩

end

end Fl4ProofsA64.P3.Sched

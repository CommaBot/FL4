/-
P4 (DESIGN.md §9), S1, AArch64: **thread selection, scheduling-context switch and timer reprogramming are charge
frames**, and with them `fl4Schedule` without the TCB-timer step: `fl4ScheduleRest` (`awaken`, `checkDomainTime`,
`fl4SelectThread`, `fl4ScAndTimer`), with `fl4Schedule = fl4Awaken >>= fl4ScheduleRest` (`fl4Schedule_eq`). No premises.
-/
import Fl4ProofsA64.P4.AcSched3

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

instance (limit : Nat) : IsFC (fl4NextDomain limit : SMonad Z Unit) := by
  unfold fl4NextDomain
  refine ⟨FCOp.bind (FCOp.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => MachineKeep.refl _) (fun _ => rfl)) fun _ => ?_⟩
  unfold doExtendedOp
  exact (inferInstance : IsFC _).fc

instance (limit : Nat) : IsFC (fl4ChooseNewThread limit : SMonad Z Unit) := by fcInst fl4ChooseNewThread
instance (limit : Nat) (c cur idle : ObjRef) (d : Domain) (w : Bool) :
    IsFC (fl4SelectCandidate limit c cur idle d w : SMonad Z Unit) := by fcInst fl4SelectCandidate

instance (limit : Nat) : IsFC (fl4SelectAction limit : SMonad Z Unit) := by
  unfold fl4SelectAction
  refine ⟨FCOp.bind FCOp.get fun s => FCOp.when _ ?_⟩
  dsimp only
  refine FCOp.bind ?_ fun _ => ?_
  · exact (inferInstance : IsFC _).fc
  · split <;> exact (inferInstance : IsFC _).fc

instance (limit : Nat) : IsFC (fl4SelectThread limit : SMonad Z Unit) := by fcInst fl4SelectThread
instance (q : List ObjRef) : IsFC (fl4ReleaseDeadline q : SMonad Z (Option Time)) := by fcInst fl4ReleaseDeadline
instance (timer : State Z → Fl4TimerView) : IsFC (fl4SetNextInterrupt timer : SMonad Z Unit) := by
  fcInst fl4SetNextInterrupt
instance : IsFC (fl4SwitchSchedContext : SMonad Z Unit) := by fcInst fl4SwitchSchedContext
instance (timer : State Z → Fl4TimerView) : IsFC (fl4ScAndTimer timer : SMonad Z Unit) := by fcInst fl4ScAndTimer

/-- `fl4Schedule` without the TCB-timer step `fl4Awaken`. -/
def fl4ScheduleRest (limit : Nat) (timer : State Z → Fl4TimerView) : SMonad Z Unit := do
  awaken
  checkDomainTime
  fl4SelectThread limit
  fl4ScAndTimer timer

theorem fl4Schedule_eq (limit : Nat) (timer : State Z → Fl4TimerView) :
    fl4Schedule limit timer = (fl4Awaken >>= fun _ => fl4ScheduleRest limit timer) := rfl

instance (limit : Nat) (timer : State Z → Fl4TimerView) : IsFC (fl4ScheduleRest limit timer : SMonad Z Unit) := by
  unfold fl4ScheduleRest; infer_instance

end

end Fl4ProofsA64.P4

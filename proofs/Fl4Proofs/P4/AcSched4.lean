/-
P4 (DESIGN.md §9), S1, AArch64: **thread selection, scheduling-context switch and timer reprogramming are charge
frames**, and with them `schedule` without the TCB-timer step: `fl4ScheduleRest` (`awaken`, `checkDomainTime`,
`fl4SelectThread`, `scAndTimer`), with `schedule = fl4Awaken >>= fl4ScheduleRest` (`fl4Schedule_eq`). No premises.
-/
import Fl4Proofs.P4.AcSched3

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

instance (limit : Nat) : IsFC (nextDomain limit : SMonad Z Unit) := by
  unfold nextDomain
  refine ⟨FCOp.bind (FCOp.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => MachineKeep.refl _) (fun _ => rfl)) fun _ => ?_⟩
  unfold doExtendedOp
  exact (inferInstance : IsFC _).fc

instance (limit : Nat) : IsFC (chooseNewThread limit : SMonad Z Unit) := by fcInst chooseNewThread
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
instance (timer : State Z → Fl4TimerView) : IsFC (setNextInterrupt timer : SMonad Z Unit) := by
  fcInst setNextInterrupt
instance : IsFC (switchSchedContext : SMonad Z Unit) := by fcInst switchSchedContext
instance (timer : State Z → Fl4TimerView) : IsFC (scAndTimer timer : SMonad Z Unit) := by fcInst scAndTimer

/-- `schedule` without the TCB-timer step `fl4Awaken`. -/
def fl4ScheduleRest (limit : Nat) (timer : State Z → Fl4TimerView) : SMonad Z Unit := do
  awaken
  checkDomainTime
  fl4SelectThread limit
  scAndTimer timer

theorem fl4Schedule_eq (limit : Nat) (timer : State Z → Fl4TimerView) :
    schedule limit timer = (fl4Awaken >>= fun _ => fl4ScheduleRest limit timer) := rfl

instance (limit : Nat) (timer : State Z → Fl4TimerView) : IsFC (fl4ScheduleRest limit timer : SMonad Z Unit) := by
  unfold fl4ScheduleRest; infer_instance

end

end Fl4Proofs.P4

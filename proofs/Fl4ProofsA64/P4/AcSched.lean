/-
P4 (DESIGN.md §9), S1, AArch64: **the scheduler is a charge frame.** `IsFC` instances for the heap readers, the queue
and scheduler-action operations, the refill library and the schedule. Every instance is `unfold f; infer_instance`
(plus `split` for a `match`). No premises.
-/
import Fl4ProofsA64.P4.AcSchedBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ### Heap readers -/

instance (p : ObjRef) : IsFC (getObject p : SMonad Z KernelObject) := by unfold getObject; infer_instance
instance {α : Type} (f : Tcb → α) (p : ObjRef) : IsFC (threadGet f p : SMonad Z α) := by
  unfold threadGet; infer_instance
instance (p : ObjRef) : IsFC (getThreadState p : SMonad Z ThreadState) := by unfold getThreadState; infer_instance
instance (f : Tcb → Option ObjRef) (p : ObjRef) : IsFC (getTcbObjRef f p : SMonad Z (Option ObjRef)) := by
  unfold getTcbObjRef; infer_instance
instance (p : ObjRef) : IsFC (getSchedContext p : SMonad Z SchedContext) := by
  unfold getSchedContext
  refine ⟨FCOp.bind (IsFC.fc) fun obj => ?_⟩
  cases obj <;> first | exact (inferInstance : IsFC _).fc | skip
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : IsFC (getScObjRef f p : SMonad Z (Option ObjRef)) := by
  unfold getScObjRef; infer_instance
instance (p : ObjRef) : IsFC (getRefills p : SMonad Z (List Refill)) := by unfold getRefills; infer_instance
instance (p : ObjRef) : IsFC (getRefillHead p : SMonad Z Refill) := by unfold getRefillHead; infer_instance
instance (p : ObjRef) : IsFC (getRefillTail p : SMonad Z Refill) := by unfold getRefillTail; infer_instance
instance (p : ObjRef) : IsFC (isRoundRobin p : SMonad Z Bool) := by unfold isRoundRobin; infer_instance
instance (p : ObjRef) : IsFC (getScActive p : SMonad Z Bool) := by unfold getScActive; infer_instance
instance (p : ObjRef) : IsFC (getScRefillReady p : SMonad Z Bool) := by unfold getScRefillReady; infer_instance
instance (p : ObjRef) (u : Ticks) : IsFC (getScRefillSufficient p u : SMonad Z Bool) := by
  unfold getScRefillSufficient; infer_instance
instance (p : ObjRef) (u : Ticks) : IsFC (fl4GetScRefillSufficient p u : SMonad Z Bool) := by
  unfold fl4GetScRefillSufficient; infer_instance

/-! ### Queues and the scheduler action -/

instance (a : SchedulerAction) : IsFC (setSchedulerAction a : SMonad Z Unit) := by
  unfold setSchedulerAction
  exact IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => MachineKeep.refl _) (fun _ => rfl)
instance (q : List ObjRef) : IsFC (setReleaseQueue q : SMonad Z Unit) := by
  unfold setReleaseQueue
  exact IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => MachineKeep.refl _) (fun _ => rfl)
instance (d : Domain) (p : Priority) (q : ReadyQueue) : IsFC (setTcbQueue d p q : SMonad Z Unit) := by
  unfold setTcbQueue
  exact IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => MachineKeep.refl _) (fun _ => rfl)
instance (d : Domain) (p : Priority) : IsFC (getTcbQueue d p : SMonad Z ReadyQueue) := by
  unfold getTcbQueue; infer_instance
instance (act : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : IsFC (tcbSchedAction act t : SMonad Z Unit) := by
  unfold tcbSchedAction; infer_instance
instance (t : ObjRef) : IsFC (tcbReleaseRemove t : SMonad Z Unit) := by
  unfold tcbReleaseRemove
  have : IsFC (NonDet.modify (fun s : State Z => { s with reprogramTimer := true }) : SMonad Z Unit) :=
    IsFC.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => MachineKeep.refl _) (fun _ => rfl)
  infer_instance

end

end Fl4ProofsA64.P4

/-
P3x (aarch64, a64p8 W4-p3x V1): `PI NeR` instances of the scheduler / IPC spec functions, **generated** from
`P3/SpecFrameSchedA` and `P3/SpecFrameIpcA` (`handoff/tools/gen_inst.py`: every `SPresInst (f …) := ⟨by unfold f; spres⟩`
becomes `PI NeR (f …) := ⟨by unfold f; pi⟩`). No premise; new module.
-/
import Fl4ProofsA64.P3.ExtPresCoreA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

instance (mop : NonDet MachineState α) : PI NeR (doMachineOp (Z := Unit) mop) := ⟨by unfold doMachineOp; pi⟩
instance (p : ObjRef) : PI NeR (getObject (Z := Unit) p) := ⟨by unfold getObject; pi⟩
instance (p : ObjRef) (f : SchedContext → SchedContext) : PI NeR (updateSchedContext (Z := Unit) p f) :=
  ⟨by unfold updateSchedContext; pi⟩


instance {α : Type} (f : Tcb → α) (t : ObjRef) : PI NeR (threadGet (Z := Unit) f t) :=
  ⟨by unfold threadGet; pi⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : PI NeR (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; pi⟩
instance (r : ObjRef) : PI NeR (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; pi⟩
instance (d : Domain) (p : Priority) : PI NeR (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; pi⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : PI NeR (setTcbQueue (Z := Unit) d p q) :=
  ⟨by unfold setTcbQueue; pi⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : PI NeR (tcbSchedAction (Z := Unit) a t) :=
  ⟨by unfold tcbSchedAction; pi⟩
instance (a : SchedulerAction) : PI NeR (setSchedulerAction (Z := Unit) a) :=
  ⟨by unfold setSchedulerAction; pi⟩
instance (t : ObjRef) : PI NeR (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; pi⟩
instance (p : ObjRef) : PI NeR (getObject (Z := Unit) p) := ⟨by unfold getObject; pi⟩
instance (p : ObjRef) : PI NeR (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; pi⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : PI NeR (getScObjRef (Z := Unit) f p) :=
  ⟨by unfold getScObjRef; pi⟩
instance (p : ObjRef) : PI NeR (getRefills (Z := Unit) p) := ⟨by unfold getRefills; pi⟩
instance (p : ObjRef) : PI NeR (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; pi⟩
instance (p : ObjRef) : PI NeR (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; pi⟩
instance (p : ObjRef) : PI NeR (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; pi⟩
instance (p : ObjRef) (u : Ticks) : PI NeR (getScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold getScRefillSufficient; pi⟩
instance (p : ObjRef) (u : Ticks) : PI NeR (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; pi⟩
instance (p : ObjRef) : PI NeR (getScActive (Z := Unit) p) := ⟨by unfold getScActive; pi⟩
instance (p : ObjRef) : PI NeR (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; pi⟩
instance : PI NeR (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; pi⟩
instance (t : ObjRef) : PI NeR (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; pi⟩
instance : PI NeR (fl4ChooseThread (Z := Unit)) := ⟨by unfold fl4ChooseThread; pi⟩
instance (t : ObjRef) : PI NeR (fl4SwitchToThread (Z := Unit) t) := ⟨by unfold fl4SwitchToThread; pi⟩
instance (eop : DetExtMonad Unit) : PI NeR (doExtendedOp (Z := Unit) eop) := ⟨by unfold doExtendedOp; pi⟩
instance (limit : Nat) : PI NeR (fl4NextDomain (Z := Unit) limit) := ⟨by unfold fl4NextDomain; pi⟩
instance (limit : Nat) : PI NeR (fl4ChooseNewThread (Z := Unit) limit) := ⟨by unfold fl4ChooseNewThread; pi⟩
instance (limit : Nat) (c cu i : ObjRef) (d : Domain) (w : Bool) :
    PI NeR (fl4SelectCandidate (Z := Unit) limit c cu i d w) := ⟨by unfold fl4SelectCandidate; pi⟩
instance (p : CslotPtr) : PI NeR (getCap (Z := Unit) p) := ⟨by unfold getCap; pi⟩
instance (p : ObjRef) (f : Refill → Refill) : PI NeR (updateRefillHd (Z := Unit) p f) :=
  ⟨by unfold updateRefillHd; pi⟩
instance (p : ObjRef) (f : Refill → Refill) : PI NeR (updateRefillTl (Z := Unit) p f) :=
  ⟨by unfold updateRefillTl; pi⟩
instance (p : ObjRef) (r : Refill) : PI NeR (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; pi⟩
instance (p : ObjRef) : PI NeR (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; pi⟩
instance (p : ObjRef) : PI NeR (refillSize (Z := Unit) p) := ⟨by unfold refillSize; pi⟩
instance (p : ObjRef) : PI NeR (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; pi⟩
instance (p : ObjRef) : PI NeR (refillFull (Z := Unit) p) := ⟨by unfold refillFull; pi⟩
instance (p : ObjRef) (r : Refill) : PI NeR (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; pi⟩
instance (p : ObjRef) : PI NeR (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; pi⟩
instance (p : ObjRef) : PI NeR (refillHeadOverlappingLoop (Z := Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; pi⟩
instance (p : ObjRef) : PI NeR (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; pi⟩
instance (o : Option ObjRef) (a b : Option Bool) : PI NeR (ifCondRefillUnblockCheck (Z := Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; pi⟩
instance (p : ObjRef) : PI NeR (mergeNonoverlappingHeadRefill (Z := Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; pi⟩
instance (m : Ticks) (p : ObjRef) : PI NeR (headInsufficientLoopWith (Z := Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; pi⟩
instance (p : ObjRef) (u : Ticks) : PI NeR (chargeEntireHeadRefill (Z := Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; pi⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : PI NeR (handleOverrunWith (Z := Unit) l p u) :=
  ⟨by unfold handleOverrunWith; pi⟩
instance (l m u : Ticks) : PI NeR (refillBudgetCheckWith (Z := Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; pi⟩
instance (u : Ticks) : PI NeR (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; pi⟩
instance (u : Ticks) : PI NeR (refillBudgetCheckRoundRobin (Z := Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; pi⟩
instance : PI NeR (fl4CommitTime (Z := Unit)) := ⟨by unfold fl4CommitTime; pi⟩
instance : PI NeR (fl4SwitchSchedContext (Z := Unit)) := ⟨by unfold fl4SwitchSchedContext; pi⟩
instance (q : List ObjRef) : PI NeR (fl4ReleaseDeadline (Z := Unit) q) := ⟨by unfold fl4ReleaseDeadline; pi⟩
instance (timer : State Unit → Fl4TimerView) : PI NeR (fl4SetNextInterrupt (Z := Unit) timer) :=
  ⟨by unfold fl4SetNextInterrupt; pi⟩
instance (timer : State Unit → Fl4TimerView) : PI NeR (fl4ScAndTimer (Z := Unit) timer) :=
  ⟨by unfold fl4ScAndTimer; pi⟩
instance : PI NeR (tcbReleaseDequeue (Z := Unit)) := ⟨by unfold tcbReleaseDequeue; pi⟩
instance : PI NeR (awaken (Z := Unit)) := ⟨by unfold awaken; pi⟩
instance : PI NeR (checkDomainTime (Z := Unit)) := ⟨by unfold checkDomainTime; pi⟩
instance (lookup : Bool) (t : ObjRef) : PI NeR (lookupIpcBuffer (Z := Unit) lookup t) :=
  ⟨by unfold lookupIpcBuffer; pi⟩
instance (scPtr : ObjRef) (cap : Ticks) (toUs : Ticks → Word64) :
    PI NeR (schedContextUpdateConsumedWith (Z := Unit) cap toUs scPtr) :=
  ⟨by unfold schedContextUpdateConsumedWith; pi⟩
instance (t : ObjRef) : PI NeR (schedContextCancelYieldTo (Z := Unit) t) :=
  ⟨by unfold schedContextCancelYieldTo; pi⟩
instance (t : ObjRef) : PI NeR (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; pi⟩
instance (r : ObjRef) (ts : ThreadState) [NotRvm ts] : PI NeR (setThreadState (Z := Unit) r ts) :=
  ⟨by unfold setThreadState; pi⟩
instance (t : ObjRef) : PI NeR (archActivateIdleThread (Z := Unit) t) :=
  ⟨by unfold archActivateIdleThread; pi⟩
instance (t : ObjRef) : PI NeR (fl4ActivateState (Z := Unit) t) := ⟨by unfold fl4ActivateState; pi⟩
instance : PI NeR (fl4ActivateThread (Z := Unit)) := ⟨by unfold fl4ActivateThread; pi⟩
instance {α : Type} [Nonempty α] (C : α → KernelObject) (ptr : ObjRef) :
    PI NeR (getSimpleKo (Z := Unit) C ptr) := ⟨by unfold getSimpleKo; pi⟩
instance {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (ptr : ObjRef) :
    PI NeR (getSkObjRef (Z := Unit) C f ptr) := ⟨by unfold getSkObjRef; pi⟩
instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β) (R : β → β → Prop) :
    PI NeR (orderedInsert (Z := Unit) t ts f R) := ⟨by unfold orderedInsert; pi⟩
instance (t : ObjRef) (qs : List ObjRef) : PI NeR (tcbAppend (Z := Unit) t qs) := ⟨by unfold tcbAppend; pi⟩
instance (t e : ObjRef) : PI NeR (tcbEpDequeue (Z := Unit) t e) := ⟨by unfold tcbEpDequeue; pi⟩
instance (t e : ObjRef) : PI NeR (tcbNtfnDequeue (Z := Unit) t e) := ⟨by unfold tcbNtfnDequeue; pi⟩
instance (t e : ObjRef) (b : Bool) : PI NeR (tcbEpAppend (Z := Unit) t e b) := ⟨by unfold tcbEpAppend; pi⟩
instance (t e : ObjRef) : PI NeR (tcbNtfnAppend (Z := Unit) t e) := ⟨by unfold tcbNtfnAppend; pi⟩
instance (t : ObjRef) : PI NeR (tcbReleaseEnqueue (Z := Unit) t) := ⟨by unfold tcbReleaseEnqueue; pi⟩
instance (p : ObjRef) : PI NeR (postpone (Z := Unit) p) := ⟨by unfold postpone; pi⟩
instance (p : ObjRef) : PI NeR (schedContextResume (Z := Unit) p) := ⟨by unfold schedContextResume; pi⟩
instance (t : ObjRef) : PI NeR (testReschedule (Z := Unit) t) := ⟨by unfold testReschedule; pi⟩
instance (sc t : ObjRef) : PI NeR (schedContextDonate (Z := Unit) sc t) :=
  ⟨by unfold schedContextDonate; pi⟩
instance (t n : ObjRef) : PI NeR (maybeDonateSc (Z := Unit) t n) := ⟨by unfold maybeDonateSc; pi⟩
instance (n t : ObjRef) : PI NeR (maybeReturnSc (Z := Unit) n t) := ⟨by unfold maybeReturnSc; pi⟩
instance (sc r : ObjRef) : PI NeR (replyUnlinkSc (Z := Unit) sc r) := ⟨by unfold replyUnlinkSc; pi⟩
instance (t r : ObjRef) : PI NeR (replyUnlinkTcb (Z := Unit) t r) := ⟨by unfold replyUnlinkTcb; pi⟩
instance (c r : ObjRef) : PI NeR (replyRemove (Z := Unit) c r) := ⟨by unfold replyRemove; pi⟩
instance (t r : ObjRef) : PI NeR (replyRemoveTcb (Z := Unit) t r) := ⟨by unfold replyRemoveTcb; pi⟩
instance (sc r : ObjRef) : PI NeR (bindScReply (Z := Unit) sc r) := ⟨by unfold bindScReply; pi⟩
instance (c e r : ObjRef) (d : Bool) : PI NeR (replyPush (Z := Unit) c e r d) :=
  ⟨by unfold replyPush; pi⟩
instance (s : ThreadState) : PI NeR (getBlockingObject (Z := Unit) s) := ⟨by unfold getBlockingObject; pi⟩
instance (s : ThreadState) (t : ObjRef) (r : Option ObjRef) : PI NeR (blockedCancelIpc (Z := Unit) s t r) :=
  ⟨by unfold blockedCancelIpc; pi⟩
instance (t n : ObjRef) : PI NeR (cancelSignal (Z := Unit) t n) := ⟨by unfold cancelSignal; pi⟩
instance (t : ObjRef) : PI NeR (cancelIpc (Z := Unit) t) := ⟨by unfold cancelIpc; pi⟩
instance (n : ObjRef) (q : List ObjRef) (b : Badge) : PI NeR (updateWaitingNtfn (Z := Unit) n q b) :=
  ⟨by unfold updateWaitingNtfn; pi⟩
instance (t e : ObjRef) (b : Badge) (g gr c : Bool) : PI NeR (sendIpcBlocked (Z := Unit) t e b g gr c) :=
  ⟨by unfold sendIpcBlocked; pi⟩
instance (n : ObjRef) (b : Badge) : PI NeR (sendSignal (Z := Unit) n b) := ⟨by unfold sendSignal; pi⟩
instance (sc : ObjRef) : PI NeR (fl4SchedContextUpdateConsumed (Z := Unit) sc) :=
  ⟨by unfold fl4SchedContextUpdateConsumed; pi⟩
instance (t : ObjRef) : PI NeR (isValidTimeoutHandler (Z := Unit) t) :=
  ⟨by unfold isValidTimeoutHandler; pi⟩
instance (t : ObjRef) (i : MessageInfo) : PI NeR (setMessageInfo (Z := Unit) t i) :=
  ⟨by unfold setMessageInfo; pi⟩
instance (irq : Irq) : PI NeR (getIrqSlot (Z := Unit) irq) := ⟨by unfold getIrqSlot; pi⟩
instance (irq : Irq) : PI NeR (archMaskIrqSignal (Z := Unit) irq) := ⟨by unfold archMaskIrqSignal; pi⟩


end

end Fl4ProofsA64.P3.Sched

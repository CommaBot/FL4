/-
P3 (aarch64, A64-P3 sigwake2): **the spec's machine state across the wake** (`wake_msA`): no step of `specWake` writes
it. The instance list is `P3/Stage3WkKeepA`'s. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3WkKeepA
import Fl4ProofsA64.P3.NtfnWakeA
import Fl4ProofsA64.P3.IpcXferLoopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched

noncomputable section

/-- The machine state is kept. -/
def MsEqA (σ σ' : State Unit) : Prop := σ'.machineState = σ.machineState

instance : PreO MsEqA := ⟨fun _ => rfl, fun h1 h2 => Eq.trans h2 h1⟩

class MsInst {α : Type} (m : SMonad Unit α) : Prop where
  pres : PresR MsEqA m

theorem msEq_maybeM {α : Type} {f : α → SMonad Unit Unit} (hf : ∀ a, PresR MsEqA (f a)) (o : Option α) :
    PresR MsEqA (NonDet.maybeM f o) := by
  cases o
  · exact PresR.pure _
  · exact hf _

macro "mspres" : tactic => `(tactic|
  repeat' (first
    | exact MsInst.pres
    | exact PresR.pure _
    | exact PresR.gets _
    | exact PresR.get
    | exact PresR.getsThe _
    | exact PresR.assertOpt _
    | exact PresR.assert _
    | exact PresR.fail
    | exact PresR.selectF _
    | exact PresR.modify _ (fun _ => rfl)
    | refine msEq_maybeM (fun _ => ?_) _
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | refine PresR.mapM (fun _ => ?_) _
    | refine PresR.whileLoop (fun _ => ?_) _
    | dsimp only
    | split))

instance (p : ObjRef) (o : KernelObject) : MsInst (setObject (Z := Unit) p o) := ⟨setObject_msA p o⟩
instance (f : Tcb → Tcb) (t : ObjRef) : MsInst (threadSet (Z := Unit) f t) := ⟨by unfold threadSet; mspres⟩
instance (p : ObjRef) (f : SchedContext → SchedContext) : MsInst (updateSchedContext (Z := Unit) p f) :=
  ⟨by unfold updateSchedContext; mspres⟩
instance (f : (Option ObjRef → Option ObjRef) → SchedContext → SchedContext) (p : ObjRef) (v : Option ObjRef) :
    MsInst (setScObjRef (Z := Unit) f p v) := ⟨by unfold setScObjRef; mspres⟩
instance (f : (Option ObjRef → Option ObjRef) → Tcb → Tcb) (t : ObjRef) (v : Option ObjRef) :
    MsInst (setTcbObjRef (Z := Unit) f t v) := ⟨by unfold setTcbObjRef; mspres⟩
instance (f : Notification → Option ObjRef) (p : ObjRef) : MsInst (getNtfnObjRef (Z := Unit) f p) :=
  ⟨by unfold getNtfnObjRef getSkObjRef getSimpleKo; mspres⟩
instance {α : Type} (f : Tcb → α) (t : ObjRef) : MsInst (threadGet (Z := Unit) f t) := ⟨by unfold threadGet; mspres⟩
instance (f : Tcb → Option ObjRef) (r : ObjRef) : MsInst (getTcbObjRef (Z :=
  Unit) f r) :=
  ⟨by unfold getTcbObjRef; mspres⟩
instance (r : ObjRef) : MsInst (getThreadState (Z := Unit) r) := ⟨by unfold getThreadState; mspres⟩
instance (d : Domain) (p : Priority) : MsInst (getTcbQueue (Z := Unit) d p) := ⟨by unfold getTcbQueue; mspres⟩
instance (d : Domain) (p : Priority) (q : ReadyQueue) : MsInst (setTcbQueue (Z :=
  Unit) d p q) :=
  ⟨by unfold setTcbQueue; mspres⟩
instance (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) : MsInst (tcbSchedAction (Z :=
  Unit) a t) :=
  ⟨by unfold tcbSchedAction; mspres⟩
instance (a : SchedulerAction) : MsInst (setSchedulerAction (Z := Unit) a) := ⟨by unfold setSchedulerAction; mspres⟩
instance (t : ObjRef) : MsInst (tcbReleaseRemove (Z := Unit) t) := ⟨by unfold tcbReleaseRemove; mspres⟩
instance (p : ObjRef) : MsInst (getObject (Z := Unit) p) := ⟨by unfold getObject; mspres⟩
instance (p : ObjRef) : MsInst (getSchedContext (Z := Unit) p) := ⟨by unfold getSchedContext; mspres⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : MsInst (getScObjRef (Z :=
  Unit) f p) :=
  ⟨by unfold getScObjRef; mspres⟩
instance (p : ObjRef) : MsInst (getRefills (Z := Unit) p) := ⟨by unfold getRefills; mspres⟩
instance (p : ObjRef) : MsInst (getRefillHead (Z := Unit) p) := ⟨by unfold getRefillHead; mspres⟩
instance (p : ObjRef) : MsInst (getRefillTail (Z := Unit) p) := ⟨by unfold getRefillTail; mspres⟩
instance (p : ObjRef) : MsInst (getScRefillReady (Z := Unit) p) := ⟨by unfold getScRefillReady; mspres⟩
instance (p : ObjRef) (u : Ticks) : MsInst (getScRefillSufficient (Z :=
  Unit) p u) :=
  ⟨by unfold getScRefillSufficient; mspres⟩
instance (p : ObjRef) (u : Ticks) : MsInst (fl4GetScRefillSufficient (Z :=
  Unit) p u) :=
  ⟨by unfold fl4GetScRefillSufficient; mspres⟩
instance (p : ObjRef) : MsInst (getScActive (Z := Unit) p) := ⟨by unfold getScActive; mspres⟩
instance (p : ObjRef) : MsInst (isRoundRobin (Z := Unit) p) := ⟨by unfold isRoundRobin; mspres⟩
instance : MsInst (rescheduleRequired (Z := Unit)) := ⟨by unfold rescheduleRequired; mspres⟩
instance (t : ObjRef) : MsInst (possibleSwitchTo (Z := Unit) t) := ⟨by unfold possibleSwitchTo; mspres⟩
instance (p : ObjRef) (f : Refill → Refill) : MsInst (updateRefillHd (Z :=
  Unit) p f) :=
  ⟨by unfold updateRefillHd; mspres⟩
instance (p : ObjRef) (f : Refill → Refill) : MsInst (updateRefillTl (Z :=
  Unit) p f) :=
  ⟨by unfold updateRefillTl; mspres⟩
instance (p : ObjRef) (r : Refill) : MsInst (refillAddTail (Z := Unit) p r) := ⟨by unfold refillAddTail; mspres⟩
instance (p : ObjRef) : MsInst (refillPopHead (Z := Unit) p) := ⟨by unfold refillPopHead; mspres⟩
instance (p : ObjRef) : MsInst (refillSize (Z := Unit) p) := ⟨by unfold refillSize; mspres⟩
instance (p : ObjRef) : MsInst (refillSingle (Z := Unit) p) := ⟨by unfold refillSingle; mspres⟩
instance (p : ObjRef) : MsInst (refillFull (Z := Unit) p) := ⟨by unfold refillFull; mspres⟩
instance (p : ObjRef) (r : Refill) : MsInst (scheduleUsed (Z := Unit) p r) := ⟨by unfold scheduleUsed; mspres⟩
instance (p : ObjRef) : MsInst (mergeOverlappingRefills (Z := Unit) p) := ⟨by unfold mergeOverlappingRefills; mspres⟩
instance (p : ObjRef) : MsInst (refillHeadOverlappingLoop (Z :=
  Unit) p) :=
  ⟨by unfold refillHeadOverlappingLoop; mspres⟩
instance (p : ObjRef) : MsInst (refillUnblockCheck (Z := Unit) p) := ⟨by unfold refillUnblockCheck; mspres⟩
instance (o : Option ObjRef) (a b : Option Bool) : MsInst (ifCondRefillUnblockCheck (Z :=
  Unit) o a b) :=
  ⟨by unfold ifCondRefillUnblockCheck; mspres⟩
instance (p : ObjRef) : MsInst (mergeNonoverlappingHeadRefill (Z :=
  Unit) p) :=
  ⟨by unfold mergeNonoverlappingHeadRefill; mspres⟩
instance (m : Ticks) (p : ObjRef) : MsInst (headInsufficientLoopWith (Z :=
  Unit) m p) :=
  ⟨by unfold headInsufficientLoopWith; mspres⟩
instance (p : ObjRef) (u : Ticks) : MsInst (chargeEntireHeadRefill (Z :=
  Unit) p u) :=
  ⟨by unfold chargeEntireHeadRefill; mspres⟩
instance (l : Ticks) (p : ObjRef) (u : Ticks) : MsInst (handleOverrunWith (Z :=
  Unit) l p u) :=
  ⟨by unfold handleOverrunWith; mspres⟩
instance (l m u : Ticks) : MsInst (refillBudgetCheckWith (Z :=
  Unit) l m u) :=
  ⟨by unfold refillBudgetCheckWith; mspres⟩
instance (u : Ticks) : MsInst (fl4RefillBudgetCheck (Z := Unit) u) := ⟨by unfold fl4RefillBudgetCheck; mspres⟩
instance (u : Ticks) : MsInst (refillBudgetCheckRoundRobin (Z :=
  Unit) u) :=
  ⟨by unfold refillBudgetCheckRoundRobin; mspres⟩
instance (t : ObjRef) : MsInst (setThreadStateAct (Z := Unit) t) := ⟨by unfold setThreadStateAct; mspres⟩
instance {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β) (R : β → β → Prop) :
    MsInst (orderedInsert (Z :=
  Unit) t ts f R) :=
  ⟨by unfold orderedInsert; mspres⟩
instance (t : ObjRef) : MsInst (tcbReleaseEnqueue (Z := Unit) t) := ⟨by unfold tcbReleaseEnqueue; mspres⟩
instance (p : ObjRef) : MsInst (postpone (Z := Unit) p) := ⟨by unfold postpone; mspres⟩
instance (p : ObjRef) : MsInst (schedContextResume (Z := Unit) p) := ⟨by unfold schedContextResume; mspres⟩
instance (t : ObjRef) : MsInst (testReschedule (Z := Unit) t) := ⟨by unfold testReschedule; mspres⟩
instance (sc t : ObjRef) : MsInst (schedContextDonate (Z := Unit) sc t) := ⟨by unfold schedContextDonate; mspres⟩
instance (t n : ObjRef) : MsInst (maybeDonateSc (Z := Unit) t n) := ⟨by unfold maybeDonateSc; mspres⟩

instance (o : Option ObjRef) : MsInst (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) o) :=
  ⟨by unfold ifSporadicCurScTestRefillUnblockCheck; mspres⟩

theorem specWakeTail_msA (t n : ObjRef) : PresR MsEqA (specWakeTail t n) := by
  unfold specWakeTail; mspres

/-- **The spec's wake keeps the machine state.** -/
theorem wake_msA {σ σ' : State Unit} {np dsp : ObjRef} {x' : Notification} {xd : Tcb} {b : Word}
    (hkd : σ.kheap dsp = some (.tcb xd)) (hnd : np ≠ dsp)
    (hm : ((), σ') ∈ (specWake dsp np b (updK σ np (.notification x'))).1) : σ'.machineState = σ.machineState := by
  have hk1 : (updK σ np (.notification x')).kheap dsp = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hnd.symm]; exact hkd
  rw [specWake_eq hk1] at hm
  exact (specWakeTail_msA dsp np _ ((), σ') hm).trans
    (show (stsAct _ dsp).machineState = σ.machineState by unfold stsAct; split_ifs <;> rfl)

end

end Fl4ProofsA64.P3

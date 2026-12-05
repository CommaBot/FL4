/-
P3 (aarch64, sigwake2): **determinism of `sendSignal`** (at most one outcome at every state), on top of `P3/SpecDetA`:
`asUser` of a register write, `cancelIpc`, the donate/resume path (`maybeDonateSc`, `schedContextDonate`,
`schedContextResume`, `postpone`, `tcbReleaseEnqueue`), `updateWaitingNtfn` and `sendSignal`.
`sendSignal_singletonA`: with no failure, one outcome is the whole outcome set. No named premise.
-/
import Fl4ProofsA64.P3.SpecDetA

namespace Fl4ProofsA64.P3.Det
open Fl4Spec Fl4SpecA64

section
variable {σ α β : Type}

theorem det_mapM {f : α → NonDet σ β} (h : ∀ a, Det (f a)) : ∀ l, Det (NonDet.mapM f l)
  | [] => det_pure _
  | a :: l => by
    unfold NonDet.mapM
    exact det_bind' (h a) fun _ => det_bind' (det_mapM h l) fun _ => det_pure _

/-- `selectF` of a singleton outcome set. -/
theorem det_selectF_single (a : α) (p : Prop) : Det (NonDet.selectF ({a}, p) : NonDet σ α) := by
  constructor; intro s x y hx hy
  have hx' : x.1 = a := hx.1
  have hy' : y.1 = a := hy.1
  have e1 : x.2 = s := hx.2
  have e2 : y.2 = s := hy.2
  exact Prod.ext (hx'.trans hy'.symm) (e1.trans e2.symm)

end

section Spec

theorem det_getScObjRef (f : SchedContext → Option ObjRef) (p : ObjRef) :
    Det (getScObjRef (Z := Unit) f p) := by
  unfold getScObjRef; det
  all_goals exact det_getSchedContext _

theorem det_setScObjRef {α : Type} (f : (α → α) → SchedContext → SchedContext) (p : ObjRef) (new : α) :
    Det (setScObjRef (Z := Unit) f p new) := by
  unfold setScObjRef; exact det_updateSchedContext _ _

theorem det_getTcbQueue (d : Domain) (p : Priority) : Det (getTcbQueue (Z := Unit) d p) := by
  unfold getTcbQueue; det

theorem det_setTcbQueue (d : Domain) (p : Priority) (q : ReadyQueue) : Det (setTcbQueue (Z := Unit) d p q) := by
  unfold setTcbQueue; det

theorem det_tcbSchedAction (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    Det (tcbSchedAction (Z := Unit) a t) := by
  unfold tcbSchedAction; det
  all_goals first | exact det_threadGet _ _ | exact det_getTcbQueue _ _ | exact det_setTcbQueue _ _ _ | exact det_mapM (fun _ => det_getsThe _) _

theorem det_setReleaseQueue (q : List ObjRef) : Det (setReleaseQueue (Z := Unit) q) := by
  unfold setReleaseQueue; det

theorem det_tcbReleaseRemove (t : ObjRef) : Det (tcbReleaseRemove (Z := Unit) t) := by
  unfold tcbReleaseRemove; det
  all_goals exact det_setReleaseQueue _

theorem det_testReschedule (t : ObjRef) : Det (testReschedule (Z := Unit) t) := by
  unfold testReschedule; det
  all_goals exact det_rescheduleRequired

theorem det_schedContextDonate (sc t : ObjRef) : Det (schedContextDonate (Z := Unit) sc t) := by
  unfold schedContextDonate; det
  all_goals first | exact det_getScObjRef _ _ | exact det_tcbSchedAction _ _ | exact det_tcbReleaseRemove _ | exact det_threadSet _ _ | exact det_testReschedule _ | exact det_setScObjRef _ _ _ | exact det_mapM (fun _ => det_getsThe _) _

theorem det_readyTimesAppend (t : ObjRef) (qs : List ObjRef) : Det (readyTimesAppend (Z := Unit) t qs) := by
  unfold readyTimesAppend orderedInsert; det
  all_goals first | exact det_mapM (fun _ => det_getsThe _) _

theorem det_tcbReleaseEnqueue (t : ObjRef) : Det (tcbReleaseEnqueue (Z := Unit) t) := by
  unfold tcbReleaseEnqueue; det
  all_goals first | exact det_readyTimesAppend _ _ | exact det_setReleaseQueue _ | exact det_mapM (fun _ => det_getsThe _) _

theorem det_postpone (sc : ObjRef) : Det (postpone (Z := Unit) sc) := by
  unfold postpone; det
  all_goals first | exact det_getScObjRef _ _ | exact det_tcbSchedAction _ _ | exact det_tcbReleaseEnqueue _ | exact det_mapM (fun _ => det_getsThe _) _

theorem det_schedContextResume (sc : ObjRef) : Det (schedContextResume (Z := Unit) sc) := by
  unfold schedContextResume getScRefillReady getScRefillSufficient; det
  all_goals first | exact det_getSchedContext _ | exact det_threadGet _ _ | exact det_getTcbQueue _ _ | exact det_postpone _ | exact det_mapM (fun _ => det_getsThe _) _

theorem det_maybeDonateSc (t n : ObjRef) : Det (maybeDonateSc (Z := Unit) t n) := by
  unfold maybeDonateSc getNtfnObjRef getSkObjRef; det
  all_goals first | exact det_getTcbObjRef _ _ | exact det_getSimpleKo _ _ | exact det_getScObjRef _ _ | exact det_schedContextDonate _ _ | exact det_schedContextResume _ | exact det_mapM (fun _ => det_getsThe _) _

theorem det_getThreadState (t : ObjRef) : Det (getThreadState (Z := Unit) t) := by
  unfold getThreadState; exact det_threadGet _ _

theorem det_getTcbObjRef (f : Tcb → Option ObjRef) (t : ObjRef) : Det (getTcbObjRef (Z := Unit) f t) := by
  unfold getTcbObjRef; det
  all_goals exact det_threadGet _ _

theorem det_getBlockingObject (st : ThreadState) : Det (getBlockingObject (Z := Unit) st) := by
  unfold getBlockingObject; exact det_assertOpt _

theorem det_getNotification (p : ObjRef) : Det (getNotification (Z := Unit) p) := by
  unfold getNotification; first | exact det_getSimpleKo _ _ | (det; all_goals exact det_getSimpleKo _ _)

theorem det_setNotification (p : ObjRef) (n : Notification) : Det (setNotification (Z := Unit) p n) := by
  unfold setNotification; first | exact det_setSimpleKo _ _ _ | (det; all_goals exact det_setSimpleKo _ _ _)

theorem det_asUser_setRegister (t : ObjRef) (r : Register) (v : Word) :
    Det (asUser (Z := Unit) t (setRegister r v)) := by
  unfold asUser; det
  all_goals first | exact det_getsThe _ | exact det_setObject _ _ | (unfold setRegister NonDet.modify; exact det_selectF_single _ _)

theorem det_selectF_setRegister {σ : Type} (r : Register) (v : Word) (uc : UserContext) :
    Det (NonDet.selectF (σ := σ) (setRegister r v uc)) := by
  unfold setRegister NonDet.modify; exact det_selectF_single _ _

theorem det_blockedCancelIpc (st : ThreadState) (t : ObjRef) (ro : Option ObjRef) :
    Det (blockedCancelIpc (Z := Unit) st t ro) := by
  unfold blockedCancelIpc; det
  all_goals first | exact det_getBlockingObject _ | exact det_tcbEpDequeue _ _ | exact det_replyUnlinkTcb _ _ | exact det_setThreadState _ _

theorem det_cancelSignal (t n : ObjRef) : Det (cancelSignal (Z := Unit) t n) := by
  unfold cancelSignal; det
  all_goals first | exact det_tcbNtfnDequeue _ _ | exact det_setThreadState _ _

theorem det_updateWaitingNtfn (n : ObjRef) (q : List ObjRef) (b : Badge) :
    Det (updateWaitingNtfn (Z := Unit) n q b) := by
  unfold updateWaitingNtfn ifSporadicCurScTestRefillUnblockCheck; det
  all_goals first | exact det_tcbNtfnDequeue _ _ | exact det_setThreadState _ _ | exact det_asUser_setRegister _ _ _ | exact det_maybeDonateSc _ _ | exact det_possibleSwitchTo _ | exact det_getTcbObjRef _ _ | exact det_ifCondRefillUnblockCheck _ _ _ | exact det_selectF_setRegister _ _ _ | exact det_mapM (fun _ => det_getsThe _) _

theorem det_replyRemoveTcb (t r : ObjRef) : Det (replyRemoveTcb (Z := Unit) t r) := by
  unfold replyRemoveTcb; det
  all_goals first | exact det_pure _ | exact det_getsThe _ | exact det_threadGet _ _ | exact det_getThreadState _ | exact det_threadSet _ _ | exact det_setThreadState _ _ | exact det_replyUnlinkTcb _ _ | exact det_blockedCancelIpc _ _ _ | exact det_cancelSignal _ _ | exact det_getSchedContext _ | exact det_updateSchedContext _ _ | exact det_getSimpleKo _ _ | exact det_setSimpleKo _ _ _ | exact det_updateSkObjRef _ _ _ _ | exact det_assert _ | exact det_liftM (det_getSchedContext _) | exact det_getNotification _ | exact det_setNotification _ _ | exact det_asUser_setRegister _ _ _ | exact det_maybeDonateSc _ _ | exact det_possibleSwitchTo _ | exact det_getTcbObjRef _ _ | exact det_ifCondRefillUnblockCheck _ _ _ | exact det_updateWaitingNtfn _ _ _ | exact det_selectF_setRegister _ _ _ | exact det_mapM (fun _ => det_getsThe _) _

theorem det_cancelIpc (t : ObjRef) : Det (cancelIpc (Z := Unit) t) := by
  unfold cancelIpc; det
  all_goals first | exact det_pure _ | exact det_getsThe _ | exact det_threadGet _ _ | exact det_getThreadState _ | exact det_threadSet _ _ | exact det_setThreadState _ _ | exact det_replyUnlinkTcb _ _ | exact det_blockedCancelIpc _ _ _ | exact det_cancelSignal _ _ | exact det_getSchedContext _ | exact det_updateSchedContext _ _ | exact det_getSimpleKo _ _ | exact det_setSimpleKo _ _ _ | exact det_updateSkObjRef _ _ _ _ | exact det_assert _ | exact det_liftM (det_getSchedContext _) | exact det_getNotification _ | exact det_setNotification _ _ | exact det_asUser_setRegister _ _ _ | exact det_maybeDonateSc _ _ | exact det_possibleSwitchTo _ | exact det_getTcbObjRef _ _ | exact det_ifCondRefillUnblockCheck _ _ _ | exact det_updateWaitingNtfn _ _ _ | exact det_selectF_setRegister _ _ _ | exact det_mapM (fun _ => det_getsThe _) _ | exact det_replyRemoveTcb _ _

theorem det_sendSignal (n : ObjRef) (b : Badge) : Det (sendSignal (Z := Unit) n b) := by
  unfold sendSignal ifSporadicCurScTestRefillUnblockCheck; det
  all_goals first | exact det_pure _ | exact det_getsThe _ | exact det_threadGet _ _ | exact det_getThreadState _ | exact det_threadSet _ _ | exact det_setThreadState _ _ | exact det_replyUnlinkTcb _ _ | exact det_blockedCancelIpc _ _ _ | exact det_cancelSignal _ _ | exact det_getSchedContext _ | exact det_updateSchedContext _ _ | exact det_getSimpleKo _ _ | exact det_setSimpleKo _ _ _ | exact det_updateSkObjRef _ _ _ _ | exact det_assert _ | exact det_liftM (det_getSchedContext _) | exact det_getNotification _ | exact det_setNotification _ _ | exact det_asUser_setRegister _ _ _ | exact det_maybeDonateSc _ _ | exact det_possibleSwitchTo _ | exact det_getTcbObjRef _ _ | exact det_ifCondRefillUnblockCheck _ _ _ | exact det_updateWaitingNtfn _ _ _ | exact det_selectF_setRegister _ _ _ | exact det_mapM (fun _ => det_getsThe _) _ | exact det_replyRemoveTcb _ _ | exact det_cancelIpc _

/-- `sendSignal` does not fail and has an outcome: that outcome is the whole outcome set. -/
theorem sendSignal_singletonA {n : ObjRef} {b : Badge} {s s' : State Unit}
    (hf : ¬ (sendSignal (Z := Unit) n b s).2) (hm : ((), s') ∈ (sendSignal (Z := Unit) n b s).1) :
    sendSignal (Z := Unit) n b s = ({((), s')}, False) :=
  Prod.ext (Set.ext fun y => ⟨fun hy => Set.mem_singleton_iff.2 ((det_sendSignal n b).det s y ((), s') hy hm),
    fun hy => (Set.mem_singleton_iff.1 hy) ▸ hm⟩) (eq_false hf)

end Spec

end Fl4ProofsA64.P3.Det

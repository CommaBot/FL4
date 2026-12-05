/-
P3 (aarch64, A64-P3 Stage 4, line tcbregr): **`suspend` keeps `OffQ0A c`** (`c` in no ready or release queue and not the
pending switch target: `OffQA` of `Stage3NBSignalWakeA`, restated here because that module is downstream of the TCB
dispatch) for every `c`: `cancel_ipc`, the restart-pc write, the dequeue, the release-queue removal, the yield cancel and
`set_thread_state Inactive` only remove queue members. Used for the caller at the mid state of a ReadRegisters /
CopyRegisters with the suspension bit.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3DelSvSuspendA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- `c` is in no ready or release queue and is not the pending switch target. -/
def OffQ0A (c : ObjRef) (σ : State Unit) : Prop :=
  (∀ d p, c ∉ σ.readyQueues d p) ∧ c ∉ σ.releaseQueue ∧ ∀ u, σ.schedulerAction = .switchThread u → u ≠ c

theorem OffQ0A.congr {c : ObjRef} {σ σ' : State Unit} (h : OffQ0A c σ) (hq : σ'.readyQueues = σ.readyQueues)
    (hr : σ'.releaseQueue = σ.releaseQueue) (ha : σ'.schedulerAction = σ.schedulerAction) : OffQ0A c σ' :=
  ⟨fun d p => by rw [hq]; exact h.1 d p, by rw [hr]; exact h.2.1, fun u e => h.2.2 u (ha ▸ e)⟩

theorem OffQ0A.tkeep {c : ObjRef} {σ σ' : State Unit} (k : TKeepA σ σ') (h : OffQ0A c σ) : OffQ0A c σ' := by
  obtain ⟨-, er, eq, -, ea, -⟩ := k
  exact h.congr eq er ea

theorem HT.off0T {α : Type} {m : SMonad Unit α} (h : TPres m) (c : ObjRef) : HT (OffQ0A c) m (fun _ => OffQ0A c) :=
  fun σ hσ r hr => hσ.tkeep (h σ r hr)

theorem threadSet_off0 (c d : ObjRef) (f : Tcb → Tcb) :
    HT (OffQ0A c) (threadSet (Z := Unit) f d) (fun _ => OffQ0A c) :=
  fun σ hσ r hr => by
    obtain ⟨x, -, e⟩ := threadSet_spec hr
    rw [e]
    exact hσ.congr rfl rfl rfl

theorem setThreadState_off0 (c d : ObjRef) (ts : ThreadState) :
    HT (OffQ0A c) (setThreadState (Z := Unit) d ts) (fun _ => OffQ0A c) := by
  unfold setThreadState setThreadStateAct
  refine HT.bind (Q := fun _ => OffQ0A c) (threadSet_off0 c d _) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.gets _ fun σ h => h) fun cur => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.gets _ fun σ h => h) fun act => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.gets _ fun σ h => h) fun sch => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  unfold setSchedulerAction
  refine HT.modify _ fun σ h => ⟨h.1, h.2.1, fun u e => ?_⟩
  cases e

theorem replyUnlinkTcb_off0 (c d r : ObjRef) :
    HT (OffQ0A c) (replyUnlinkTcb (Z := Unit) d r) (fun _ => OffQ0A c) := by
  unfold replyUnlinkTcb
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
  exact setThreadState_off0 c d _

theorem replyRemoveTcb_off0 (c t r : ObjRef) :
    HT (OffQ0A c) (replyRemoveTcb (Z := Unit) t r) (fun _ => OffQ0A c) := by
  unfold replyRemoveTcb
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.gets _ fun _ h => h) fun o => ?_
  cases o with
  | none => exact replyUnlinkTcb_off0 c t r
  | some sc =>
    dsimp only
    refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
    refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
    refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
    refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
    refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun _ => ?_
    exact replyUnlinkTcb_off0 c t r

/-- A dequeue only removes ready-queue members. -/
theorem dequeue_off0 (c t : ObjRef) :
    HT (OffQ0A c) (tcbSchedAction (Z := Unit) tcbSchedDequeue t) (fun _ => OffQ0A c) := by
  unfold Fl4SpecA64.tcbSchedAction
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.threadGet _ t fun _ h _ _ => h) fun d => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.threadGet _ t fun _ h _ _ => h) fun p => ?_
  unfold Fl4SpecA64.getTcbQueue
  refine HT.bind (Q := fun q σ => OffQ0A c σ ∧ q = σ.readyQueues d p)
    (HT.bind (Q := fun qs σ => OffQ0A c σ ∧ qs = σ.readyQueues) (HT.gets _ fun _ h => ⟨h, rfl⟩) fun qs =>
      HT.pure _ fun σ h => ⟨h.1, by rw [h.2]⟩) fun queue => ?_
  refine HT.bind (Q := fun q' σ => (OffQ0A c σ ∧ queue = σ.readyQueues d p) ∧ q' = tcbSchedDequeue t queue)
    (HT.pure _ fun _ h => ⟨h, rfl⟩) fun queue' => ?_
  unfold Fl4SpecA64.setTcbQueue
  refine HT.modify _ fun σ h => ?_
  obtain ⟨⟨hI, hq⟩, hq'⟩ := h
  refine ⟨fun d' p' hm => ?_, hI.2.1, hI.2.2⟩
  by_cases e : d' = d ∧ p' = p
  · simp only [if_pos e] at hm
    rw [hq'] at hm
    have h1 := (List.mem_filter.1 hm).1
    rw [hq, ← e.1, ← e.2] at h1
    exact hI.1 d' p' h1
  · simp only [if_neg e] at hm
    exact hI.1 d' p' hm

/-- The release-queue removal only removes release-queue members. -/
theorem relRemove_off0 (c t : ObjRef) :
    HT (OffQ0A c) (tcbReleaseRemove (Z := Unit) t) (fun _ => OffQ0A c) := by
  unfold Fl4SpecA64.tcbReleaseRemove
  refine HT.bind (Q := fun qs σ => OffQ0A c σ ∧ qs = σ.releaseQueue) (HT.gets _ fun σ hσ => ⟨hσ, rfl⟩) fun qs => ?_
  refine HT.bind (Q := fun _ σ => OffQ0A c σ ∧ qs = σ.releaseQueue)
    (HT.when (fun _ => HT.modify _ fun σ hσ => ⟨⟨hσ.1.1, hσ.1.2.1, hσ.1.2.2⟩, hσ.2⟩) (fun _ σ hσ => hσ)) fun _ => ?_
  refine HT.bind (Q := fun qs' σ => OffQ0A c σ ∧ qs = σ.releaseQueue ∧ qs' = tcbSchedDequeue t qs)
    (HT.pure _ fun σ hσ => ⟨hσ.1, hσ.2, rfl⟩) fun qs' => ?_
  refine HT.modify _ fun σ hσ => ?_
  obtain ⟨hI, hq, hq'⟩ := hσ
  refine ⟨hI.1, fun hm => ?_, hI.2.2⟩
  have h2 : c ∈ qs' := hm
  rw [hq'] at h2
  exact hI.2.1 (hq ▸ (List.mem_filter.1 h2).1)

theorem blockedCancelIpc_off0 (c : ObjRef) (st : ThreadState) (t : ObjRef) (ro : Option ObjRef) :
    HT (OffQ0A c) (blockedCancelIpc (Z := Unit) st t ro) (fun _ => OffQ0A c) := by
  unfold blockedCancelIpc getBlockingObject
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.assertOpt _ fun _ _ _ h => h) fun ep => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by unfold tcbEpDequeue; tpres) c) fun _ => ?_
  cases ro with
  | none => exact setThreadState_off0 c t _
  | some r => exact HT.bind (Q := fun _ => OffQ0A c) (replyUnlinkTcb_off0 c t r) fun _ => setThreadState_off0 c t _

/-- **`cancel_ipc` keeps `OffQ0A c`**, every arm. -/
theorem cancelIpc_off0 (c t : ObjRef) : HT (OffQ0A c) (cancelIpc (Z := Unit) t) (fun _ => OffQ0A c) := by
  unfold cancelIpc
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun st => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (threadSet_off0 c t _) fun _ => ?_
  cases st with
  | blockedOnSend _ _ => exact blockedCancelIpc_off0 c _ t _
  | blockedOnReceive _ _ _ => exact blockedCancelIpc_off0 c _ t _
  | blockedOnNotification e =>
    dsimp only
    unfold cancelSignal
    exact HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by unfold tcbNtfnDequeue; tpres) c) fun _ =>
      setThreadState_off0 c t _
  | blockedOnReply r => exact replyRemoveTcb_off0 c t r
  | _ => exact HT.pure _ fun _ h => h

/-- **`suspend` keeps `OffQ0A c`.** -/
theorem suspend_off0 (c t : ObjRef) : HT (OffQ0A c) (Fl4SpecA64.suspend (Z := Unit) t) (fun _ => OffQ0A c) := by
  unfold Fl4SpecA64.suspend
  refine HT.bind (Q := fun _ => OffQ0A c) (cancelIpc_off0 c t) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by tpres) c) fun st => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (HT.off0T (by unfold updateRestartPc; tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (dequeue_off0 c t) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c) (relRemove_off0 c t) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQ0A c)
    (HT.off0T (by unfold schedContextCancelYieldTo NonDet.maybeM; tpres) c) fun _ => ?_
  exact setThreadState_off0 c t _

end

end Fl4ProofsA64.P3.Sched

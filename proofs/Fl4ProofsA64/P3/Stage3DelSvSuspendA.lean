/-
P3 (AArch64, delete hooks, contract §88): **`SchedValidA` across the Thread finaliser's `unbind_notification`,
`unbind_from_sc` and `suspend`** (the composites over G1's primitives).

`cancel_ipc` needs nothing on any arm; `suspend` needs nothing; `unbind_from_sc` needs `RqDomPrio` (its dequeue must
empty every ready queue of the unbound thread before its SC goes), which `unbind_notification` keeps.

* **`cancelIpc_fia`**, **`dequeueW_fia`**, **`suspend_schedValid`**, **`unbindFromSc_schedValid`**,
  **`unbindNotification_schedValid`**, **`threadFinPrefix_schedValid`**.

No premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.Stage3DelXSchedValidA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

instance (g : Option ObjRef → Option ObjRef) : TcbScFn (tcbBoundNotificationUpdate g) := ⟨fun _ => ⟨rfl, rfl⟩⟩

instance (t : ObjRef) (v : Option ObjRef) : TPresInst (setTcbObjRef (Z := Unit) tcbYieldToUpdate t v) :=
  ⟨threadSet_tpres (tcbYieldToUpdate fun _ => v) t⟩

instance (t : ObjRef) (v : Option ObjRef) : TPresInst (setTcbObjRef (Z := Unit) tcbBoundNotificationUpdate t v) :=
  ⟨threadSet_tpres (tcbBoundNotificationUpdate fun _ => v) t⟩

theorem frameOK_true : FrameOK (fun _ => True) := ⟨fun _ _ _ h => h, fun _ _ _ _ _ _ h => h, fun _ _ h => h⟩

theorem HT.tp {α : Type} {m : SMonad Unit α} (h : TPres m) : HT FIA m (fun _ σ => FIA σ) :=
  fun σ hσ r hr => hσ.ofTKeep (h σ r hr)

theorem inactive_fia (t : ObjRef) : HT FIA (setThreadState (Z := Unit) t .inactive) (fun _ σ => FIA σ) :=
  HT.mono (setThreadState_fia t .inactive rfl (fun _ => True) frameOK_true.tcb frameOK_true.act)
    (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)

theorem unlink_fia (t r : ObjRef) : HT FIA (replyUnlinkTcb (Z := Unit) t r) (fun _ σ => FIA σ) :=
  HT.mono (replyUnlinkTcb_fia t r (fun _ => True) frameOK_true) (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)

theorem blockedCancelIpc_fia (st : ThreadState) (t : ObjRef) (ro : Option ObjRef) :
    HT FIA (blockedCancelIpc (Z := Unit) st t ro) (fun _ σ => FIA σ) := by
  unfold blockedCancelIpc getBlockingObject
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.assertOpt _ fun _ _ _ h => h) fun ep => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by unfold tcbEpDequeue; tpres)) fun _ => ?_
  cases ro with
  | none => exact inactive_fia t
  | some r => exact HT.bind (Q := fun _ σ => FIA σ) (unlink_fia t r) fun _ => inactive_fia t

theorem replyRemoveTcb_fia (t r : ObjRef) : HT FIA (replyRemoveTcb (Z := Unit) t r) (fun _ σ => FIA σ) := by
  unfold replyRemoveTcb
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.gets _ fun _ h => h) fun o => ?_
  cases o with
  | none => exact unlink_fia t r
  | some sc =>
    dsimp only
    refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun _ => ?_
    exact unlink_fia t r

/-- **`cancel_ipc` keeps `FIA`**, every arm. -/
theorem cancelIpc_fia (t : ObjRef) : HT FIA (cancelIpc (Z := Unit) t) (fun _ σ => FIA σ) := by
  unfold cancelIpc
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun st => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) ?_ fun _ => ?_
  · intro σ hσ r hr
    obtain ⟨x, hx, hr2⟩ := threadSet_spec hr
    rw [hr2]
    exact hσ.ofTcbUpd hx (x' := { x with tcbFault := none }) rfl (fun _ => rfl)
  cases st with
  | blockedOnSend _ _ => exact blockedCancelIpc_fia _ t _
  | blockedOnReceive _ _ _ => exact blockedCancelIpc_fia _ t _
  | blockedOnNotification e =>
    dsimp only
    unfold cancelSignal
    exact HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by unfold tcbNtfnDequeue; tpres)) fun _ => inactive_fia t
  | blockedOnReply r => exact replyRemoveTcb_fia t r
  | _ => exact HT.pure _ fun _ h => h

/-- A dequeue only removes ready-queue members. -/
theorem dequeueW_fia (t : ObjRef) : HT FIA (tcbSchedAction (Z := Unit) tcbSchedDequeue t) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.tcbSchedAction
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.threadGet _ t fun _ h _ _ => h) fun d => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.threadGet _ t fun _ h _ _ => h) fun p => ?_
  unfold Fl4SpecA64.getTcbQueue
  refine HT.bind (Q := fun q σ => FIA σ ∧ q = σ.readyQueues d p)
    (HT.bind (Q := fun qs σ => FIA σ ∧ qs = σ.readyQueues) (HT.gets _ fun _ h => ⟨h, rfl⟩) fun qs =>
      HT.pure _ fun σ h => ⟨h.1, by rw [h.2]⟩) fun queue => ?_
  refine HT.bind (Q := fun q' σ => (FIA σ ∧ queue = σ.readyQueues d p) ∧ q' = tcbSchedDequeue t queue)
    (HT.pure _ fun _ h => ⟨h, rfl⟩) fun queue' => ?_
  unfold Fl4SpecA64.setTcbQueue
  refine HT.modify _ fun σ h => ?_
  obtain ⟨⟨hI, hq⟩, hq'⟩ := h
  refine hI.updRq _ fun d' p' t' hm => Or.inl ?_
  by_cases e : d' = d ∧ p' = p
  · rw [if_pos e, hq'] at hm
    rw [e.1, e.2, ← hq]; exact (List.mem_filter.1 hm).1
  · rw [if_neg e] at hm; exact hm

theorem suspend_fia (t : ObjRef) : HT FIA (Fl4SpecA64.suspend (Z := Unit) t) (fun _ σ => FIA σ) := by
  unfold Fl4SpecA64.suspend
  refine HT.bind (Q := fun _ σ => FIA σ) (cancelIpc_fia t) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by tpres)) fun st => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by unfold updateRestartPc; tpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (dequeueW_fia t) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ)
    (HT.mono (relRemoveD t (fun _ => True) (fun _ _ h => h) (fun _ _ h => h)) (fun _ h => ⟨h, trivial⟩)
      (fun _ _ h => h.1)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ) (HT.tp (by unfold schedContextCancelYieldTo NonDet.maybeM; tpres))
    fun _ => inactive_fia t

/-- **`suspend` keeps `SchedValidA`.** -/
theorem suspend_schedValid (t : ObjRef) :
    HT SchedValidA (Fl4SpecA64.suspend (Z := Unit) t) (fun _ σ => SchedValidA σ) :=
  HT.mono (suspend_fia t) (fun _ h => FIA.ofValid h) (fun _ _ h => h.toValid)

/-! ## `rescheduleRequired` and `RqDomPrio` -/

theorem enqueue_rq (t : ObjRef) :
    HT RqDomPrio (tcbSchedAction (Z := Unit) tcbSchedEnqueue t) (fun _ σ => RqDomPrio σ) := by
  unfold Fl4SpecA64.tcbSchedAction
  refine HT.bind (Q := fun d σ => RqDomPrio σ ∧ ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain)
    (HT.threadGet _ t fun σ h x hx => ⟨h, x, hx, rfl⟩) fun d => ?_
  refine HT.bind (Q := fun p σ => RqDomPrio σ ∧ ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain ∧ p = x.tcbPriority)
    (HT.threadGet _ t fun σ h x hx => ?_) fun p => ?_
  · obtain ⟨hD, x0, e0, hd⟩ := h
    rw [hx] at e0
    obtain rfl : x = x0 := KernelObject.tcb.inj (Option.some.inj e0)
    exact ⟨hD, x, hx, hd, rfl⟩
  unfold Fl4SpecA64.getTcbQueue
  refine HT.bind (Q := fun q σ => (RqDomPrio σ ∧ ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain ∧
      p = x.tcbPriority) ∧ q = σ.readyQueues d p)
    (HT.bind (Q := fun qs σ => (RqDomPrio σ ∧ ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain ∧
      p = x.tcbPriority) ∧ qs = σ.readyQueues) (HT.gets _ fun _ h => ⟨h, rfl⟩) fun qs =>
      HT.pure _ fun σ h => ⟨h.1, by rw [h.2]⟩) fun queue => ?_
  refine HT.bind (Q := fun q' σ => ((RqDomPrio σ ∧ ∃ x, σ.kheap t = some (.tcb x) ∧ d = x.tcbDomain ∧
      p = x.tcbPriority) ∧ queue = σ.readyQueues d p) ∧ q' = tcbSchedEnqueue t queue)
    (HT.pure _ fun _ h => ⟨h, rfl⟩) fun queue' => ?_
  unfold Fl4SpecA64.setTcbQueue
  refine HT.modify _ fun σ h => ?_
  obtain ⟨⟨⟨hD, x, ex, hd, hp⟩, hq⟩, hq'⟩ := h
  intro f d' p' y hy hm
  dsimp only at hy hm
  by_cases e : d' = d ∧ p' = p
  · rw [if_pos e, hq'] at hm
    have hm' : f = t ∨ f ∈ queue := by
      unfold tcbSchedEnqueue at hm
      split_ifs at hm
      all_goals first | exact List.mem_cons.1 hm | exact Or.inr hm
    rcases hm' with rfl | hm'
    · rw [ex] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      exact ⟨e.1.trans hd, e.2.trans hp⟩
    · rw [hq, ← e.1, ← e.2] at hm'
      exact hD f d' p' y hy hm'
  · rw [if_neg e] at hm
    exact hD f d' p' y hy hm

theorem HT.ro {α : Type} {m : SMonad Unit α} (h : CPres m) :
    HT RqDomPrio m (fun _ σ => RqDomPrio σ) := fun σ hσ r hr => hσ.ofCells (h σ r hr)

theorem reschedule_rq :
    HT RqDomPrio (rescheduleRequired (Z := Unit))
      (fun _ σ => RqDomPrio σ ∧ σ.schedulerAction = .chooseNewThread) := by
  unfold Fl4SpecA64.rescheduleRequired
  have fin : HT RqDomPrio (setSchedulerAction (Z := Unit) .chooseNewThread)
      (fun _ σ => RqDomPrio σ ∧ σ.schedulerAction = .chooseNewThread) := by
    unfold Fl4SpecA64.setSchedulerAction
    exact HT.modify _ fun σ h => ⟨h, rfl⟩
  refine HT.bind (Q := fun _ σ => RqDomPrio σ) (HT.gets _ fun _ h => h) fun action => ?_
  cases action with
  | switchThread t =>
    dsimp only
    refine HT.bind (Q := fun _ σ => RqDomPrio σ) (HT.gets _ fun _ h => h) fun sched => ?_
    refine HT.bind (Q := fun _ σ => RqDomPrio σ) ?_ fun _ => fin
    refine HT.when (fun _ => ?_) (fun _ _ h => h)
    refine HT.bind (Q := fun _ σ => RqDomPrio σ) (HT.threadGet _ t fun _ h _ _ => h) fun scOpt => ?_
    refine HT.bind (Q := fun _ σ => RqDomPrio σ) (HT.assertOpt _ fun _ _ _ h => h) fun scp => ?_
    refine HT.bind (Q := fun _ σ => RqDomPrio σ) (HT.getsThe _ fun _ h _ _ => h) fun suf => ?_
    refine HT.bind (Q := fun _ σ => RqDomPrio σ) (HT.getsThe _ fun _ h _ _ => h) fun rdy => ?_
    refine HT.bind (Q := fun _ σ => RqDomPrio σ) (HT.assert fun _ _ h => h) fun _ => ?_
    exact enqueue_rq t
  | resumeCurThread => exact fin
  | chooseNewThread => exact fin

/-! ## `unbind_from_sc` -/

/-- If `t` is current, the action does not resume it. -/
def NoResume (t : ObjRef) (σ : State Unit) : Prop := σ.curThread = t → σ.schedulerAction ≠ .resumeCurThread

theorem schedContextUnbindTcb_fia (sc : ObjRef) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ) (schedContextUnbindTcb (Z := Unit) sc) (fun _ σ => FIA σ) := by
  unfold schedContextUnbindTcb
  have rd : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m →
      HT (fun σ => FIA σ ∧ RqDomPrio σ) m (fun _ σ => FIA σ ∧ RqDomPrio σ) :=
    fun h1 h2 σ h r hr => ⟨h.1.ofTKeep (h1 σ r hr), h.2.ofCells (h2 σ r hr)⟩
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ) (rd (by tpres) (by cpres)) fun x => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ) (HT.assertOpt _ fun _ _ _ h => h) fun t => ?_
  refine HT.bind (Q := fun cur σ => (FIA σ ∧ RqDomPrio σ) ∧ cur = σ.curThread)
    (HT.gets _ fun _ h => ⟨h, rfl⟩) fun cur => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ ∧ NoResume t σ) ?_ fun _ => ?_
  · refine HT.when (fun _ => ?_) (fun hn σ h => ⟨h.1.1, h.1.2, fun e => absurd (h.2.trans e).symm hn⟩)
    intro σ h r hr
    have a := reschedX (fun _ => False) (fun _ => False) (fun _ => True) (fun _ _ h => h) (fun _ _ h => h)
      σ ⟨h.1.1.toX _ _, trivial⟩ r hr
    have b := reschedule_rq σ h.1.2 r hr
    exact ⟨a.1.toA, b.1, fun _ => by rw [b.2]; intro e; cases e⟩
  refine HT.bind (Q := fun _ σ => FIA σ ∧ NoResume t σ ∧ NoQ t σ)
    (HT.mono (deqD t (NoResume t) (fun _ _ h => h)) (fun _ h => h) (fun _ _ h => h)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIA σ ∧ (NoResume t σ ∧ NoQ t σ) ∧ t ∉ σ.releaseQueue)
    (HT.mono (relRemoveD t (fun σ => NoResume t σ ∧ NoQ t σ) (fun _ _ h => h) (fun _ _ h => h))
      (fun _ h => h) (fun _ _ h => h)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => FIX (fun u => u = t) (fun _ => False) σ ∧ NoResume t σ)
    (HT.mono (setScNoneD t (NoResume t) (fun _ _ _ _ _ _ h => h)) (fun _ h => ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩)
      (fun _ _ h => h)) fun _ => ?_
  refine HT.mono (P := FIA) (HT.tp (by tpres)) (fun σ h => ?_) (fun _ _ h => h)
  by_cases e : σ.curThread = t
  · exact ⟨⟨h.1.1.rq, fun e1 => absurd e1 (h.2 e), fun u x s a b c => h.1.1.blk u x s a b c id⟩, h.1.2⟩
  · exact h.1.toA' e

theorem unbindFromSc_schedValid (t : ObjRef) :
    HT (fun σ => SchedValidA σ ∧ RqDomPrio σ) (unbindFromSc (Z := Unit) t) (fun _ σ => SchedValidA σ) := by
  refine HT.mono (P := fun σ => FIA σ ∧ RqDomPrio σ) (Q := fun _ σ => FIA σ) ?_
    (fun _ h => ⟨FIA.ofValid h.1, h.2⟩) (fun _ _ h => h.toValid)
  unfold unbindFromSc
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ)
    (fun σ h r hr => ?_) fun o => ?_
  · have h1 : TPres (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t) := by unfold getTcbObjRef; tpres
    have h2 : CPres (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t) := by unfold getTcbObjRef; cpres
    exact ⟨h.1.ofTKeep (h1 σ r hr), h.2.ofCells (h2 σ r hr)⟩
  refine HT.bind (Q := fun _ σ => FIA σ) ?_ fun _ => HT.tp ?_
  · cases o with
    | none => exact HT.pure _ fun _ h => h.1
    | some sc => exact schedContextUnbindTcb_fia sc
  · unfold completeYieldTo setConsumed schedContextUpdateConsumed schedContextCancelYieldTo
      NonDet.maybeM
    tpres

/-! ## `unbind_notification` -/

theorem unbindNotification_schedValid (t : ObjRef) :
    HT (fun σ => SchedValidA σ ∧ RqDomPrio σ) (unbindNotification (Z := Unit) t)
      (fun _ σ => SchedValidA σ ∧ RqDomPrio σ) := by
  refine HT.mono (P := fun σ => FIA σ ∧ RqDomPrio σ) (Q := fun _ σ => FIA σ ∧ RqDomPrio σ) ?_
    (fun _ h => ⟨FIA.ofValid h.1, h.2⟩) (fun _ _ h => ⟨h.1.toValid, h.2⟩)
  unfold unbindNotification
  have rd : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m →
      HT (fun σ => FIA σ ∧ RqDomPrio σ) m (fun _ σ => FIA σ ∧ RqDomPrio σ) :=
    fun h1 h2 σ h r hr => ⟨h.1.ofTKeep (h1 σ r hr), h.2.ofCells (h2 σ r hr)⟩
  refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ)
    (rd (by unfold getTcbObjRef; tpres) (by unfold getTcbObjRef; cpres)) fun o => ?_
  cases o with
  | none => exact HT.pure _ fun _ h => h
  | some n =>
    show HT _ (doUnbindNotification (Z := Unit) n t) _
    unfold doUnbindNotification
    refine HT.bind (Q := fun _ σ => FIA σ ∧ RqDomPrio σ)
      (rd (by unfold setNtfnObjRef updateSkObjRef; tpres) (by unfold setNtfnObjRef updateSkObjRef; cpres))
      fun _ => ?_
    intro σ h r hr
    have tk : TPres (setTcbObjRef (Z := Unit) tcbBoundNotificationUpdate t none) := TPresInst.pres
    refine ⟨h.1.ofTKeep (tk σ r hr), ?_⟩
    obtain ⟨x, hx, e⟩ := threadSet_spec hr
    rw [e]
    exact h.2.ofTcbRepl hx rfl rfl

/-- **The Thread finaliser's three spec steps** in order (`fl4FinaliseCap`'s `threadCap` arm). -/
theorem threadFinPrefix_schedValid (t : ObjRef) :
    HT (fun σ => SchedValidA σ ∧ RqDomPrio σ)
      (do unbindNotification (Z := Unit) t
          unbindFromSc t
          Fl4SpecA64.suspend t)
      (fun _ σ => SchedValidA σ) :=
  HT.bind (Q := fun _ σ => SchedValidA σ ∧ RqDomPrio σ) (unbindNotification_schedValid t) fun _ =>
    HT.bind (Q := fun _ σ => SchedValidA σ) (unbindFromSc_schedValid t) fun _ => suspend_schedValid t

end

end Fl4ProofsA64.P3.Sched

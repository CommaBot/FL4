/-
P3 (AArch64, delete hooks, record edit #5): **`BlkQueuedA` across the finalisers' spec steps**.

* `BlkMonoA p`: every TCB stays one, with its state unchanged or not blocked on a queue (`NoBlkA`); every endpoint and
  notification other than `p` keeps its queue. A preorder, and every step of `cancel_all_ipc`, `cancel_all_signals` and
  the notification unbinds is in it.
* `cancelAllIpc_blkA`, `cancelAllSignals_blkA`: the threads queued on `p` end unblocked.
* `BlkQueuedA.finA`: the record field at the final state.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3FieldsA
import Fl4ProofsA64.P3.SigTcbKeepA
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.ReplyRemoveInvA
import Fl4ProofsA64.P3.NtfnSpecA
import Fl4ProofsA64.P3.EpSpecA
import Fl4ProofsA64.P3.EpCancelIpcA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

/-- A thread state that is queued nowhere on an endpoint or a notification. -/
def NoBlkA (ts : ThreadState) : Prop := epBlocked ts = none ∧ ∀ p, ts ≠ .blockedOnNotification p

theorem noBlk_restartA : NoBlkA .restart := ⟨rfl, fun _ h => by cases h⟩
theorem noBlk_inactiveA : NoBlkA .inactive := ⟨rfl, fun _ h => by cases h⟩

/-- The TCB at `r` is not queued. -/
def NoBA (σ : State Unit) (r : ObjRef) : Prop := ∃ x, σ.kheap r = some (.tcb x) ∧ NoBlkA x.tcbState

/-- A step that blocks no thread and keeps the queues of the endpoints and notifications other than `p`. -/
structure BlkMonoA (p : ObjRef) (σ σ' : State Unit) : Prop where
  tcb : ∀ u x, σ.kheap u = some (.tcb x) → ∃ y, σ'.kheap u = some (.tcb y) ∧
    (y.tcbState = x.tcbState ∨ NoBlkA y.tcbState)
  ep : ∀ r y, r ≠ p → σ.kheap r = some (.endpoint y) → σ'.kheap r = some (.endpoint y)
  ntfn : ∀ r y, r ≠ p → σ.kheap r = some (.notification y) →
    ∃ y', σ'.kheap r = some (.notification y') ∧ y'.ntfnObj = y.ntfnObj

theorem BlkMonoA.refl (p : ObjRef) (σ : State Unit) : BlkMonoA p σ σ :=
  ⟨fun _ x h => ⟨x, h, Or.inl rfl⟩, fun _ _ _ h => h, fun _ y _ h => ⟨y, h, rfl⟩⟩

theorem BlkMonoA.trans {p : ObjRef} {σ1 σ2 σ3 : State Unit} (h1 : BlkMonoA p σ1 σ2) (h2 : BlkMonoA p σ2 σ3) :
    BlkMonoA p σ1 σ3 := by
  refine ⟨fun u x h => ?_, fun r y ne h => h2.ep r y ne (h1.ep r y ne h), fun r y ne h => ?_⟩
  · obtain ⟨y, hy, a⟩ := h1.tcb u x h
    obtain ⟨z, hz, b⟩ := h2.tcb u y hy
    refine ⟨z, hz, ?_⟩
    rcases b with b | b
    · rcases a with a | a
      · exact Or.inl (b.trans a)
      · exact Or.inr (b ▸ a)
    · exact Or.inr b
  · obtain ⟨y1, hy1, a⟩ := h1.ntfn r y ne h
    obtain ⟨y2, hy2, b⟩ := h2.ntfn r y1 ne hy1
    exact ⟨y2, hy2, b.trans a⟩

instance (p : ObjRef) : PreO (BlkMonoA p) := ⟨fun σ => BlkMonoA.refl p σ, fun h1 h2 => h1.trans h2⟩

theorem NoBA.mono {p r : ObjRef} {σ σ' : State Unit} (h : NoBA σ r) (K : BlkMonoA p σ σ') : NoBA σ' r := by
  obtain ⟨x, hx, n⟩ := h
  obtain ⟨y, hy, a⟩ := K.tcb r x hx
  refine ⟨y, hy, ?_⟩
  rcases a with a | a
  · rw [a]; exact n
  · exact a

/-- A step changing only sched contexts. -/
theorem BlkMonoA.of_scOnly {p : ObjRef} {α : Type} {m : SMonad Unit α} (h : TcKPresA m) : PresR (BlkMonoA p) m := by
  intro σ x hx
  have k := h σ x hx
  exact ⟨fun u y hu => ⟨y, k.1 u _ hu (fun _ _ e => by cases e), Or.inl rfl⟩,
    fun r y _ hr => k.1 r _ hr (fun _ _ e => by cases e),
    fun r y _ hr => ⟨y, k.1 r _ hr (fun _ _ e => by cases e), rfl⟩⟩

/-- One object replaced. -/
theorem BlkMonoA.updA {p q : ObjRef} {σ : State Unit} {o0 o : KernelObject} (hq : σ.kheap q = some o0)
    (ht : ∀ x, o0 = .tcb x → ∃ y, o = .tcb y ∧ (y.tcbState = x.tcbState ∨ NoBlkA y.tcbState))
    (he : ∀ y, o0 = .endpoint y → q = p)
    (hn : ∀ y, o0 = .notification y → q = p ∨ ∃ y', o = .notification y' ∧ y'.ntfnObj = y.ntfnObj) :
    BlkMonoA p σ { σ with kheap := Function.update σ.kheap q (some o) } := by
  refine ⟨fun u x hu => ?_, fun r y ne hr => ?_, fun r y ne hr => ?_⟩
  · by_cases e : u = q
    · subst e
      rw [hq] at hu
      obtain ⟨y, rfl, a⟩ := ht x (Option.some.inj hu)
      exact ⟨y, Function.update_self _ _ _, a⟩
    · exact ⟨x, (Function.update_of_ne e _ _).trans hu, Or.inl rfl⟩
  · have e : r ≠ q := fun e => by
      subst e
      rw [hq] at hr
      exact ne (he y (Option.some.inj hr))
    exact (Function.update_of_ne e _ _).trans hr
  · by_cases e : r = q
    · subst e
      rw [hq] at hr
      rcases hn y (Option.some.inj hr) with c | ⟨y', rfl, a⟩
      · exact absurd c ne
      · exact ⟨y', Function.update_self _ _ _, a⟩
    · exact ⟨y, (Function.update_of_ne e _ _).trans hr, rfl⟩

/-! ## The leaves -/

theorem getSimpleKo_tkA {α : Type} [Nonempty α] (C : α → KernelObject) (p : ObjRef) :
    TcKPresA (getSimpleKo (Z := Unit) C p) := by
  unfold getSimpleKo; tckpres

theorem setEndpoint_blkA (p : ObjRef) (z : Endpoint) : PresR (BlkMonoA p) (setEndpoint (Z := Unit) p z) := by
  intro σ r hr
  obtain ⟨y, hy, e⟩ := setSimpleKo_memA _ _ _ hr
  rw [e]
  exact BlkMonoA.updA hy (fun _ h => by cases h) (fun _ _ => rfl) (fun _ h => by cases h)

theorem setNotification_blkA (p : ObjRef) (z : Notification) :
    PresR (BlkMonoA p) (setSimpleKo (Z := Unit) KernelObject.notification p z) := by
  intro σ r hr
  obtain ⟨y, hy, e⟩ := setSimpleKo_memA _ _ _ hr
  rw [e]
  exact BlkMonoA.updA hy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ => Or.inl rfl)

theorem setReply_blkA (p q : ObjRef) (z : Reply) :
    PresR (BlkMonoA p) (setSimpleKo (Z := Unit) KernelObject.reply q z) := by
  intro σ r hr
  obtain ⟨y, hy, e⟩ := setSimpleKo_memA _ _ _ hr
  rw [e]
  exact BlkMonoA.updA hy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

theorem threadSet_blkA (p t : ObjRef) (f : Tcb → Tcb)
    (hf : ∀ x, (f x).tcbState = x.tcbState ∨ NoBlkA (f x).tcbState) :
    PresR (BlkMonoA p) (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨x, hx, e⟩ := threadSet_memA f t hr
  rw [e]
  exact BlkMonoA.updA hx (fun x' h => by cases h; exact ⟨_, rfl, hf x⟩) (fun _ h => by cases h)
    (fun _ h => by cases h)

theorem setThreadState_blkA (p t : ObjRef) {ts : ThreadState} (h : NoBlkA ts) :
    PresR (BlkMonoA p) (setThreadState (Z := Unit) t ts) := by
  unfold setThreadState
  exact PresR.bind (threadSet_blkA p t _ fun _ => Or.inr h) fun _ => BlkMonoA.of_scOnly TcKInst.pres

theorem tcbEpDequeue_blkA (t p : ObjRef) : PresR (BlkMonoA p) (tcbEpDequeue (Z := Unit) t p) := by
  unfold tcbEpDequeue
  refine PresR.bind (BlkMonoA.of_scOnly (getSimpleKo_tkA _ _)) fun ep => ?_
  refine PresR.bind (PresR.pure _) fun q => ?_
  refine PresR.bind (PresR.assert _) fun _ => ?_
  refine PresR.bind (PresR.pure _) fun q' => ?_
  exact PresR.bind (PresR.pure _) fun ep' => setEndpoint_blkA p _

theorem tcbNtfnDequeue_blkA (t p : ObjRef) : PresR (BlkMonoA p) (tcbNtfnDequeue (Z := Unit) t p) := by
  unfold tcbNtfnDequeue
  refine PresR.bind (BlkMonoA.of_scOnly (getSimpleKo_tkA _ _)) fun ntfn => ?_
  refine PresR.bind (PresR.pure _) fun q => ?_
  refine PresR.bind (PresR.assert _) fun _ => ?_
  refine PresR.bind (PresR.pure _) fun q' => ?_
  exact PresR.bind (PresR.pure _) fun n' => setNotification_blkA p _

theorem replyUnlinkTcb_blkA (p t r : ObjRef) : PresR (BlkMonoA p) (replyUnlinkTcb (Z := Unit) t r) := by
  unfold replyUnlinkTcb
  refine PresR.bind (BlkMonoA.of_scOnly (getSimpleKo_tkA _ _)) fun reply => ?_
  refine PresR.bind (PresR.assert _) fun _ => ?_
  refine PresR.bind (BlkMonoA.of_scOnly TcKInst.pres) fun ts => ?_
  refine PresR.bind (PresR.assert _) fun _ => ?_
  refine PresR.bind ?_ fun _ => setThreadState_blkA p t noBlk_inactiveA
  unfold setReplyObjRef updateSkObjRef
  exact PresR.bind (BlkMonoA.of_scOnly (getSimpleKo_tkA _ _)) fun sc => setReply_blkA p r _

/-- The restart tail of a queued thread's removal. -/
theorem restartTail_tkA (t : ObjRef) : TcKPresA (do
    let scOpt ← getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t
    ifSporadicCurScAssertRefillUnblockCheck scOpt
    possibleSwitchTo t : SMonad Unit Unit) := by
  tckpres

theorem restartThreadIfNoFault_blkA (p t : ObjRef) :
    PresR (BlkMonoA p) (restartThreadIfNoFault (Z := Unit) t) := by
  unfold restartThreadIfNoFault
  refine PresR.bind (BlkMonoA.of_scOnly TcKInst.pres) fun fault => ?_
  refine PresR.ite' ?_ (setThreadState_blkA p t noBlk_inactiveA)
  exact PresR.bind (setThreadState_blkA p t noBlk_restartA) fun _ => BlkMonoA.of_scOnly (restartTail_tkA t)

/-- `set_thread_state` to an unqueued state, then a step keeping it, leaves the thread unqueued. -/
theorem stsThen_noBA {p t : ObjRef} {ts : ThreadState} (h : NoBlkA ts) {m : SMonad Unit Unit}
    (hm : PresR (BlkMonoA p) m) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ ((setThreadState (Z := Unit) t ts >>= fun _ => m) σ).1) : NoBA r.2 t := by
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨y, hy, e⟩ := setThreadState_memA (σ1 := x.2) hx
  exact NoBA.mono ⟨y, hy, e ▸ h⟩ (hm x.2 r hr)

theorem restartThreadIfNoFault_noBA {t : ObjRef} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (restartThreadIfNoFault (Z := Unit) t σ).1) : NoBA r.2 t := by
  unfold restartThreadIfNoFault at hr
  obtain ⟨x, -, hr⟩ := mem_bindA.1 hr
  split at hr
  · exact stsThen_noBA (p := t) noBlk_restartA (BlkMonoA.of_scOnly (restartTail_tkA t)) hr
  · obtain ⟨y, hy, e⟩ := setThreadState_memA (σ1 := r.2) hr
    exact ⟨y, hy, e ▸ noBlk_inactiveA⟩

theorem removeAndRestartEp_blkA (t p : ObjRef) :
    PresR (BlkMonoA p) (removeAndRestartEpQueuedThread (Z := Unit) t p) := by
  unfold removeAndRestartEpQueuedThread
  refine PresR.bind (tcbEpDequeue_blkA t p) fun _ => ?_
  refine PresR.bind (BlkMonoA.of_scOnly TcKInst.pres) fun st => ?_
  refine PresR.bind (PresR.pure _) fun o => ?_
  refine PresR.bind ?_ fun _ => restartThreadIfNoFault_blkA p t
  cases o with
  | none => exact PresR.pure _
  | some rp => exact replyUnlinkTcb_blkA p t rp

theorem removeAndRestartEp_noBA {t p : ObjRef} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (removeAndRestartEpQueuedThread (Z := Unit) t p σ).1) : NoBA r.2 t := by
  unfold removeAndRestartEpQueuedThread at hr
  obtain ⟨_, -, hr⟩ := mem_bindA.1 hr
  obtain ⟨_, -, hr⟩ := mem_bindA.1 hr
  obtain ⟨_, -, hr⟩ := mem_bindA.1 hr
  obtain ⟨_, -, hr⟩ := mem_bindA.1 hr
  exact restartThreadIfNoFault_noBA hr

theorem removeAndRestartNtfn_blkA (t p : ObjRef) :
    PresR (BlkMonoA p) (removeAndRestartNtfnQueuedThread (Z := Unit) t p) := by
  unfold removeAndRestartNtfnQueuedThread
  refine PresR.bind (tcbNtfnDequeue_blkA t p) fun _ => ?_
  exact PresR.bind (setThreadState_blkA p t noBlk_restartA) fun _ => BlkMonoA.of_scOnly (restartTail_tkA t)

theorem removeAndRestartNtfn_noBA {t p : ObjRef} {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (removeAndRestartNtfnQueuedThread (Z := Unit) t p σ).1) : NoBA r.2 t := by
  unfold removeAndRestartNtfnQueuedThread at hr
  obtain ⟨_, -, hr⟩ := mem_bindA.1 hr
  exact stsThen_noBA (p := p) noBlk_restartA (BlkMonoA.of_scOnly (restartTail_tkA t)) hr

/-- A loop over queued threads each step of which leaves its thread unqueued. -/
theorem mapMx_blkA {p : ObjRef} {β : Type} {f : ObjRef → SMonad Unit β} (hf : ∀ t, PresR (BlkMonoA p) (f t))
    (hn : ∀ t σ r, r ∈ (f t σ).1 → NoBA r.2 t) :
    ∀ (l : List ObjRef) (σ : State Unit) (r : Unit × State Unit), r ∈ (NonDet.mapMx f l σ).1 →
      BlkMonoA p σ r.2 ∧ ∀ t ∈ l, NoBA r.2 t
  | [], σ, r, hr => by
    unfold NonDet.mapMx at hr
    have e : r = ((), σ) := hr
    rw [e]
    exact ⟨BlkMonoA.refl p σ, fun _ h => by cases h⟩
  | a :: l, σ, r, hr => by
    unfold NonDet.mapMx at hr
    obtain ⟨x, hx, hr⟩ := hr
    obtain ⟨k, d⟩ := mapMx_blkA hf hn l x.2 r hr
    refine ⟨(hf a σ x hx).trans k, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with e | h
    · rw [e]; exact (hn a σ x hx).mono k
    · exact d t h

/-- **`cancel_all_ipc`**: `BlkMonoA`, and every thread queued on the endpoint ends unqueued. -/
theorem cancelAllIpc_blkA {p : ObjRef} {σ : State Unit} {y : Endpoint} (hy : σ.kheap p = some (.endpoint y))
    {r : Unit × State Unit} (hr : r ∈ (cancelAllIpc (Z := Unit) p σ).1) :
    BlkMonoA p σ r.2 ∧ ∀ t ∈ y.epQueue, NoBA r.2 t := by
  unfold cancelAllIpc at hr
  rw [nd_bind_one (getEndpoint_eq hy)] at hr
  have go : ∀ q : List ObjRef, r ∈ ((NonDet.mapMx (fun t => removeAndRestartEpQueuedThread (Z := Unit) t p) q >>=
      fun _ => rescheduleRequired) σ).1 → BlkMonoA p σ r.2 ∧ ∀ t ∈ q, NoBA r.2 t := by
    intro q h
    obtain ⟨x, hx, h⟩ := mem_bindA.1 h
    obtain ⟨k, d⟩ := mapMx_blkA (fun t => removeAndRestartEp_blkA t p) (fun t _ _ h => removeAndRestartEp_noBA h)
      q σ x hx
    have k2 := BlkMonoA.of_scOnly (p := p) rescheduleRequired_tkA x.2 r h
    exact ⟨k.trans k2, fun t ht => (d t ht).mono k2⟩
  cases y with
  | idleEP =>
    have e : r = ((), σ) := hr
    rw [e]
    exact ⟨BlkMonoA.refl p σ, fun _ h => by cases h⟩
  | sendEP q => exact go q (by dsimp only at hr; rw [nd_pure_bind'] at hr; exact hr)
  | recvEP q => exact go q (by dsimp only at hr; rw [nd_pure_bind'] at hr; exact hr)

/-- **`cancel_all_signals`**: `BlkMonoA`, and every thread queued on the notification ends unqueued. -/
theorem cancelAllSignals_blkA {p : ObjRef} {σ : State Unit} {y : Notification}
    (hy : σ.kheap p = some (.notification y)) {r : Unit × State Unit}
    (hr : r ∈ (cancelAllSignals (Z := Unit) p σ).1) :
    BlkMonoA p σ r.2 ∧ ∀ q, y.ntfnObj = .waitingNtfn q → ∀ t ∈ q, NoBA r.2 t := by
  unfold cancelAllSignals at hr
  rw [nd_bind_one (getNotification_eq hy)] at hr
  cases ho : y.ntfnObj with
  | waitingNtfn q =>
    rw [ho] at hr
    obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
    obtain ⟨k, d⟩ := mapMx_blkA (fun t => removeAndRestartNtfn_blkA t p) (fun t _ _ h => removeAndRestartNtfn_noBA h)
      q σ x hx
    have k2 := BlkMonoA.of_scOnly (p := p) rescheduleRequired_tkA x.2 r hr
    refine ⟨k.trans k2, fun q' e t ht => ?_⟩
    injection e with e
    exact (d t (e ▸ ht)).mono k2
  | idleNtfn =>
    rw [ho] at hr
    have e : r = ((), σ) := hr
    rw [e]
    exact ⟨BlkMonoA.refl p σ, fun _ h => by cases h⟩
  | activeNtfn b =>
    rw [ho] at hr
    have e : r = ((), σ) := hr
    rw [e]
    exact ⟨BlkMonoA.refl p σ, fun _ h => by cases h⟩

/-! ## The unbinds before `cancel_all_signals` -/

theorem setNtfnObjRef_blkA (p : ObjRef) (f : (Option ObjRef → Option ObjRef) → Notification → Notification)
    (o : Option ObjRef) : PresR (BlkMonoA p) (setNtfnObjRef (Z := Unit) f p o) := by
  unfold setNtfnObjRef updateSkObjRef
  exact PresR.bind (BlkMonoA.of_scOnly (getSimpleKo_tkA _ _)) fun x => setNotification_blkA p _

theorem schedContextMaybeUnbindNtfn_blkA (p : ObjRef) :
    PresR (BlkMonoA p) (schedContextMaybeUnbindNtfn (Z := Unit) p) := by
  unfold schedContextMaybeUnbindNtfn getNtfnObjRef getSkObjRef
  refine PresR.bind (PresR.bind (BlkMonoA.of_scOnly (getSimpleKo_tkA _ _)) fun _ => PresR.pure _) fun o => ?_
  cases o with
  | none => exact PresR.pure _
  | some sc =>
    show PresR (BlkMonoA p) (doUnbindNtfnSc (Z := Unit) p sc)
    unfold doUnbindNtfnSc
    refine PresR.bind (setNtfnObjRef_blkA p _ _) fun _ => BlkMonoA.of_scOnly ?_
    unfold setScObjRef
    exact TcKInst.pres

theorem unbindMaybeNotification_blkA (p : ObjRef) :
    PresR (BlkMonoA p) (unbindMaybeNotification (Z := Unit) p) := by
  unfold unbindMaybeNotification getNtfnObjRef getSkObjRef
  refine PresR.bind (PresR.bind (BlkMonoA.of_scOnly (getSimpleKo_tkA _ _)) fun _ => PresR.pure _) fun o => ?_
  cases o with
  | none => exact PresR.pure _
  | some t =>
    show PresR (BlkMonoA p) (doUnbindNotification (Z := Unit) p t)
    unfold doUnbindNotification setTcbObjRef
    exact PresR.bind (setNtfnObjRef_blkA p _ _) fun _ => threadSet_blkA p t _ fun _ => Or.inl rfl

/-! ## `cancel_ipc` of a receiver holding a reply object -/

/-- **`cancel_ipc` of a thread blocked on a receive**: `BlkMonoA`, and each thread queued on its endpoint ends
unqueued (the thread itself) or stays queued. -/
theorem cancelIpc_recv_blkA {σ σ' : State Unit} {t e rp : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {z : Endpoint} (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) {d : ReceiverPayload}
    (hs : x.tcbState = .blockedOnReceive e (some rp) d)
    (h : ((), σ') ∈ (cancelIpc (Z := Unit) t σ).1) :
    BlkMonoA e σ σ' ∧ ∀ u ∈ z.epQueue,
      NoBA σ' u ∨ ∃ z', σ'.kheap e = some (.endpoint z') ∧ u ∈ z'.epQueue := by
  have het : e ≠ t := fun c => by rw [c, hk] at hkz; cases hkz
  have hkz1 : (updK σ t (.tcb { x with tcbFault := none })).kheap e = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne het]; exact hkz
  have hf : BlkMonoA e σ (updK σ t (.tcb { x with tcbFault := none })) :=
    BlkMonoA.updA hk (fun y h => by cases h; exact ⟨_, rfl, Or.inl rfl⟩) (fun _ h => by cases h)
      (fun _ h => by cases h)
  have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
  have hmono := tcbEpDequeue_blkA t e (updK σ t (.tcb { x with tcbFault := none }))
    ((), updK (updK σ t (.tcb { x with tcbFault := none })) e (.endpoint (epDeq z t)))
    (by rw [hdq]; exact rfl)
  unfold cancelIpc at h
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)] at h
  generalize hσ1 : updK σ t (.tcb { x with tcbFault := none }) = σ1 at h hdq hf hmono
  rw [hs] at h
  dsimp only at h
  unfold blockedCancelIpc at h
  obtain ⟨y1, hy1, h⟩ := mem_bindA.1 h
  have e1 : y1 = (e, σ1) := hy1
  subst e1
  obtain ⟨y2, hy2, h⟩ := mem_bindA.1 h
  rw [hdq] at hy2
  have e2 : y2 = ((), updK σ1 e (.endpoint (epDeq z t))) := hy2
  subst e2
  dsimp only at h
  have rest : ∀ q, PresR (BlkMonoA q) (do
      replyUnlinkTcb (Z := Unit) t rp
      setThreadState t .inactive : SMonad Unit Unit) := fun q =>
    PresR.bind (replyUnlinkTcb_blkA q t rp) fun _ => setThreadState_blkA q t noBlk_inactiveA
  have k2 := rest e _ _ h
  have kt := rest t _ _ h
  refine ⟨(hf.trans hmono).trans k2, fun u hu => ?_⟩
  by_cases c : u = t
  · subst c
    obtain ⟨_, -, h'⟩ := mem_bindA.1 h
    obtain ⟨y, hy, ey⟩ := setThreadState_memA h'
    exact Or.inl ⟨y, hy, ey ▸ noBlk_inactiveA⟩
  · refine Or.inr ⟨epDeq z t, kt.ep e _ het (by rw [updK_kheap, Function.update_self]), ?_⟩
    rw [epDeq_queue]
    unfold removeAll
    exact List.mem_filter.2 ⟨hu, decide_eq_true (Ne.symm c)⟩

/-! ## The record field -/

/-- **`BlkQueuedA` at the final state**: a `BlkMonoA p` step after which the threads queued on `p` are unqueued. -/
theorem BlkQueuedA.finA {T E N : Set U64} {m m' : U64 → U64} {σ σ' : State Unit} {p : ObjRef}
    (h : BlkQueuedA T E N m σ) (K : BlkMonoA p σ σ')
    (ht : ∀ t ∈ T, ∃ x, σ.kheap (specPtr t) = some (.tcb x))
    (hm : ∀ t ∈ T, m' (Notif.tBlockA t) = m (Notif.tBlockA t))
    (de : ∀ y, σ.kheap p = some (.endpoint y) → ∀ r ∈ y.epQueue,
      NoBA σ' r ∨ ∃ y', σ'.kheap p = some (.endpoint y') ∧ r ∈ y'.epQueue)
    (dn : ∀ y q, σ.kheap p = some (.notification y) → y.ntfnObj = .waitingNtfn q → ∀ r ∈ q,
      NoBA σ' r ∨ ∃ y' q', σ'.kheap p = some (.notification y') ∧ y'.ntfnObj = .waitingNtfn q' ∧ r ∈ q') :
    BlkQueuedA T E N m' σ' where
  ep := fun t h1 x' hk e hb => by
    obtain ⟨x, hx⟩ := ht t h1
    obtain ⟨x1, hx1, hs⟩ := K.tcb _ _ hx
    rw [hk] at hx1; cases hx1
    rcases hs with es | nb
    swap
    · rw [nb.1] at hb; cases hb
    obtain ⟨a, y, b, c⟩ := h.ep t h1 x hx e (es ▸ hb)
    by_cases ne : e = p
    · subst ne
      rcases de y b _ c with ⟨z, hz, nb⟩ | ⟨y', hy', c'⟩
      · rw [hk] at hz; cases hz
        rw [nb.1] at hb; cases hb
      · exact ⟨by rw [hm t h1]; exact a, y', hy', c'⟩
    · exact ⟨by rw [hm t h1]; exact a, y, K.ep _ _ ne b, c⟩
  ntfn := fun t h1 x' hk q hb => by
    obtain ⟨x, hx⟩ := ht t h1
    obtain ⟨x1, hx1, hs⟩ := K.tcb _ _ hx
    rw [hk] at hx1; cases hx1
    rcases hs with es | nb
    swap
    · exact absurd hb (nb.2 q)
    obtain ⟨a, y, l, b, c, d⟩ := h.ntfn t h1 x hx q (es.symm.trans hb)
    by_cases ne : q = p
    · subst ne
      rcases dn y l b c _ d with ⟨z, hz, nb⟩ | ⟨y', q', hy', c', d'⟩
      · rw [hk] at hz; cases hz
        exact absurd hb (nb.2 _)
      · exact ⟨by rw [hm t h1]; exact a, y', q', hy', c', d'⟩
    · obtain ⟨y', hy', e⟩ := K.ntfn _ _ ne b
      exact ⟨by rw [hm t h1]; exact a, y', l, hy', e.trans c, d⟩

end

end Fl4ProofsA64.P3

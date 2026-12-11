/-
P4 (DESIGN.md §9), S2f, AArch64: **`capDeleteOne sl` writes no cap at another slot** (the restated `delSrc` hook of `ArmEnv`,
`src ≠ sl`). `fastFinalise` (the reply, endpoint and notification arms) only writes thread, endpoint, notification, Reply and
scheduling-context objects without changing their cap slots, so `capsOfState` is unchanged (`CE`); `emptySlot` nulls only
`sl`. The proof mirrors the `KL` tree of `AcFinLinksArm` with `CE` in place of `KL`. No premise.
-/
import Fl4ProofsA64.P4.AcFinLinksCap

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- An object write that keeps the object's cap slots keeps `capsOfState`. -/
theorem ce_update_same {σ σ' : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (hk : σ'.kheap = Function.update σ.kheap p (some new)) (hc : capOf new = capOf old) :
    capsOfState σ' = capsOfState σ := by
  funext ptr
  unfold capsOfState
  by_cases hx : ptr.1 = p
  · rw [hk, hx, Function.update_self, hold]; exact congrFun hc ptr.2
  · rw [hk, Function.update_of_ne hx]

/-- `m` keeps every slot's cap. -/
def CE {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, capsOfState x.2 = capsOfState σ

theorem CE.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : CE m) (h2 : ∀ a, CE (f a)) :
    CE (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h2 y.1 y.2 x hx').trans (h1 σ y hy)

theorem CE.ofKH {α : Type} {m : SMonad Unit α} (h : KH m) : CE m := fun σ x hx => capsOfState_of_kheap (h σ x hx).1
theorem CE.same {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : CE m := fun σ x hx => by rw [h σ x hx]
theorem CE.pure {α : Type} (a : α) : CE (Pure.pure a : SMonad Unit α) := CE.ofKH (KH.pure a)
theorem CE.gets {α : Type} (f : State Unit → α) : CE (NonDet.gets f : SMonad Unit α) := CE.ofKH (KH.gets f)
theorem CE.assert (c : Prop) : CE (NonDet.assert c : SMonad Unit Unit) := CE.same fun s y hy => by obtain ⟨-, e⟩ := hy; rw [e]
theorem CE.assertOpt {α : Type} (o : Option α) : CE (NonDet.assertOpt o : SMonad Unit α) := by
  cases o with
  | none => intro σ x hx; simp [NonDet.assertOpt, NonDet.fail] at hx
  | some a => exact CE.pure a
theorem CE.modify (f : State Unit → State Unit) (h : ∀ s, (f s).kheap = s.kheap)
    (a : ∀ s, (f s).archState.armAsidTable = s.archState.armAsidTable := by intro; rfl) : CE (NonDet.modify f : SMonad Unit Unit) :=
  CE.ofKH (KH.modify f h a)

theorem CE.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : CE m) : CE (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact CE.pure _

theorem CE.maybeM {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, CE (f a)) (o : Option α) : CE (NonDet.maybeM f o) := by
  unfold NonDet.maybeM
  cases o with
  | none => exact CE.pure _
  | some a => exact h a

theorem CE.mapMx {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, CE (f a)) : ∀ l, CE (NonDet.mapMx f l)
  | [] => CE.pure ()
  | a :: l => show CE (f a >>= fun _ => NonDet.mapMx f l) from CE.bind (h a) fun _ => CE.mapMx h l

/-! ## Leaves -/

theorem CE.threadGet {α : Type} (f : Tcb → α) (p : ObjRef) : CE (Fl4SpecA64.threadGet f p : SMonad Unit α) := by
  unfold Fl4SpecA64.threadGet
  exact CE.bind (CE.ofKH (KH.getsThe _)) fun _ => CE.pure _

theorem CE.getSchedContext (p : ObjRef) : CE (Fl4SpecA64.getSchedContext p : SMonad Unit SchedContext) :=
  CE.same fun σ x hx => by
    unfold Fl4SpecA64.getSchedContext at hx
    obtain ⟨⟨ko, s1⟩, h1, h2⟩ := bind_mem hx
    obtain ⟨ko', hk, e⟩ := getObject_memC h1
    cases e
    dsimp only at h2
    cases ko with
    | schedContext sc n => have e := pure_mem h2; rw [e]
    | _ => simp [NonDet.fail] at h2

theorem CE.fail {α : Type} : CE (NonDet.fail : SMonad Unit α) := fun σ x hx => by simp [NonDet.fail] at hx

theorem CE.getObject (p : ObjRef) : CE (Fl4SpecA64.getObject p : SMonad Unit KernelObject) :=
  CE.same fun σ x hx => by obtain ⟨_, -, e⟩ := getObject_memC hx; rw [e]

theorem CE.getSkObjRef {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (p : ObjRef) :
    CE (Fl4SpecA64.getSkObjRef C f p : SMonad Unit (Option ObjRef)) := by
  unfold Fl4SpecA64.getSkObjRef getSimpleKo
  refine CE.bind (CE.bind (CE.getObject _) fun o => CE.bind (CE.assert _) fun _ => ?_) fun _ => CE.pure _
  split
  · exact CE.pure _
  · exact CE.fail

theorem CE.threadSet (f : Tcb → Tcb) (t : ObjRef) (hc : ∀ x, capOf (.tcb (f x)) = capOf (.tcb x) := by intro x; rfl) :
    CE (Fl4SpecA64.threadSet f t : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨tc, h, e⟩ := threadSet_memF hx
  rw [e]
  exact ce_update_same h rfl (hc tc)

theorem CE.updateSchedContext (p : ObjRef) (f : SchedContext → SchedContext) :
    CE (Fl4SpecA64.updateSchedContext p f : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.updateSchedContext at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨ko, h, e⟩ := getObject_memC hy
  subst e
  cases ko with
  | schedContext sc n =>
    obtain ⟨-, -, e⟩ := setObject_memC g
    rw [e]
    exact ce_update_same h rfl rfl
  | _ => simp [NonDet.fail] at g

theorem CE.setNtfnRef (upd : (Option ObjRef → Option ObjRef) → Notification → Notification) (p : ObjRef)
    (v : Option ObjRef) : CE (setNtfnObjRef upd p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold setNtfnObjRef updateSkObjRef at hx
  obtain ⟨⟨nt, s0⟩, hg, g⟩ := bind_mem hx
  obtain ⟨h, es⟩ := getNotification_mem hg
  dsimp only at h es g
  subst es
  obtain ⟨_, -, e⟩ := setNotification_mem g
  rw [e]
  exact ce_update_same h rfl rfl

theorem CE.setReplyRef (upd : (Option ObjRef → Option ObjRef) → Reply → Reply) (p : ObjRef) (v : Option ObjRef) :
    CE (setReplyObjRef upd p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold setReplyObjRef updateSkObjRef at hx
  obtain ⟨⟨rep, s0⟩, hg, g⟩ := bind_mem hx
  obtain ⟨h, es⟩ := getReply_mem hg
  dsimp only at h es g
  subst es
  obtain ⟨_, -, e⟩ := setReply_mem g
  rw [e]
  exact ce_update_same h rfl rfl

theorem CE.tcbSchedAction (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    CE (Fl4SpecA64.tcbSchedAction a t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.tcbSchedAction getTcbQueue setTcbQueue
  exact CE.bind (CE.threadGet _ _) fun _ => CE.bind (CE.threadGet _ _) fun _ =>
    CE.bind (CE.bind (CE.gets _) fun _ => CE.pure _) fun _ => CE.bind (CE.pure _) fun _ => CE.modify _ fun _ => rfl

theorem CE.tcbReleaseRemove (t : ObjRef) : CE (Fl4SpecA64.tcbReleaseRemove t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.tcbReleaseRemove setReleaseQueue
  exact CE.bind (CE.gets _) fun _ => CE.bind (CE.when (CE.modify _ fun _ => rfl)) fun _ =>
    CE.bind (CE.pure _) fun _ => CE.modify _ fun _ => rfl

/-- The scheduler calls of cancellation are charge frames (`IsFC`): they keep every cap. -/
theorem CE.ofFC {m : SMonad Unit Unit} [h : IsFC m] : CE m := fun σ x hx => capsOfState_frameC (h.fc σ x hx)
theorem CE.switch (t : ObjRef) : CE (possibleSwitchTo (Z := Unit) t) := CE.ofFC
theorem CE.resched : CE (rescheduleRequired (Z := Unit)) := CE.ofFC
theorem CE.unblock (o : Option ObjRef) : CE (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) o) :=
  fun σ x hx => capsOfState_frameC
    ((inferInstance : IsFC (ifCondRefillUnblockCheck o (some false) (some true) : SMonad Unit Unit)).fc σ x hx)

theorem CE.testReschedule (t : ObjRef) : CE (Fl4SpecA64.testReschedule t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.testReschedule
  exact CE.bind (CE.gets _) fun _ => CE.bind (CE.gets _) fun _ => CE.bind (CE.pure _) fun _ => CE.when CE.resched

theorem CE.schedContextDonate (sc t : ObjRef) : CE (Fl4SpecA64.schedContextDonate sc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.schedContextDonate getScObjRef setScObjRef setTcbObjRef
  refine CE.bind (CE.bind (CE.getSchedContext _) fun _ => CE.pure _) fun o => ?_
  refine CE.bind (CE.when ?_) fun _ => CE.bind (CE.updateSchedContext _ _) fun _ => CE.threadSet _ _
  exact CE.bind (CE.assertOpt _) fun _ => CE.bind (CE.tcbSchedAction _ _) fun _ =>
    CE.bind (CE.tcbReleaseRemove _) fun _ => CE.bind (CE.threadSet _ _) fun _ => CE.testReschedule _

theorem CE.replyUnlinkSc (sc r : ObjRef) : CE (Fl4SpecA64.replyUnlinkSc sc r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyUnlinkSc NonDet.liftM
  have getR : CE (getReply r : SMonad Unit Reply) := CE.same fun _ _ hx => (getReply_mem hx).2
  refine CE.bind (CE.bind (CE.getSchedContext _) fun _ => CE.pure _) fun l => CE.bind getR fun rep => ?_
  split
  all_goals
    repeat' first
      | exact CE.pure _
      | exact CE.assert _
      | exact CE.setReplyRef _ _ _
      | exact CE.updateSchedContext _ _
      | refine CE.bind ?_ (fun _ => ?_)
      | split

/-! ## The queue and thread-state writes -/

theorem CE.epDequeue (t p : ObjRef) : CE (tcbEpDequeue t p : SMonad Unit Unit) := by
  intro σ x hx
  unfold tcbEpDequeue at hx
  obtain ⟨⟨ep, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getEndpoint_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, hk', e1⟩ := setEndpoint_mem d5
  cases e1
  exact ce_update_same hk rfl rfl

theorem CE.ntfnDequeue (t n : ObjRef) : CE (tcbNtfnDequeue t n : SMonad Unit Unit) := by
  intro σ x hx
  unfold tcbNtfnDequeue at hx
  obtain ⟨⟨nt, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, hk', e1⟩ := setNotification_mem d5
  rw [e1]
  exact ce_update_same hk rfl rfl

theorem CE.setState (t : ObjRef) (st : ThreadState) : CE (Fl4SpecA64.setThreadState t st : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.setThreadState at hx
  obtain ⟨⟨u, s1⟩, h2, g2⟩ := bind_mem hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF h2
  have e1 : s1 = updHeap σ t (.tcb { tc with tcbState := st }) := (Prod.mk.inj e).2
  subst e1
  have heap : x.2.kheap = (updHeap σ t (.tcb { tc with tcbState := st })).kheap := (setThreadStateAct_kh t _ x g2).1
  exact (capsOfState_of_kheap heap).trans (ce_update_same hk rfl rfl)

/-! ## The cancellation steps -/

theorem CE.replyUnlinkTcb (t r : ObjRef) : CE (Fl4SpecA64.replyUnlinkTcb t r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyUnlinkTcb
  refine CE.bind (CE.same fun _ _ hx => (getReply_mem hx).2) fun _ => ?_
  refine CE.bind (CE.assert _) fun _ => ?_
  refine CE.bind (by unfold getThreadState; exact CE.threadGet _ _) fun _ => ?_
  refine CE.bind (CE.assert _) fun _ => ?_
  exact CE.bind (CE.setReplyRef _ _ _) fun _ => CE.setState t .inactive

theorem CE.restartThreadIfNoFault (t : ObjRef) : CE (Fl4SpecA64.restartThreadIfNoFault t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.restartThreadIfNoFault
  refine CE.bind (CE.threadGet _ _) fun f => ?_
  split
  · exact CE.bind (CE.setState t .restart) fun _ =>
      CE.bind (CE.threadGet _ _) fun _ => CE.bind (CE.unblock _) fun _ => CE.switch _
  · exact CE.setState t .inactive

theorem CE.removeAndRestartEp (t p : ObjRef) : CE (Fl4SpecA64.removeAndRestartEpQueuedThread t p : SMonad Unit Unit) := by
  unfold Fl4SpecA64.removeAndRestartEpQueuedThread
  refine CE.bind (CE.epDequeue t p) fun _ => ?_
  refine CE.bind (by unfold getThreadState; exact CE.threadGet _ _) fun st => ?_
  refine CE.bind (CE.pure _) fun ro => ?_
  exact CE.bind (CE.maybeM (fun r => CE.replyUnlinkTcb t r) ro) fun _ => CE.restartThreadIfNoFault t

theorem CE.cancelAllIpc (p : ObjRef) : CE (Fl4SpecA64.cancelAllIpc p : SMonad Unit Unit) := by
  unfold Fl4SpecA64.cancelAllIpc
  refine CE.bind (CE.same fun _ _ hx => (getEndpoint_mem hx).2) fun ep => ?_
  cases ep with
  | idleEP => exact CE.pure _
  | sendEP q =>
    exact CE.bind (CE.pure _) fun _ => CE.bind (CE.mapMx (fun a => CE.removeAndRestartEp a p) _) fun _ => CE.resched
  | recvEP q =>
    exact CE.bind (CE.pure _) fun _ => CE.bind (CE.mapMx (fun a => CE.removeAndRestartEp a p) _) fun _ => CE.resched

theorem CE.removeAndRestartNtfn (t n : ObjRef) :
    CE (Fl4SpecA64.removeAndRestartNtfnQueuedThread t n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.removeAndRestartNtfnQueuedThread
  refine CE.bind (CE.ntfnDequeue t n) fun _ => ?_
  exact CE.bind (CE.setState t .restart) fun _ => CE.bind (CE.threadGet _ _) fun _ => CE.bind (CE.unblock _) fun _ => CE.switch _

theorem CE.cancelAllSignals (n : ObjRef) : CE (Fl4SpecA64.cancelAllSignals n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.cancelAllSignals
  refine CE.bind (CE.same fun _ _ hx => (getNotification_mem hx).2) fun nt => ?_
  cases h : nt.ntfnObj with
  | waitingNtfn q => exact CE.bind (CE.mapMx (fun a => CE.removeAndRestartNtfn a n) _) fun _ => CE.resched
  | idleNtfn => exact CE.pure _
  | activeNtfn b => exact CE.pure _

theorem CE.blockedCancelIpc (st : ThreadState) (t : ObjRef) (ro : Option ObjRef) :
    CE (Fl4SpecA64.blockedCancelIpc st t ro : SMonad Unit Unit) := by
  unfold Fl4SpecA64.blockedCancelIpc getBlockingObject
  refine CE.bind (CE.assertOpt _) fun e => ?_
  refine CE.bind (CE.epDequeue t e) fun _ => ?_
  cases ro with
  | none =>
    first
    | exact CE.setState t .inactive
    | exact CE.bind (CE.pure _) fun _ => CE.setState t .inactive
  | some r => exact CE.bind (CE.replyUnlinkTcb t r) fun _ => CE.setState t .inactive

theorem CE.cancelSignal (t n : ObjRef) : CE (Fl4SpecA64.cancelSignal t n : SMonad Unit Unit) := by
  unfold Fl4SpecA64.cancelSignal
  exact CE.bind (CE.ntfnDequeue t n) fun _ => CE.setState t .inactive

theorem CE.replyRemoveTcb (t r : ObjRef) : CE (Fl4SpecA64.replyRemoveTcb t r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyRemoveTcb
  refine CE.bind (by unfold getThreadState; exact CE.threadGet _ _) fun _ => ?_
  refine CE.bind (CE.assert _) fun _ => ?_
  refine CE.bind (CE.gets _) fun o => ?_
  cases o with
  | none =>
    first
    | exact CE.replyUnlinkTcb t r
    | exact CE.bind (CE.pure _) fun _ => CE.replyUnlinkTcb t r
  | some sc =>
    dsimp only
    unfold NonDet.liftM
    refine CE.bind (CE.bind (CE.getSchedContext _) fun _ => CE.pure _) fun _ => ?_
    refine CE.bind (CE.getSkObjRef _ _ _) fun _ => ?_
    refine CE.bind (CE.assert _) fun _ => ?_
    refine CE.bind (CE.updateSchedContext _ _) fun _ => ?_
    refine CE.bind (CE.setReplyRef _ _ _) fun _ => ?_
    exact CE.replyUnlinkTcb t r

theorem CE.cancelIpc (t : ObjRef) : CE (Fl4SpecA64.cancelIpc t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.cancelIpc
  refine CE.bind (by unfold getThreadState; exact CE.threadGet _ _) fun st => ?_
  refine CE.bind (CE.threadSet _ _) fun _ => ?_
  cases st <;> first
    | exact CE.blockedCancelIpc _ _ _
    | exact CE.cancelSignal _ _
    | exact CE.replyRemoveTcb _ _
    | exact CE.pure _

theorem CE.replyRemove (t r : ObjRef) : CE (Fl4SpecA64.replyRemove t r : SMonad Unit Unit) := by
  unfold Fl4SpecA64.replyRemove
  refine CE.bind (CE.same fun _ _ hx => (getReply_mem hx).2) fun _ => ?_
  refine CE.bind (CE.assert _) fun _ => ?_
  refine CE.bind (CE.gets _) fun o => ?_
  cases o with
  | none =>
    first
    | exact CE.replyUnlinkTcb t r
    | exact CE.bind (CE.pure _) fun _ => CE.replyUnlinkTcb t r
  | some sc =>
    dsimp only
    unfold NonDet.liftM
    refine CE.bind (CE.bind (CE.getSchedContext _) fun _ => CE.pure _) fun _ => ?_
    refine CE.bind (CE.threadGet _ _) fun _ => ?_
    refine CE.bind (CE.replyUnlinkSc _ _) fun _ => ?_
    refine CE.bind (CE.when (CE.schedContextDonate _ _)) fun _ => ?_
    exact CE.replyUnlinkTcb t r

theorem CE.replyArm (r : ObjRef) : CE (getReplyTcb r >>= fun tptr =>
    match tptr with
    | none => (Pure.pure () : SMonad Unit Unit)
    | some tp => getThreadState tp >>= fun state =>
        match state with
        | .blockedOnReply r => Fl4SpecA64.replyRemove tp r
        | _ => Fl4SpecA64.cancelIpc tp) := by
  refine CE.bind (by unfold getReplyTcb NonDet.liftM; exact CE.bind (CE.same fun _ _ hx => (getReply_mem hx).2) fun _ => CE.pure _) fun o => ?_
  cases o with
  | none => exact CE.pure _
  | some tp =>
    refine CE.bind (by unfold getThreadState; exact CE.threadGet _ _) fun st => ?_
    cases st <;> first
      | exact CE.replyRemove _ _
      | exact CE.cancelIpc _

theorem CE.ntfnArm (n : ObjRef) : CE (Fl4SpecA64.schedContextMaybeUnbindNtfn n >>= fun _ =>
    Fl4SpecA64.unbindMaybeNotification n >>= fun _ => Fl4SpecA64.cancelAllSignals n : SMonad Unit Unit) := by
  refine CE.bind ?_ fun _ => CE.bind ?_ fun _ => CE.cancelAllSignals n
  · unfold Fl4SpecA64.schedContextMaybeUnbindNtfn getNtfnObjRef
    refine CE.bind (CE.getSkObjRef _ _ _) fun _ => CE.maybeM (fun _ => ?_) _
    unfold Fl4SpecA64.doUnbindNtfnSc setScObjRef
    exact CE.bind (CE.setNtfnRef _ _ _) fun _ => CE.updateSchedContext _ _
  · unfold Fl4SpecA64.unbindMaybeNotification
    refine CE.bind (CE.getSkObjRef _ _ _) fun _ => CE.maybeM (fun _ => ?_) _
    unfold Fl4SpecA64.doUnbindNotification
    exact CE.bind (CE.setNtfnRef _ _ _) fun _ => CE.threadSet _ _

theorem CE.fastFinalise (cap : Cap) (final : Bool) : CE (fastFinalise cap final : SMonad Unit Unit) := by
  cases cap with
  | nullCap => exact CE.pure _
  | replyCap r rr => show CE (NonDet.when final _); exact CE.when (CE.replyArm r)
  | endpointCap p b r => show CE (NonDet.when final _); exact CE.when (CE.cancelAllIpc p)
  | notificationCap p b r => show CE (NonDet.when final _); exact CE.when (CE.ntfnArm p)
  | _ => exact CE.fail

/-! ## `emptySlot` and `capDeleteOne` -/

/-- `m` keeps every cap but the one in `sl`. -/
def CEn {α : Type} (sl : CslotPtr) (m : SMonad Unit α) : Prop :=
  ∀ σ, ∀ x ∈ (m σ).1, ∀ q, q ≠ sl → capsOfState x.2 q = capsOfState σ q

theorem CEn.bind {α β : Type} {sl : CslotPtr} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : CEn sl m)
    (h2 : ∀ a, CEn sl (f a)) : CEn sl (m >>= f) := fun σ x hx q hq => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h2 y.1 y.2 x hx' q hq).trans (h1 σ y hy q hq)

theorem CE.toN {α : Type} {m : SMonad Unit α} (h : CE m) (sl : CslotPtr) : CEn sl m :=
  fun σ x hx q _ => by rw [h σ x hx]

theorem CEn.setCap (c : Cap) (sl : CslotPtr) : CEn sl (Fl4SpecA64.setCap c sl : SMonad Unit Unit) := by
  intro σ x hx q hq
  obtain ⟨p, cref⟩ := sl
  obtain ⟨ko, ko', hk, hup, e⟩ := setCap_mem hx
  rw [e, capsOfState_updHeap]
  by_cases hq1 : q.1 = p
  · rw [if_pos hq1]
    have hq2 : q.2 ≠ cref := fun e => hq (Prod.ext hq1 e)
    rw [hup.capOf_ne hq2]
    unfold capsOfState
    rw [hq1, hk]
  · rw [if_neg hq1]

theorem CEn.emptySlot (slot : CslotPtr) (cl : Cap) : CEn slot (Fl4SpecA64.emptySlot slot cl : SMonad Unit Unit) := by
  unfold Fl4SpecA64.emptySlot
  refine CEn.bind ((CE.same fun _ _ hx => (getCap_memC hx).2).toN _) fun c => ?_
  split
  · exact (CE.pure _).toN _
  · refine CEn.bind ((CE.gets _).toN _) fun _ => CEn.bind ((CE.gets _).toN _) fun _ => CEn.bind ((CE.pure _).toN _) fun _ => ?_
    refine CEn.bind ((CE.ofKH fun σ x hx => by rw [setCdt_mem hx]; exact ⟨rfl, rfl⟩).toN _) fun _ => ?_
    refine CEn.bind ((CE.ofKH (KH.doExtendedOp _)).toN _) fun _ => ?_
    refine CEn.bind ((CE.ofKH fun σ x hx => by rw [setOriginal_mem hx]; exact ⟨rfl, rfl⟩).toN _) fun _ => ?_
    exact CEn.bind (CEn.setCap _ _) fun _ => (CE.ofKH fun σ x hx => postCapDeletion_kheap hx).toN _

/-- **`delSrc`**: `capDeleteOne sl` keeps the cap in every other slot. -/
theorem capDeleteOne_caps_ne {σ : State Unit} {sl src : CslotPtr} {c : Cap} {x : Unit × State Unit} (hne : src ≠ sl)
    (hc : capsOfState σ src = some c) (hx : x ∈ ((capDeleteOne sl : SMonad Unit Unit) σ).1) :
    capsOfState x.2 src = some c := by
  unfold capDeleteOne at hx
  obtain ⟨⟨cap, s1⟩, w2, v2⟩ := bind_mem hx
  obtain ⟨-, es⟩ := getCap_memC w2
  have es' : s1 = σ := es
  rw [es'] at v2
  unfold NonDet.unless at v2
  split at v2
  · have e := pure_mem v2
    rw [e]; exact hc
  · obtain ⟨⟨f, s2⟩, w3, v3⟩ := bind_mem v2
    have e3 : (f, s2) = (decide (isFinalCap' cap σ), σ) := w3
    obtain ⟨-, hf2⟩ := Prod.mk.inj e3
    obtain ⟨⟨u4, s4⟩, w4, v4⟩ := bind_mem v3
    rw [hf2] at w4
    have c1 : capsOfState s4 = capsOfState σ := CE.fastFinalise cap f σ _ w4
    rw [CEn.emptySlot sl _ s4 x v4 src hne, c1]
    exact hc

end

end Fl4ProofsA64.P4

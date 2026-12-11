/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I5: Signal that wakes a queued waiter** (port of the A64 `ConfWake`, l4v
`send_signal_reads_respects`, `WaitingNtfn` branch): `xnk_sendSignal_wake_rr`. The head `d` of the queue is dequeued, set Running and
receives the badge. **[S]** (scope): neither `d` nor the notification has a scheduling context, so the donation and scheduler tail
does nothing (that tail is X-C3). `hauth`: the subject has `Notify` on `n`; an unobserved notification then has unobserved waiters
(`queued`), so the two runs may wake different threads. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendPartnerX1
import Fl4Proofs.P4.ConfIpcRecvCoreX
import Fl4Proofs.P4.ConfSchedActX
import Fl4Proofs.P3.NtfnSched

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The notification after the thread `d` left its queue. -/
def xnkDeq (d : ObjRef) (x : Notification) : Notification :=
  ntfnObjUpdate (fun _ => match removeAll d (ntfnQueueOf x) with
    | [] => Ntfn.idleNtfn
    | _ => Ntfn.waitingNtfn (removeAll d (ntfnQueueOf x))) x

/-- The woken thread: Running, with the badge. -/
def xnkTcb (x : Tcb) (b : Badge) : Tcb := setReg { x with tcbState := .running } badge_register b

def xnkStep (σ : State DetExt) (n d : ObjRef) (x : Notification) (xd : Tcb) (b : Badge) : State DetExt :=
  updK (updK σ n (.notification (xnkDeq d x))) d (.tcb (xnkTcb xd b))

/-- After `d` was made Running (no context): the badge, then the empty scheduling-context tail. -/
theorem xnk_tail_eq {σ : State DetExt} {n d : ObjRef} {x : Notification} {xd : Tcb} (hk : σ.kheap n = some (.notification x))
    (hd : σ.kheap d = some (.tcb xd)) (hsc : xd.tcbSchedContext = none) (hns : x.ntfnSc = none) (nd : n ≠ d) :
    (maybeDonateSc (Z := DetExt) d n σ = ({((), σ)}, False)) ∧ possibleSwitchTo (Z := DetExt) d σ = ({((), σ)}, False) ∧
      getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d σ = ({(none, σ)}, False) := by
  have g : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d σ = ({(none, σ)}, False) := by
    rw [← hsc]; exact threadGet_eq _ hd
  refine ⟨?_, xsp_switch_noSc hd hsc, g⟩
  unfold maybeDonateSc
  rw [nd_bind_one g]
  unfold NonDet.when
  rw [if_pos rfl]
  show (getNtfnObjRef Notification.ntfnSc n >>= _) σ = _
  rw [nd_bind_one (xrc_getNtfnObjRef hk _), hns]
  rfl

/-- `sendSignal n` wakes the head `d` of a waiting notification: `d` is blocked on `n` and is not the current thread; neither has a
scheduling context. -/
structure XnkPre (n d : ObjRef) (rest : List ObjRef) (σ : State DetExt) : Prop where
  ntfn : ∃ x, σ.kheap n = some (.notification x) ∧ x.ntfnObj = .waitingNtfn (d :: rest) ∧ x.ntfnSc = none
  waiter : ∃ xd, σ.kheap d = some (.tcb xd) ∧ xd.tcbSchedContext = none ∧ xd.tcbState = .blockedOnNotification n
  cur : d ≠ σ.curThread

theorem xnk_out {n d : ObjRef} {rest : List ObjRef} {σ : State DetExt} (h : XnkPre n d rest σ) (b : Badge) {x : Notification}
    {xd : Tcb} (hk : σ.kheap n = some (.notification x)) (hkd : σ.kheap d = some (.tcb xd)) :
    sendSignal (Z := DetExt) n b σ = ({((), xnkStep σ n d x xd b)}, False) := by
  obtain ⟨x', hk', hq, hns⟩ := h.ntfn
  obtain rfl : x = x' := by rw [hk] at hk'; simpa using hk'
  obtain ⟨xd', hkd', hsc, -⟩ := h.waiter
  obtain rfl : xd = xd' := by rw [hkd] at hkd'; simpa using hkd'
  have nd : n ≠ d := fun e => by rw [e, hkd] at hk; cases hk
  have hqx : ntfnQueueOf x = d :: rest := by unfold ntfnQueueOf; rw [hq]; rfl
  have k1 : (updK σ n (.notification (xnkDeq d x))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne nd.symm]; exact hkd
  have run : setThreadState (Z := DetExt) d .running (updK σ n (.notification (xnkDeq d x))) =
      ({((), updK (updK σ n (.notification (xnkDeq d x))) d (.tcb { xd with tcbState := .running }))}, False) := by
    rw [xsp_sts_unsched_eq k1 hsc]
    unfold xbl_blockStep
    rw [if_neg (fun c => h.cur c.1)]
  have k2 : (updK (updK σ n (.notification (xnkDeq d x))) d (.tcb { xd with tcbState := .running })).kheap d =
      some (.tcb { xd with tcbState := .running }) := by rw [updK_kheap, Function.update_self]
  have reg : asUser (Z := DetExt) d (setRegister badge_register b)
      (updK (updK σ n (.notification (xnkDeq d x))) d (.tcb { xd with tcbState := .running })) =
      ({((), xnkStep σ n d x xd b)}, False) := by
    rw [asUser_setRegister_eq _ _ k2]
    unfold xnkStep xnkTcb updK
    simp only [Function.update_idem]
  have k3 : (xnkStep σ n d x xd b).kheap d = some (.tcb (xnkTcb xd b)) := by
    unfold xnkStep; rw [updK_kheap, Function.update_self]
  have n3 : (xnkStep σ n d x xd b).kheap n = some (.notification (xnkDeq d x)) := by
    unfold xnkStep; rw [updK_kheap, Function.update_of_ne nd, updK_kheap, Function.update_self]
  obtain ⟨md, sw, g⟩ := xnk_tail_eq (x := xnkDeq d x) (xd := xnkTcb xd b) n3 k3 hsc hns nd
  unfold sendSignal
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  have : (match x.ntfnObj, x.ntfnBoundTcb with
      | .idleNtfn, some tcb => (getThreadState tcb >>= fun st => if receiveBlocked st = true then
          (cancelIpc tcb >>= fun _ => setThreadState tcb .running >>= fun _ => asUser tcb (setRegister badge_register b) >>= fun _ =>
            maybeDonateSc tcb n >>= fun _ => NonDet.gets (schedulable tcb) >>= fun sched =>
            NonDet.when (sched = true) (possibleSwitchTo tcb) >>= fun _ => getTcbObjRef Tcb.tcbSchedContext tcb >>= fun scopt =>
            ifSporadicCurScTestRefillUnblockCheck scopt)
          else setNotification n (ntfnObjUpdate (fun _ => .activeNtfn b) x) : SMonad DetExt Unit)
      | .idleNtfn, none => setNotification n (ntfnObjUpdate (fun _ => .activeNtfn b) x)
      | .waitingNtfn queue, _ => updateWaitingNtfn n queue b
      | .activeNtfn badge', _ => setNotification n (ntfnObjUpdate (fun _ => .activeNtfn (combineNtfnBadges b badge')) x)) =
      updateWaitingNtfn (Z := DetExt) n (d :: rest) b := by rw [hq]
  refine (congrFun this σ).trans ?_
  unfold updateWaitingNtfn
  rw [nd_bind_one (show NonDet.assert (σ := State DetExt) (d :: rest ≠ []) σ = ({((), σ)}, False) by simp [NonDet.assert])]
  simp only [nd_pure_bind', show the (d :: rest).head? = d from rfl]
  show (tcbNtfnDequeue d n >>= _) σ = _
  rw [nd_bind_one (show tcbNtfnDequeue (Z := DetExt) d n σ = ({((), updK σ n (.notification (xnkDeq d x)))}, False) from
    tcbNtfnDequeue_eq hk (by rw [hqx]; exact List.mem_cons_self ..))]
  show (setThreadState d .running >>= _) (updK σ n (.notification (xnkDeq d x))) = _
  rw [nd_bind_one run]
  show (asUser d (setRegister badge_register b) >>= _) _ = _
  rw [nd_bind_one reg]
  show (maybeDonateSc d n >>= _) (xnkStep σ n d x xd b) = _
  rw [nd_bind_one md, nd_gets_bind]
  have w : (NonDet.when (schedulable d (xnkStep σ n d x xd b) = true) (possibleSwitchTo (Z := DetExt) d))
      (xnkStep σ n d x xd b) = ({((), xnkStep σ n d x xd b)}, False) := by
    unfold NonDet.when
    split_ifs
    · exact sw
    · rfl
  rw [nd_bind_one w, nd_bind_one g]
  rfl

/-- A waiter blocked on `n` has the `Receive` edge to `n`. -/
theorem xnk_recvEdge {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {d n : ObjRef} {xd : Tcb}
    (hk : σ.kheap d = some (.tcb xd)) (hst : xd.tcbState = .blockedOnNotification n) : xbl_EpPeer aag d n :=
  ⟨.receive, Or.inr (Or.inr rfl), hp.objs d .receive n (StateObjsToPolicy.threadSt d n xd.tcbState .receive
    (by simp [tcbStates]; exact ⟨xd, by unfold tcbOf; rw [hk], rfl⟩) (by rw [hst]; rfl))⟩

/-- **An unobserved notification the subject may notify has an unobserved waiter.** -/
theorem xnk_unobs {aag : PASX L} {l : L} {n d : ObjRef} (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy)
    (hr : (aag.objAbs d, .receive, aag.objAbs n) ∈ aag.policy) (hn : ¬ (aag.canRead n ∨ aag.canAffect l n)) :
    SilentX aag l d := by
  refine ⟨fun hd => hn (Or.inl ?_), fun ⟨hc, hd⟩ => hn (Or.inr ⟨hc, ?_⟩)⟩ <;>
    exact SubjectReads.queued (a := aag.subject) (auth' := .notify) (t := aag.objAbs d) (auth := .receive) hauth
      (Or.inl rfl) hr (Or.inr rfl) hd

/-- The `Receive` edge of a queued waiter. -/
theorem xnk_edge {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) {d n : ObjRef} {xd : Tcb}
    (hk : σ.kheap d = some (.tcb xd)) (hst : xd.tcbState = .blockedOnNotification n) :
    (aag.objAbs d, .receive, aag.objAbs n) ∈ aag.policy :=
  hp.objs d .receive n (StateObjsToPolicy.threadSt d n xd.tcbState .receive
    (by simp [tcbStates]; exact ⟨xd, by unfold tcbOf; rw [hk], rfl⟩) (by rw [hst]; rfl))

/-- **A Signal that wakes a waiter without a scheduling context respects reads.** The head `d` is a parameter of the precondition;
`xnk_sendSignal_wake_rr` removes it. -/
theorem xnk_sendSignal_wake_rr (aag : PASX L) (l : L) (n : ObjRef) (b : Badge)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) :
    ReadsRespectsX aag l (fun s => PasRefined aag s ∧ ∃ d rest, XnkPre n d rest s) (sendSignal n b : SMonad DetExt Unit) := by
  intro s t hI hA ⟨hps, ds, rs, hs⟩ ⟨hpt, dt, rt, ht⟩ x hx y hy
  obtain ⟨xs, hks, hqs, -⟩ := hs.ntfn
  obtain ⟨xt, hkt, hqt, -⟩ := ht.ntfn
  obtain ⟨xds, hkds, -, hsts⟩ := hs.waiter
  obtain ⟨xdt, hkdt, -, hstt⟩ := ht.waiter
  rw [xnk_out hs b hks hkds] at hx
  rw [xnk_out ht b hkt hkdt] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  refine ⟨rfl, ?_⟩
  have es := xnk_edge hps hkds hsts
  have et := xnk_edge hpt hkdt hstt
  have nds : n ≠ ds := fun e => by have a := hks; rw [e, hkds] at a; cases a
  have ndt : n ≠ dt := fun e => by have a := hkt; rw [e, hkdt] at a; cases a
  unfold xnkStep
  by_cases hobs : aag.canRead n ∨ aag.canAffect l n
  · have e := xix_kheap_eq hI hA hobs
    rw [hks, hkt] at e
    obtain rfl : xs = xt := by simpa using e
    obtain rfl : ds = dt := by
      rw [hqs] at hqt
      exact (List.cons.inj (Ntfn.waitingNtfn.inj hqt)).1
    have dobs := (xnk_recvEdge hps hkds hsts).obs hobs
    obtain rfl : xds = xdt := xix_tcb_eq hI hA dobs hkds hkdt
    have w := xbl_write2 hI hA n (a := .notification (xnkDeq ds xs)) (b := .notification (xnkDeq ds xs)) trivial trivial
      fun _ => rfl
    exact xbl_write2 w.1 w.2 ds (a := .tcb (xnkTcb xds b)) (b := .tcb (xnkTcb xds b)) trivial trivial fun _ => rfl
  · have w := xbl_write2 hI hA n (a := .notification (xnkDeq ds xs)) (b := .notification (xnkDeq dt xt)) trivial trivial
      fun h => absurd h hobs
    have k1 : (updK s n (.notification (xnkDeq ds xs))).kheap ds = some (.tcb xds) := by
      rw [updK_kheap, Function.update_of_ne nds.symm]; exact hkds
    have k2 : (updK t n (.notification (xnkDeq dt xt))).kheap dt = some (.tcb xdt) := by
      rw [updK_kheap, Function.update_of_ne ndt.symm]; exact hkdt
    have a := silent_writeX (y := xnkTcb xds b) k1 (xnk_unobs hauth es hobs)
    have c := silent_writeX (y := xnkTcb xdt b) k2 (xnk_unobs hauth et hobs)
    have ra := SchedEqX.reads a.1 rfl rfl
    have rc := SchedEqX.reads c.1 rfl rfl
    exact ⟨(ra.symm.trans w.1).trans rc, (a.2.symm.trans w.2).trans c.2⟩

end

end Fl4Proofs.P4

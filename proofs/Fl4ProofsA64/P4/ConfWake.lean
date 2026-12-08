/-
P4 (DESIGN.md §9), confidentiality **C3, the first wake-up: `sendSignal` on a waiting notification, the waiter has no
scheduling context** (l4v `send_signal_reads_respects`, the `WaitingNtfn` branch; `reads_read_queued_thread_read_ep`).

`updateWaitingNtfn` dequeues the head `d` of the notification's queue, sets it `running`, writes the badge register, and runs the
scheduling-context tail (`maybeDonateSc`, `possibleSwitchTo`, the refill check). **Here the tail is empty**: `d` has no scheduling
context and the notification has none (`WakePre`), so `maybeDonateSc`, `possibleSwitchTo` (`tcbSchedContext = none`) and the refill
check do nothing. The SC donation and the scheduler tail are a later stage (C3h).

The confidentiality content: the head `d` of the queue is read from the notification. Two runs that differ in an **unobserved**
notification wake **different** threads. That is harmless because the waiter is unobserved too: the subject has `Notify` to the
notification (`hauth`) and `d` is blocked on it (a `Receive` edge, `PasRefined` + the thread-state edge), so the `queued` rule
of `SubjectReads` would make a readable `d` force a readable notification. Conversely an observed notification has an observed
waiter (`epReceivers`): the same thread is woken in both runs and its TCB is equal.

The thread being woken is not the running one (it is blocked, the current thread is not: `WakePre.cur`), so `set_thread_state_act`
does nothing and the scheduler action is untouched.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfWait
import Fl4ProofsA64.P4.ConfFrame2
import Fl4ProofsA64.P3.SchedOpsA
import Fl4ProofsA64.P3.EpSpecA
import Fl4ProofsA64.P3.Stage3WakeInvA
import Fl4ProofsA64.P3.ScSwitchA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

/-! ### The outcome -/

/-- The notification after the head `d` of its queue was dequeued. -/
def deqN (d : ObjRef) (x : Notification) : Notification :=
  ntfnObjUpdate (fun _ => match removeAll d (ntfnQueueOf x) with
    | [] => Ntfn.idleNtfn
    | _ => Ntfn.waitingNtfn (removeAll d (ntfnQueueOf x))) x

/-- The state after the wake-up: the notification updated, the waiter `running` with the badge in its register. -/
def wakeSt (σ : State Z) (n d : ObjRef) (x : Notification) (xd : Tcb) (b : Badge) : State Z :=
  updK (updK σ n (.notification (deqN d x))) d (.tcb (setReg { xd with tcbState := .running } badge_register b))

theorem stsAct_of_ne {σ : State Z} {t : ObjRef} (h : t ≠ σ.curThread) : stsAct σ t = σ := by
  unfold stsAct
  rw [if_neg (fun hh => h hh.1)]

theorem updK_idem {σ : State Z} (p : ObjRef) (o o' : KernelObject) : updK (updK σ p o) p o' = updK σ p o' := by
  unfold updK
  simp only [Function.update_idem]

/-- The one outcome of `sendSignal` on a waiting notification whose head waiter has no SC. -/
theorem sendSignal_wake_eq {σ : State Z} {n d : ObjRef} {rest : List ObjRef} {x : Notification} {xd : Tcb} (b : Badge)
    (hk : σ.kheap n = some (.notification x)) (hq : x.ntfnObj = .waitingNtfn (d :: rest))
    (hkd : σ.kheap d = some (.tcb xd)) (hsc : xd.tcbSchedContext = none) (hnsc : x.ntfnSc = none)
    (hcur : d ≠ σ.curThread) :
    sendSignal n b σ = ({((), wakeSt σ n d x xd b)}, False) := by
  have hnd : n ≠ d := fun e => by subst e; rw [hk] at hkd; cases hkd
  have hqx : ntfnQueueOf x = d :: rest := by unfold ntfnQueueOf; rw [hq]; rfl
  unfold sendSignal
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  obtain ⟨o, bt, sc⟩ := x
  simp only at hq
  subst hq
  show updateWaitingNtfn n (d :: rest) b σ = _
  unfold updateWaitingNtfn
  show (NonDet.assert _ >>= _) σ = _
  rw [nd_bind_one (show NonDet.assert (σ := State Z) (d :: rest ≠ []) σ = ({((), σ)}, False) by simp [NonDet.assert])]
  show ((pure (the (d :: rest).head?) : NonDet (State Z) ObjRef) >>= _) σ = _
  rw [nd_pure_bind']
  show (tcbNtfnDequeue d n >>= _) σ = _
  rw [nd_bind_one (tcbNtfnDequeue_eq hk (by rw [hqx]; exact List.mem_cons_self ..))]
  have hk1 : (updK σ n (.notification (deqN d ⟨.waitingNtfn (d :: rest), bt, sc⟩))).kheap d = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hnd.symm]; exact hkd
  show (setThreadState d .running >>= _) (updK σ n (.notification (deqN d ⟨.waitingNtfn (d :: rest), bt, sc⟩))) = _
  rw [nd_bind_one (setThreadState_eq _ hk1)]
  rw [stsAct_of_ne (by exact hcur)]
  have hk2 : (updK (updK σ n (.notification (deqN d ⟨.waitingNtfn (d :: rest), bt, sc⟩))) d
      (.tcb { xd with tcbState := .running })).kheap d = some (.tcb { xd with tcbState := .running }) := by
    rw [updK_kheap, Function.update_self]
  show (asUser d (setRegister badge_register b) >>= _) _ = _
  rw [nd_bind_one (asUser_setRegister_eq _ _ hk2), updK_idem]
  have hk3 : (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b).kheap d =
      some (.tcb (setReg { xd with tcbState := .running } badge_register b)) := by
    unfold wakeSt; rw [updK_kheap, Function.update_self]
  have hkn3 : (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b).kheap n =
      some (.notification (deqN d ⟨.waitingNtfn (d :: rest), bt, sc⟩)) := by
    unfold wakeSt; rw [updK_kheap, Function.update_of_ne hnd, updK_kheap, Function.update_self]
  -- the scheduling-context tail does nothing
  have hmd : maybeDonateSc (Z := Z) d n (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b) =
      ({((), wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b)}, False) := by
    unfold maybeDonateSc
    show (getTcbObjRef Tcb.tcbSchedContext d >>= _) _ = _
    rw [nd_bind_one (Fl4ProofsA64.P3.Endp.getTcbObjRef_eq _ hk3)]
    have h3 : (setReg { xd with tcbState := .running } badge_register b).tcbSchedContext = none := hsc
    unfold NonDet.when
    rw [if_pos h3]
    show (getNtfnObjRef Notification.ntfnSc n >>= _) _ = _
    rw [nd_bind_one (Fl4ProofsA64.P3.getNtfnObjRef_eqAD hkn3 _)]
    have h4 : (deqN d ⟨.waitingNtfn (d :: rest), bt, sc⟩).ntfnSc = none := hnsc
    show (NonDet.maybeM _ (deqN d ⟨.waitingNtfn (d :: rest), bt, sc⟩).ntfnSc) _ = _
    rw [h4]
    rfl
  show (maybeDonateSc d n >>= _) (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b) = _
  rw [nd_bind_one hmd]
  have hps : possibleSwitchTo (Z := Z) d (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b) =
      ({((), wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b)}, False) := by
    rw [Fl4ProofsA64.P3.Sched.possibleSwitchTo_unfoldAD hk3]
    have h3 : (setReg { xd with tcbState := .running } badge_register b).tcbSchedContext = none := hsc
    rw [if_neg (by simp [h3])]
  show (NonDet.gets _ >>= _) _ = _
  rw [nd_gets_bind]
  show ((NonDet.when (schedulable d (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b) = true) (possibleSwitchTo d)) >>= _)
    (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b) = _
  have hw : (NonDet.when (schedulable d (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b) = true)
      (possibleSwitchTo (Z := Z) d)) (wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b) =
      ({((), wakeSt σ n d ⟨.waitingNtfn (d :: rest), bt, sc⟩ xd b)}, False) := by
    unfold NonDet.when
    split_ifs
    · exact hps
    · rfl
  rw [nd_bind_one hw]
  show (getTcbObjRef Tcb.tcbSchedContext d >>= _) _ = _
  rw [nd_bind_one (Fl4ProofsA64.P3.Endp.getTcbObjRef_eq _ hk3)]
  have h3 : (setReg { xd with tcbState := .running } badge_register b).tcbSchedContext = none := hsc
  show (ifSporadicCurScTestRefillUnblockCheck (setReg { xd with tcbState := .running } badge_register b).tcbSchedContext) _ = _
  rw [h3]
  rfl


/-! ### The policy facts -/

variable {L : Type}

/-- A waiter blocked on `n` has the `Receive` edge to `n`. -/
theorem recvEdge {aag : PASA L} {σ : State Z} (hp : PasRefined aag σ) {d n : ObjRef} {xd : Tcb}
    (hk : σ.kheap d = some (.tcb xd)) (hst : xd.tcbState = .blockedOnNotification n) :
    (aag.objAbs d, .receive, aag.objAbs n) ∈ aag.policy :=
  hp.objs d .receive n (StateObjsToPolicy.threadSt d n xd.tcbState .receive (by simp [tcbStates, tcbOf, hk])
    (by rw [hst]; rfl))

/-- **An unobserved notification has an unobserved waiter**: the subject notifies it (`hauth`) and the waiter receives on it,
so a readable waiter would make the notification readable (`queued`). -/
theorem wake_unobs (aag : PASA L) (l : L) {n d : ObjRef} (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy)
    (hrecv : (aag.objAbs d, .receive, aag.objAbs n) ∈ aag.policy) (hn1 : ¬ aag.canRead n) (hn2 : ¬ aag.canAffect l n) :
    ¬ aag.canRead d ∧ ¬ aag.canAffect l d := by
  constructor
  · intro hd
    exact hn1 (SubjectReads.queued (a := aag.subject) (auth' := .notify) (t := aag.objAbs d) (auth := .receive) hauth
      (Or.inl rfl) hrecv (Or.inr rfl) hd)
  · rintro ⟨hc, hd⟩
    exact hn2 ⟨hc, SubjectReads.queued (a := aag.subject) (auth' := .notify) (t := aag.objAbs d) (auth := .receive) hauth
      (Or.inl rfl) hrecv (Or.inr rfl) hd⟩

/-- **An observed notification has an observed waiter** (`epReceivers`). -/
theorem wake_obs (aag : PASA L) (l : L) {n d : ObjRef} (hrecv : (aag.objAbs d, .receive, aag.objAbs n) ∈ aag.policy)
    (h : aag.canRead n ∨ aag.canAffect l n) : aag.canRead d ∨ aag.canAffect l d := by
  rcases h with h | ⟨hc, h⟩
  · exact Or.inl (SubjectReads.epReceivers h hrecv)
  · exact Or.inr ⟨hc, SubjectReads.epReceivers h hrecv⟩

/-! ### `reads_respects` of the wake-up -/

/-- `sendSignal n` wakes the head `d` of a waiting notification: `d` is blocked on `n`, has no SC, `n` has none, and the running
thread is not blocked on a notification (so it is not `d`). -/
def WakePre (n : ObjRef) (σ : State Z) : Prop :=
  ∃ x d rest xd, σ.kheap n = some (.notification x) ∧ x.ntfnObj = .waitingNtfn (d :: rest) ∧ σ.kheap d = some (.tcb xd) ∧
    xd.tcbSchedContext = none ∧ x.ntfnSc = none ∧ xd.tcbState = .blockedOnNotification n ∧
    ∀ xc, σ.kheap σ.curThread = some (.tcb xc) → ∀ m, xc.tcbState ≠ .blockedOnNotification m

/-- **`reads_respects` of a Signal that wakes a waiter without a scheduling context** (l4v `send_signal_reads_respects`,
`WaitingNtfn` branch). `hauth` is the subject's `Notify` authority over the notification (policy-level: it is what the decode of
the invocation grants). -/
theorem sendSignal_wake_reads_respects (aag : PASA L) (l : L) (n : ObjRef) (b : Badge)
    (hauth : (aag.subject, .notify, aag.objAbs n) ∈ aag.policy) :
    ReadsRespects aag l (fun s => PasRefined aag s ∧ WakePre n s) (sendSignal n b : SMonad Z Unit) := by
  intro s t hI hA ⟨hps, xs, ds, rs, xds, hks, hqs, hkds, hscs, hnscs, hsts, hcs⟩
    ⟨hpt, xt, dt, rt, xdt, hkt, hqt, hkdt, hsct, hnsct, hstt, hct⟩ x hx y hy
  have hds : ds ≠ s.curThread := fun e => hcs xds (e ▸ hkds) n hsts
  have hdt : dt ≠ t.curThread := fun e => hct xdt (e ▸ hkdt) n hstt
  rw [sendSignal_wake_eq b hks hqs hkds hscs hnscs hds] at hx
  rw [sendSignal_wake_eq b hkt hqt hkdt hsct hnsct hdt] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  refine ⟨rfl, ?_⟩
  have hrs := recvEdge hps hkds hsts
  have hrt := recvEdge hpt hkdt hstt
  have hnds : n ≠ ds := fun e => by subst e; rw [hks] at hkds; cases hkds
  have hndt : n ≠ dt := fun e => by subst e; rw [hkt] at hkdt; cases hkdt
  unfold wakeSt
  by_cases hobs : aag.canRead n ∨ aag.canAffect l n
  · have e := kheap_eq_of_obs hI hA hobs
    rw [hks, hkt] at e
    obtain rfl : xs = xt := KernelObject.notification.inj (Option.some.inj e)
    obtain rfl : ds = dt := by
      rw [hqs] at hqt
      exact (List.cons.inj (Ntfn.waitingNtfn.inj hqt)).1
    have e2 := kheap_eq_of_obs hI hA (wake_obs aag l hrs hobs)
    rw [hkds, hkdt] at e2
    obtain rfl : xds = xdt := KernelObject.tcb.inj (Option.some.inj e2)
    exact ⟨(hI.write_same n (NonArch.notification _)).write_same ds (NonArch.tcb _),
      (hA.write_same n (NonArch.notification _)).write_same ds (NonArch.tcb _)⟩
  · push_neg at hobs
    have hus := wake_unobs aag l hauth hrs hobs.1 hobs.2
    have hut := wake_unobs aag l hauth hrt hobs.1 hobs.2
    have hs1 : ∃ o, (updK s n (.notification (deqN ds xs))).kheap ds = some o ∧ NonArch o :=
      ⟨.tcb xds, by rw [updK_kheap, Function.update_of_ne hnds.symm]; exact hkds, NonArch.tcb _⟩
    have ht1 : ∃ o, (updK t n (.notification (deqN dt xt))).kheap dt = some o ∧ NonArch o :=
      ⟨.tcb xdt, by rw [updK_kheap, Function.update_of_ne hndt.symm]; exact hkdt, NonArch.tcb _⟩
    exact ⟨(hI.write_unobs (NonArch.notification _) (NonArch.notification _) hobs.1).write_unobs2 (NonArch.tcb _)
        (NonArch.tcb _) hs1 ht1 hus.1 hut.1,
      (hA.write_unobs (NonArch.notification _) (NonArch.notification _) hobs.2).write_unobs2 (NonArch.tcb _)
        (NonArch.tcb _) hs1 ht1 hus.2 hut.2⟩

end

end Fl4ProofsA64.P4

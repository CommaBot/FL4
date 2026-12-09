/-
P4 (DESIGN.md §9), confidentiality **C3g, `cancelIpc`: the queue cases** (l4v `cancel_ipc_reads_respects`).

`cancelIpc t` of a thread blocked in a queue: clears its fault, **dequeues it from the queue it waits in** (an endpoint's send or receive
queue without a reply object, or a notification's queue), and sets it `Inactive` (`set_thread_state`, whose scheduler tail changes the
scheduler action iff `t` is the current thread under `resume_cur_thread`). Three writes: the TCB `t` (twice), the queue object `q`.

Confidentiality: `t` is a thread whose label the subject can read (`hsub : aag.canRead t`; the subject's own thread or one readable through the policy), so its TCB and the queue it is blocked in
(named in its state) are the same in two related states. If the queue object is observed it is equal and the same dequeue is written; if
not, the objects may differ and nobody reads them (`cancelStep_equiv`).

Not covered: a receive-blocked thread with a reply object (`replyUnlinkTcb`), `blockedOnReply` (`replyRemoveTcb`): later slices.

Hypotheses: `hsub` and the branch preconditions `CancelNtfnPre`/`CancelEpPre`, which the two runs must both satisfy (pairs of runs in different
branches are not covered). No [J]/[P]/[W] hook premises.
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfWaitBlock
import Fl4ProofsA64.P3.EpSpecA
import Fl4ProofsA64.P3.CancelIpcReplyProgA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The three writes of a queue-case `cancelIpc`, and the scheduler tail. -/
def cancelSt (σ : State Z) (t q : ObjRef) (T1 T2 : Tcb) (Q : KernelObject) : State Z :=
  stsAct (updK (updK (updK σ t (.tcb T1)) q Q) t (.tcb T2)) t

/-- **Both equivalences across the three writes**: `T1`, `T2` are the same in both runs (the thread is observed), the queue object is
the same when observed. `T2` is not runnable (the thread is `Inactive`). -/
theorem cancelStep_equiv {aag : PASA L} {l : L} {s s' : State Z} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (t q : ObjRef) (T1 T2 : Tcb) (hT2 : runnable T2.tcbState = false) (Qs Qt : KernelObject) (hQs : NonArch Qs)
    (hQt : NonArch Qt) (hQ : (aag.canRead q ∨ aag.canAffect l q) → Qs = Qt) :
    ReadsEquiv aag (cancelSt s t q T1 T2 Qs) (cancelSt s' t q T1 T2 Qt) ∧
      AffectsEquiv aag l (cancelSt s t q T1 T2 Qs) (cancelSt s' t q T1 T2 Qt) := by
  have I1 := hI.write_same t (NonArch.tcb T1)
  have A1 := hA.write_same t (NonArch.tcb T1)
  have key : ReadsEquiv aag (updK (updK s t (.tcb T1)) q Qs) (updK (updK s' t (.tcb T1)) q Qt) ∧
      AffectsEquiv aag l (updK (updK s t (.tcb T1)) q Qs) (updK (updK s' t (.tcb T1)) q Qt) := by
    by_cases hobs : aag.canRead q ∨ aag.canAffect l q
    · obtain rfl := hQ hobs
      exact ⟨I1.write_same q hQs, A1.write_same q hQs⟩
    · push_neg at hobs
      exact ⟨I1.write_unobs hQs hQt hobs.1, A1.write_unobs hQs hQt hobs.2⟩
  have I3 := key.1.write_same t (NonArch.tcb T2)
  have A3 := key.2.write_same t (NonArch.tcb T2)
  have hns : ∀ σ' : State Z, ¬ schedulable t (updK σ' t (.tcb T2)) = true := fun σ' h => by
    have := (Fl4ProofsA64.P3.Sched.schedulable_partsAD h).1 T2 (by rw [updK_kheap, Function.update_self])
    rw [hT2] at this; cases this
  exact ⟨ReadsEquiv.stsAct_equiv I3 (hns _) (hns _), AffectsEquiv.stsAct_equiv I3 A3 (hns _) (hns _)⟩

/-! ### A thread blocked on a notification -/

/-- The thread `t` is blocked on the notification `n` and queued there. -/
def CancelNtfnPre (t n : ObjRef) (σ : State Z) : Prop :=
  ∃ x y, σ.kheap t = some (.tcb x) ∧ x.tcbState = .blockedOnNotification n ∧ σ.kheap n = some (.notification y) ∧
    t ∈ ntfnQueueOf y

theorem cancelIpc_ntfn_eq {σ : State Z} {t n : ObjRef} {x : Tcb} {y : Notification} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnNotification n) (hkn : σ.kheap n = some (.notification y)) (hq : t ∈ ntfnQueueOf y) :
    cancelIpc t σ = ({((), cancelSt σ t n { x with tcbFault := none }
      { { x with tcbFault := none } with tcbState := .inactive } (.notification (deqN t y)))}, False) := by
  have hnt : n ≠ t := fun e => by subst e; rw [hk] at hkn; cases hkn
  rcases x with ⟨c1, c2, c3, c4, c5, st, ib, fa, bn, mc, sc, yt, pr, dm, fl, ar, ex⟩
  simp only at hs
  subst hs
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  show (cancelSignal t n) _ = _
  unfold cancelSignal
  show (tcbNtfnDequeue t n >>= _) _ = _
  rw [nd_bind_one (tcbNtfnDequeue_eq (p := n) (t := t) ?_ hq)]
  rw [setThreadState_eq _ ?_]
  all_goals first
    | rfl
    | (rw [updK_kheap, Function.update_of_ne hnt.symm, updK_kheap, Function.update_self]; done)
    | (rw [updK_kheap, Function.update_of_ne hnt]; exact hkn)

/-- **`reads_respects` of `cancelIpc` for a thread queued on a notification.** -/
theorem cancelIpc_ntfn_reads_respects (aag : PASA L) (l : L) (t n : ObjRef) (hsub : aag.canRead t) :
    ReadsRespects aag l (CancelNtfnPre t n) (cancelIpc t : SMonad Z Unit) := by
  intro s s' hI hA ⟨x, y, hk, hs, hkn, hq⟩ ⟨x', y', hk', hs', hkn', hq'⟩ r hr r' hr'
  rw [cancelIpc_ntfn_eq hk hs hkn hq] at hr
  rw [cancelIpc_ntfn_eq hk' hs' hkn' hq'] at hr'
  obtain rfl := Set.mem_singleton_iff.mp hr
  obtain rfl := Set.mem_singleton_iff.mp hr'
  refine ⟨rfl, ?_⟩
  have e := kheap_eq_of_obs hI hA (Or.inl hsub)
  rw [hk, hk'] at e
  obtain rfl : x = x' := KernelObject.tcb.inj (Option.some.inj e)
  exact cancelStep_equiv hI hA t n _ _ rfl _ _ (NonArch.notification _) (NonArch.notification _) (fun hobs => by
    have e2 := kheap_eq_of_obs hI hA hobs
    rw [hkn, hkn'] at e2
    obtain rfl : y = y' := KernelObject.notification.inj (Option.some.inj e2)
    try rfl)

/-! ### A thread blocked on an endpoint (send, or receive without a reply object) -/

/-- The thread `t` is queued on the endpoint `e` and blocked on a send, or on a receive with no reply object. -/
def CancelEpPre (t e : ObjRef) (σ : State Z) : Prop :=
  ∃ x z, σ.kheap t = some (.tcb x) ∧
    ((∃ p, x.tcbState = .blockedOnSend e p) ∨ (∃ d, x.tcbState = .blockedOnReceive e none d)) ∧
    σ.kheap e = some (.endpoint z) ∧ t ∈ z.epQueue

theorem cancelIpc_ep_eq {σ : State Z} {t e : ObjRef} {x : Tcb} {z : Endpoint} (hk : σ.kheap t = some (.tcb x))
    (hs : (∃ p, x.tcbState = .blockedOnSend e p) ∨ (∃ d, x.tcbState = .blockedOnReceive e none d))
    (hke : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) :
    cancelIpc t σ = ({((), cancelSt σ t e { x with tcbFault := none }
      { { x with tcbFault := none } with tcbState := .inactive } (.endpoint (epDeq z t)))}, False) := by
  have het : e ≠ t := fun c => by subst c; rw [hk] at hke; cases hke
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  generalize ({ x with tcbFault := none } : Tcb) = T1
  have hke1 : (updK σ t (.tcb T1)).kheap e = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne het]; exact hke
  have hk2 : (updK (updK σ t (.tcb T1)) e (.endpoint (epDeq z t))).kheap t = some (.tcb T1) := by
    rw [updK_kheap, Function.update_of_ne het.symm, updK_kheap, Function.update_self]
  rcases hs with ⟨p, hs⟩ | ⟨d, hs⟩
  · rw [hs]
    dsimp only
    unfold blockedCancelIpc getBlockingObject
    show ((pure e : NonDet (State Z) ObjRef) >>= _) _ = _
    rw [nd_pure_bind']
    show (tcbEpDequeue t e >>= _) _ = _
    rw [nd_bind_one (tcbEpDequeue_eq hke1 hq)]
    show (setThreadState t .inactive) _ = _
    rw [setThreadState_eq _ hk2]
    rfl
  · rw [hs]
    dsimp only
    unfold blockedCancelIpc getBlockingObject
    show ((pure e : NonDet (State Z) ObjRef) >>= _) _ = _
    rw [nd_pure_bind']
    show (tcbEpDequeue t e >>= _) _ = _
    rw [nd_bind_one (tcbEpDequeue_eq hke1 hq)]
    show (setThreadState t .inactive) _ = _
    rw [setThreadState_eq _ hk2]
    rfl

/-- **`reads_respects` of `cancelIpc` for a thread queued on an endpoint** (send, or receive without a reply object). -/
theorem cancelIpc_ep_reads_respects (aag : PASA L) (l : L) (t e : ObjRef) (hsub : aag.canRead t) :
    ReadsRespects aag l (CancelEpPre t e) (cancelIpc t : SMonad Z Unit) := by
  intro s s' hI hA ⟨x, z, hk, hs, hke, hq⟩ ⟨x', z', hk', hs', hke', hq'⟩ r hr r' hr'
  rw [cancelIpc_ep_eq hk hs hke hq] at hr
  rw [cancelIpc_ep_eq hk' hs' hke' hq'] at hr'
  obtain rfl := Set.mem_singleton_iff.mp hr
  obtain rfl := Set.mem_singleton_iff.mp hr'
  refine ⟨rfl, ?_⟩
  have e0 := kheap_eq_of_obs hI hA (Or.inl hsub)
  rw [hk, hk'] at e0
  obtain rfl : x = x' := KernelObject.tcb.inj (Option.some.inj e0)
  exact cancelStep_equiv hI hA t e _ _ rfl _ _ (NonArch.endpoint _) (NonArch.endpoint _) (fun hobs => by
    have e2 := kheap_eq_of_obs hI hA hobs
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    try rfl)

end

end Fl4ProofsA64.P4

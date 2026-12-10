/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, I8 (part 1): `cancelIpc` of a thread blocked on an endpoint or a notification**
(l4v `Ipc_IF`: `cancel_ipc_reads_respects`; port of the A64 `ConfCancel`). One-run closed forms of `blockedCancelIpc` without a
reply object and of `cancelSignal`, then `ReadsRespectsX`. The cancelled thread is the subject's own. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcBlockX1
import Fl4Proofs.P4.ConfIpcEvalScX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The thread's TCB after `cancelIpc` cleared its fault. -/
abbrev cx_x1 (x : Tcb) : Tcb := { x with tcbFault := none }

/-- The endpoint after `tptr` left its queue. -/
def cx_epDeq (q : Endpoint) (t : ObjRef) : Endpoint :=
  match removeAll t q.epQueue with
  | [] => Endpoint.idleEP
  | _ => updateEpQueue q (removeAll t q.epQueue) true

/-- The notification after `tptr` left its queue. -/
def cx_ntDeq (n : Notification) (t : ObjRef) : Notification :=
  ntfnObjUpdate (fun _ => match removeAll t (ntfnQueueOf n) with
      | [] => Ntfn.idleNtfn
      | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf n))) n

theorem cx_epDeq_run {σ : State DetExt} {t e : ObjRef} {q : Endpoint} (he : σ.kheap e = some (.endpoint q))
    (hm : t ∈ q.epQueue) :
    tcbEpDequeue (Z := DetExt) t e σ = ({((), updK σ e (.endpoint (cx_epDeq q t)))}, False) := by
  unfold tcbEpDequeue
  rw [nd_bind_one (getEndpoint_eq he)]
  erw [nd_pure_bind']
  rw [nd_bind_one (xsc_assert hm σ)]
  erw [nd_pure_bind', nd_pure_bind']
  exact setEndpoint_eq _ he

theorem cx_ntDeq_run {σ : State DetExt} {t n : ObjRef} {y : Notification} (hk : σ.kheap n = some (.notification y))
    (hm : t ∈ ntfnQueueOf y) :
    tcbNtfnDequeue (Z := DetExt) t n σ = ({((), updK σ n (.notification (cx_ntDeq y t)))}, False) := by
  unfold tcbNtfnDequeue
  rw [nd_bind_one (getNotification_eq hk)]
  erw [nd_pure_bind']
  rw [nd_bind_one (xsc_assert hm σ)]
  erw [nd_pure_bind', nd_pure_bind']
  show setNotification (Z := DetExt) n (cx_ntDeq y t) σ = _
  exact setNotification_eq (cx_ntDeq y t) hk

/-- Two writes at `t` and `q`, then `Inactive`. -/
theorem cx_blk2 {aag : PASX L} {l : L} {s s' : State DetExt} (hI : ReadsEquivX aag s s') (hA : AffectsEquivX aag l s s')
    {t q : ObjRef} (htq : t ≠ q) (T1 : Tcb) (Qs Qt : KernelObject) (hQs : NonArchObj Qs) (hQt : NonArchObj Qt)
    (hQ : (aag.canRead q ∨ aag.canAffect l q) → Qs = Qt) :
    ReadsEquivX aag (xbl_blockStep (updK (updK s t (.tcb T1)) q Qs) t T1 .inactive)
        (xbl_blockStep (updK (updK s' t (.tcb T1)) q Qt) t T1 .inactive) ∧
      AffectsEquivX aag l (xbl_blockStep (updK (updK s t (.tcb T1)) q Qs) t T1 .inactive)
        (xbl_blockStep (updK (updK s' t (.tcb T1)) q Qt) t T1 .inactive) := by
  have w1 := xbl_write2 hI hA t (a := .tcb T1) (b := .tcb T1) trivial trivial fun _ => rfl
  have w2 := xbl_write2 w1.1 w1.2 q hQs hQt hQ
  have hk : ∀ u : State DetExt, ∀ O, (updK (updK u t (.tcb T1)) q O).kheap t = some (.tcb T1) := fun u O => by
    rw [updK_kheap, Function.update_of_ne htq, updK_kheap, Function.update_self]
  exact xbl_blockStep_equiv w2.1 w2.2 .inactive (hk s Qs) (hk s' Qt)

theorem cx_tcb_same {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} (hsub : aag.canRead p) {x y : Tcb} (hx : s.kheap p = some (.tcb x)) (hy : t.kheap p = some (.tcb y)) : x = y :=
  xix_tcb_eq hI hA (Or.inl hsub) hx hy

theorem cx_rr_ex {ι : Type} {aag : PASX L} {l : L} {P : ι → State DetExt → Prop} {m : NonDet (State DetExt) Unit}
    (h : ∀ i, ReadsRespectsX aag l (P i) m)
    (huniq : ∀ s t i j, ReadsEquivX aag s t → AffectsEquivX aag l s t → P i s → P j t → i = j) :
    ReadsRespectsX aag l (fun s => ∃ i, P i s) m := by
  intro s t hI hA ⟨i, hs⟩ ⟨j, ht⟩ x hx y hy
  obtain rfl := huniq s t i j hI hA hs ht
  exact h i s t hI hA hs ht x hx y hy

/-! ### A thread blocked on a notification -/

def CxNtfnPre (t n : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x y, σ.kheap t = some (.tcb x) ∧ x.tcbState = .blockedOnNotification n ∧ σ.kheap n = some (.notification y) ∧
    t ∈ ntfnQueueOf y

theorem cx_cancel_ntfn {σ : State DetExt} {t n : ObjRef} {x : Tcb} {y : Notification} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnNotification n) (hkn : σ.kheap n = some (.notification y)) (hq : t ∈ ntfnQueueOf y) :
    cancelIpc (Z := DetExt) t σ = ({((), xbl_blockStep (updK (updK σ t (.tcb (cx_x1 x))) n (.notification (cx_ntDeq y t))) t (cx_x1 x) .inactive)}, False) := by
  have hnt : t ≠ n := fun e => by subst e; rw [hk] at hkn; cases hkn
  have hxe : ({ x with tcbFault := none, tcbState := ThreadState.blockedOnNotification n } : Tcb) = cx_x1 x := by
    show _ = ({ x with tcbFault := none } : Tcb); rw [← hs]
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk), hs]
  dsimp only
  rw [hxe]
  show (cancelSignal t n) _ = _
  unfold cancelSignal
  show (tcbNtfnDequeue t n >>= _) _ = _
  erw [nd_bind_one (cx_ntDeq_run (by rw [updK_kheap, Function.update_of_ne hnt.symm]; exact hkn) hq)]
  have hk2 : (updK (updK σ t (.tcb (cx_x1 x))) n (.notification (cx_ntDeq y t))).kheap t = some (.tcb (cx_x1 x)) := by
    rw [updK_kheap, Function.update_of_ne hnt, updK_kheap, Function.update_self]
  exact xbl_setThreadState_block_eq (ts := .inactive) hk2 rfl

theorem cx_ntfn_rr (aag : PASX L) (l : L) (t n : ObjRef) (hsub : aag.canRead t) :
    ReadsRespectsX aag l (CxNtfnPre t n) (cancelIpc t : SMonad DetExt Unit) := by
  intro s s' hI hA ⟨x, y, hk, hs, hkn, hq⟩ ⟨x', y', hk', hs', hkn', hq'⟩ r hr r' hr'
  rw [cx_cancel_ntfn hk hs hkn hq] at hr
  rw [cx_cancel_ntfn hk' hs' hkn' hq'] at hr'
  obtain rfl := Set.mem_singleton_iff.mp hr
  obtain rfl := Set.mem_singleton_iff.mp hr'
  refine ⟨rfl, ?_⟩
  obtain rfl := cx_tcb_same hI hA hsub hk hk'
  have hnt : t ≠ n := fun e => by subst e; rw [hk] at hkn; cases hkn
  exact cx_blk2 hI hA hnt _ _ _ trivial trivial (fun hobs => by
    have e2 := xix_kheap_eq hI hA hobs
    rw [hkn, hkn'] at e2
    obtain rfl : y = y' := KernelObject.notification.inj (Option.some.inj e2)
    rfl)

/-! ### A thread blocked on an endpoint (send, or receive without a reply object) -/

def CxEpPre (t e : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x z, σ.kheap t = some (.tcb x) ∧
    ((∃ p, x.tcbState = .blockedOnSend e p) ∨ (∃ d, x.tcbState = .blockedOnReceive e none d)) ∧
    σ.kheap e = some (.endpoint z) ∧ t ∈ z.epQueue

theorem cx_cancel_ep {σ : State DetExt} {t e : ObjRef} {x : Tcb} {z : Endpoint} (hk : σ.kheap t = some (.tcb x))
    (hs : (∃ p, x.tcbState = .blockedOnSend e p) ∨ (∃ d, x.tcbState = .blockedOnReceive e none d))
    (hke : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) :
    cancelIpc (Z := DetExt) t σ = ({((), xbl_blockStep (updK (updK σ t (.tcb (cx_x1 x))) e (.endpoint (cx_epDeq z t))) t (cx_x1 x) .inactive)}, False) := by
  have het : t ≠ e := fun c => by subst c; rw [hk] at hke; cases hke
  have hke1 : (updK σ t (.tcb (cx_x1 x))).kheap e = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne het.symm]; exact hke
  have hk2 : (updK (updK σ t (.tcb (cx_x1 x))) e (.endpoint (cx_epDeq z t))).kheap t = some (.tcb (cx_x1 x)) := by
    rw [updK_kheap, Function.update_of_ne het, updK_kheap, Function.update_self]
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  rcases hs with ⟨p, hs⟩ | ⟨d, hs⟩
  · have hxe : ({ x with tcbFault := none, tcbState := ThreadState.blockedOnSend e p } : Tcb) = cx_x1 x := by
      show _ = ({ x with tcbFault := none } : Tcb); rw [← hs]
    rw [hs]
    dsimp only
    rw [hxe]
    unfold blockedCancelIpc getBlockingObject
    show ((pure e : NonDet (State DetExt) ObjRef) >>= _) _ = _
    erw [nd_pure_bind']
    show (tcbEpDequeue t e >>= _) _ = _
    erw [nd_bind_one (cx_epDeq_run hke1 hq)]
    show setThreadState t ThreadState.inactive _ = _
    exact xbl_setThreadState_block_eq (ts := .inactive) hk2 rfl
  · have hxe : ({ x with tcbFault := none, tcbState := ThreadState.blockedOnReceive e none d } : Tcb) = cx_x1 x := by
      show _ = ({ x with tcbFault := none } : Tcb); rw [← hs]
    rw [hs]
    dsimp only
    rw [hxe]
    unfold blockedCancelIpc getBlockingObject
    show ((pure e : NonDet (State DetExt) ObjRef) >>= _) _ = _
    erw [nd_pure_bind']
    show (tcbEpDequeue t e >>= _) _ = _
    erw [nd_bind_one (cx_epDeq_run hke1 hq)]
    show setThreadState t ThreadState.inactive _ = _
    exact xbl_setThreadState_block_eq (ts := .inactive) hk2 rfl

theorem cx_ep_rr (aag : PASX L) (l : L) (t e : ObjRef) (hsub : aag.canRead t) :
    ReadsRespectsX aag l (CxEpPre t e) (cancelIpc t : SMonad DetExt Unit) := by
  intro s s' hI hA ⟨x, z, hk, hs, hke, hq⟩ ⟨x', z', hk', hs', hke', hq'⟩ r hr r' hr'
  rw [cx_cancel_ep hk hs hke hq] at hr
  rw [cx_cancel_ep hk' hs' hke' hq'] at hr'
  obtain rfl := Set.mem_singleton_iff.mp hr
  obtain rfl := Set.mem_singleton_iff.mp hr'
  refine ⟨rfl, ?_⟩
  obtain rfl := cx_tcb_same hI hA hsub hk hk'
  have het : t ≠ e := fun c => by subst c; rw [hk] at hke; cases hke
  exact cx_blk2 hI hA het _ _ _ trivial trivial (fun hobs => by
    have e2 := xix_kheap_eq hI hA hobs
    rw [hke, hke'] at e2
    obtain rfl : z = z' := KernelObject.endpoint.inj (Option.some.inj e2)
    rfl)

end

end Fl4Proofs.P4

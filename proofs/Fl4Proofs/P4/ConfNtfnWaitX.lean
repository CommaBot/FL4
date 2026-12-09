/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I5: the blocking Wait on a notification** (port of the A64 `ConfWaitBlock`,
l4v `receive_signal_reads_respects`): `xnw_receiveSignal_block_rr`. The thread `t` blocks on the idle or waiting notification `n`
and enters its queue in priority order; queued threads are peers of `n` (`xbl_EpPeer`), so whoever observes `n` observes their
priorities. **[S]** (scope): the notification's scheduling context is not the thread's, so `maybe_return_sc` does nothing; the
returning tail is X-C3. The subject reads `t`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcBlockX1
import Fl4Proofs.P4.ConfIpcRecvCoreX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `t` may block on the idle or waiting notification `n`. -/
structure XnwPre (aag : PASX L) (t n : ObjRef) (σ : State DetExt) : Prop where
  thread : ∃ xt, σ.kheap t = some (.tcb xt) ∧ ∀ x, σ.kheap n = some (.notification x) →
    ¬ (x.ntfnSc = xt.tcbSchedContext ∧ x.ntfnSc ≠ none)
  peer : xbl_EpPeer aag t n
  ntfn : ∃ x, σ.kheap n = some (.notification x) ∧ (∀ b, x.ntfnObj ≠ .activeNtfn b) ∧
    ∀ y ∈ ntfnQueueOf x, (∃ ty, σ.kheap y = some (.tcb ty)) ∧ xbl_EpPeer aag y n

/-- The queue of `n` after `t` entered it, ordered by the priorities of `σ`. -/
def xnwQueue (σ : State DetExt) (t : ObjRef) (x : Notification) : Notification :=
  { x with ntfnObj := .waitingNtfn (specIns (ntfnQueueOf x) (xbl_prioAt σ) (xbl_prioAt σ t) t) }

def xnwStep (σ : State DetExt) (t n : ObjRef) (xt : Tcb) (x : Notification) : State DetExt :=
  updK (xbl_blockStep σ t xt (.blockedOnNotification n)) n (.notification (xnwQueue σ t x))

theorem xnw_out {aag : PASX L} {t n : ObjRef} {σ : State DetExt} (h : XnwPre aag t n σ) (b : Badge) (r : CapRights)
    {xt : Tcb} {x : Notification} (hkt : σ.kheap t = some (.tcb xt)) (hk : σ.kheap n = some (.notification x)) :
    receiveSignal (Z := DetExt) t (.notificationCap n b r) true σ = ({((), xnwStep σ t n xt x)}, False) := by
  obtain ⟨xt', hkt', hret⟩ := h.thread
  obtain rfl : xt = xt' := by rw [hkt] at hkt'; simpa using hkt'
  obtain ⟨x', hk', hna, hq⟩ := h.ntfn
  obtain rfl : x = x' := by rw [hk] at hk'; simpa using hk'
  have nt : n ≠ t := fun e => by rw [e, hkt] at hk; cases hk
  have kb := xbl_blockStep_kheap σ t xt (.blockedOnNotification n)
  have kn : (xbl_blockStep σ t xt (.blockedOnNotification n)).kheap n = some (.notification x) := by
    rw [kb, Function.update_of_ne nt]; exact hk
  have kt : (xbl_blockStep σ t xt (.blockedOnNotification n)).kheap t =
      some (.tcb { xt with tcbState := .blockedOnNotification n }) := by rw [kb, Function.update_self]
  have prio : xbl_prioAt σ t = xt.tcbPriority := by simp only [xbl_prioAt, hkt]
  have app : tcbNtfnAppend (Z := DetExt) t n (xbl_blockStep σ t xt (.blockedOnNotification n)) =
      ({((), xnwStep σ t n xt x)}, False) := by
    unfold xnwStep xnwQueue
    rw [prio]
    refine tcbNtfnAppend_eq (xt := { xt with tcbState := .blockedOnNotification n }) kn kt (xbl_prioAt σ) fun y hy => ?_
    exact xbl_prio_after (x' := { xt with tcbState := .blockedOnNotification n }) hkt rfl (by rw [kb]) (hq y hy).1
  have blocked : receiveSignalBlocked (Z := DetExt) t n true σ = ({((), xnwStep σ t n xt x)}, False) := by
    unfold receiveSignalBlocked
    rw [if_pos rfl, nd_bind_one (xbl_setThreadState_block_eq (ts := .blockedOnNotification n) hkt rfl), nd_bind_one app]
    unfold maybeReturnSc
    have kn2 : (xnwStep σ t n xt x).kheap n = some (.notification (xnwQueue σ t x)) := by
      unfold xnwStep; rw [updK_kheap, Function.update_self]
    have kt2 : (xnwStep σ t n xt x).kheap t = some (.tcb { xt with tcbState := .blockedOnNotification n }) := by
      unfold xnwStep; rw [updK_kheap, Function.update_of_ne nt.symm]; exact kt
    have g1 : getNtfnObjRef (Z := DetExt) Notification.ntfnSc n (xnwStep σ t n xt x) = ({(x.ntfnSc, xnwStep σ t n xt x)}, False) :=
      xrc_getNtfnObjRef kn2 _
    have g2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext t (xnwStep σ t n xt x) =
        ({(xt.tcbSchedContext, xnwStep σ t n xt x)}, False) :=
      threadGet_eq (x := { xt with tcbState := .blockedOnNotification n }) _ kt2
    rw [nd_bind_one g1, nd_bind_one g2]
    unfold NonDet.when
    rw [if_neg (hret x hk)]
    rfl
  unfold receiveSignal
  show ((pure n : NonDet (State DetExt) ObjRef) >>= _) σ = _
  rw [nd_pure_bind']
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  cases ho : x.ntfnObj with
  | activeNtfn b' => exact absurd ho (hna b')
  | idleNtfn => exact blocked
  | waitingNtfn q => exact blocked

/-- **A blocking Wait on an idle or waiting notification respects reads.** -/
theorem xnw_receiveSignal_block_rr (aag : PASX L) (l : L) (t n : ObjRef) (b : Badge) (r : CapRights) (hsub : aag.canRead t) :
    ReadsRespectsX aag l (XnwPre aag t n) (receiveSignal t (.notificationCap n b r) true : SMonad DetExt Unit) := by
  intro s s' hI hA hs ht x hx y hy
  obtain ⟨xt, hkt, -⟩ := hs.thread
  obtain ⟨xt', hkt', -⟩ := ht.thread
  obtain ⟨nx, hk, -, hq⟩ := hs.ntfn
  obtain ⟨nx', hk', -, -⟩ := ht.ntfn
  rw [xnw_out hs b r hkt hk] at hx
  rw [xnw_out ht b r hkt' hk'] at hy
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain rfl := Set.mem_singleton_iff.mp hy
  refine ⟨rfl, ?_⟩
  obtain rfl : xt = xt' := xix_tcb_eq hI hA (Or.inl hsub) hkt hkt'
  have w := xbl_blockStep_equiv hI hA (.blockedOnNotification n) hkt hkt'
  refine xbl_write2 w.1 w.2 n (a := .notification (xnwQueue s t nx)) (b := .notification (xnwQueue s' t nx')) trivial trivial
    fun h => ?_
  have e := xix_kheap_eq hI hA h
  rw [hk, hk'] at e
  obtain rfl : nx = nx' := by simpa using e
  have pr : ∀ z, xbl_EpPeer aag z n → xbl_prioAt s z = xbl_prioAt s' z := fun z hz => by
    simp only [xbl_prioAt, xix_kheap_eq hI hA (hz.obs h)]
  unfold xnwQueue specIns
  rw [pr t hs.peer]
  congr 4
  · exact takeWhile_congr' fun z hz => by rw [pr z (hq z hz).2]
  · congr 1
    exact dropWhile_congr' fun z hz => by rw [pr z (hq z hz).2]

end

end Fl4Proofs.P4

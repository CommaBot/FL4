/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0b, Signal and non-blocking Send that wake no thread** (l4v `proof/infoflow/Ipc_IF.thy`:
`send_signal_reads_respects`, `send_ipc_reads_respects`).

**Scope.** `sendSignal_rr` covers only `SigPending n`: the notification is active, or idle with no bound thread, or idle with a bound
thread not blocked on a receive. The signal is pended. Every waking branch (a waiter queue, a receive-blocked bound thread) is outside
the precondition. `sendIpc_nbDrop_rr` covers a non-blocking send on an endpoint with no receiver queued. No `PasRefined`, no hook: both
hold for every policy; an observed notification is equal in the two runs, an unobserved one may differ. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfLookupX
import Fl4Proofs.P4.ConfBaseX
import Fl4Proofs.P3.NtfnSpec
import Fl4Proofs.P3.EpSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The notification after a signal that wakes no one: the badge is stored, or combined with the pending one. -/
def sigPend (b : Badge) (n : Notification) : Notification :=
  ntfnObjUpdate (fun o => match o with
    | .activeNtfn b' => .activeNtfn (combineNtfnBadges b b')
    | _ => .activeNtfn b) n

/-- `sendSignal n` wakes no thread. -/
def SigPending (n : ObjRef) (σ : State DetExt) : Prop :=
  ∃ x, σ.kheap n = some (.notification x) ∧
    ((∃ b, x.ntfnObj = .activeNtfn b) ∨
     (x.ntfnObj = .idleNtfn ∧ (x.ntfnBoundTcb = none ∨
        ∃ tcb y, x.ntfnBoundTcb = some tcb ∧ σ.kheap tcb = some (.tcb y) ∧ receiveBlocked y.tcbState = false)))

/-- The one outcome of a pending signal. -/
theorem sendSignal_pending_eq {σ : State DetExt} {n : ObjRef} (b : Badge) (h : SigPending n σ) :
    ∃ x, σ.kheap n = some (.notification x) ∧
      sendSignal n b σ = ({((), updK σ n (.notification (sigPend b x)))}, False) := by
  obtain ⟨x, hk, hc⟩ := h
  refine ⟨x, hk, ?_⟩
  unfold sendSignal
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hk)]
  obtain ⟨o, bt, sc⟩ := x
  rcases hc with ⟨b', hb'⟩ | ⟨hid, hbt | ⟨tcb, y, hbt, hy, hrb⟩⟩
  · simp only at hb'
    subst hb'
    exact setNotification_eq _ hk
  · simp only at hid hbt
    subst hid; subst hbt
    exact setNotification_eq _ hk
  · simp only at hid hbt
    subst hid; subst hbt
    show (getThreadState tcb >>= _) σ = _
    rw [nd_bind_one (getThreadState_eq hy)]
    simp only [hrb, Bool.false_eq_true, ↓reduceIte]
    exact setNotification_eq _ hk

/-- **`reads_respects` of a pending Signal** (module docstring: the no-wake branches only). -/
theorem sendSignal_rr (aag : PASX L) (l : L) (n : ObjRef) (b : Badge) :
    ReadsRespectsX aag l (SigPending n) (sendSignal n b : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨xs, hks, hes⟩ := sendSignal_pending_eq b hs
  obtain ⟨xt, hkt, het⟩ := sendSignal_pending_eq b ht
  rw [hes] at hx
  rw [het] at hy
  have hx' := Set.mem_singleton_iff.mp hx
  have hy' := Set.mem_singleton_iff.mp hy
  subst hx' hy'
  have eq : aag.canRead n ∨ aag.canAffect l n → KernelObject.notification (sigPend b xs) = .notification (sigPend b xt) := by
    intro hobs
    have e := xcl_kheap hI hA hobs
    rw [hks, hkt] at e
    obtain rfl : xs = xt := KernelObject.notification.inj (Option.some.inj e)
    rfl
  exact ⟨rfl, xcb_reads_write hI trivial trivial (fun h => eq (Or.inl h)),
    xcb_affects_write hA trivial trivial (fun h => eq (Or.inr h))⟩

/-- The endpoint has no receiver queued: a non-blocking send finds nothing to do. -/
def EpNoRecv (ep : ObjRef) (σ : State DetExt) : Prop :=
  ∃ e, σ.kheap ep = some (.endpoint e) ∧ (e = .idleEP ∨ ∃ q, e = .sendEP q)

theorem sendIpc_nbDrop_eq {σ : State DetExt} {ep : ObjRef} (call : Bool) (badge : Badge) (cg cgr cd : Bool) (thread : ObjRef)
    (h : EpNoRecv ep σ) : sendIpc false call badge cg cgr cd thread ep σ = ({((), σ)}, False) := by
  obtain ⟨e, hk, hc⟩ := h
  unfold sendIpc
  show (getEndpoint ep >>= _) σ = _
  rw [nd_bind_one (Fl4Proofs.P3.Endp.getEndpoint_eq hk)]
  rcases hc with rfl | ⟨q, rfl⟩ <;> rfl

/-- **`reads_respects` of the NBSend drop.** -/
theorem sendIpc_nbDrop_rr (aag : PASX L) (l : L) (ep : ObjRef) (call : Bool) (badge : Badge) (cg cgr cd : Bool) (thread : ObjRef) :
    ReadsRespectsX aag l (EpNoRecv ep) (sendIpc false call badge cg cgr cd thread ep : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  rw [sendIpc_nbDrop_eq call badge cg cgr cd thread hs] at hx
  rw [sendIpc_nbDrop_eq call badge cg cgr cd thread ht] at hy
  have hx' := Set.mem_singleton_iff.mp hx
  have hy' := Set.mem_singleton_iff.mp hy
  subst hx' hy'
  exact ⟨rfl, hI, hA⟩

end

end Fl4Proofs.P4

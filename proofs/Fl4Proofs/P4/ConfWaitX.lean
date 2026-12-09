/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0b, Poll** (l4v `receive_signal_reads_respects`).

**Scope.** `receiveSignal_poll_rr` covers only `receiveSignal` with `isBlocking = false` on a notification that is not active: the
thread's badge register is set to `0`, nothing else changes. The active receive and the blocking receive are not covered.
No `PasRefined`, no hook. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSignalX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Poll precondition: `thread` is a TCB, `n` a notification that is not active. -/
def PollPre (thread n : ObjRef) (σ : State DetExt) : Prop :=
  (∃ x, σ.kheap thread = some (.tcb x)) ∧ ∃ nt, σ.kheap n = some (.notification nt) ∧ ∀ b, nt.ntfnObj ≠ .activeNtfn b

/-- The one outcome of a Poll. -/
theorem receiveSignal_poll_eq {σ : State DetExt} {thread n : ObjRef} (b : Badge) (r : CapRights) (h : PollPre thread n σ) :
    ∃ x, σ.kheap thread = some (.tcb x) ∧
      receiveSignal thread (.notificationCap n b r) false σ = ({((), updK σ thread (.tcb (setReg x badge_register 0)))}, False) := by
  obtain ⟨⟨x, hx⟩, nt, hn, hna⟩ := h
  refine ⟨x, hx, ?_⟩
  unfold receiveSignal
  show ((pure n : NonDet (State DetExt) ObjRef) >>= _) σ = _
  rw [nd_pure_bind']
  show (getNotification n >>= _) σ = _
  rw [nd_bind_one (getNotification_eq hn)]
  obtain ⟨o, bt, sc⟩ := nt
  cases o with
  | activeNtfn b' => exact absurd rfl (hna b')
  | idleNtfn =>
    show (receiveSignalBlocked thread n false) σ = _
    unfold receiveSignalBlocked doNbrecvFailedTransfer
    simp only [Bool.false_eq_true, ↓reduceIte]
    show (asUser thread (setRegister badge_register 0) >>= _) σ = _
    rw [nd_bind_one (asUser_setRegister_eq _ _ hx)]
    rfl
  | waitingNtfn q =>
    show (receiveSignalBlocked thread n false) σ = _
    unfold receiveSignalBlocked doNbrecvFailedTransfer
    simp only [Bool.false_eq_true, ↓reduceIte]
    show (asUser thread (setRegister badge_register 0) >>= _) σ = _
    rw [nd_bind_one (asUser_setRegister_eq _ _ hx)]
    rfl

/-- **`reads_respects` of a Poll** on a non-active notification. -/
theorem receiveSignal_poll_rr (aag : PASX L) (l : L) (thread n : ObjRef) (b : Badge) (r : CapRights) :
    ReadsRespectsX aag l (PollPre thread n) (receiveSignal thread (.notificationCap n b r) false : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨xs, hks, hes⟩ := receiveSignal_poll_eq b r hs
  obtain ⟨xt, hkt, het⟩ := receiveSignal_poll_eq b r ht
  rw [hes] at hx
  rw [het] at hy
  have hx' := Set.mem_singleton_iff.mp hx
  have hy' := Set.mem_singleton_iff.mp hy
  subst hx' hy'
  have eq : aag.canRead thread ∨ aag.canAffect l thread →
      KernelObject.tcb (setReg xs badge_register 0) = .tcb (setReg xt badge_register 0) := by
    intro hobs
    have e := xcl_kheap hI hA hobs
    rw [hks, hkt] at e
    obtain rfl : xs = xt := KernelObject.tcb.inj (Option.some.inj e)
    rfl
  exact ⟨rfl, xcb_reads_write hI trivial trivial (fun h => eq (Or.inl h)),
    xcb_affects_write hA trivial trivial (fun h => eq (Or.inr h))⟩

end

end Fl4Proofs.P4

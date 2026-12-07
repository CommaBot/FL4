/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, `sendIpc` / `receiveIpc` with no partner**: the whole spec functions on the states
where they find no partner (the non-blocking receive without a Reply cap included). `sendIpc` blocking, on an endpoint with no receiver queued; `receiveIpc` on an endpoint with no sender queued,
by a thread with no bound notification, with no Reply cap or with one whose Reply object is free. The paths with a partner
(message transfer), a bound notification, or a Reply object already in use are **not** covered here. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfIpcWait

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] [ExtView Z]

/-- `ReadsRespects` moves to a computation with the same outcomes on a stronger precondition. -/
theorem ReadsRespects.of_agree {α : Type} {aag : PASA L} {l : L} {P Q : State Z → Prop} {f g : NonDet (State Z) α}
    (h : ReadsRespects aag l P f) (hP : ∀ s, Q s → P s) (e : ∀ s, Q s → g s = f s) : ReadsRespects aag l Q g := by
  intro s t hI hA hs ht x hx y hy
  rw [e s hs] at hx
  rw [e t ht] at hy
  exact h s t hI hA (hP s hs) (hP t ht) x hx y hy

/-- The endpoint at `e` has no receiver queued. -/
def NoReceiver (e : ObjRef) (σ : State Z) : Prop :=
  ∀ q, σ.kheap e = some (.endpoint q) → q = .idleEP ∨ ∃ ts, q = .sendEP ts

/-- The endpoint at `e` has no sender queued. -/
def NoSender (e : ObjRef) (σ : State Z) : Prop :=
  ∀ q, σ.kheap e = some (.endpoint q) → q = .idleEP ∨ ∃ ts, q = .recvEP ts

/-- **A blocking `sendIpc` with no receiver respects reads.** -/
theorem sendIpc_noReceiver_reads_respects (aag : PASA L) (l : L) (call : Bool) (badge : Badge) (cg cgr cd : Bool)
    (p e : ObjRef) : ReadsRespects aag l (fun σ : State Z => EpWaitPre aag p e σ ∧ NoReceiver e σ)
      (sendIpc true call badge cg cgr cd p e) := by
  refine (sendIpcBlocked_reads_respects aag l p e badge cg cgr call).of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨q, hq, -⟩ := h.1.ep
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  rcases h.2 q hq with rfl | ⟨ts, rfl⟩ <;> rfl

/-- The thread `p` has no bound notification. -/
def Unbound (p : ObjRef) (σ : State Z) : Prop := ∀ x, σ.kheap p = some (.tcb x) → x.tcbBoundNotification = none

/-- **`receiveIpc` without a Reply cap, with no sender, blocking, respects reads.** -/
theorem receiveIpc_noSender_reads_respects (aag : PASA L) (l : L) (p e : ObjRef) (badge : Badge) (R : CapRights) :
    ReadsRespects aag l (fun σ : State Z => EpWaitPre aag p e σ ∧ NoSender e σ ∧ Unbound p σ)
      (receiveIpc p (.endpointCap e badge R) true .nullCap) := by
  refine (receiveIpcBlocked_reads_respects aag l p e).of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨q, hq, -⟩ := h.1.ep
  obtain ⟨x, hx⟩ := h.1.thread
  have hb := h.2.2 x hx
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq),
    nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(none, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  rcases h.2.1 q hq with rfl | ⟨ts, rfl⟩ <;> exact nd_pure_bind' () _ σ

/-- The Reply object at `r` is not in use. -/
def ReplyFree (r : ObjRef) (σ : State Z) : Prop := ∀ y, σ.kheap r = some (.reply y) → y.replyTcb = none

/-- **`receiveIpc` with a free Reply object, with no sender, blocking, respects reads.** -/
theorem receiveIpc_noSender_reply_reads_respects (aag : PASA L) (l : L) (p e r : ObjRef) (badge : Badge) (R : CapRights)
    {rc : Cap} (hrc : ∃ m, rc = .replyCap r m) :
    ReadsRespects aag l (fun σ : State Z => EpWaitReplyPre aag p e r σ ∧ NoSender e σ ∧ Unbound p σ ∧ ReplyFree r σ)
      (receiveIpc p (.endpointCap e badge R) true rc) := by
  obtain ⟨m, rfl⟩ := hrc
  refine (receiveIpcBlocked_reply_reads_respects aag l p e r).of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨q, hq, -⟩ := h.1.ep
  obtain ⟨x, hx⟩ := h.1.thread
  obtain ⟨y, hy⟩ := h.1.reply
  have hb := h.2.2.1 x hx
  have hf := h.2.2.2 y hy
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (show getReplyTcb (Z := Z) r σ = ({(none, σ)}, False) by rw [← hf]; exact getReplyTcb_eq hy)]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  refine (nd_pure_bind' () _ σ).trans ?_
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq),
    nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(none, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  rcases h.2.1 q hq with rfl | ⟨ts, rfl⟩ <;> exact nd_pure_bind' () _ σ

/-- **A non-blocking `receiveIpc` without a Reply cap, with no sender, respects reads.** -/
theorem receiveIpc_noSender_nb_reads_respects (aag : PASA L) (l : L) (p e : ObjRef) (badge : Badge) (R : CapRights) :
    ReadsRespects aag l (fun σ : State Z => (∃ x, σ.kheap p = some (.tcb x)) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧
        NoSender e σ ∧ Unbound p σ) (receiveIpc p (.endpointCap e badge R) false .nullCap) := by
  refine (receiveIpcBlocked_nb_reads_respects aag l p e none).of_agree (fun _ h => h.1) fun σ h => ?_
  obtain ⟨⟨x, hx⟩, ⟨q, hq⟩, hs, hu⟩ := h
  have hb := hu x hx
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq),
    nd_bind_one (show getTcbObjRef (Z := Z) Tcb.tcbBoundNotification p σ = ({(none, σ)}, False) by
      rw [← hb]; exact threadGet_eq _ hx)]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  rcases hs q hq with rfl | ⟨ts, rfl⟩ <;> exact nd_pure_bind' () _ σ

end

end Fl4ProofsA64.P4

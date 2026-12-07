/-
P4 (DESIGN.md §9), confidentiality **C3c, receiving a Call that leaves the sender inactive** (l4v `receive_ipc`, the arm
`set_thread_state sender Inactive` of `if (can_grant ∨ can_grant_reply) ∧ reply ≠ None`): the sender of a Call is not pushed onto
the Reply stack but made inactive. Two receivers of the waiting Call (`P4/ConfRecvPartner`):

* `receiveIpc_call_null_reads_respects`: the receiver passes no Reply cap (`reply = none`), whatever the sender's grant rights;
* `receiveIpc_call_nogrant_reads_respects`: the receiver passes a free Reply object `r`, and the sender has neither Grant nor
  GrantReply.

This removes the `senderIsCall = false` premise of the no-Reply-cap receive and the grant premise of the Reply-cap receive in
`ConfRecvTop`. No donation (the sender has no scheduling context), register transfer only. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfRecvPartner

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- `set_thread_state d Inactive`. -/
def inactRx (σ : State Unit) (d : ObjRef) : State Unit := blockStep σ d (tcbAt σ d) .inactive

theorem inactRx_equiv {aag : PASA L} {l : L} {s t : State Unit} {d : ObjRef} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hs : ∃ x, s.kheap d = some (.tcb x)) (ht : ∃ x, t.kheap d = some (.tcb x)) :
    ReadsEquiv aag (inactRx s d) (inactRx t d) ∧ AffectsEquiv aag l (inactRx s d) (inactRx t d) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  have e1 : tcbAt s d = x := by simp only [tcbAt, hx]
  have e2 : tcbAt t d = y := by simp only [tcbAt, hy]
  unfold inactRx
  rw [e1, e2]
  exact blockStep_equiv hI hA .inactive hx hy

/-- The common prefix of the two arms up to the choice between `replyPush` and `Inactive`. -/
theorem recv_inact_tail {σ1 : State Unit} {d : ObjRef} {x2 : Tcb} (hx2 : σ1.kheap d = some (.tcb x2)) :
    setThreadState (Z := Unit) d .inactive σ1 = ({((), inactRx σ1 d)}, False) := by
  have et : tcbAt σ1 d = x2 := by simp only [tcbAt, hx2]
  unfold inactRx; rw [et]; exact setThreadState_unsched_eq hx2 (Or.inl rfl)

theorem receiveIpc_call_null_out {p e d : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : SendHead p e d pl σ)
    (hc : pl.senderIsCall = true) (badge : Badge) (R : CapRights) (block : Bool) :
    receiveIpc (Z := Unit) p (.endpointCap e badge R) block .nullCap σ =
      ({((), inactRx (rxStep σ p e d pl.senderBadge) d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  have f := recv_facts h
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hsc, hf⟩ := f.sender
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have hb := h.unbound xr hkr
  have bn : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification p σ = ({(none, σ)}, False) := by
    rw [← hb]; exact threadGet_eq _ hkr
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := Unit) Tcb.tcbFault d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq), nd_bind_one bn]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  refine (nd_pure_bind' () _ σ).trans ?_
  rw [nd_bind_one (show NonDet.assert (σ := State Unit) (d :: q ≠ []) σ = ({((), σ)}, False) by simp [NonDet.assert])]
  simp only [nd_pure_bind']
  rw [nd_bind_one (show tcbEpDequeue (Z := Unit) (the (d :: q).head?) e σ = ({((), deqStep σ e d)}, False) from f.deq),
    nd_bind_one (show getThreadState (Z := Unit) (the (d :: q).head?) (deqStep σ e d) =
      ({(.blockedOnSend e pl, deqStep σ e d)}, False) by rw [← hst]; exact getThreadState_eq hx1)]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one (show doIpcTransfer (Z := Unit) (the (d :: q).head?) (some e) pl.senderBadge pl.senderCanGrant p
      (deqStep σ e d) = ({((), rxStep σ p e d pl.senderBadge)}, False) from f.move),
    nd_bind_one (show getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (the (d :: q).head?) (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) from sc1)]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one (show threadGet (Z := Unit) Tcb.tcbFault (the (d :: q).head?) (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) from ft)]
  rw [if_pos (Or.inl hc), if_neg (fun c => c.2 rfl)]
  exact recv_inact_tail hx2

/-- **Receiving a Call (no Reply cap passed; the sender goes inactive) respects reads.** -/
theorem receiveIpc_call_null_reads_respects (aag : PASA L) (l : L) (p e d : ObjRef) (pl : SenderPayload)
    (hd : aag.canRead d) (hc : pl.senderIsCall = true) (badge : Badge) (R : CapRights) (block : Bool) :
    ReadsRespects aag l (SendHead p e d pl) (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => inactRx (rxStep σ p e d pl.senderBadge) d)
    (fun σ h => congrArg Prod.fst (receiveIpc_call_null_out h hc badge R block)) (fun s t hI hA hs ht => ?_)
  have w := recv_equiv hd hI hA hs ht
  obtain ⟨x, hx, -⟩ := (recv_facts hs).sender
  obtain ⟨y, hy, -⟩ := (recv_facts ht).sender
  exact inactRx_equiv w.1 w.2 ⟨x, hx⟩ ⟨y, hy⟩

theorem receiveIpc_call_nogrant_out {p e d r : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : CallWait p e d r pl σ)
    (hc : pl.senderIsCall = true) (hg : pl.senderCanGrant = false ∧ pl.senderCanGrantReply = false) (badge : Badge)
    (R m : CapRights) (block : Bool) :
    receiveIpc (Z := Unit) p (.endpointCap e badge R) block (.replyCap r m) σ =
      ({((), inactRx (rxStep σ p e d pl.senderBadge) d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  have f := recv_facts h.toSendHead
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hsc, hf⟩ := f.sender
  obtain ⟨y, hy, hfree⟩ := h.reply
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have hb := h.unbound xr hkr
  have rt : getReplyTcb (Z := Unit) r σ = ({(none, σ)}, False) := by rw [← hfree]; exact getReplyTcb_eq hy
  have bn : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification p σ = ({(none, σ)}, False) := by
    rw [← hb]; exact threadGet_eq _ hkr
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := Unit) Tcb.tcbFault d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one rt]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  refine (nd_pure_bind' () _ σ).trans ?_
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq), nd_bind_one bn]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, if_false, NonDet.when]
  refine (nd_pure_bind' () _ σ).trans ?_
  rw [nd_bind_one (show NonDet.assert (σ := State Unit) (d :: q ≠ []) σ = ({((), σ)}, False) by simp [NonDet.assert])]
  simp only [nd_pure_bind']
  rw [nd_bind_one (show tcbEpDequeue (Z := Unit) (the (d :: q).head?) e σ = ({((), deqStep σ e d)}, False) from f.deq),
    nd_bind_one (show getThreadState (Z := Unit) (the (d :: q).head?) (deqStep σ e d) =
      ({(.blockedOnSend e pl, deqStep σ e d)}, False) by rw [← hst]; exact getThreadState_eq hx1)]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one (show doIpcTransfer (Z := Unit) (the (d :: q).head?) (some e) pl.senderBadge pl.senderCanGrant p
      (deqStep σ e d) = ({((), rxStep σ p e d pl.senderBadge)}, False) from f.move),
    nd_bind_one (show getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (the (d :: q).head?) (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) from sc1)]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one (show threadGet (Z := Unit) Tcb.tcbFault (the (d :: q).head?) (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) from ft)]
  rw [if_pos (Or.inl hc), if_neg (fun c => by rcases c with ⟨c | c, -⟩ <;> simp_all)]
  exact recv_inact_tail hx2

/-- **Receiving a Call without Grant / GrantReply with a free Reply object respects reads.** -/
theorem receiveIpc_call_nogrant_reads_respects (aag : PASA L) (l : L) (p e d r : ObjRef) (pl : SenderPayload)
    (hd : aag.canRead d) (hc : pl.senderIsCall = true) (hg : pl.senderCanGrant = false ∧ pl.senderCanGrantReply = false)
    (badge : Badge) (R m : CapRights) (block : Bool) :
    ReadsRespects aag l (CallWait p e d r pl)
      (receiveIpc p (.endpointCap e badge R) block (.replyCap r m) : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => inactRx (rxStep σ p e d pl.senderBadge) d)
    (fun σ h => congrArg Prod.fst (receiveIpc_call_nogrant_out h hc hg badge R m block)) (fun s t hI hA hs ht => ?_)
  have w := recv_equiv hd hI hA hs.toSendHead ht.toSendHead
  obtain ⟨x, hx, -⟩ := (recv_facts hs.toSendHead).sender
  obtain ⟨y, hy, -⟩ := (recv_facts ht.toSendHead).sender
  exact inactRx_equiv w.1 w.2 ⟨x, hx⟩ ⟨y, hy⟩

end

end Fl4ProofsA64.P4

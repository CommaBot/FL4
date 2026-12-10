/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: receiving a Call that leaves the sender inactive** (port of the A64
`ConfRecvNoGrant`): no Reply cap passed (`xrg_receiveIpc_null_rr`), or a free Reply object and a sender with neither Grant nor
GrantReply (`xrg_receiveIpc_nogrant_rr`). No donation, registers-only transfer. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcRecvPartnerX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `set_thread_state d Inactive`. -/
def xrgInact (σ : State DetExt) (d : ObjRef) : State DetExt := xbl_blockStep σ d (xix_tcbD σ d) .inactive

theorem xrg_inact_equiv {aag : PASX L} {l : L} {s t : State DetExt} {d : ObjRef} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hs : ∃ x, s.kheap d = some (.tcb x)) (ht : ∃ x, t.kheap d = some (.tcb x)) :
    ReadsEquivX aag (xrgInact s d) (xrgInact t d) ∧ AffectsEquivX aag l (xrgInact s d) (xrgInact t d) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  have e1 : xix_tcbD s d = x := xix_tcbD_eq hx
  have e2 : xix_tcbD t d = y := xix_tcbD_eq hy
  unfold xrgInact
  rw [e1, e2]
  exact xbl_blockStep_equiv hI hA .inactive hx hy

/-- The common prefix of the two arms up to the choice between `replyPush` and `Inactive`. -/
theorem xrg_tail {σ1 : State DetExt} {d : ObjRef} {x2 : Tcb} (hx2 : σ1.kheap d = some (.tcb x2)) :
    setThreadState (Z := DetExt) d .inactive σ1 = ({((), xrgInact σ1 d)}, False) := by
  have et : xix_tcbD σ1 d = x2 := xix_tcbD_eq hx2
  unfold xrgInact; rw [et]; exact xbl_setThreadState_block_eq hx2 rfl

theorem xrg_null_out {p e d : ObjRef} {pl : SenderPayload} {σ : State DetExt} (h : XrpHead p e d pl σ)
    (hc : pl.senderIsCall = true) (badge : Badge) (R : CapRights) (block : Bool) :
    receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap σ =
      ({((), xrgInact (xrpRx σ p e d pl.senderBadge) d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  have f := xrp_facts h
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hsc, hf⟩ := f.sender
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := DetExt) Tcb.tcbFault d (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  rw [xrc_eq_after_null h.unbound hkr hq]
  simp only [xrcAfter]
  rw [nd_bind_one (show NonDet.assert (σ := State DetExt) (d :: q ≠ []) σ = ({((), σ)}, False) by simp [NonDet.assert])]
  simp only [nd_pure_bind']
  rw [nd_bind_one (show tcbEpDequeue (Z := DetExt) (the (d :: q).head?) e σ = ({((), xspDeq σ e d)}, False) from f.deq),
    nd_bind_one (show getThreadState (Z := DetExt) (the (d :: q).head?) (xspDeq σ e d) =
      ({(.blockedOnSend e pl, xspDeq σ e d)}, False) by rw [← hst]; exact getThreadState_eq hx1)]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one (show doIpcTransfer (Z := DetExt) (the (d :: q).head?) (some e) pl.senderBadge pl.senderCanGrant p
      (xspDeq σ e d) = ({((), xrpRx σ p e d pl.senderBadge)}, False) from f.move),
    nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext (the (d :: q).head?) (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) from sc1)]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one (show threadGet (Z := DetExt) Tcb.tcbFault (the (d :: q).head?) (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) from ft)]
  rw [if_pos (Or.inl hc), if_neg (by simp)]
  exact xrg_tail hx2

/-- **Receiving a Call (no Reply cap passed; the sender goes inactive) respects reads.** -/
theorem xrg_receiveIpc_null_rr (aag : PASX L) (l : L) (p e d : ObjRef) (pl : SenderPayload)
    (hd : aag.canRead d) (hc : pl.senderIsCall = true) (badge : Badge) (R : CapRights) (block : Bool) :
    ReadsRespectsX aag l (XrpHead p e d pl) (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xrgInact (xrpRx σ p e d pl.senderBadge) d)
    (fun σ h => congrArg Prod.fst (xrg_null_out h hc badge R block)) (fun s t hI hA hs ht => ?_)
  have w := xrp_equiv hd hI hA hs ht
  obtain ⟨x, hx, -⟩ := (xrp_facts hs).sender
  obtain ⟨y, hy, -⟩ := (xrp_facts ht).sender
  exact xrg_inact_equiv w.1 w.2 ⟨x, hx⟩ ⟨y, hy⟩

theorem xrg_nogrant_out {p e d r : ObjRef} {pl : SenderPayload} {σ : State DetExt} (h : XrpCallWait p e d r pl σ)
    (hc : pl.senderIsCall = true) (hg : pl.senderCanGrant = false ∧ pl.senderCanGrantReply = false) (badge : Badge)
    (R m : CapRights) (block : Bool) :
    receiveIpc (Z := DetExt) p (.endpointCap e badge R) block (.replyCap r m) σ =
      ({((), xrgInact (xrpRx σ p e d pl.senderBadge) d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  have f := xrp_facts h.toXrpHeadG
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hsc, hf⟩ := f.sender
  obtain ⟨y, hy, hfree⟩ := h.reply
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have rt : getReplyTcb (Z := DetExt) r σ = ({(none, σ)}, False) := by rw [← hfree]; exact getReplyTcb_eq hy
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := DetExt) Tcb.tcbFault d (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  rw [xrc_eq_after_reply h.unbound hkr hq rt]
  simp only [xrcAfter]
  rw [nd_bind_one (show NonDet.assert (σ := State DetExt) (d :: q ≠ []) σ = ({((), σ)}, False) by simp [NonDet.assert])]
  simp only [nd_pure_bind']
  rw [nd_bind_one (show tcbEpDequeue (Z := DetExt) (the (d :: q).head?) e σ = ({((), xspDeq σ e d)}, False) from f.deq),
    nd_bind_one (show getThreadState (Z := DetExt) (the (d :: q).head?) (xspDeq σ e d) =
      ({(.blockedOnSend e pl, xspDeq σ e d)}, False) by rw [← hst]; exact getThreadState_eq hx1)]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one (show doIpcTransfer (Z := DetExt) (the (d :: q).head?) (some e) pl.senderBadge pl.senderCanGrant p
      (xspDeq σ e d) = ({((), xrpRx σ p e d pl.senderBadge)}, False) from f.move),
    nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext (the (d :: q).head?) (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) from sc1)]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one (show threadGet (Z := DetExt) Tcb.tcbFault (the (d :: q).head?) (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) from ft)]
  rw [if_pos (Or.inl hc), if_neg (fun c => by rcases c with ⟨c | c, -⟩ <;> simp_all)]
  exact xrg_tail hx2

/-- **Receiving a Call without Grant / GrantReply with a free Reply object respects reads.** -/
theorem xrg_receiveIpc_nogrant_rr (aag : PASX L) (l : L) (p e d r : ObjRef) (pl : SenderPayload)
    (hd : aag.canRead d) (hc : pl.senderIsCall = true) (hg : pl.senderCanGrant = false ∧ pl.senderCanGrantReply = false)
    (badge : Badge) (R m : CapRights) (block : Bool) :
    ReadsRespectsX aag l (XrpCallWait p e d r pl)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block (.replyCap r m) : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xrgInact (xrpRx σ p e d pl.senderBadge) d)
    (fun σ h => congrArg Prod.fst (xrg_nogrant_out h hc hg badge R m block)) (fun s t hI hA hs ht => ?_)
  have w := xrp_equiv hd hI hA hs.toXrpHeadG ht.toXrpHeadG
  obtain ⟨x, hx, -⟩ := (xrp_facts hs.toXrpHeadG).sender
  obtain ⟨y, hy, -⟩ := (xrp_facts ht.toXrpHeadG).sender
  exact xrg_inact_equiv w.1 w.2 ⟨x, hx⟩ ⟨y, hy⟩

end

end Fl4Proofs.P4

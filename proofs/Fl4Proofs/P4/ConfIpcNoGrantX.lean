/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: a Call without Grant or GrantReply to a waiting receiver** (port of the
A64 `ConfNoGrant`): the sender goes inactive, then the receiver runs; the receiver has no Reply object
(`xng_sendIpc_plain_rr`) or one that links it (`xng_sendIpc_linked_rr`). No donation, registers-only transfer. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendPartnerX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The sender goes inactive, then the receiver runs. -/
def xngInact (σ : State DetExt) (p d : ObjRef) : State DetExt := xspRun (xbl_blockStep σ p (xix_tcbD σ p) .inactive) d

theorem xng_inact_equiv {aag : PASX L} {l : L} {s t : State DetExt} {p d : ObjRef} (pd : p ≠ d) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hps : ∃ x, s.kheap p = some (.tcb x)) (hpt : ∃ x, t.kheap p = some (.tcb x))
    (hds : ∃ x, s.kheap d = some (.tcb x)) (hdt : ∃ x, t.kheap d = some (.tcb x)) :
    ReadsEquivX aag (xngInact s p d) (xngInact t p d) ∧ AffectsEquivX aag l (xngInact s p d) (xngInact t p d) := by
  obtain ⟨x, hx⟩ := hps
  obtain ⟨y, hy⟩ := hpt
  obtain ⟨u, hu⟩ := hds
  obtain ⟨v, hv⟩ := hdt
  have e1 : xix_tcbD s p = x := xix_tcbD_eq hx
  have e2 : xix_tcbD t p = y := xix_tcbD_eq hy
  have w := xbl_blockStep_equiv hI hA .inactive hx hy
  unfold xngInact
  rw [e1, e2]
  refine xsp_run_equiv w.1 w.2 ⟨u, ?_⟩ ⟨v, ?_⟩
  · rw [xbl_blockStep_kheap, Function.update_of_ne pd.symm, hu]
  · rw [xbl_blockStep_kheap, Function.update_of_ne pd.symm, hv]

/-- The tail of the no-grant arm, from a state `σ1` where the sender `p` (no fault) and receiver `d` (no scheduling context) are TCBs. -/
theorem xng_tail {σ1 : State DetExt} {p d : ObjRef} (pd : p ≠ d) {yp xd : Tcb} (hyp : σ1.kheap p = some (.tcb yp))
    (hxd : σ1.kheap d = some (.tcb xd)) (hsc : xd.tcbSchedContext = none) :
    ((setThreadState (Z := DetExt) p .inactive >>= fun _ => setThreadState (Z := DetExt) d .running >>= fun _ =>
      getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d >>= fun destSc => ifSporadicCurScTestRefillUnblockCheck destSc >>= fun _ =>
      possibleSwitchTo d : SMonad DetExt Unit) σ1) = ({((), xngInact σ1 p d)}, False) := by
  have e1 : xix_tcbD σ1 p = yp := xix_tcbD_eq hyp
  have inact := xbl_setThreadState_block_eq (ts := .inactive) hyp rfl
  have hd2 : (xbl_blockStep σ1 p yp .inactive).kheap d = some (.tcb xd) := by
    rw [xbl_blockStep_kheap, Function.update_of_ne pd.symm, hxd]
  have et : xix_tcbD (xbl_blockStep σ1 p yp .inactive) d = xd := xix_tcbD_eq hd2
  have run : setThreadState (Z := DetExt) d .running (xbl_blockStep σ1 p yp .inactive) =
      ({((), xngInact σ1 p d)}, False) := by
    unfold xngInact xspRun; rw [e1, et]; exact xsp_sts_unsched_eq hd2 hsc
  have kd : (xngInact σ1 p d).kheap d = some (.tcb { xd with tcbState := .running }) := by
    unfold xngInact xspRun; rw [e1, et, xbl_blockStep_kheap, Function.update_self]
  have sc2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xngInact σ1 p d) = ({(none, xngInact σ1 p d)}, False) := by
    rw [← hsc]; exact threadGet_eq (x := { xd with tcbState := .running }) _ kd
  have sw : possibleSwitchTo (Z := DetExt) d (xngInact σ1 p d) = ({((), xngInact σ1 p d)}, False) := by
    unfold possibleSwitchTo
    rw [nd_bind_one sc2, nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun c => c.1 rfl)]
    rfl
  rw [nd_bind_one inact, nd_bind_one run, nd_bind_one sc2]
  refine (nd_pure_bind' () _ _).trans ?_
  exact sw

/-! ### Receiver without a Reply object -/

theorem xng_xfer_facts {p e d : ObjRef} {cg : Bool} {r : Option ObjRef} {σ : State DetExt} (h : XspRecvHead p e d cg r σ)
    (badge : Badge) :
    p ≠ d ∧ (∃ y, (xspXfer σ p e d badge).kheap p = some (.tcb y) ∧ y.tcbFault = none) ∧
      ∃ x, (xspXfer σ p e d badge).kheap d = some (.tcb x) ∧ x.tcbSchedContext = none := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨pd, ys, -, hys, -, hfs, -⟩ := h.xfer
  have ha := (xsp_prefix_facts h badge).2.2.2
  obtain ⟨x2, hx2, -, hsc⟩ := ha.dest
  have pe : p ≠ e := fun c => by rw [c, hq] at hys; simp at hys
  exact ⟨pd, ⟨ys, (ha.rest p pd pe).trans hys, hfs⟩, x2, hx2, hsc⟩

theorem xng_plain_out {cd : Bool} {p e d : ObjRef} {σ : State DetExt} (h : XspRecvHead p e d false none σ) (block : Bool)
    (badge : Badge) :
    sendIpc (Z := DetExt) block true badge false false cd p e σ =
      ({((), xngInact (xspXfer σ p e d badge) p d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, ⟨-, -, x1, -, hx1, -⟩, hx, ha⟩ := xsp_prefix_facts h badge
  obtain ⟨pl, hst⟩ := (h.dest x1 (by
    have de : d ≠ e := fun c => by
      obtain ⟨-, -, x, -, hk, -⟩ := h.xfer
      rw [c, hq] at hk; simp at hk
    have k := hx1; unfold xspDeq at k; rwa [updK_kheap, Function.update_of_ne de] at k)).1
  obtain ⟨pd, ⟨y, hy, hfy⟩, x2, hx2, hsc⟩ := xng_xfer_facts h badge
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspXfer σ p e d badge) =
      ({(none, xspXfer σ p e d badge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := DetExt) Tcb.tcbFault p (xspXfer σ p e d badge) = ({(none, xspXfer σ p e d badge)}, False) := by
    rw [← hfy]; exact threadGet_eq _ hy
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one ft]
  rw [if_pos (Or.inl trivial), if_neg (fun c => c.2 rfl)]
  exact xng_tail pd hy hx2 hsc

/-- **A Call without Grant / GrantReply to a waiting receiver with no Reply object respects reads.** -/
theorem xng_sendIpc_plain_rr {cd : Bool} (aag : PASX L) (l : L) (p e d : ObjRef) (hp : aag.canRead p) (block : Bool)
    (badge : Badge) :
    ReadsRespectsX aag l (XspRecvHead p e d false none) (sendIpc (Z := DetExt) block true badge false false cd p e : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xngInact (xspXfer σ p e d badge) p d)
    (fun σ h => congrArg Prod.fst (xng_plain_out h block badge)) (fun s t hI hA hs ht => ?_)
  have w := xsp_prefix_equiv hp hI hA hs ht badge
  obtain ⟨pd, ⟨y, hy, -⟩, x, hx, -⟩ := xng_xfer_facts hs badge
  obtain ⟨-, ⟨y', hy', -⟩, x', hx', -⟩ := xng_xfer_facts ht badge
  exact xng_inact_equiv pd w.1 w.2 ⟨y, hy⟩ ⟨y', hy'⟩ ⟨x, hx⟩ ⟨x', hx'⟩

/-! ### Receiver linked to its Reply object -/

theorem xng_unlink_facts {p e d r : ObjRef} {cg : Bool} {σ : State DetExt} (h : XspCallHead p e d r cg σ) (badge : Badge) :
    (∃ y, (xspUnlink (xspXfer σ p e d badge) d r).kheap p = some (.tcb y) ∧ y.tcbFault = none) ∧
      ∃ x, (xspUnlink (xspXfer σ p e d badge) d r).kheap d = some (.tcb x) ∧ x.tcbSchedContext = none := by
  obtain ⟨pd, ⟨ys, hys, hfs⟩, x2, hx2, hsc⟩ := xng_xfer_facts h.toXspRecvHead badge
  have rp : r ≠ p := fun c => by
    obtain ⟨y, hy, -⟩ := h.reply
    obtain ⟨-, ys', -, hys', -⟩ := h.xfer
    rw [c, hys'] at hy; simp at hy
  refine ⟨⟨ys, ?_, hfs⟩, { xix_tcbD (xspXfer σ p e d badge) d with tcbState := .inactive }, ?_, ?_⟩
  · unfold xspUnlink
    rw [xbl_blockStep_kheap, Function.update_of_ne pd, updK_kheap, Function.update_of_ne rp.symm]
    exact hys
  · unfold xspUnlink; rw [xbl_blockStep_kheap, Function.update_self]
  · rw [xix_tcbD_eq hx2]; exact hsc

theorem xng_linked_out {cd : Bool} {p e d r : ObjRef} {σ : State DetExt} (h : XspCallHead p e d r false σ) (block : Bool)
    (badge : Badge) :
    sendIpc (Z := DetExt) block true badge false false cd p e σ =
      ({((), xngInact (xspUnlink (xspXfer σ p e d badge) d r) p d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, ⟨-, -, x1, -, hx1, -⟩, hx, ha⟩ := xsp_prefix_facts h.toXspRecvHead badge
  obtain ⟨pl, hst⟩ := (h.dest x1 (by
    have de : d ≠ e := fun c => by
      obtain ⟨-, -, x, -, hk, -⟩ := h.xfer
      rw [c, hq] at hk; simp at hk
    have k := hx1; unfold xspDeq at k; rwa [updK_kheap, Function.update_of_ne de] at k)).1
  obtain ⟨pd, -, x2, hx2, hsc⟩ := xng_xfer_facts h.toXspRecvHead badge
  obtain ⟨hul, -⟩ := xsp_call_facts h badge
  obtain ⟨⟨y, hy, hfy⟩, x4, hx4, hsc4⟩ := xng_unlink_facts h badge
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspUnlink (xspXfer σ p e d badge) d r) =
      ({(none, xspUnlink (xspXfer σ p e d badge) d r)}, False) := by
    rw [← hsc4]; exact threadGet_eq _ hx4
  have ft : threadGet (Z := DetExt) Tcb.tcbFault p (xspUnlink (xspXfer σ p e d badge) d r) =
      ({(none, xspUnlink (xspXfer σ p e d badge) d r)}, False) := by
    rw [← hfy]; exact threadGet_eq _ hy
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_bind_one (show NonDet.maybeM (fun r' => replyUnlinkTcb (Z := DetExt) d r') (some r)
    (xspXfer σ p e d badge) = ({((), xspUnlink (xspXfer σ p e d badge) d r)}, False) from hul) _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one ft]
  rw [if_pos (Or.inl trivial), if_neg (fun c => by rcases c with ⟨c | c, -⟩ <;> exact Bool.noConfusion c)]
  exact xng_tail pd hy hx4 hsc4

/-- **A Call without Grant / GrantReply to a waiting receiver linked to a Reply object respects reads.** -/
theorem xng_sendIpc_linked_rr {cd : Bool} (aag : PASX L) (l : L) (p e d r : ObjRef) (hp : aag.canRead p) (block : Bool)
    (badge : Badge) :
    ReadsRespectsX aag l (XspCallHead p e d r false) (sendIpc (Z := DetExt) block true badge false false cd p e : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xngInact (xspUnlink (xspXfer σ p e d badge) d r) p d)
    (fun σ h => congrArg Prod.fst (xng_linked_out h block badge)) (fun s t hI hA hs ht => ?_)
  have u := xsp_unlink_equiv badge hI hA hp hs ht
  obtain ⟨pd, -, -⟩ := xng_xfer_facts hs.toXspRecvHead badge
  obtain ⟨⟨y, hy, -⟩, x, hx, -⟩ := xng_unlink_facts hs badge
  obtain ⟨⟨y', hy', -⟩, x', hx', -⟩ := xng_unlink_facts ht badge
  exact xng_inact_equiv pd u.1 u.2 ⟨y, hy⟩ ⟨y', hy'⟩ ⟨x, hx⟩ ⟨x', hx'⟩

end

end Fl4Proofs.P4

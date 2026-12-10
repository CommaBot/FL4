/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: `receiveIpc` from a waiting sender** (port of the A64
`ConfRecvPartner`), registers-only transfer: `xrp_receiveIpc_plain_rr` (no Reply cap, the sender is a plain Send) and
`xrp_receiveIpc_call_rr` (free Reply object, the sender is a Call with Grant or GrantReply, no donation: the sender has no
scheduling context). The receiver is quiet (`XrcQuiet`), the sender has no fault and no scheduling context and is readable; `d`
and its payload are parameters (the stitched top splits on them). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendPartnerX2
import Fl4Proofs.P4.ConfIpcRecvCoreX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A sender `d` waiting at `e` with payload `pl` and scheduling context `sco` (`XrpHead`: none); `d` can transfer its registers
to the receiver `p`, which has no bound notification. -/
structure XrpHeadG (p e d : ObjRef) (pl : SenderPayload) (sco : Option ObjRef) (σ : State DetExt) : Prop where
  ep : ∃ q, σ.kheap e = some (.endpoint (.sendEP (d :: q)))
  xfer : xix_RegsPre d p pl.senderCanGrant σ
  sender : ∀ x, σ.kheap d = some (.tcb x) → x.tcbState = .blockedOnSend e pl ∧ x.tcbSchedContext = sco
  unbound : XrcQuiet p σ

/-- `e` has a send queue headed by `d`, waiting with payload `pl` and no scheduling context; `d` can transfer its registers
to the receiver `p`, which has no bound notification. -/
abbrev XrpHead (p e d : ObjRef) (pl : SenderPayload) (σ : State DetExt) : Prop := XrpHeadG p e d pl none σ

def xrpRx (σ : State DetExt) (p e d : ObjRef) (badge : Badge) : State DetExt :=
  updK (xspDeq σ e d) p (.tcb (xferTcb (xix_tcbD (xspDeq σ e d) p) (xix_tcbD (xspDeq σ e d) d) badge))

structure XrpFactsG (p e d : ObjRef) (pl : SenderPayload) (sco : Option ObjRef) (σ : State DetExt) : Prop where
  deq : tcbEpDequeue (Z := DetExt) d e σ = ({((), xspDeq σ e d)}, False)
  pre : xix_RegsPre d p pl.senderCanGrant (xspDeq σ e d)
  state : ∃ x, (xspDeq σ e d).kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnSend e pl
  move : doIpcTransfer (Z := DetExt) d (some e) pl.senderBadge pl.senderCanGrant p (xspDeq σ e d) =
    ({((), xrpRx σ p e d pl.senderBadge)}, False)
  sender : ∃ x, (xrpRx σ p e d pl.senderBadge).kheap d = some (.tcb x) ∧ x.tcbSchedContext = sco ∧ x.tcbFault = none
  receiver : ∃ x, (xrpRx σ p e d pl.senderBadge).kheap p = some (.tcb x)
  recvSc : ∀ xr', σ.kheap p = some (.tcb xr') → ∃ x, (xrpRx σ p e d pl.senderBadge).kheap p = some (.tcb x) ∧
    x.tcbSchedContext = xr'.tcbSchedContext
  rest : ∀ y, y ≠ p → y ≠ e → (xrpRx σ p e d pl.senderBadge).kheap y = σ.kheap y

abbrev XrpFactsN (p e d : ObjRef) (pl : SenderPayload) (σ : State DetExt) : Prop := XrpFactsG p e d pl none σ

theorem xrp_facts_g {p e d : ObjRef} {pl : SenderPayload} {sco : Option ObjRef} {σ : State DetExt} (h : XrpHeadG p e d pl sco σ) :
    XrpFactsG p e d pl sco σ := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hne, xs, xr, hks, hkr, hf, hnb, hc⟩ := h.xfer
  have de : d ≠ e := fun c => by rw [c, hq] at hks; simp at hks
  have pe : p ≠ e := fun c => by rw [c, hq] at hkr; simp at hkr
  have k : ∀ y, y ≠ e → (xspDeq σ e d).kheap y = σ.kheap y := fun y hy => by
    unfold xspDeq; rw [updK_kheap, Function.update_of_ne hy]
  have tx : xix_RegsPre d p pl.senderCanGrant (xspDeq σ e d) :=
    ⟨hne, xs, xr, (k d de).trans hks, (k p pe).trans hkr, hf, hnb, hc⟩
  have xo : (xrpRx σ p e d pl.senderBadge).kheap p = some (.tcb (xferTcb xr xs pl.senderBadge)) := by
    unfold xrpRx
    rw [updK_kheap, Function.update_self, xix_tcbD_eq ((k d de).trans hks), xix_tcbD_eq ((k p pe).trans hkr)]
  have rest : ∀ y, y ≠ p → y ≠ e → (xrpRx σ p e d pl.senderBadge).kheap y = σ.kheap y := fun y yp ye => by
    unfold xrpRx; rw [updK_kheap, Function.update_of_ne yp, k y ye]
  refine ⟨?_, tx, ⟨xs, (k d de).trans hks, (h.sender xs hks).1⟩, ?_,
    ⟨xs, (rest d hne de).trans hks, (h.sender xs hks).2, hf⟩,
    ⟨xferTcb xr xs pl.senderBadge, xo⟩,
    fun xr' hk => ⟨xferTcb xr xs pl.senderBadge, xo, by
      rw [(xsp_xferTcb_keep xr xs pl.senderBadge).2]
      rw [hkr] at hk
      exact congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj hk))⟩, rest⟩
  · have := tcbEpDequeue_eq (σ := σ) (t := d) hq (by simp [Endpoint.epQueue])
    unfold xspDeq xbl_epAt
    rw [hq]; exact this
  · obtain ⟨xs', xr', h1, h2, h3⟩ := xix_regs_eq (some e) pl.senderBadge pl.senderCanGrant tx
    rw [(k d de).trans hks] at h1
    rw [(k p pe).trans hkr] at h2
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h1 h2
    subst h1 h2
    rw [h3]; unfold xrpRx; rw [xix_tcbD_eq ((k d de).trans hks), xix_tcbD_eq ((k p pe).trans hkr)]

theorem xrp_facts {p e d : ObjRef} {pl : SenderPayload} {σ : State DetExt} (h : XrpHead p e d pl σ) :
    XrpFactsN p e d pl σ := xrp_facts_g h

theorem xrp_equiv_g {aag : PASX L} {l : L} {p e d : ObjRef} {pl : SenderPayload} {sco : Option ObjRef} {s t : State DetExt}
    (hd : aag.canRead d) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XrpHeadG p e d pl sco s)
    (ht : XrpHeadG p e d pl sco t) :
    ReadsEquivX aag (xrpRx s p e d pl.senderBadge) (xrpRx t p e d pl.senderBadge) ∧
      AffectsEquivX aag l (xrpRx s p e d pl.senderBadge) (xrpRx t p e d pl.senderBadge) := by
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := ht.ep
  have es : xbl_epAt s e = .sendEP (d :: q) := by unfold xbl_epAt; rw [hq]
  have et : xbl_epAt t e = .sendEP (d :: q') := by unfold xbl_epAt; rw [hq']
  have w : ReadsEquivX aag (xspDeq s e d) (xspDeq t e d) ∧ AffectsEquivX aag l (xspDeq s e d) (xspDeq t e d) :=
    xbl_write2 hI hA e trivial trivial fun h => by
      have c := xix_kheap_eq hI hA h
      rw [hq, hq'] at c
      simp only [Option.some.injEq, KernelObject.endpoint.injEq] at c
      rw [es, et, c]
  have fs := xrp_facts_g hs
  have ft := xrp_facts_g ht
  have m1 : ((), xrpRx s p e d pl.senderBadge) ∈
      (doIpcTransfer (Z := DetExt) d (some e) pl.senderBadge pl.senderCanGrant p (xspDeq s e d)).1 := by rw [fs.move]; rfl
  have m2 : ((), xrpRx t p e d pl.senderBadge) ∈
      (doIpcTransfer (Z := DetExt) d (some e) pl.senderBadge pl.senderCanGrant p (xspDeq t e d)).1 := by rw [ft.move]; rfl
  exact (xix_rr_regs aag l d p (some e) pl.senderBadge pl.senderCanGrant hd _ _ w.1 w.2 fs.pre ft.pre
    _ m1 _ m2).2

theorem xrp_equiv {aag : PASX L} {l : L} {p e d : ObjRef} {pl : SenderPayload} {s t : State DetExt} (hd : aag.canRead d)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hs : XrpHead p e d pl s) (ht : XrpHead p e d pl t) :
    ReadsEquivX aag (xrpRx s p e d pl.senderBadge) (xrpRx t p e d pl.senderBadge) ∧
      AffectsEquivX aag l (xrpRx s p e d pl.senderBadge) (xrpRx t p e d pl.senderBadge) :=
  xrp_equiv_g hd hI hA hs ht

/-! ### Plain Send waiting -/

theorem xrp_plain_out {p e d : ObjRef} {pl : SenderPayload} {σ : State DetExt} (h : XrpHead p e d pl σ)
    (hc : pl.senderIsCall = false) (badge : Badge) (R : CapRights) (block : Bool) :
    receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap σ =
      ({((), xspRun (xrpRx σ p e d pl.senderBadge) d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  have f := xrp_facts h
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hsc, hf⟩ := f.sender
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have et : xix_tcbD (xrpRx σ p e d pl.senderBadge) d = x2 := xix_tcbD_eq hx2
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := DetExt) Tcb.tcbFault d (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  have run : setThreadState (Z := DetExt) d .running (xrpRx σ p e d pl.senderBadge) =
      ({((), xspRun (xrpRx σ p e d pl.senderBadge) d)}, False) := by
    unfold xspRun; rw [et]; exact xsp_sts_unsched_eq hx2 hsc
  have kd : (xspRun (xrpRx σ p e d pl.senderBadge) d).kheap d = some (.tcb { x2 with tcbState := .running }) := by
    unfold xspRun; rw [et, xbl_blockStep_kheap, Function.update_self]
  have sw : possibleSwitchTo (Z := DetExt) d (xspRun (xrpRx σ p e d pl.senderBadge) d) =
      ({((), xspRun (xrpRx σ p e d pl.senderBadge) d)}, False) := by
    have sc2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspRun (xrpRx σ p e d pl.senderBadge) d) =
        ({(none, xspRun (xrpRx σ p e d pl.senderBadge) d)}, False) := by
      rw [← hsc]; exact threadGet_eq (x := { x2 with tcbState := .running }) _ kd
    unfold possibleSwitchTo
    rw [nd_bind_one sc2, nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun c => c.1 rfl)]
    rfl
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
  rw [if_neg (by simp [hc])]
  rw [nd_bind_one (show setThreadState (Z := DetExt) (the (d :: q).head?) .running (xrpRx σ p e d pl.senderBadge) =
    ({((), xspRun (xrpRx σ p e d pl.senderBadge) d)}, False) from run)]
  exact sw

/-- **Receiving a plain Send (registers only, sender without scheduling context) respects reads.** -/
theorem xrp_receiveIpc_plain_rr (aag : PASX L) (l : L) (p e d : ObjRef) (pl : SenderPayload)
    (hd : aag.canRead d) (hc : pl.senderIsCall = false) (badge : Badge) (R : CapRights) (block : Bool) :
    ReadsRespectsX aag l (XrpHead p e d pl) (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xspRun (xrpRx σ p e d pl.senderBadge) d)
    (fun σ h => congrArg Prod.fst (xrp_plain_out h hc badge R block)) (fun s t hI hA hs ht => ?_)
  have w := xrp_equiv hd hI hA hs ht
  obtain ⟨x, hx, -⟩ := (xrp_facts hs).sender
  obtain ⟨y, hy, -⟩ := (xrp_facts ht).sender
  exact xsp_run_equiv w.1 w.2 ⟨x, hx⟩ ⟨y, hy⟩

/-! ### Call waiting -/

/-- `XrpHead` with a free Reply object `r`. -/
structure XrpCallWait (p e d r : ObjRef) (pl : SenderPayload) (σ : State DetExt) : Prop extends XrpHead p e d pl σ where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

theorem xrp_callWait_noDonate {p e d r : ObjRef} {pl : SenderPayload} {σ : State DetExt} (h : XrpCallWait p e d r pl σ) :
    xsp_NoDonate d p r false (xrpRx σ p e d pl.senderBadge) := by
  have f := xrp_facts h.toXrpHeadG
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨y, hy, -⟩ := h.reply
  obtain ⟨x, hx, -⟩ := f.sender
  have rp : r ≠ p := fun c => by
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    rw [c, hkr] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  exact ⟨⟨x, hx⟩, f.receiver, ⟨y, (f.rest r rp re).trans hy⟩, fun c => Bool.noConfusion c.2.2⟩

theorem xrp_call_out {p e d r : ObjRef} {pl : SenderPayload} {σ : State DetExt} (h : XrpCallWait p e d r pl σ)
    (hc : pl.senderIsCall = true) (hg : pl.senderCanGrant = true ∨ pl.senderCanGrantReply = true) (badge : Badge)
    (R m : CapRights) (block : Bool) :
    receiveIpc (Z := DetExt) p (.endpointCap e badge R) block (.replyCap r m) σ =
      ({((), xspPush (xrpRx σ p e d pl.senderBadge) d r)}, False) := by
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
  have push := xsp_replyPush_out (xrp_callWait_noDonate h)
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
  rw [if_pos (Or.inl hc), if_pos ⟨hg, Option.some_ne_none r⟩]
  rw [nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext (the (d :: q).head?) (xrpRx σ p e d pl.senderBadge) =
      ({(none, xrpRx σ p e d pl.senderBadge)}, False) from sc1)]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, decide_false]
  exact push

/-- **Receiving a Call with Grant or GrantReply (no donation) respects reads.** -/
theorem xrp_receiveIpc_call_rr (aag : PASX L) (l : L) (p e d r : ObjRef) (pl : SenderPayload)
    (hd : aag.canRead d) (hc : pl.senderIsCall = true) (hg : pl.senderCanGrant = true ∨ pl.senderCanGrantReply = true)
    (badge : Badge) (R m : CapRights) (block : Bool) :
    ReadsRespectsX aag l (XrpCallWait p e d r pl)
      (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block (.replyCap r m) : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xspPush (xrpRx σ p e d pl.senderBadge) d r)
    (fun σ h => congrArg Prod.fst (xrp_call_out h hc hg badge R m block)) (fun s t hI hA hs ht => ?_)
  have w := xrp_equiv hd hI hA hs.toXrpHeadG ht.toXrpHeadG
  have ns := xrp_callWait_noDonate hs
  have nt := xrp_callWait_noDonate ht
  have m1 : ((), xspPush (xrpRx s p e d pl.senderBadge) d r) ∈
      (replyPush (Z := DetExt) d p r false (xrpRx s p e d pl.senderBadge)).1 := by rw [xsp_replyPush_out ns]; rfl
  have m2 : ((), xspPush (xrpRx t p e d pl.senderBadge) d r) ∈
      (replyPush (Z := DetExt) d p r false (xrpRx t p e d pl.senderBadge)).1 := by rw [xsp_replyPush_out nt]; rfl
  exact (xsp_replyPush_rr aag l d p r false _ _ w.1 w.2 ns nt _ m1 _ m2).2

end

end Fl4Proofs.P4

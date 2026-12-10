/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: `receiveIpc` from a sender with a scheduling context** (A64
`ConfRecvDonate`, without its `[S]` `NoSwitch` and non-sporadic premises): `xrd_receiveIpc_sc_rr` (a plain Send: the sender
resumes with its own context) and `xrd_receiveIpc_calldon_rr` (a Call that donates it to the receiver; free Reply object). The
sender `d` and its context `sc` are readable; registers-only transfer; a quiet receiver; a pending `switchThread` candidate and its
context are readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcRecvDonateX1
import Fl4Proofs.P4.ConfIpcRecvPartnerX1
import Fl4Proofs.P4.ConfIpcSendDonateX4

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What `receive_ipc` does with the sender after the refill test (copied from the spec). -/
def xrdCont (sender thread : ObjRef) (data : SenderPayload) (reply : Option ObjRef) : SMonad DetExt Unit := do
  let fault ← threadGet Tcb.tcbFault sender
  if data.senderIsCall ∨ fault ≠ none
  then
    if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ reply ≠ none
    then do
      let senderSc ← getTcbObjRef Tcb.tcbSchedContext sender
      let donate ← pure (decide (senderSc ≠ none ∧ ¬(fault.elim false isTimeoutFault = true)))
      replyPush sender thread (the reply) donate
    else setThreadState sender .inactive
  else do
    setThreadState sender .running
    possibleSwitchTo sender

/-- The sender waits with the context `sc`; the endpoint part of the receive is the refill test on `sc`, then `xrdCont`. -/
theorem xrd_after_eq {p e d sc : ObjRef} {pl : SenderPayload} {σ : State DetExt} (h : XrpHeadG p e d pl (some sc) σ)
    {q : List ObjRef} (hq : σ.kheap e = some (.endpoint (.sendEP (d :: q)))) (block : Bool) (reply : Option ObjRef) :
    xrcAfter (Z := DetExt) p e block reply (.sendEP (d :: q)) σ =
      (ifSporadicCurScAssertRefillUnblockCheck (some sc) >>= fun _ => xrdCont d p pl reply) (xrpRx σ p e d pl.senderBadge) := by
  have f := xrp_facts_g h
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hxs, -⟩ := f.sender
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xrpRx σ p e d pl.senderBadge) =
      ({(some sc, xrpRx σ p e d pl.senderBadge)}, False) := by rw [← hxs]; exact threadGet_eq _ hx2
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
      ({(some sc, xrpRx σ p e d pl.senderBadge)}, False) from sc1)]
  rfl

/-- The dequeue and the transfer keep what the scheduler premises read. -/
theorem xrd_rx_fr {p e d : ObjRef} {pl : SenderPayload} {sco : Option ObjRef} {σ : State DetExt} (h : XrpHeadG p e d pl sco σ) :
    XsdFr σ (xrpRx σ p e d pl.senderBadge) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨-, xs, xr, hks, hkr, -⟩ := h.xfer
  have de : d ≠ e := fun c => by rw [c, hq] at hks; simp at hks
  have pe : p ≠ e := fun c => by rw [c, hq] at hkr; simp at hkr
  have f1 : XsdFr σ (xspDeq σ e d) := xsdFr_obj _ _ _ (fun _ h => by cases h)
  have kd : (xspDeq σ e d).kheap d = some (.tcb xs) := by unfold xspDeq; rw [updK_kheap, Function.update_of_ne de]; exact hks
  have kp : (xspDeq σ e d).kheap p = some (.tcb xr) := by unfold xspDeq; rw [updK_kheap, Function.update_of_ne pe]; exact hkr
  have f2 : XsdFr (xspDeq σ e d) (xrpRx σ p e d pl.senderBadge) := by
    unfold xrpRx
    rw [xix_tcbD_eq kd, xix_tcbD_eq kp]
    exact xsdFr_tcb kp (xsp_xferTcb_keep xr xs _).2.symm
  exact f1.trans f2

/-- `SendHead` with the sender's context `sc`; the Send is not a Call and the sender is not the current thread. -/
structure XrdScHead (aag : PASX L) (p e d : ObjRef) (pl : SenderPayload) (sc : ObjRef) (σ : State DetExt) : Prop
    extends XrpHeadG p e d pl (some sc) σ where
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n)
  dcur : d ≠ σ.curThread
  notCall : pl.senderIsCall = false
  swok : SwOkX aag σ
  swsc : XsdSwSc aag σ

/-- **Receiving a plain Send from a sender with a scheduling context respects reads.** -/
theorem xrd_receiveIpc_sc_rr (aag : PASX L) (l : L) (p e d sc : ObjRef) (pl : SenderPayload) (hd : aag.canRead d)
    (hscr : aag.canRead sc) (badge : Badge) (R : CapRights) (block : Bool) :
    ReadsRespectsX aag l (XrdScHead aag p e d pl sc) (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have eqn : ∀ σ : State DetExt, XrdScHead aag p e d pl sc σ →
      receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap σ =
        (ifSporadicCurScAssertRefillUnblockCheck (some sc) >>= fun _ => xrdCont d p pl none) (xrpRx σ p e d pl.senderBadge) := by
    intro σ h
    obtain ⟨q, hq⟩ := h.ep
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    rw [xrc_eq_after_null h.unbound hkr hq]
    exact xrd_after_eq h.toXrpHeadG hq block none
  rw [eqn s hs] at hx
  rw [eqn t ht] at hy
  have w := xrp_equiv_g hd hI hA hs.toXrpHeadG ht.toXrpHeadG
  have facts : ∀ σ : State DetExt, XrdScHead aag p e d pl sc σ → ∃ c n xd, (xrpRx σ p e d pl.senderBadge).kheap sc =
      some (.schedContext c n) ∧ (xrpRx σ p e d pl.senderBadge).kheap d = some (.tcb xd) ∧ xd.tcbSchedContext = some sc ∧
      xd.tcbFault = none := by
    intro σ h
    obtain ⟨q, hq⟩ := h.ep
    obtain ⟨c, n, hsc⟩ := h.ctx
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    have f := xrp_facts_g h.toXrpHeadG
    obtain ⟨xd, hxd, h1, h2⟩ := f.sender
    have pc : sc ≠ p := fun e' => by rw [e', hkr] at hsc; cases hsc
    have ec : sc ≠ e := fun e' => by rw [e', hq] at hsc; cases hsc
    exact ⟨c, n, xd, (f.rest sc pc ec).trans hsc, hxd, h1, h2⟩
  obtain ⟨c, n, xd, k1, k2, k3, k4⟩ := facts s hs
  obtain ⟨c', n', xd', k1', k2', k3', k4'⟩ := facts t ht
  have fr := xrd_rx_fr hs.toXrpHeadG
  have fr' := xrd_rx_fr ht.toXrpHeadG
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have rf := xru_ifCond_rr aag l w.1 w.2 (some sc) (fun _ h => Option.some.inj h ▸ hscr) _ _ ha hb
  have ka := xrd_ifCond_keep k1 _ _ ha
  have kb := xrd_ifCond_keep k1' _ _ hb
  have ds : d ≠ sc := fun h => by have z := k2.symm.trans ((congrArg (fun z => (xrpRx s p e d pl.senderBadge).kheap z) h).trans k1); cases z
  have da : a.2.kheap d = some (.tcb xd) := (ka.other d ds).trans k2
  have db : b.2.kheap d = some (.tcb xd') := (kb.other d ds).trans k2'
  have exd : xd = xd' := xix_tcb_eq rf.1 rf.2 (Or.inl hd) da db
  subst exd
  have run : ∀ (σ : State DetExt), σ.kheap d = some (.tcb xd) → d ≠ σ.curThread → xrdCont d p pl none σ =
      possibleSwitchTo d (updK σ d (.tcb { xd with tcbState := .running })) := by
    intro σ hk hc
    have ft : threadGet (Z := DetExt) Tcb.tcbFault d σ = ({(none, σ)}, False) := by rw [← k4]; exact threadGet_eq _ hk
    have st : setThreadState (Z := DetExt) d .running σ = ({((), updK σ d (.tcb { xd with tcbState := .running }))}, False) := by
      rw [setThreadState_eq _ hk]
      unfold stsAct
      rw [if_neg (fun c => hc c.1)]
    unfold xrdCont
    rw [nd_bind_one ft, if_neg (by simp [hs.notCall])]
    exact nd_bind_one st _
  rw [run _ da (by rw [ka.cur, fr.cur]; exact hs.dcur)] at hx1
  rw [run _ db (by rw [kb.cur, fr'.cur]; exact ht.dcur)] at hy1
  have W := xbl_write2 rf.1 rf.2 d (a := .tcb { xd with tcbState := .running }) (b := .tcb { xd with tcbState := .running })
    trivial trivial fun _ => rfl
  have act : ∀ r, a.2.schedulerAction = .switchThread r → s.schedulerAction = .switchThread r := fun r hr => by
    rcases fr.act with h | h
    · rw [← h, ← ka.act]; exact hr
    · rw [ka.act, h] at hr; cases hr
  have sw : SwOkX aag (updK a.2 d (.tcb { xd with tcbState := .running })) := fun r hr => hs.swok r (act r hr)
  have swsc : XsdSwSc aag (updK a.2 d (.tcb { xd with tcbState := .running })) := by
    intro r z sc' hr hk hz
    by_cases rd : r = d
    · rw [updK_kheap, rd, Function.update_self] at hk
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hk
      rw [← hk] at hz
      have : sc = sc' := Option.some.inj (k3.symm.trans hz)
      exact this ▸ hscr
    rw [updK_kheap, Function.update_of_ne rd] at hk
    have rs : r ≠ sc := fun h => by
      obtain ⟨c1, hc1, -⟩ := ka.ctx
      rw [h, hc1] at hk; cases hk
    rw [ka.other r rs] at hk
    obtain ⟨y0, h0, e0⟩ := fr.tcb r z hk
    exact hs.swsc r y0 sc' (act r hr) h0 (e0.trans hz)
  have r := possibleSwitchTo_rrX aag l W.1 W.2 sw swsc hd (xs := { xd with tcbState := .running })
    (by rw [updK_kheap, Function.update_self]) (by rw [updK_kheap, Function.update_self]) hx1 hy1
  exact ⟨rfl, r.1, r.2.1⟩

/-- A waiting Call from a sender `d` that owns the context `sc`, with a free Reply object `r`; the receiver `p` has no context. -/
structure XrdCallHead (aag : PASX L) (p e d r : ObjRef) (pl : SenderPayload) (sc : ObjRef) (σ : State DetExt) : Prop
    extends XrpHeadG p e d pl (some sc) σ where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scTcb = some d ∧ XcdStackOk r c σ
  calleeNoSc : ∀ x, σ.kheap p = some (.tcb x) → x.tcbSchedContext = none
  isCall : pl.senderIsCall = true
  grant : pl.senderCanGrant = true ∨ pl.senderCanGrantReply = true
  swok : SwOkX aag σ
  swsc : XsdSwSc aag σ

/-- After the transfer, whatever the refill test did, the facts the donating push needs hold. -/
theorem xrd_call_facts {aag : PASX L} {p e d r sc : ObjRef} {pl : SenderPayload} {σ : State DetExt}
    (h : XrdCallHead aag p e d r pl sc σ) {a : Unit × State DetExt}
    (ha : a ∈ ((ifSporadicCurScAssertRefillUnblockCheck (some sc) : SMonad DetExt Unit) (xrpRx σ p e d pl.senderBadge)).1) :
    ∃ c n xd xp y, XcdFacts aag d p r sc a.2 c n xd xp y ∧
      (∃ c0 n0, (xrpRx σ p e d pl.senderBadge).kheap sc = some (.schedContext c0 n0)) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨c, n, hsc, hcp, hs⟩ := h.ctx
  obtain ⟨y, hy, -⟩ := h.reply
  have f := xrp_facts_g h.toXrpHeadG
  obtain ⟨dp, -, xr, -, hkr, -⟩ := h.xfer
  obtain ⟨x2, hx2, hxs, hf⟩ := f.sender
  obtain ⟨xp, hxp, hxpsc⟩ := f.recvSc xr hkr
  have rp : r ≠ p := fun c => by rw [c, hkr] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  have pc : sc ≠ p := fun e' => by rw [e', hkr] at hsc; cases hsc
  have ec : sc ≠ e := fun e' => by rw [e', hq] at hsc; cases hsc
  have hsc1 : (xrpRx σ p e d pl.senderBadge).kheap sc = some (.schedContext c n) := (f.rest sc pc ec).trans hsc
  have hy1 : (xrpRx σ p e d pl.senderBadge).kheap r = some (.reply y) := (f.rest r rp re).trans hy
  have k := xrd_ifCond_keep hsc1 _ _ ha
  obtain ⟨c1, kc, ct, cr⟩ := k.ctx
  have ne : ∀ z o, (xrpRx σ p e d pl.senderBadge).kheap z = some o → (∀ c n, o ≠ .schedContext c n) → z ≠ sc :=
    fun z o hz no h => by
      rw [h, hsc1] at hz
      exact no c n (Option.some.inj hz).symm
  have ka : ∀ z o, (xrpRx σ p e d pl.senderBadge).kheap z = some o → (∀ c n, o ≠ .schedContext c n) → a.2.kheap z = some o :=
    fun z o hz no => (k.other z (ne z o hz no)).trans hz
  have fr := xrd_rx_fr h.toXrpHeadG
  have act : ∀ q', a.2.schedulerAction = .switchThread q' → σ.schedulerAction = .switchThread q' := fun q' hq' => by
    rcases fr.act with e0 | e0
    · rw [← e0, ← k.act]; exact hq'
    · rw [k.act, e0] at hq'; cases hq'
  refine ⟨c1, n, x2, xp, y, ⟨kc, ct.trans hcp, fun r0 rs h0 => ?_, ka d _ hx2 (fun _ _ h => by cases h), hxs, hf,
    ka p _ hxp (fun _ _ h => by cases h), hxpsc.trans (h.calleeNoSc xr hkr), ka r _ hy1 (fun _ _ h => by cases h), dp,
    fun q' hq' => h.swok q' (act q' hq'), fun q' z sc' hq' hk hz => ?_⟩, c, n, hsc1⟩
  · obtain ⟨r0r, y0, hy0⟩ := hs r0 rs (cr ▸ h0)
    have r0p : r0 ≠ p := fun e' => by rw [e', hkr] at hy0; cases hy0
    have r0e : r0 ≠ e := fun e' => by rw [e', hq] at hy0; cases hy0
    exact ⟨r0r, y0, ka r0 _ ((f.rest r0 r0p r0e).trans hy0) (fun _ _ h => by cases h)⟩
  · have qs : q' ≠ sc := fun h => by rw [h, kc] at hk; cases hk
    rw [k.other q' qs] at hk
    obtain ⟨y0, h0, e0⟩ := fr.tcb q' z hk
    exact h.swsc q' y0 sc' (act q' hq') h0 (e0.trans hz)

/-- **Receiving a Call that donates its context respects reads.** -/
theorem xrd_receiveIpc_calldon_rr (aag : PASX L) (l : L) (p e d r sc : ObjRef) (pl : SenderPayload) (hd : aag.canRead d)
    (hscr : aag.canRead sc) (badge : Badge) (R m : CapRights) (block : Bool) :
    ReadsRespectsX aag l (XrdCallHead aag p e d r pl sc)
      (receiveIpc p (.endpointCap e badge R) block (.replyCap r m) : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have eqn : ∀ σ : State DetExt, XrdCallHead aag p e d r pl sc σ →
      receiveIpc (Z := DetExt) p (.endpointCap e badge R) block (.replyCap r m) σ =
        (ifSporadicCurScAssertRefillUnblockCheck (some sc) >>= fun _ => xrdCont d p pl (some r))
          (xrpRx σ p e d pl.senderBadge) := by
    intro σ h
    obtain ⟨q, hq⟩ := h.ep
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    obtain ⟨z, hz, hfree⟩ := h.reply
    have rt : getReplyTcb (Z := DetExt) r σ = ({(none, σ)}, False) := by rw [← hfree]; exact getReplyTcb_eq hz
    rw [xrc_eq_after_reply h.unbound hkr hq rt]
    exact xrd_after_eq h.toXrpHeadG hq block (some r)
  rw [eqn s hs] at hx
  rw [eqn t ht] at hy
  have w := xrp_equiv_g hd hI hA hs.toXrpHeadG ht.toXrpHeadG
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have rf := xru_ifCond_rr aag l w.1 w.2 (some sc) (fun _ h => Option.some.inj h ▸ hscr) _ _ ha hb
  obtain ⟨c, n, xd, xp, z, f, -⟩ := xrd_call_facts hs ha
  obtain ⟨c', n', xd', xp', z', g, -⟩ := xrd_call_facts ht hb
  have run : ∀ (σ : State DetExt) c n xd xp z, XcdFacts aag d p r sc σ c n xd xp z →
      xrdCont d p pl (some r) σ = schedContextDonate sc p (xcdPre σ d r sc c n xd z) := by
    intro σ c n xd xp z f
    have ft : threadGet (Z := DetExt) Tcb.tcbFault d σ = ({(none, σ)}, False) := by rw [← f.fault]; exact threadGet_eq _ f.kp
    have gs : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d σ = ({(some sc, σ)}, False) := by
      rw [← f.psc]; exact threadGet_eq _ f.kp
    unfold xrdCont
    rw [nd_bind_one ft, if_pos (Or.inl hs.isCall), if_pos ⟨hs.grant, Option.some_ne_none r⟩, nd_bind_one gs]
    simp only [nd_pure_bind']
    exact (show ∀ b : Bool, b = true → replyPush (Z := DetExt) d p r b σ = schedContextDonate sc p (xcdPre σ d r sc c n xd z) from
      fun b hb => by rw [hb]; exact (xcd_pre_facts f).1) _ (by simp)
  rw [run _ _ _ _ _ _ f] at hx1
  rw [run _ _ _ _ _ _ g] at hy1
  obtain ⟨-, s1, s2, s3, sfr, sst⟩ := xcd_pre_facts f
  obtain ⟨-, t1, t2, t3, tfr, tst⟩ := xcd_pre_facts g
  have dr : d ≠ r := fun h => by have z := f.kp.symm.trans ((congrArg (fun z => a.2.kheap z) h).trans f.kr); cases z
  have exd : xd = xd' := xix_tcb_eq rf.1 rf.2 (Or.inl hd) f.kp g.kp
  subst exd
  have ec : c = c' ∧ n = n' := by
    have e := xix_kheap_eq rf.1 rf.2 (Or.inl hscr : aag.canRead sc ∨ aag.canAffect l sc)
    rw [f.ksc, g.ksc] at e
    simpa using e
  obtain ⟨rfl, rfl⟩ := ec
  have W1 := xbl_write2 rf.1 rf.2 r (a := .reply { z with replyTcb := some d }) (b := .reply { z' with replyTcb := some d })
    trivial trivial fun h => by
      have e := xix_kheap_eq rf.1 rf.2 h
      rw [f.kr, g.kr] at e
      simp only [Option.some.injEq, KernelObject.reply.injEq] at e
      rw [e]
  have W2 := xbl_blockStep_equiv (p := d) (x := xd) (y := xd) W1.1 W1.2 (.blockedOnReply r)
    (by rw [updK_kheap, Function.update_of_ne dr]; exact f.kp) (by rw [updK_kheap, Function.update_of_ne dr]; exact g.kp)
  have W3 := xcd_clear_equiv W2.1 W2.2 sst tst
  have W4 := xbl_write2 W3.1 W3.2 sc (a := .schedContext { c with scReplies := r :: c.scReplies } n)
    (b := .schedContext { c with scReplies := r :: c.scReplies } n) trivial trivial fun _ => rfl
  have W5 := xbl_write2 W4.1 W4.2 r (a := .reply { { z with replyTcb := some d } with replySc := some sc })
    (b := .reply { { z' with replyTcb := some d } with replySc := some sc }) trivial trivial fun _ => rfl
  have don := xsd_donate_rr aag l W5.1 W5.2 (sfr.swok f.swok) (sfr.swsc f.swsc) hd s1 t1 f.owner g.owner s2 t2 s3
    (xd' := xp') t3 f.pd hx1 hy1
  exact ⟨rfl, don.1, don.2⟩

end

end Fl4Proofs.P4

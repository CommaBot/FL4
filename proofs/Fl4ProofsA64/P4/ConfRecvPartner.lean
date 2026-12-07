/-
P4 (DESIGN.md §9), confidentiality **C3c, `receiveIpc` from a waiting sender**, the register-transfer slice (`P4/ConfTransfer`):

* `receiveIpc_plain_reads_respects`: no Reply cap, the sender at the head of the queue is a plain Send;
* `receiveIpc_call_reads_respects`: a free Reply object, the sender is a Call with Grant or GrantReply (no donation: the sender
  has no scheduling context).

The receiving thread has no bound notification; the sender has no scheduling context and no fault. `d` (the sender) and its
payload `pl` are parameters; the case split belongs to the stitched top. The transfer needs `canRead d`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfIpcNoPartner

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- `e` has a send queue headed by `d`, waiting with payload `pl` and no scheduling context; `d` can transfer its registers
to the receiver `p`, which has no bound notification. -/
structure SendHead (p e d : ObjRef) (pl : SenderPayload) (σ : State Unit) : Prop where
  ep : ∃ q, σ.kheap e = some (.endpoint (.sendEP (d :: q)))
  xfer : TransferRegsPre d p pl.senderCanGrant σ
  sender : ∀ x, σ.kheap d = some (.tcb x) → x.tcbState = .blockedOnSend e pl ∧ x.tcbSchedContext = none
  unbound : NtfnQuiet p σ

/-- `SendHead` with the sender's scheduling context `sco` (`none` for `SendHead`): donation round 1. -/
structure SendHeadG (p e d : ObjRef) (pl : SenderPayload) (sco : Option ObjRef) (σ : State Unit) : Prop where
  ep : ∃ q, σ.kheap e = some (.endpoint (.sendEP (d :: q)))
  xfer : TransferRegsPre d p pl.senderCanGrant σ
  sender : ∀ x, σ.kheap d = some (.tcb x) → x.tcbState = .blockedOnSend e pl ∧ x.tcbSchedContext = sco
  unbound : NtfnQuiet p σ

theorem SendHead.toG {p e d : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : SendHead p e d pl σ) :
    SendHeadG p e d pl none σ := ⟨h.ep, h.xfer, h.sender, h.unbound⟩

def rxStep (σ : State Unit) (p e d : ObjRef) (badge : Badge) : State Unit :=
  updK (deqStep σ e d) p (xferObj d p badge (deqStep σ e d))

structure RecvFactsG (p e d : ObjRef) (pl : SenderPayload) (sco : Option ObjRef) (σ : State Unit) : Prop where
  deq : tcbEpDequeue (Z := Unit) d e σ = ({((), deqStep σ e d)}, False)
  pre : TransferRegsPre d p pl.senderCanGrant (deqStep σ e d)
  state : ∃ x, (deqStep σ e d).kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnSend e pl
  move : doIpcTransfer (Z := Unit) d (some e) pl.senderBadge pl.senderCanGrant p (deqStep σ e d) =
    ({((), rxStep σ p e d pl.senderBadge)}, False)
  sender : ∃ x, (rxStep σ p e d pl.senderBadge).kheap d = some (.tcb x) ∧ x.tcbSchedContext = sco ∧ x.tcbFault = none
  receiver : ∃ x, (rxStep σ p e d pl.senderBadge).kheap p = some (.tcb x)
  recvSc : ∀ xr', σ.kheap p = some (.tcb xr') → ∃ x, (rxStep σ p e d pl.senderBadge).kheap p = some (.tcb x) ∧
    x.tcbSchedContext = xr'.tcbSchedContext
  rest : ∀ y, y ≠ p → y ≠ e → (rxStep σ p e d pl.senderBadge).kheap y = σ.kheap y

abbrev RecvFacts (p e d : ObjRef) (pl : SenderPayload) (σ : State Unit) : Prop := RecvFactsG p e d pl none σ

theorem recv_facts_g {p e d : ObjRef} {pl : SenderPayload} {sco : Option ObjRef} {σ : State Unit} (h : SendHeadG p e d pl sco σ) :
    RecvFactsG p e d pl sco σ := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hne, xs, xr, hks, hkr, hf, hnb, hc⟩ := h.xfer
  have de : d ≠ e := fun c => by rw [c, hq] at hks; simp at hks
  have pe : p ≠ e := fun c => by rw [c, hq] at hkr; simp at hkr
  have eq : epAt σ e = .sendEP (d :: q) := by simp only [epAt, hq]
  have k : ∀ y, y ≠ e → (deqStep σ e d).kheap y = σ.kheap y := fun y hy => by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne hy]
  have tx : TransferRegsPre d p pl.senderCanGrant (deqStep σ e d) :=
    ⟨hne, xs, xr, (k d de).trans hks, (k p pe).trans hkr, hf, hnb, hc⟩
  have xo : xferObj d p pl.senderBadge (deqStep σ e d) = .tcb (xferTcb xs xr pl.senderBadge) := by
    unfold xferObj
    simp only [Fl4ProofsA64.P4.tcbOf, (k d de).trans hks, (k p pe).trans hkr, Option.getD_some]
  have rest : ∀ y, y ≠ p → y ≠ e → (rxStep σ p e d pl.senderBadge).kheap y = σ.kheap y := fun y yp ye => by
    unfold rxStep; rw [updK_kheap, Function.update_of_ne yp, k y ye]
  refine ⟨?_, tx, ⟨xs, (k d de).trans hks, (h.sender xs hks).1⟩, ?_,
    ⟨xs, (rest d hne de).trans hks, (h.sender xs hks).2, hf⟩,
    ⟨xferTcb xs xr pl.senderBadge, by unfold rxStep; rw [updK_kheap, Function.update_self, xo]⟩,
    fun xr' hk => ⟨xferTcb xs xr pl.senderBadge, by unfold rxStep; rw [updK_kheap, Function.update_self, xo], by
      rw [(xferTcb_keep xs xr pl.senderBadge).2]
      rw [hkr] at hk
      exact congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj hk))⟩, rest⟩
  · unfold deqStep; rw [eq]; exact tcbEpDequeue_eq hq (by simp [Endpoint.epQueue])
  · obtain ⟨xs', xr', h1, h2, h3⟩ := doIpcTransfer_regs_eq (some e) pl.senderBadge pl.senderCanGrant tx
    rw [(k d de).trans hks] at h1
    rw [(k p pe).trans hkr] at h2
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h1 h2
    subst h1 h2
    rw [h3]; unfold rxStep; rw [xo]

theorem recv_facts {p e d : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : SendHead p e d pl σ) :
    RecvFacts p e d pl σ := recv_facts_g h.toG

theorem recv_equiv_g {aag : PASA L} {l : L} {p e d : ObjRef} {pl : SenderPayload} {sco : Option ObjRef} {s t : State Unit}
    (hd : aag.canRead d) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : SendHeadG p e d pl sco s)
    (ht : SendHeadG p e d pl sco t) :
    ReadsEquiv aag (rxStep s p e d pl.senderBadge) (rxStep t p e d pl.senderBadge) ∧
      AffectsEquiv aag l (rxStep s p e d pl.senderBadge) (rxStep t p e d pl.senderBadge) := by
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := ht.ep
  have es : epAt s e = .sendEP (d :: q) := by simp only [epAt, hq]
  have et : epAt t e = .sendEP (d :: q') := by simp only [epAt, hq']
  have w : ReadsEquiv aag (deqStep s e d) (deqStep t e d) ∧ AffectsEquiv aag l (deqStep s e d) (deqStep t e d) :=
    write2_equiv hI hA e (NonArch.endpoint _) (NonArch.endpoint _) fun h => by
      have c := kheap_eq_of_obs hI hA h
      rw [hq, hq'] at c
      simp only [Option.some.injEq, KernelObject.endpoint.injEq] at c
      rw [es, et, c]
  have fs := recv_facts_g hs
  have ft := recv_facts_g ht
  have m1 : ((), rxStep s p e d pl.senderBadge) ∈
      (doIpcTransfer (Z := Unit) d (some e) pl.senderBadge pl.senderCanGrant p (deqStep s e d)).1 := by rw [fs.move]; rfl
  have m2 : ((), rxStep t p e d pl.senderBadge) ∈
      (doIpcTransfer (Z := Unit) d (some e) pl.senderBadge pl.senderCanGrant p (deqStep t e d)).1 := by rw [ft.move]; rfl
  exact (doIpcTransfer_regs_reads_respects aag l d p (some e) pl.senderBadge pl.senderCanGrant hd _ _ w.1 w.2 fs.pre ft.pre
    _ m1 _ m2).2

theorem recv_equiv {aag : PASA L} {l : L} {p e d : ObjRef} {pl : SenderPayload} {s t : State Unit} (hd : aag.canRead d)
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : SendHead p e d pl s) (ht : SendHead p e d pl t) :
    ReadsEquiv aag (rxStep s p e d pl.senderBadge) (rxStep t p e d pl.senderBadge) ∧
      AffectsEquiv aag l (rxStep s p e d pl.senderBadge) (rxStep t p e d pl.senderBadge) :=
  recv_equiv_g hd hI hA hs.toG ht.toG

/-! ### Plain Send waiting -/

theorem receiveIpc_plain_out {p e d : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : SendHead p e d pl σ)
    (hc : pl.senderIsCall = false) (badge : Badge) (R : CapRights) (block : Bool) :
    receiveIpc (Z := Unit) p (.endpointCap e badge R) block .nullCap σ =
      ({((), runStep (rxStep σ p e d pl.senderBadge) d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  have f := recv_facts h
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hsc, hf⟩ := f.sender
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have et : tcbAt (rxStep σ p e d pl.senderBadge) d = x2 := by simp only [tcbAt, hx2]
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := Unit) Tcb.tcbFault d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  have run : setThreadState (Z := Unit) d .running (rxStep σ p e d pl.senderBadge) =
      ({((), runStep (rxStep σ p e d pl.senderBadge) d)}, False) := by
    unfold runStep; rw [et]; exact setThreadState_unsched_eq hx2 (Or.inr hsc)
  have kd : (runStep (rxStep σ p e d pl.senderBadge) d).kheap d = some (.tcb { x2 with tcbState := .running }) := by
    unfold runStep; rw [et, blockStep_kheap, Function.update_self]
  have sw : possibleSwitchTo (Z := Unit) d (runStep (rxStep σ p e d pl.senderBadge) d) =
      ({((), runStep (rxStep σ p e d pl.senderBadge) d)}, False) := by
    have sc2 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (runStep (rxStep σ p e d pl.senderBadge) d) =
        ({(none, runStep (rxStep σ p e d pl.senderBadge) d)}, False) := by
      rw [← hsc]; exact threadGet_eq (x := { x2 with tcbState := .running }) _ kd
    unfold possibleSwitchTo
    rw [nd_bind_one sc2, nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun c => c.1 rfl)]
    rfl
  rw [receiveIpc_eq_after_null h.unbound hkr hq]
  simp only [recvAfter]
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
  rw [if_neg (by simp [hc])]
  rw [nd_bind_one (show setThreadState (Z := Unit) (the (d :: q).head?) .running (rxStep σ p e d pl.senderBadge) =
    ({((), runStep (rxStep σ p e d pl.senderBadge) d)}, False) from run)]
  exact sw

/-- **Receiving a plain Send (registers only, sender without scheduling context) respects reads.** -/
theorem receiveIpc_plain_reads_respects (aag : PASA L) (l : L) (p e d : ObjRef) (pl : SenderPayload)
    (hd : aag.canRead d) (hc : pl.senderIsCall = false) (badge : Badge) (R : CapRights) (block : Bool) :
    ReadsRespects aag l (SendHead p e d pl) (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => runStep (rxStep σ p e d pl.senderBadge) d)
    (fun σ h => congrArg Prod.fst (receiveIpc_plain_out h hc badge R block)) (fun s t hI hA hs ht => ?_)
  have w := recv_equiv hd hI hA hs ht
  obtain ⟨x, hx, -⟩ := (recv_facts hs).sender
  obtain ⟨y, hy, -⟩ := (recv_facts ht).sender
  exact runStep_equiv w.1 w.2 ⟨x, hx⟩ ⟨y, hy⟩

/-! ### Call waiting -/

/-- `SendHead` with a free Reply object `r`. -/
structure CallWait (p e d r : ObjRef) (pl : SenderPayload) (σ : State Unit) : Prop extends SendHead p e d pl σ where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

theorem callWait_noDonate {p e d r : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : CallWait p e d r pl σ) :
    NoDonatePre d p r false (rxStep σ p e d pl.senderBadge) := by
  have f := recv_facts h.toSendHead
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨y, hy, -⟩ := h.reply
  obtain ⟨x, hx, -⟩ := f.sender
  have rp : r ≠ p := fun c => by
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    rw [c, hkr] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  exact ⟨⟨x, hx⟩, f.receiver, ⟨y, (f.rest r rp re).trans hy⟩, fun c => Bool.noConfusion c.2.2⟩

theorem receiveIpc_call_out {p e d r : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : CallWait p e d r pl σ)
    (hc : pl.senderIsCall = true) (hg : pl.senderCanGrant = true ∨ pl.senderCanGrantReply = true) (badge : Badge)
    (R m : CapRights) (block : Bool) :
    receiveIpc (Z := Unit) p (.endpointCap e badge R) block (.replyCap r m) σ =
      ({((), replyPushStep (rxStep σ p e d pl.senderBadge) d r)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  have f := recv_facts h.toSendHead
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hsc, hf⟩ := f.sender
  obtain ⟨y, hy, hfree⟩ := h.reply
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have rt : getReplyTcb (Z := Unit) r σ = ({(none, σ)}, False) := by rw [← hfree]; exact getReplyTcb_eq hy
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := Unit) Tcb.tcbFault d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  have push := replyPush_noDonate_out (callWait_noDonate h)
  rw [receiveIpc_eq_after_reply h.unbound hkr hq rt]
  simp only [recvAfter]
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
  rw [if_pos (Or.inl hc), if_pos ⟨hg, Option.some_ne_none r⟩]
  rw [nd_bind_one (show getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (the (d :: q).head?) (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) from sc1)]
  simp only [nd_pure_bind', ne_eq, not_true_eq_false, false_and, decide_false]
  exact push

/-- **Receiving a Call with Grant or GrantReply (no donation) respects reads.** -/
theorem receiveIpc_call_reads_respects (aag : PASA L) (l : L) (p e d r : ObjRef) (pl : SenderPayload)
    (hd : aag.canRead d) (hc : pl.senderIsCall = true) (hg : pl.senderCanGrant = true ∨ pl.senderCanGrantReply = true)
    (badge : Badge) (R m : CapRights) (block : Bool) :
    ReadsRespects aag l (CallWait p e d r pl)
      (receiveIpc p (.endpointCap e badge R) block (.replyCap r m) : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => replyPushStep (rxStep σ p e d pl.senderBadge) d r)
    (fun σ h => congrArg Prod.fst (receiveIpc_call_out h hc hg badge R m block)) (fun s t hI hA hs ht => ?_)
  have w := recv_equiv hd hI hA hs.toSendHead ht.toSendHead
  have ns := callWait_noDonate hs
  have nt := callWait_noDonate ht
  have m1 : ((), replyPushStep (rxStep s p e d pl.senderBadge) d r) ∈
      (replyPush (Z := Unit) d p r false (rxStep s p e d pl.senderBadge)).1 := by rw [replyPush_noDonate_out ns]; rfl
  have m2 : ((), replyPushStep (rxStep t p e d pl.senderBadge) d r) ∈
      (replyPush (Z := Unit) d p r false (rxStep t p e d pl.senderBadge)).1 := by rw [replyPush_noDonate_out nt]; rfl
  exact (replyPush_noDonate_reads_respects aag l d p r false _ _ w.1 w.2 ns nt _ m1 _ m2).2

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), confidentiality **C3b, donation round 1: receiving a plain Send from a sender that has a scheduling context**
(no donation: the sender simply resumes with its own context, `canDonate` only matters for Calls). After the register transfer the
sender's refill test (`ifSporadicCurScAssertRefillUnblockCheck`) is a no-op, the sender runs and `possibleSwitchTo` enqueues it
(`ConfSwitch`). The sender is readable (the partner of a readable endpoint).

**Scope preconditions ([S], fields of `RecvScHead`)**: `quiet` = `NoSwitch` (removal line not yet set); `ctx`'s non-sporadic
context (**to be removed by `ConfRefill` (deferred, not yet written)**). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendDonate
import Fl4ProofsA64.P4.ConfRecvPartner
import Fl4ProofsA64.P4.ConfCallDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- `SendHead` with the sender's context `sc`; the sender is not the current thread and the Send is not a Call. -/
structure RecvScHead (p e d : ObjRef) (pl : SenderPayload) (sc : ObjRef) (σ : State Unit) : Prop extends
    SendHeadG p e d pl (some sc) σ where
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scSporadic = false
  quiet : NoSwitch σ
  dcur : d ≠ σ.curThread
  notCall : pl.senderIsCall = false

theorem receiveIpc_sc_out {p e d sc : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : RecvScHead p e d pl sc σ)
    (badge : Badge) (R : CapRights) (block : Bool) :
    receiveIpc (Z := Unit) p (.endpointCap e badge R) block .nullCap σ =
      ({((), runSwStep (rxStep σ p e d pl.senderBadge) d (tcbAt (rxStep σ p e d pl.senderBadge) d))}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨c, n, hsc, hsp⟩ := h.ctx
  have f := recv_facts_g h.toSendHeadG
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨x2, hx2, hxs, hf⟩ := f.sender
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have et : tcbAt (rxStep σ p e d pl.senderBadge) d = x2 := by simp only [tcbAt, hx2]
  have pc : sc ≠ p := fun e' => by rw [e', hkr] at hsc; cases hsc
  have ec : sc ≠ e := fun e' => by rw [e', hq] at hsc; cases hsc
  have hsc1 : (rxStep σ p e d pl.senderBadge).kheap sc = some (.schedContext c n) := (f.rest sc pc ec).trans hsc
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (rxStep σ p e d pl.senderBadge) =
      ({(some sc, rxStep σ p e d pl.senderBadge)}, False) := by rw [getTcbObjRef_eq hx2, hxs]
  have ft : threadGet (Z := Unit) Tcb.tcbFault d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  have hdc : d ≠ (rxStep σ p e d pl.senderBadge).curThread := h.dcur
  have hq1 : NoSwitch (rxStep σ p e d pl.senderBadge) := h.quiet
  have kd : (updK (rxStep σ p e d pl.senderBadge) d (.tcb { x2 with tcbState := .running })).kheap d =
      some (.tcb { x2 with tcbState := .running }) := by rw [updK_kheap, Function.update_self]
  rw [receiveIpc_eq_after_null h.unbound hkr hq]
  simp only [recvAfterC]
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
      ({(some sc, rxStep σ p e d pl.senderBadge)}, False) from sc1)]
  refine (nd_bind_one (ifSporadicAssert_nop hsc1 hsp) _).trans ?_
  rw [nd_bind_one (show threadGet (Z := Unit) Tcb.tcbFault (the (d :: q).head?) (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) from ft)]
  rw [if_neg (by simp [h.notCall])]
  rw [nd_bind_one (show setThreadState (Z := Unit) (the (d :: q).head?) .running (rxStep σ p e d pl.senderBadge) =
    ({((), updK (rxStep σ p e d pl.senderBadge) d (.tcb { x2 with tcbState := .running }))}, False) from setRun_eq hx2 hdc)]
  refine (possibleSwitchTo_eq (target := d) kd hq1).trans ?_
  rw [et]
  rfl

/-- **Receiving a plain Send from a sender with a scheduling context respects reads** (registers only; `NoSwitch`, non-sporadic
context). -/
theorem receiveIpc_sc_reads_respects (aag : PASA L) (l : L) (p e d sc : ObjRef) (pl : SenderPayload) (hd : aag.canRead d)
    (badge : Badge) (R : CapRights) (block : Bool) :
    ReadsRespects aag l (RecvScHead p e d pl sc) (receiveIpc p (.endpointCap e badge R) block .nullCap : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l
    (fun σ => runSwStep (rxStep σ p e d pl.senderBadge) d (tcbAt (rxStep σ p e d pl.senderBadge) d))
    (fun σ h => congrArg Prod.fst (receiveIpc_sc_out h badge R block)) (fun s t hI hA hs ht => ?_)
  have w := recv_equiv_g hd hI hA hs.toSendHeadG ht.toSendHeadG
  obtain ⟨x, hx, -⟩ := (recv_facts_g hs.toSendHeadG).sender
  obtain ⟨y, hy, -⟩ := (recv_facts_g ht.toSendHeadG).sender
  have ex : tcbAt (rxStep s p e d pl.senderBadge) d = x := by simp only [tcbAt, hx]
  have ey : tcbAt (rxStep t p e d pl.senderBadge) d = y := by simp only [tcbAt, hy]
  rw [ex, ey]
  exact runSw_equiv w.1 w.2 hd hx hy

/-! ### Receiving a Call that donates -/

/-- A waiting Call from a sender `d` that owns the context `sc` (not sporadic, empty reply stack), with a free Reply object `r`;
the receiver `p` has no context. -/
structure DonRecvCall (p e d r : ObjRef) (pl : SenderPayload) (sc : ObjRef) (σ : State Unit) : Prop extends
    SendHeadG p e d pl (some sc) σ where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scTcb = some d ∧ c.scSporadic = false ∧ StackOk r c σ
  calleeNoSc : ∀ x, σ.kheap p = some (.tcb x) → x.tcbSchedContext = none
  quiet : NoSwitch σ
  isCall : pl.senderIsCall = true
  grant : pl.senderCanGrant = true ∨ pl.senderCanGrantReply = true

/-- The state after receiving the donating Call. -/
def recvDonStep (σ : State Unit) (p e d r : ObjRef) (badge : Badge) (sc : ObjRef) : State Unit :=
  let σ1 := rxStep σ p e d badge
  replyDonStep σ1 d p r sc (scAt σ1 sc).1 (scAt σ1 sc).2 (tcbAt σ1 d) (tcbAt σ1 p) (replyAt σ1 r)

theorem recvDon_facts {p e d r sc : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : DonRecvCall p e d r pl sc σ) :
    ∃ c n xd xp y, (rxStep σ p e d pl.senderBadge).kheap sc = some (.schedContext c n) ∧ c.scTcb = some d ∧
      c.scSporadic = false ∧ StackOk r c (rxStep σ p e d pl.senderBadge) ∧ (rxStep σ p e d pl.senderBadge).kheap d = some (.tcb xd) ∧
      xd.tcbSchedContext = some sc ∧ (rxStep σ p e d pl.senderBadge).kheap p = some (.tcb xp) ∧ xp.tcbSchedContext = none ∧
      (rxStep σ p e d pl.senderBadge).kheap r = some (.reply y) ∧
      recvDonStep σ p e d r pl.senderBadge sc = replyDonStep (rxStep σ p e d pl.senderBadge) d p r sc c n xd xp y := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨c, n, hsc, hcp, hsp, hs⟩ := h.ctx
  obtain ⟨y, hy, -⟩ := h.reply
  have f := recv_facts_g h.toSendHeadG
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  obtain ⟨x2, hx2, hxs, -⟩ := f.sender
  obtain ⟨xp, hxp, hxpsc⟩ := f.recvSc xr hkr
  have rp : r ≠ p := fun c => by rw [c, hkr] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  have pc : sc ≠ p := fun e' => by rw [e', hkr] at hsc; cases hsc
  have ec : sc ≠ e := fun e' => by rw [e', hq] at hsc; cases hsc
  have hsc1 : (rxStep σ p e d pl.senderBadge).kheap sc = some (.schedContext c n) := (f.rest sc pc ec).trans hsc
  have hy1 : (rxStep σ p e d pl.senderBadge).kheap r = some (.reply y) := (f.rest r rp re).trans hy
  have e1 : tcbAt (rxStep σ p e d pl.senderBadge) d = x2 := by simp only [tcbAt, hx2]
  have e2 : tcbAt (rxStep σ p e d pl.senderBadge) p = xp := by simp only [tcbAt, hxp]
  have e3 : replyAt (rxStep σ p e d pl.senderBadge) r = y := by simp only [replyAt, hy1]
  have hsR : StackOk r c (rxStep σ p e d pl.senderBadge) := fun r0 rs h0 => by
    obtain ⟨r0r, y0, hy0⟩ := hs r0 rs h0
    refine ⟨r0r, y0, ?_⟩
    have r0p : r0 ≠ p := fun e' => by rw [e', hkr] at hy0; cases hy0
    have r0e : r0 ≠ e := fun e' => by rw [e', hq] at hy0; cases hy0
    rw [f.rest r0 r0p r0e]; exact hy0
  refine ⟨c, n, x2, xp, y, hsc1, hcp, hsp, hsR, hx2, hxs, hxp, by rw [hxpsc]; exact h.calleeNoSc xr hkr, hy1, ?_⟩
  simp only [recvDonStep, scAt_eq hsc1, e1, e2, e3]

theorem receiveIpc_calldon_out {p e d r sc : ObjRef} {pl : SenderPayload} {σ : State Unit} (h : DonRecvCall p e d r pl sc σ)
    (badge : Badge) (R m : CapRights) (block : Bool) :
    receiveIpc (Z := Unit) p (.endpointCap e badge R) block (.replyCap r m) σ = ({((), recvDonStep σ p e d r pl.senderBadge sc)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  have f := recv_facts_g h.toSendHeadG
  obtain ⟨x1, hx1, hst⟩ := f.state
  obtain ⟨c, n, xd, xp, y, hsc1, hcp, hsp, hs, hxd, hxds, hxp, hxps, hy1, es⟩ := recvDon_facts h
  obtain ⟨y0, hy, hfree⟩ := h.reply
  obtain ⟨x2, hx2, -, hf⟩ := f.sender
  obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
  have hdp : d ≠ p := h.xfer.1
  have rt : getReplyTcb (Z := Unit) r σ = ({(none, σ)}, False) := by rw [← hfree]; exact getReplyTcb_eq hy
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (rxStep σ p e d pl.senderBadge) =
      ({(some sc, rxStep σ p e d pl.senderBadge)}, False) := by rw [getTcbObjRef_eq hxd, hxds]
  have ft : threadGet (Z := Unit) Tcb.tcbFault d (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) := by rw [← hf]; exact threadGet_eq _ hx2
  have push := replyPush_don_eq hxd hxds hxp hxps hy1 hsc1 hcp hs hdp h.quiet
  rw [es]
  rw [receiveIpc_eq_after_reply h.unbound hkr hq rt]
  simp only [recvAfterC]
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
      ({(some sc, rxStep σ p e d pl.senderBadge)}, False) from sc1)]
  refine (nd_bind_one (ifSporadicAssert_nop hsc1 hsp) _).trans ?_
  rw [nd_bind_one (show threadGet (Z := Unit) Tcb.tcbFault (the (d :: q).head?) (rxStep σ p e d pl.senderBadge) =
      ({(none, rxStep σ p e d pl.senderBadge)}, False) from ft)]
  rw [if_pos (Or.inl h.isCall), if_pos ⟨h.grant, Option.some_ne_none r⟩]
  rw [nd_bind_one (show getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (the (d :: q).head?) (rxStep σ p e d pl.senderBadge) =
      ({(some sc, rxStep σ p e d pl.senderBadge)}, False) from sc1)]
  simp only [nd_pure_bind']
  exact (show ∀ b : Bool, b = true → replyPush (Z := Unit) d p r b (rxStep σ p e d pl.senderBadge) =
    ({((), replyDonStep (rxStep σ p e d pl.senderBadge) d p r sc c n xd xp y)}, False) from
      fun b hb => by rw [hb]; exact push) _ (by simp)

/-- **Receiving a Call that donates its context respects reads** (registers only, free Reply object; `NoSwitch`, non-sporadic
context; the context `sc` is readable, so both runs have the same reply stack). -/
theorem receiveIpc_calldon_reads_respects (aag : PASA L) (l : L) (p e d r sc : ObjRef) (pl : SenderPayload) (hd : aag.canRead d)
    (hscr : aag.canRead sc) (badge : Badge) (R m : CapRights) (block : Bool) :
    ReadsRespects aag l (DonRecvCall p e d r pl sc)
      (receiveIpc p (.endpointCap e badge R) block (.replyCap r m) : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => recvDonStep σ p e d r pl.senderBadge sc)
    (fun σ h => congrArg Prod.fst (receiveIpc_calldon_out h badge R m block)) (fun s t hI hA hs ht => ?_)
  have w := recv_equiv_g hd hI hA hs.toSendHeadG ht.toSendHeadG
  obtain ⟨c, n, xd, xp, y, hsc, -, -, hks, hd1, -, hp1, -, hy1, es⟩ := recvDon_facts hs
  obtain ⟨c', n', xd', xp', y', hsc', -, -, hkt, hd1', -, hp1', -, hy1', et⟩ := recvDon_facts ht
  rw [es, et]
  exact replyDonStep_equiv w.1 w.2 hd hscr hs.toSendHeadG.xfer.1 hd1 hd1' hp1 hp1' hy1 hy1' hsc hsc' hks hkt

end

end Fl4ProofsA64.P4

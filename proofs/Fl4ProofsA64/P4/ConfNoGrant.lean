/-
P4 (DESIGN.md §9), confidentiality **C3b, a Call without Grant or GrantReply to a waiting receiver** (l4v `send_ipc`, the arm
`set_thread_state thread Inactive` of `if (can_grant ∨ can_grant_reply) ∧ reply ≠ None`): the sender is made inactive instead of
pushing onto the Reply stack, then the receiver runs. Two receivers:

* `sendIpc_nogrant_plain_reads_respects`: the receiver has no Reply object (`RecvHead … none`);
* `sendIpc_nogrant_linked_reads_respects`: its Reply object `r` links it (`CallHead`), unlinked first.

This removes the `hg : call = true → cg ∨ cgr` premise of `ConfSendTop`. No donation, register transfer only, as in `ConfSendPartner`.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendPartner

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- The sender goes inactive, then the receiver runs. -/
def inactStep (σ : State Unit) (p d : ObjRef) : State Unit := runStep (blockStep σ p (tcbAt σ p) .inactive) d

theorem inactStep_equiv {aag : PASA L} {l : L} {s t : State Unit} {p d : ObjRef} (pd : p ≠ d) (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hps : ∃ x, s.kheap p = some (.tcb x)) (hpt : ∃ x, t.kheap p = some (.tcb x))
    (hds : ∃ x, s.kheap d = some (.tcb x)) (hdt : ∃ x, t.kheap d = some (.tcb x)) :
    ReadsEquiv aag (inactStep s p d) (inactStep t p d) ∧ AffectsEquiv aag l (inactStep s p d) (inactStep t p d) := by
  obtain ⟨x, hx⟩ := hps
  obtain ⟨y, hy⟩ := hpt
  obtain ⟨u, hu⟩ := hds
  obtain ⟨v, hv⟩ := hdt
  have e1 : tcbAt s p = x := by simp only [tcbAt, hx]
  have e2 : tcbAt t p = y := by simp only [tcbAt, hy]
  have w := blockStep_equiv hI hA .inactive hx hy
  unfold inactStep
  rw [e1, e2]
  refine runStep_equiv w.1 w.2 ⟨u, ?_⟩ ⟨v, ?_⟩
  · rw [blockStep_kheap, Function.update_of_ne pd.symm, hu]
  · rw [blockStep_kheap, Function.update_of_ne pd.symm, hv]

/-- The tail of the no-grant arm, from a state `σ1` where the sender `p` (no fault) and receiver `d` (no scheduling context) are TCBs. -/
theorem inact_tail {σ1 : State Unit} {p d : ObjRef} (pd : p ≠ d) {yp xd : Tcb} (hyp : σ1.kheap p = some (.tcb yp))
    (hxd : σ1.kheap d = some (.tcb xd)) (hsc : xd.tcbSchedContext = none) :
    ((setThreadState (Z := Unit) p .inactive >>= fun _ => setThreadState (Z := Unit) d .running >>= fun _ =>
      getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d >>= fun destSc => ifSporadicCurScTestRefillUnblockCheck destSc >>= fun _ =>
      possibleSwitchTo d : SMonad Unit Unit) σ1) = ({((), inactStep σ1 p d)}, False) := by
  have e1 : tcbAt σ1 p = yp := by simp only [tcbAt, hyp]
  have inact := setThreadState_unsched_eq (ts := .inactive) hyp (Or.inl rfl)
  have hd2 : (blockStep σ1 p yp .inactive).kheap d = some (.tcb xd) := by
    rw [blockStep_kheap, Function.update_of_ne pd.symm, hxd]
  have et : tcbAt (blockStep σ1 p yp .inactive) d = xd := by simp only [tcbAt, hd2]
  have run : setThreadState (Z := Unit) d .running (blockStep σ1 p yp .inactive) =
      ({((), inactStep σ1 p d)}, False) := by
    unfold inactStep runStep; rw [e1, et]; exact setThreadState_unsched_eq hd2 (Or.inr hsc)
  have kd : (inactStep σ1 p d).kheap d = some (.tcb { xd with tcbState := .running }) := by
    unfold inactStep runStep; rw [e1, et, blockStep_kheap, Function.update_self]
  have sc2 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (inactStep σ1 p d) = ({(none, inactStep σ1 p d)}, False) := by
    rw [← hsc]; exact threadGet_eq (x := { xd with tcbState := .running }) _ kd
  have sw : possibleSwitchTo (Z := Unit) d (inactStep σ1 p d) = ({((), inactStep σ1 p d)}, False) := by
    unfold possibleSwitchTo
    rw [nd_bind_one sc2, nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun c => c.1 rfl)]
    rfl
  rw [nd_bind_one inact, nd_bind_one run, nd_bind_one sc2]
  refine (nd_pure_bind' () _ _).trans ?_
  exact sw

/-! ### Receiver without a Reply object -/

theorem nogrant_xfer_facts {p e d : ObjRef} {cg : Bool} {r : Option ObjRef} {σ : State Unit} (h : RecvHead p e d cg r σ)
    (badge : Badge) :
    p ≠ d ∧ (∃ y, (xferStep σ p e d badge).kheap p = some (.tcb y) ∧ y.tcbFault = none) ∧
      ∃ x, (xferStep σ p e d badge).kheap d = some (.tcb x) ∧ x.tcbSchedContext = none := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨pd, ys, -, hys, -, hfs, -⟩ := h.xfer
  have ha := (prefix_facts h badge).2.2.2.2
  obtain ⟨x2, hx2, -, hsc⟩ := ha.dest
  have pe : p ≠ e := fun c => by rw [c, hq] at hys; simp at hys
  exact ⟨pd, ⟨ys, (ha.rest p pd pe).trans hys, hfs⟩, x2, hx2, hsc⟩

theorem sendIpc_nogrant_plain_out {p e d : ObjRef} {σ : State Unit} (h : RecvHead p e d false none σ) (block : Bool)
    (badge : Badge) :
    sendIpc (Z := Unit) block true badge false false false p e σ =
      ({((), inactStep (xferStep σ p e d badge) p d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, -, ⟨x1, hx1, pl, hst⟩, hx, ha⟩ := prefix_facts h badge
  obtain ⟨pd, ⟨y, hy, hfy⟩, x2, hx2, hsc⟩ := nogrant_xfer_facts h badge
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (xferStep σ p e d badge) =
      ({(none, xferStep σ p e d badge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := Unit) Tcb.tcbFault p (xferStep σ p e d badge) = ({(none, xferStep σ p e d badge)}, False) := by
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
  exact inact_tail pd hy hx2 hsc

/-- **A Call without Grant / GrantReply to a waiting receiver with no Reply object respects reads.** -/
theorem sendIpc_nogrant_plain_reads_respects (aag : PASA L) (l : L) (p e d : ObjRef) (hp : aag.canRead p) (block : Bool)
    (badge : Badge) :
    ReadsRespects aag l (RecvHead p e d false none) (sendIpc block true badge false false false p e : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => inactStep (xferStep σ p e d badge) p d)
    (fun σ h => congrArg Prod.fst (sendIpc_nogrant_plain_out h block badge)) (fun s t hI hA hs ht => ?_)
  have w := prefix_equiv hp hI hA hs ht badge
  obtain ⟨pd, ⟨y, hy, -⟩, x, hx, -⟩ := nogrant_xfer_facts hs badge
  obtain ⟨-, ⟨y', hy', -⟩, x', hx', -⟩ := nogrant_xfer_facts ht badge
  exact inactStep_equiv pd w.1 w.2 ⟨y, hy⟩ ⟨y', hy'⟩ ⟨x, hx⟩ ⟨x', hx'⟩

/-! ### Receiver linked to its Reply object -/

theorem unlink_equiv {aag : PASA L} {l : L} {p e d r : ObjRef} {cg : Bool} {s t : State Unit} (badge : Badge)
    (w : ReadsEquiv aag (xferStep s p e d badge) (xferStep t p e d badge) ∧
      AffectsEquiv aag l (xferStep s p e d badge) (xferStep t p e d badge))
    (hs : CallHead p e d r cg s) (ht : CallHead p e d r cg t) :
    ReadsEquiv aag (unlinkStep (xferStep s p e d badge) d r) (unlinkStep (xferStep t p e d badge) d r) ∧
      AffectsEquiv aag l (unlinkStep (xferStep s p e d badge) d r) (unlinkStep (xferStep t p e d badge) d r) := by
  have side : ∀ σ : State Unit, CallHead p e d r cg σ → ∃ x y, (xferStep σ p e d badge).kheap d = some (.tcb x) ∧
      (xferStep σ p e d badge).kheap r = some (.reply y) ∧ r ≠ d := fun σ h => by
    obtain ⟨q, hq⟩ := h.ep
    obtain ⟨y, hy, -⟩ := h.reply
    have ha := (prefix_facts h.toRecvHead badge).2.2.2.2
    obtain ⟨x, hx, -⟩ := ha.dest
    have rd : r ≠ d := fun c => by
      obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
      rw [c, hkr] at hy; simp at hy
    have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
    exact ⟨x, y, hx, (ha.rest r rd re).trans hy, rd⟩
  obtain ⟨x, y, hx, hy, rd⟩ := side s hs
  obtain ⟨x', y', hx', hy', -⟩ := side t ht
  have wr := write2_equiv w.1 w.2 r (NonArch.reply { y with replyTcb := none })
    (NonArch.reply { y' with replyTcb := none }) fun h => by
      have c := kheap_eq_of_obs w.1 w.2 h
      rw [hy, hy'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have e1 : replyAt (xferStep s p e d badge) r = y := by simp only [replyAt, hy]
  have e2 : replyAt (xferStep t p e d badge) r = y' := by simp only [replyAt, hy']
  have e3 : tcbAt (xferStep s p e d badge) d = x := by simp only [tcbAt, hx]
  have e4 : tcbAt (xferStep t p e d badge) d = x' := by simp only [tcbAt, hx']
  unfold unlinkStep
  rw [e1, e2, e3, e4]
  exact blockStep_equiv wr.1 wr.2 .inactive (by rw [updK_kheap, Function.update_of_ne rd.symm, hx])
    (by rw [updK_kheap, Function.update_of_ne rd.symm, hx'])

/-- The sender and the receiver after the unlink. -/
theorem unlink_facts {p e d r : ObjRef} {cg : Bool} {σ : State Unit} (h : CallHead p e d r cg σ) (badge : Badge) :
    (∃ y, (unlinkStep (xferStep σ p e d badge) d r).kheap p = some (.tcb y) ∧ y.tcbFault = none) ∧
      ∃ x, (unlinkStep (xferStep σ p e d badge) d r).kheap d = some (.tcb x) ∧ x.tcbSchedContext = none := by
  obtain ⟨pd, ⟨ys, hys, hfs⟩, x2, hx2, hsc⟩ := nogrant_xfer_facts h.toRecvHead badge
  have rp : r ≠ p := fun c => by
    obtain ⟨y, hy, -⟩ := h.reply
    obtain ⟨-, ys', -, hys', -⟩ := h.xfer
    rw [c, hys'] at hy; simp at hy
  refine ⟨⟨ys, ?_, hfs⟩, { tcbAt (xferStep σ p e d badge) d with tcbState := .inactive }, ?_, ?_⟩
  · unfold unlinkStep
    rw [blockStep_kheap, Function.update_of_ne pd, updK_kheap, Function.update_of_ne rp.symm]
    exact hys
  · unfold unlinkStep; rw [blockStep_kheap, Function.update_self]
  · simp only [tcbAt, hx2, hsc]

theorem sendIpc_nogrant_linked_out {p e d r : ObjRef} {σ : State Unit} (h : CallHead p e d r false σ) (block : Bool)
    (badge : Badge) :
    sendIpc (Z := Unit) block true badge false false false p e σ =
      ({((), inactStep (unlinkStep (xferStep σ p e d badge) d r) p d)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, -, ⟨x1, hx1, pl, hst⟩, hx, ha⟩ := prefix_facts h.toRecvHead badge
  obtain ⟨pd, -, x2, hx2, hsc⟩ := nogrant_xfer_facts h.toRecvHead badge
  obtain ⟨hul, -⟩ := call_facts h badge
  obtain ⟨⟨y, hy, hfy⟩, x4, hx4, hsc4⟩ := unlink_facts h badge
  have sc1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext d (unlinkStep (xferStep σ p e d badge) d r) =
      ({(none, unlinkStep (xferStep σ p e d badge) d r)}, False) := by
    rw [← hsc4]; exact threadGet_eq _ hx4
  have ft : threadGet (Z := Unit) Tcb.tcbFault p (unlinkStep (xferStep σ p e d badge) d r) =
      ({(none, unlinkStep (xferStep σ p e d badge) d r)}, False) := by
    rw [← hfy]; exact threadGet_eq _ hy
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_bind_one (show NonDet.maybeM (fun r' => replyUnlinkTcb (Z := Unit) d r') (some r)
    (xferStep σ p e d badge) = ({((), unlinkStep (xferStep σ p e d badge) d r)}, False) from hul) _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one ft]
  rw [if_pos (Or.inl trivial), if_neg (fun c => by rcases c with ⟨c | c, -⟩ <;> exact Bool.noConfusion c)]
  exact inact_tail pd hy hx4 hsc4

/-- **A Call without Grant / GrantReply to a waiting receiver linked to a Reply object respects reads.** -/
theorem sendIpc_nogrant_linked_reads_respects (aag : PASA L) (l : L) (p e d r : ObjRef) (hp : aag.canRead p) (block : Bool)
    (badge : Badge) :
    ReadsRespects aag l (CallHead p e d r false) (sendIpc block true badge false false false p e : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => inactStep (unlinkStep (xferStep σ p e d badge) d r) p d)
    (fun σ h => congrArg Prod.fst (sendIpc_nogrant_linked_out h block badge)) (fun s t hI hA hs ht => ?_)
  have w := prefix_equiv hp hI hA hs.toRecvHead ht.toRecvHead badge
  have u := unlink_equiv badge w hs ht
  obtain ⟨pd, -, -⟩ := nogrant_xfer_facts hs.toRecvHead badge
  obtain ⟨⟨y, hy, -⟩, x, hx, -⟩ := unlink_facts hs badge
  obtain ⟨⟨y', hy', -⟩, x', hx', -⟩ := unlink_facts ht badge
  exact inactStep_equiv pd u.1 u.2 ⟨y, hy⟩ ⟨y', hy'⟩ ⟨x, hx⟩ ⟨x', hx'⟩

end

end Fl4ProofsA64.P4

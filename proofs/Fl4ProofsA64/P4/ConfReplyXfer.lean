/-
P4 (DESIGN.md §9), confidentiality **C3d, the Reply invocation, plain arm** (`doReplyTransfer sender reply grant`, l4v
`do_reply_transfer_reads_respects`): the caller `d` is blocked on the Reply object `r` (which no scheduling context's stack holds, so
`replyRemove` is `replyUnlinkTcb` alone), has no scheduling context and no fault; the reply message (registers only) goes to `d`
(`doIpcTransfer … none`), `d` runs. With no scheduling context nothing is scheduled. The sender `p` and the caller `d` are readable.

**Scope preconditions ([S], fields of `ReplyHead`)**: `unbound` (no stack holds `r`: the invariant `valid_replies`, here a
state fact), `dcur` (the caller is not the current thread). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfCallDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- `scWithReply` is the context that holds the reply (`valid_replies`: at most one), l4v `the_pred_option`. -/
theorem scWithReply_pin {σ : State Unit} {r p : ObjRef}
    (h : ∀ q, (∃ y n, σ.kheap q = some (.schedContext y n) ∧ r ∈ y.scReplies) ↔ q = p) : scWithReply r σ = some p := by
  unfold scWithReply partialInv
  split_ifs with hu
  · congr 1
    have hs : (fun y => decide (∃ sc n, σ.kheap y = some (.schedContext sc n) ∧ r ∈ sc.scReplies)) (The fun y =>
        decide (∃ sc n, σ.kheap y = some (.schedContext sc n) ∧ r ∈ sc.scReplies) = true) = true := by
      unfold The; rw [dif_pos hu]; exact (Classical.choose_spec hu).1
    exact (h _).1 (of_decide_eq_true hs)
  · exact absurd ⟨p, decide_eq_true ((h p).2 rfl), fun q hq => (h q).1 (of_decide_eq_true hq)⟩ hu

theorem scWithReply_none' {σ : State Unit} {r : ObjRef}
    (h : ∀ q y n, σ.kheap q = some (.schedContext y n) → r ∉ y.scReplies) : scWithReply r σ = none := by
  unfold scWithReply partialInv
  split_ifs with hu
  · obtain ⟨q, hq, -⟩ := hu
    obtain ⟨y, n, hk, hm⟩ := of_decide_eq_true hq
    exact absurd hm (h q y n hk)
  · rfl

/-- `reply_unlink_tcb t r` of a caller blocked on the Reply object. -/
theorem replyUnlinkTcb_reply_eq {σ : State Unit} {t r : ObjRef} {xr : Reply} {x : Tcb}
    (hkr : σ.kheap r = some (.reply xr)) (hback : xr.replyTcb = some t) (hkt : σ.kheap t = some (.tcb x))
    (hst : x.tcbState = .blockedOnReply r) :
    replyUnlinkTcb (Z := Unit) t r σ = ({((), stsAct (updK (updK σ r (.reply { xr with replyTcb := none })) t
      (.tcb { x with tcbState := .inactive })) t)}, False) := by
  have hrt : r ≠ t := by intro h; rw [h, hkt] at hkr; cases hkr
  have hkt' : (updK σ r (.reply { xr with replyTcb := none })).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hrt.symm, hkt]
  unfold replyUnlinkTcb
  rw [nd_bind_one (getReply_eq hkr), nd_bind_one (assert_true hback σ), nd_bind_one (getThreadState_eq hkt),
    nd_bind_one (assert_true (Or.inl hst) σ), nd_bind_one (setReplyTcb_eq none hkr)]
  exact setThreadState_eq .inactive hkt'

theorem ifSporadic_none_nop {σ : State Unit} :
    ifSporadicCurScTestRefillUnblockCheck (Z := Unit) none σ = ({((), σ)}, False) := by
  unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck
  simp only [NonDet.maybeM]
  rfl

theorem ifSporadic_none_pure :
    (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) none : SMonad Unit Unit) = pure () := funext fun _ => ifSporadic_none_nop

theorem runStep_ne {σ : State Unit} {d : ObjRef} (h : d ≠ σ.curThread) :
    runStep σ d = updK σ d (.tcb { tcbAt σ d with tcbState := .running }) := by
  unfold runStep blockStep
  rw [if_neg (fun c => h c.1)]

/-- A Reply to a caller without a scheduling context: the Reply object is on no stack. -/
structure ReplyHead (p r d : ObjRef) (grant : Bool) (σ : State Unit) : Prop where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d
  caller : ∃ x, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ x.tcbSchedContext = none ∧ x.tcbFault = none
  unbound : ∀ q y n, σ.kheap q = some (.schedContext y n) → r ∉ y.scReplies
  xfer : TransferRegsPre p d grant (unlinkStep σ d r)
  dcur : d ≠ σ.curThread

/-- The state after the plain Reply. -/
def replyPlainStep (σ : State Unit) (p r d : ObjRef) : State Unit :=
  runStep (updK (unlinkStep σ d r) d (xferObj p d 0 (unlinkStep σ d r))) d

theorem unlinkStep_facts {σ : State Unit} {r d : ObjRef} {y : Reply} {x : Tcb} (hy : σ.kheap r = some (.reply y))
    (hx : σ.kheap d = some (.tcb x)) :
    unlinkStep σ d r = blockStep (updK σ r (.reply { y with replyTcb := none })) d x .inactive := by
  have er : replyAt σ r = y := by simp only [replyAt, hy]
  have et : tcbAt σ d = x := by simp only [tcbAt, hx]
  unfold unlinkStep
  rw [er, et]

theorem doReplyTransfer_plain_out {p r d : ObjRef} {g : Bool} {σ : State Unit} (h : ReplyHead p r d g σ) :
    doReplyTransfer (Z := Unit) p r g σ = ({((), replyPlainStep σ p r d)}, False) := by
  obtain ⟨y, hy, hback⟩ := h.reply
  obtain ⟨x, hx, hst, hnsc, hf⟩ := h.caller
  have rd : r ≠ d := by intro e; rw [e, hx] at hy; cases hy
  have e1 : replyUnlinkTcb (Z := Unit) d r σ = ({((), unlinkStep σ d r)}, False) := by
    rw [replyUnlinkTcb_reply_eq hy hback hx hst, stsAct_unsched (ts := .inactive) (Or.inl rfl), unlinkStep_facts hy hx]
  have d1 : (unlinkStep σ d r).kheap d = some (.tcb { x with tcbState := .inactive }) := by
    rw [unlinkStep_facts hy hx, blockStep_kheap, Function.update_self]
  have hcur : (unlinkStep σ d r).curThread = σ.curThread := by
    unfold unlinkStep; rw [blockStep_cur]; rfl
  obtain ⟨xs, xr, hks, hkr, hxe⟩ := doIpcTransfer_regs_eq (σ := unlinkStep σ d r) (snd := p) (rcv := d) none 0 g h.xfer
  have hd2 : (updK (unlinkStep σ d r) d (.tcb (xferTcb xs xr 0))).kheap d = some (.tcb (xferTcb xs xr 0)) := by rw [updK_kheap, Function.update_self]
  have hd2' : d ≠ (updK (unlinkStep σ d r) d (.tcb (xferTcb xs xr 0))).curThread := by
    show d ≠ (unlinkStep σ d r).curThread
    rw [hcur]; exact h.dcur
  have et2 : tcbAt (updK (unlinkStep σ d r) d (.tcb (xferTcb xs xr 0))) d = xferTcb xs xr 0 := by simp only [tcbAt, hd2]
  have exo : xferObj p d 0 (unlinkStep σ d r) = .tcb (xferTcb xs xr 0) := by
    unfold xferObj tcbOf; rw [hks, hkr]; rfl
  have hrr : replyRemove (Z := Unit) d r σ = ({((), unlinkStep σ d r)}, False) := by
    unfold replyRemove
    rw [nd_bind_one (getReply_eq hy), nd_bind_one (assert_true hback σ),
      nd_bind_one (show NonDet.gets (scWithReply r) σ = ({(none, σ)}, False) by
        rw [← scWithReply_none' h.unbound]; rfl)]
    dsimp only
    exact e1
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq hy), hback]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getThreadState_eq hx), hst]
  dsimp only
  rw [nd_bind_one (assert_true rfl σ)]
  rw [nd_bind_one hrr]
  rw [nd_bind_one (getTcbObjRef_eq d1)]
  dsimp only
  rw [hnsc, ifSporadic_none_pure, nd_pure_bind', nd_bind_one (threadGet_eq _ d1)]
  dsimp only
  rw [hf]
  dsimp only
  rw [nd_bind_one hxe, nd_bind_one (setRun_eq hd2 hd2'), et2]
  simp only [nd_pure_bind']
  have hxr : xr = { x with tcbState := .inactive } := by
    have := d1.symm.trans hkr
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at this
    exact this.symm
  have hsc0 : (xferTcb xs xr 0).tcbSchedContext = none := by rw [(xferTcb_keep xs xr 0).2, hxr]; exact hnsc
  have k3 : (updK (updK (unlinkStep σ d r) d (.tcb (xferTcb xs xr 0))) d
      (.tcb { xferTcb xs xr 0 with tcbState := .running })).kheap d = some (.tcb { xferTcb xs xr 0 with tcbState := .running }) :=
    by rw [updK_kheap, Function.update_self]
  rw [nd_bind_one (getTcbObjRef_eq k3), nd_bind_one (getThreadState_eq k3)]
  dsimp only
  unfold NonDet.when
  rw [if_neg (by simp [hsc0])]
  unfold replyPlainStep
  rw [runStep_ne hd2', et2]
  rfl

end

end Fl4ProofsA64.P4

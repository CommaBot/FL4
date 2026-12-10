/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I7: the Reply invocation, plain arm** (port of the A64 `ConfReplyXfer`, l4v
`do_reply_transfer_reads_respects`): the caller `d` is blocked on the Reply object `r`, has no scheduling context and no fault; the
registers-only reply message goes to `d` and `d` runs (`xry_reply_plain_rr`). Also a Reply object with no caller
(`xry_reply_none_rr`). The sender `p` is readable. **[S]** (scope): no scheduling context's stack holds `r`, the caller has no
context, `d` is not the current thread. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendPartnerX2
import Fl4Proofs.P4.ConfIpcEvalScX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xry_scWithReply_none {σ : State DetExt} {r : ObjRef} (h : ∀ q y n, σ.kheap q = some (.schedContext y n) → r ∉ y.scReplies) :
    scWithReply r σ = none := by
  unfold scWithReply partialInv
  split_ifs with hu
  · obtain ⟨q, hq, -⟩ := hu
    obtain ⟨y, n, hk, hm⟩ := of_decide_eq_true hq
    exact absurd hm (h q y n hk)
  · rfl

/-- No thread is linked to the Reply object. -/
def XryNone (r : ObjRef) (σ : State DetExt) : Prop := ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = none

theorem xry_reply_none_rr (aag : PASX L) (l : L) (p r : ObjRef) (g : Bool) :
    ReadsRespectsX aag l (XryNone r) (doReplyTransfer p r g : SMonad DetExt Unit) := by
  refine xix_rr_of_step id (fun σ h => ?_) (fun _ _ hI hA _ _ => ⟨hI, hA⟩)
  obtain ⟨y, hy, hn⟩ := h
  have e : doReplyTransfer (Z := DetExt) p r g σ = ({((), σ)}, False) := by
    unfold doReplyTransfer
    rw [nd_bind_one (getReplyTcb_eq hy), hn]
    simp only [NonDet.maybeM]
    rfl
  exact congrArg Prod.fst e

/-- A Reply to a caller without a scheduling context: the Reply object is on no stack. -/
structure XryHead (p r d : ObjRef) (grant : Bool) (σ : State DetExt) : Prop where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d
  caller : ∃ x, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ x.tcbSchedContext = none ∧ x.tcbFault = none
  unbound : ∀ q y n, σ.kheap q = some (.schedContext y n) → r ∉ y.scReplies
  xfer : xix_RegsPre p d grant (xspUnlink σ d r)
  dcur : d ≠ σ.curThread

/-- The state after the plain Reply: unlink, transfer, run the caller. -/
def xryStep (σ : State DetExt) (p r d : ObjRef) : State DetExt :=
  xspRun (updK (xspUnlink σ d r) d (.tcb (xferTcb (xix_tcbD (xspUnlink σ d r) d) (xix_tcbD (xspUnlink σ d r) p) 0))) d

theorem xry_unlink_eq {σ : State DetExt} {r d : ObjRef} {y : Reply} {x : Tcb} (hy : σ.kheap r = some (.reply y))
    (hx : σ.kheap d = some (.tcb x)) :
    xspUnlink σ d r = xbl_blockStep (updK σ r (.reply { y with replyTcb := none })) d x .inactive := by
  have er : xspReplyD σ r = y := by simp only [xspReplyD, hy]
  unfold xspUnlink
  rw [er, xix_tcbD_eq hx]

theorem xry_unlink_cur (σ : State DetExt) (d r : ObjRef) : (xspUnlink σ d r).curThread = σ.curThread := by
  unfold xspUnlink xbl_blockStep
  split_ifs <;> rfl

theorem xry_reply_plain_out {p r d : ObjRef} {g : Bool} {σ : State DetExt} (h : XryHead p r d g σ) :
    doReplyTransfer (Z := DetExt) p r g σ = ({((), xryStep σ p r d)}, False) := by
  obtain ⟨y, hy, hback⟩ := h.reply
  obtain ⟨x, hx, hst, hnsc, hf⟩ := h.caller
  have rd : r ≠ d := fun e => by rw [e, hx] at hy; cases hy
  have d1 : (xspUnlink σ d r).kheap d = some (.tcb { x with tcbState := .inactive }) := by
    rw [xry_unlink_eq hy hx, xbl_blockStep_kheap, Function.update_self]
  have hcur := xry_unlink_cur σ d r
  have hrr : replyRemove (Z := DetExt) d r σ = ({((), xspUnlink σ d r)}, False) := by
    rw [xry_unlink_eq hy hx]
    exact xsc_replyRemove_none hy hback hx (Or.inl hst) (xry_scWithReply_none h.unbound)
  obtain ⟨xs, xr, hks, hkr, hxe⟩ := xix_regs_eq (σ := xspUnlink σ d r) (snd := p) (rcv := d) none 0 g h.xfer
  have hxr : xr = { x with tcbState := .inactive } := by
    have a := d1.symm.trans hkr
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at a
    exact a.symm
  have hsc0 : (xferTcb xr xs 0).tcbSchedContext = none := by rw [(xsp_xferTcb_keep xr xs 0).2, hxr]; exact hnsc
  have kd : (updK (xspUnlink σ d r) d (.tcb (xferTcb xr xs 0))).kheap d = some (.tcb (xferTcb xr xs 0)) := by
    rw [updK_kheap, Function.update_self]
  have dc : d ≠ (updK (xspUnlink σ d r) d (.tcb (xferTcb xr xs 0))).curThread := by
    show d ≠ (xspUnlink σ d r).curThread
    rw [hcur]; exact h.dcur
  have run : setThreadState (Z := DetExt) d .running (updK (xspUnlink σ d r) d (.tcb (xferTcb xr xs 0))) =
      ({((), updK (updK (xspUnlink σ d r) d (.tcb (xferTcb xr xs 0))) d
        (.tcb { xferTcb xr xs 0 with tcbState := .running }))}, False) := by
    rw [setThreadState_eq _ kd]
    unfold stsAct
    rw [if_neg (fun c => dc c.1)]
  have k3 : (updK (updK (xspUnlink σ d r) d (.tcb (xferTcb xr xs 0))) d
      (.tcb { xferTcb xr xs 0 with tcbState := .running })).kheap d =
      some (.tcb { xferTcb xr xs 0 with tcbState := .running }) := by rw [updK_kheap, Function.update_self]
  have e : xryStep σ p r d = updK (updK (xspUnlink σ d r) d (.tcb (xferTcb xr xs 0))) d
      (.tcb { xferTcb xr xs 0 with tcbState := .running }) := by
    unfold xryStep xspRun
    rw [xix_tcbD_eq hkr, xix_tcbD_eq hks, xix_tcbD_eq kd]
    unfold xbl_blockStep
    rw [if_neg (fun c => dc c.1)]
  have g1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspUnlink σ d r) = ({(none, xspUnlink σ d r)}, False) := by
    rw [← hnsc]; exact threadGet_eq (x := { x with tcbState := .inactive }) _ d1
  have ft : threadGet (Z := DetExt) Tcb.tcbFault d (xspUnlink σ d r) = ({(none, xspUnlink σ d r)}, False) := by
    rw [← hf]; exact threadGet_eq (x := { x with tcbState := .inactive }) _ d1
  have g2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xryStep σ p r d) = ({(none, xryStep σ p r d)}, False) := by
    rw [e, ← hsc0]; exact threadGet_eq (x := { xferTcb xr xs 0 with tcbState := .running }) _ k3
  have st2 : getThreadState (Z := DetExt) d (xryStep σ p r d) = ({(.running, xryStep σ p r d)}, False) := by
    rw [e]; exact getThreadState_eq (x := { xferTcb xr xs 0 with tcbState := .running }) k3
  have nop : ifSporadicCurScTestRefillUnblockCheck (Z := DetExt) none (xspUnlink σ d r) =
      ({((), xspUnlink σ d r)}, False) := rfl
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq hy), hback]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getThreadState_eq hx), hst]
  dsimp only
  rw [nd_bind_one (xsc_assert rfl σ), nd_bind_one hrr, nd_bind_one g1, nd_bind_one nop, nd_bind_one ft]
  dsimp only
  rw [nd_bind_one hxe, nd_bind_one (show setThreadState (Z := DetExt) d .running
    (updK (xspUnlink σ d r) d (.tcb (xferTcb xr xs 0))) = ({((), xryStep σ p r d)}, False) by rw [e]; exact run),
    nd_bind_one g2, nd_bind_one st2]
  unfold NonDet.when
  rw [if_neg (fun c => c.1 rfl)]
  rfl

/-- **The plain Reply respects reads.** -/
theorem xry_reply_plain_rr (aag : PASX L) (l : L) (p r d : ObjRef) (g : Bool) (hp : aag.canRead p) :
    ReadsRespectsX aag l (XryHead p r d g) (doReplyTransfer p r g : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xryStep σ p r d) (fun σ h => congrArg Prod.fst (xry_reply_plain_out h))
    (fun s t hI hA hs ht => ?_)
  obtain ⟨ys, hys, -⟩ := hs.reply
  obtain ⟨yt, hyt, -⟩ := ht.reply
  obtain ⟨xs, hxs, -⟩ := hs.caller
  obtain ⟨xt, hxt, -⟩ := ht.caller
  have rds : r ≠ d := fun e => by have a := hys; rw [e, hxs] at a; cases a
  have w := xbl_write2 hI hA r (a := .reply { ys with replyTcb := none }) (b := .reply { yt with replyTcb := none })
    trivial trivial fun h => by
      have c := xix_kheap_eq hI hA h
      rw [hys, hyt] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have U : ReadsEquivX aag (xspUnlink s d r) (xspUnlink t d r) ∧ AffectsEquivX aag l (xspUnlink s d r) (xspUnlink t d r) := by
    rw [xry_unlink_eq hys hxs, xry_unlink_eq hyt hxt]
    exact xbl_blockStep_equiv w.1 w.2 .inactive (by rw [updK_kheap, Function.update_of_ne rds.symm]; exact hxs)
      (by rw [updK_kheap, Function.update_of_ne rds.symm]; exact hxt)
  have m : ∀ σ, XryHead p r d g σ → ((), updK (xspUnlink σ d r) d
      (.tcb (xferTcb (xix_tcbD (xspUnlink σ d r) d) (xix_tcbD (xspUnlink σ d r) p) 0))) ∈
      (doIpcTransfer (Z := DetExt) p none 0 g d (xspUnlink σ d r)).1 := by
    intro σ h
    obtain ⟨a, b, ha, hb, e⟩ := xix_regs_eq (σ := xspUnlink σ d r) (snd := p) (rcv := d) none 0 g h.xfer
    rw [e, xix_tcbD_eq hb, xix_tcbD_eq ha]; rfl
  have T := (xix_rr_regs aag l p d none 0 g hp _ _ U.1 U.2 hs.xfer ht.xfer _ (m s hs) _ (m t ht)).2
  have kd : ∀ (u : State DetExt) (o : KernelObject), (updK u d o).kheap d = some o := fun u o => by
    rw [updK_kheap, Function.update_self]
  unfold xryStep
  exact xsp_run_equiv T.1 T.2 ⟨_, kd _ _⟩ ⟨_, kd _ _⟩

end

end Fl4Proofs.P4

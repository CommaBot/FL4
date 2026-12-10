/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: a Call to a waiting receiver, no donation** (port of the A64
`ConfReplyPush` and the Call half of `ConfSendPartner`): `xsp_replyPush_rr` (`replyPush` without donation) and
`xsp_sendIpc_call_rr` (Call with Grant or GrantReply to a receiver with a Reply object and no scheduling context,
registers-only transfer). The sender must be readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendPartnerX1
import Fl4Proofs.P4.ConfIpcEvalScX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The Reply object at `r`, or the default. -/
def xspReplyD (σ : State DetExt) (r : ObjRef) : Reply :=
  match σ.kheap r with
  | some (.reply y) => y
  | _ => { replyTcb := none, replySc := none }

/-- Caller, callee and Reply object exist, and the push does not donate a scheduling context. -/
structure xsp_NoDonate (caller callee r : ObjRef) (canDonate : Bool) (σ : State DetExt) : Prop where
  hasCaller : ∃ x, σ.kheap caller = some (.tcb x)
  hasCallee : ∃ x, σ.kheap callee = some (.tcb x)
  hasReply : ∃ y, σ.kheap r = some (.reply y)
  noDonate : ¬ ((xix_tcbD σ caller).tcbSchedContext ≠ none ∧ (xix_tcbD σ callee).tcbSchedContext = none ∧ canDonate = true)

def xspPush (σ : State DetExt) (caller r : ObjRef) : State DetExt :=
  xbl_blockStep (updK σ r (.reply { xspReplyD σ r with replyTcb := some caller })) caller (xix_tcbD σ caller) (.blockedOnReply r)

theorem xsp_replyPush_out {caller callee r : ObjRef} {cd : Bool} {σ : State DetExt}
    (h : xsp_NoDonate caller callee r cd σ) :
    replyPush (Z := DetExt) caller callee r cd σ = ({((), xspPush σ caller r)}, False) := by
  obtain ⟨x, hx⟩ := h.hasCaller
  obtain ⟨z, hz⟩ := h.hasCallee
  obtain ⟨y, hy⟩ := h.hasReply
  have ex : xix_tcbD σ caller = x := xix_tcbD_eq hx
  have ez : xix_tcbD σ callee = z := xix_tcbD_eq hz
  have ey : xspReplyD σ r = y := by simp only [xspReplyD, hy]
  have nd := h.noDonate
  rw [ex, ez] at nd
  have cr : caller ≠ r := fun c => by rw [c, hy] at hx; simp at hx
  have k : (updK σ r (.reply (replyTcbUpdate (fun _ => some caller) y))).kheap caller = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne cr, hx]
  unfold replyPush xspPush
  rw [ex, ey,
    nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext caller σ = ({(x.tcbSchedContext, σ)}, False) from
      threadGet_eq _ hx),
    nd_bind_one (show getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext callee σ = ({(z.tcbSchedContext, σ)}, False) from
      threadGet_eq _ hz),
    nd_bind_one (xsc_setReplyObjRef hy replyTcbUpdate (some caller)),
    nd_bind_one (xbl_setThreadState_block_eq (ts := .blockedOnReply r) k rfl)]
  unfold NonDet.when
  rw [if_neg nd]
  rfl

/-- **`replyPush` without donation respects reads.** -/
theorem xsp_replyPush_rr (aag : PASX L) (l : L) (caller callee r : ObjRef) (cd : Bool) :
    ReadsRespectsX aag l (xsp_NoDonate caller callee r cd) (replyPush caller callee r cd) := by
  refine xix_rr_of_step (fun σ => xspPush σ caller r)
    (fun σ h => congrArg Prod.fst (xsp_replyPush_out h)) (fun s t hI hA hs ht => ?_)
  obtain ⟨x, hx⟩ := hs.hasCaller
  obtain ⟨x', hx'⟩ := ht.hasCaller
  obtain ⟨y, hy⟩ := hs.hasReply
  obtain ⟨y', hy'⟩ := ht.hasReply
  have e1 : xix_tcbD s caller = x := xix_tcbD_eq hx
  have e2 : xix_tcbD t caller = x' := xix_tcbD_eq hx'
  have e3 : xspReplyD s r = y := by simp only [xspReplyD, hy]
  have e4 : xspReplyD t r = y' := by simp only [xspReplyD, hy']
  have cr : caller ≠ r := fun c => by rw [c, hy] at hx; simp at hx
  have w := xbl_write2 hI hA r (a := .reply { y with replyTcb := some caller })
    (b := .reply { y' with replyTcb := some caller }) trivial trivial fun h => by
      have c := xix_kheap_eq hI hA h
      rw [hy, hy'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  unfold xspPush
  rw [e1, e2, e3, e4]
  -- the TCB write: when `caller` is observed, the two runs' TCBs are equal in `s` and `t`
  have ko : ∀ (u : State DetExt) (z : Reply), u.kheap caller = (updK u r (.reply z)).kheap caller := fun u z => by
    rw [updK_kheap, Function.update_of_ne cr]
  exact xbl_blockStep_equiv w.1 w.2 (.blockedOnReply r) ((ko s _).symm.trans hx) ((ko t _).symm.trans hx')

/-! ### Call, no donation -/

/-- `XspRecvHead` with a Reply object `r` that links `d`. -/
structure XspCallHead (p e d r : ObjRef) (grant : Bool) (σ : State DetExt) : Prop extends XspRecvHead p e d grant (some r) σ where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d

/-- `reply_unlink_tcb d r`. -/
def xspUnlink (σ : State DetExt) (d r : ObjRef) : State DetExt :=
  xbl_blockStep (updK σ r (.reply { xspReplyD σ r with replyTcb := none })) d (xix_tcbD σ d) .inactive

def xspCall (σ : State DetExt) (p e d r : ObjRef) (badge : Badge) : State DetExt :=
  xspRun (xspPush (xspUnlink (xspXfer σ p e d badge) d r) p r) d

/-- The facts the Call branch needs about its intermediate states. -/
theorem xsp_call_facts {p e d r : ObjRef} {cg : Bool} {σ : State DetExt} (h : XspCallHead p e d r cg σ) (badge : Badge) :
    replyUnlinkTcb (Z := DetExt) d r (xspXfer σ p e d badge) =
      ({((), xspUnlink (xspXfer σ p e d badge) d r)}, False) ∧
    xsp_NoDonate p d r false (xspUnlink (xspXfer σ p e d badge) d r) ∧
    (∃ x, (xspPush (xspUnlink (xspXfer σ p e d badge) d r) p r).kheap d = some (.tcb x) ∧
      x.tcbSchedContext = none) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨pd, ys, -, hys, -⟩ := h.xfer
  obtain ⟨y, hy, hback⟩ := h.reply
  have ha := (xsp_prefix_facts h.toXspRecvHead badge).2.2.2
  obtain ⟨x2, hx2, ⟨pl, hst⟩, hsc⟩ := ha.dest
  have pe : p ≠ e := fun c => by rw [c, hq] at hys; simp at hys
  have rd : r ≠ d := fun c => by
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    rw [c, hkr] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  have rp : r ≠ p := fun c => by rw [c, hys] at hy; simp at hy
  have hr2 : (xspXfer σ p e d badge).kheap r = some (.reply y) := (ha.rest r rd re).trans hy
  have hp2 : (xspXfer σ p e d badge).kheap p = some (.tcb ys) := (ha.rest p pd pe).trans hys
  have er : xspReplyD (xspXfer σ p e d badge) r = y := by simp only [xspReplyD, hr2]
  have et : xix_tcbD (xspXfer σ p e d badge) d = x2 := xix_tcbD_eq hx2
  have k3 : (xspUnlink (xspXfer σ p e d badge) d r).kheap =
      Function.update (Function.update (xspXfer σ p e d badge).kheap r (some (.reply { y with replyTcb := none }))) d
        (some (.tcb { x2 with tcbState := .inactive })) := by
    unfold xspUnlink; rw [xbl_blockStep_kheap, er, et, updK_kheap]
  have d3 : (xspUnlink (xspXfer σ p e d badge) d r).kheap d = some (.tcb { x2 with tcbState := .inactive }) := by
    rw [k3, Function.update_self]
  have r3 : (xspUnlink (xspXfer σ p e d badge) d r).kheap r = some (.reply { y with replyTcb := none }) := by
    rw [k3, Function.update_of_ne rd, Function.update_self]
  have p3 : (xspUnlink (xspXfer σ p e d badge) d r).kheap p = some (.tcb ys) := by
    rw [k3, Function.update_of_ne pd, Function.update_of_ne rp.symm, hp2]
  refine ⟨?_, ⟨⟨ys, p3⟩, ⟨_, d3⟩, ⟨_, r3⟩, fun c => Bool.noConfusion c.2.2⟩, ?_⟩
  · rw [xsc_replyUnlinkTcb hr2 hback hx2 (Or.inr ⟨_, _, hst⟩)]
    unfold xspUnlink
    rw [er, et]
  · refine ⟨{ x2 with tcbState := .inactive }, ?_, hsc⟩
    unfold xspPush
    rw [xbl_blockStep_kheap, Function.update_of_ne pd.symm, updK_kheap, Function.update_of_ne rd.symm, d3]

theorem xsp_sendIpc_call_out {p e d r : ObjRef} {cg cgr : Bool} {σ : State DetExt} (h : XspCallHead p e d r cg σ)
    (hg : cg = true ∨ cgr = true) (block : Bool) (badge : Badge) :
    sendIpc (Z := DetExt) block true badge cg cgr false p e σ = ({((), xspCall σ p e d r badge)}, False) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, ⟨pd, -, x1, -, hx1, -⟩, hx, ha⟩ := xsp_prefix_facts h.toXspRecvHead badge
  obtain ⟨pl, hst⟩ := (h.dest x1 (by
    have de : d ≠ e := fun c => by
      obtain ⟨-, -, x, -, hk, -⟩ := h.xfer
      rw [c, hq] at hk; simp at hk
    have k := hx1; unfold xspDeq at k; rwa [updK_kheap, Function.update_of_ne de] at k)).1
  obtain ⟨x2, hx2, -, hsc⟩ := ha.dest
  obtain ⟨hul, hnd, x4, hx4, hsc4⟩ := xsp_call_facts h badge
  have pe : p ≠ e := fun c => by
    obtain ⟨-, ys, -, hys, -⟩ := h.xfer
    rw [c, hq] at hys; simp at hys
  obtain ⟨-, ys, -, hys, -, hfs, -⟩ := h.xfer
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspUnlink (xspXfer σ p e d badge) d r) =
      ({(none, xspUnlink (xspXfer σ p e d badge) d r)}, False) := by
    have k : (xspUnlink (xspXfer σ p e d badge) d r).kheap d =
        some (.tcb { xix_tcbD (xspXfer σ p e d badge) d with tcbState := .inactive }) := by
      unfold xspUnlink; rw [xbl_blockStep_kheap, Function.update_self]
    have c : (xix_tcbD (xspXfer σ p e d badge) d).tcbSchedContext = none := by rw [xix_tcbD_eq hx2]; exact hsc
    rw [← c]; exact threadGet_eq (x := { xix_tcbD (xspXfer σ p e d badge) d with tcbState := .inactive }) _ k
  obtain ⟨yp, hyp⟩ := hnd.hasCaller
  have fp : threadGet (Z := DetExt) Tcb.tcbFault p (xspUnlink (xspXfer σ p e d badge) d r) =
      ({(none, xspUnlink (xspXfer σ p e d badge) d r)}, False) := by
    have rp : r ≠ p := fun c => by
      obtain ⟨y, hy, -⟩ := h.reply
      rw [c, hys] at hy; simp at hy
    have k : (xspUnlink (xspXfer σ p e d badge) d r).kheap p = some (.tcb ys) := by
      unfold xspUnlink
      rw [xbl_blockStep_kheap, Function.update_of_ne pd, updK_kheap, Function.update_of_ne rp.symm]
      exact (ha.rest p pd pe).trans hys
    rw [← hfs]; exact threadGet_eq _ k
  have push := xsp_replyPush_out hnd
  have e4 : xix_tcbD (xspPush (xspUnlink (xspXfer σ p e d badge) d r) p r) d = x4 := xix_tcbD_eq hx4
  have run : setThreadState (Z := DetExt) d .running (xspPush (xspUnlink (xspXfer σ p e d badge) d r) p r) =
      ({((), xspCall σ p e d r badge)}, False) := by
    unfold xspCall xspRun; rw [e4]; exact xsp_sts_unsched_eq hx4 hsc4
  have kd : (xspCall σ p e d r badge).kheap d = some (.tcb { x4 with tcbState := .running }) := by
    unfold xspCall xspRun; rw [e4, xbl_blockStep_kheap, Function.update_self]
  have sc2 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspCall σ p e d r badge) =
      ({(none, xspCall σ p e d r badge)}, False) := by
    rw [← hsc4]; exact threadGet_eq (x := { x4 with tcbState := .running }) _ kd
  have sw : possibleSwitchTo (Z := DetExt) d (xspCall σ p e d r badge) = ({((), xspCall σ p e d r badge)}, False) := by
    unfold possibleSwitchTo
    rw [nd_bind_one sc2, nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun c => c.1 rfl)]
    rfl
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_bind_one (show NonDet.maybeM (fun r' => replyUnlinkTcb (Z := DetExt) d r') (some r)
    (xspXfer σ p e d badge) = ({((), xspUnlink (xspXfer σ p e d badge) d r)}, False) from hul) _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one fp]
  rw [if_pos (Or.inl trivial), if_pos ⟨hg, Option.some_ne_none r⟩]
  rw [nd_bind_one (show replyPush (Z := DetExt) p d (the (some r)) false (xspUnlink (xspXfer σ p e d badge) d r) =
    ({((), xspPush (xspUnlink (xspXfer σ p e d badge) d r) p r)}, False) from push)]
  rw [nd_bind_one run, nd_bind_one sc2]
  refine (nd_pure_bind' () _ _).trans ?_
  exact sw

/-- After the transfer, the receiver `d` and its Reply object `r` are still a TCB and a Reply object. -/
theorem xsp_call_side {p e d r : ObjRef} {cg : Bool} {σ : State DetExt} (h : XspCallHead p e d r cg σ) (badge : Badge) :
    ∃ x y, (xspXfer σ p e d badge).kheap d = some (.tcb x) ∧ (xspXfer σ p e d badge).kheap r = some (.reply y) ∧ r ≠ d := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨y, hy, -⟩ := h.reply
  have ha := (xsp_prefix_facts h.toXspRecvHead badge).2.2.2
  obtain ⟨x, hx, -⟩ := ha.dest
  have rd : r ≠ d := fun c => by
    obtain ⟨-, -, xr, -, hkr, -⟩ := h.xfer
    rw [c, hkr] at hy; simp at hy
  have re : r ≠ e := fun c => by rw [c, hq] at hy; simp at hy
  exact ⟨x, y, hx, (ha.rest r rd re).trans hy, rd⟩

/-- Unlinking the receiver's Reply object (the receiver goes inactive) keeps the equivalences after the transfer. -/
theorem xsp_unlink_equiv {aag : PASX L} {l : L} {p e d r : ObjRef} {cg : Bool} {s t : State DetExt} (badge : Badge)
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hp : aag.canRead p) (hs : XspCallHead p e d r cg s)
    (ht : XspCallHead p e d r cg t) :
    ReadsEquivX aag (xspUnlink (xspXfer s p e d badge) d r) (xspUnlink (xspXfer t p e d badge) d r) ∧
      AffectsEquivX aag l (xspUnlink (xspXfer s p e d badge) d r) (xspUnlink (xspXfer t p e d badge) d r) := by
  have w := xsp_prefix_equiv hp hI hA hs.toXspRecvHead ht.toXspRecvHead badge
  obtain ⟨x, y, hx, hy, rd⟩ := xsp_call_side hs badge
  obtain ⟨x', y', hx', hy', -⟩ := xsp_call_side ht badge
  have wr := xbl_write2 w.1 w.2 r (a := .reply { y with replyTcb := none })
    (b := .reply { y' with replyTcb := none }) trivial trivial fun h => by
      have c := xix_kheap_eq w.1 w.2 h
      rw [hy, hy'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have e1 : xspReplyD (xspXfer s p e d badge) r = y := by simp only [xspReplyD, hy]
  have e2 : xspReplyD (xspXfer t p e d badge) r = y' := by simp only [xspReplyD, hy']
  have e3 : xix_tcbD (xspXfer s p e d badge) d = x := xix_tcbD_eq hx
  have e4 : xix_tcbD (xspXfer t p e d badge) d = x' := xix_tcbD_eq hx'
  unfold xspUnlink
  rw [e1, e2, e3, e4]
  exact xbl_blockStep_equiv wr.1 wr.2 .inactive (by rw [updK_kheap, Function.update_of_ne rd.symm, hx])
    (by rw [updK_kheap, Function.update_of_ne rd.symm, hx'])

/-- **A Call with Grant or GrantReply to a waiting receiver (registers only, no donation) respects reads.** -/
theorem xsp_sendIpc_call_rr (aag : PASX L) (l : L) (p e d r : ObjRef) (hp : aag.canRead p) (block : Bool)
    (badge : Badge) (cg cgr : Bool) (hg : cg = true ∨ cgr = true) :
    ReadsRespectsX aag l (XspCallHead p e d r cg) (sendIpc block true badge cg cgr false p e : SMonad DetExt Unit) := by
  refine xix_rr_of_step (fun σ => xspCall σ p e d r badge)
    (fun σ h => congrArg Prod.fst (xsp_sendIpc_call_out h hg block badge)) (fun s t hI hA hs ht => ?_)
  have fs := xsp_call_facts hs badge
  have ft := xsp_call_facts ht badge
  have u := xsp_unlink_equiv badge hI hA hp hs ht
  have m1 : ((), xspPush (xspUnlink (xspXfer s p e d badge) d r) p r) ∈
      (replyPush (Z := DetExt) p d r false (xspUnlink (xspXfer s p e d badge) d r)).1 := by
    rw [xsp_replyPush_out fs.2.1]; rfl
  have m2 : ((), xspPush (xspUnlink (xspXfer t p e d badge) d r) p r) ∈
      (replyPush (Z := DetExt) p d r false (xspUnlink (xspXfer t p e d badge) d r)).1 := by
    rw [xsp_replyPush_out ft.2.1]; rfl
  have push := (xsp_replyPush_rr aag l p d r false _ _ u.1 u.2 fs.2.1 ft.2.1 _ m1 _ m2).2
  obtain ⟨x, hx, -⟩ := fs.2.2
  obtain ⟨y, hy, -⟩ := ft.2.2
  exact xsp_run_equiv push.1 push.2 ⟨x, hx⟩ ⟨y, hy⟩

end

end Fl4Proofs.P4

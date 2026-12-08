/-
P4 (DESIGN.md §9), confidentiality **C3d, the Reply invocation that returns the scheduling context** (`doReplyTransfer sender reply grant`
for a caller `d` blocked on `r`, which is the head of the stack of the context `sc` that the replier `p` holds): `replyRemove` pops
`r` (`unlinkScHead`), gives `sc` back to `d` (`schedContextDonate`, `donStep`), unlinks `d` from `r`; then the register transfer to `d`,
`d` runs, and `possibleSwitchTo d` enqueues it (`swStep`). With a context the caller is scheduled. The head fixes the caller, the
Reply object, the context and its stack head; `pin` pins `scWithReply`.

**Scope preconditions ([S], fields of `ReplyScHead`)**: `quiet` = `NoSwitch` (removal line not yet set, most likely C5);
the context is not sporadic (to be removed by `ConfRefill` (deferred)); **`RefillOk`**: the context's head refill is ready and sufficient,
otherwise the spec raises a timeout fault or postpones (to be removed by the C3f / refill line). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfReplyRemove

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-! ### Heap facts of `unlinkScHead` -/

theorem ush_sc {σ : State Unit} {sc r : ObjRef} {c : SchedContext} {n : Nat} {tl : List ObjRef} (hrsc : r ≠ sc)
    (hr' : ∀ r' rs, tl = r' :: rs → r' ≠ sc) :
    (unlinkScHead σ sc r c n tl).kheap sc = some (.schedContext (scRepliesUpdate List.tail c) n) := by
  unfold unlinkScHead
  cases tl with
  | nil => dsimp only; rw [updK_kheap, Function.update_of_ne hrsc.symm, updK_kheap, Function.update_self]
  | cons r' rs =>
    dsimp only
    rw [updK_kheap, Function.update_of_ne hrsc.symm, updK_kheap, Function.update_of_ne (hr' r' rs rfl).symm, updK_kheap,
      Function.update_self]

theorem ush_other {σ : State Unit} {sc r x : ObjRef} {c : SchedContext} {n : Nat} {tl : List ObjRef} (hx : x ≠ sc) (hxr : x ≠ r)
    (hr' : ∀ r' rs, tl = r' :: rs → x ≠ r') : (unlinkScHead σ sc r c n tl).kheap x = σ.kheap x := by
  unfold unlinkScHead
  cases tl with
  | nil => dsimp only; rw [updK_kheap, Function.update_of_ne hxr, updK_kheap, Function.update_of_ne hx]
  | cons r' rs =>
    dsimp only
    rw [updK_kheap, Function.update_of_ne hxr, updK_kheap, Function.update_of_ne (hr' r' rs rfl), updK_kheap, Function.update_of_ne hx]

theorem ush_r {σ : State Unit} {sc r : ObjRef} {c : SchedContext} {n : Nat} {tl : List ObjRef} {y : Reply} (hrsc : r ≠ sc)
    (hr' : ∀ r' rs, tl = r' :: rs → r ≠ r') (hy : σ.kheap r = some (.reply y)) :
    (unlinkScHead σ sc r c n tl).kheap r = some (.reply { y with replySc := none }) := by
  unfold unlinkScHead
  cases tl with
  | nil =>
    dsimp only
    have : replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r = y := by
      simp only [replyAt, updK_kheap, Function.update_of_ne hrsc, hy]
    rw [updK_kheap, Function.update_self, this]
  | cons r' rs =>
    dsimp only
    have : replyAt (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r'
        (.reply { replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' with replySc := some sc })) r = y := by
      simp only [replyAt, updK_kheap, Function.update_of_ne hrsc, Function.update_of_ne (hr' r' rs rfl), hy]
    rw [updK_kheap, Function.update_self, this]

theorem ush_sa (σ : State Unit) (sc r : ObjRef) (c : SchedContext) (n : Nat) (tl : List ObjRef) :
    (unlinkScHead σ sc r c n tl).schedulerAction = σ.schedulerAction ∧ (unlinkScHead σ sc r c n tl).curThread = σ.curThread ∧
      (unlinkScHead σ sc r c n tl).curTime = σ.curTime := by
  unfold unlinkScHead
  cases tl <;> exact ⟨rfl, rfl, rfl⟩

theorem donMid_curTime (σ : State Unit) (f : ObjRef) (xf : Tcb) : (donMid σ f xf).curTime = σ.curTime := by
  unfold donMid
  split_ifs <;> rfl

theorem blockStep_curTime (σ : State Unit) (t : ObjRef) (x : Tcb) (ts : ThreadState) : (blockStep σ t x ts).curTime = σ.curTime := by
  unfold blockStep
  split_ifs <;> rfl

/-! ### The head and the outcome -/

/-- The state after `replyRemove` of the head Reply object with the return of the context. -/
def replyScMid (σ : State Unit) (p r d sc : ObjRef) (c : SchedContext) (n : Nat) (tl : List ObjRef) : State Unit :=
  unlinkStep (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n (tcbAt σ p) (tcbAt σ d)) d r

/-- The state after the Reply that returns the context. -/
def replyScStep (σ : State Unit) (p r d sc : ObjRef) (c : SchedContext) (n : Nat) (tl : List ObjRef) : State Unit :=
  runSwStep (updK (replyScMid σ p r d sc c n tl) d (xferObj p d 0 (replyScMid σ p r d sc c n tl))) d
    (tcbAt (updK (replyScMid σ p r d sc c n tl) d (xferObj p d 0 (replyScMid σ p r d sc c n tl))) d)

/-- A Reply to a caller whose context the replier holds: `r` is the head of the context's stack. -/
structure ReplyScHead (p r d sc : ObjRef) (grant : Bool) (σ : State Unit) : Prop where
  reply : ∃ y, σ.kheap r = some (.reply y) ∧ y.replyTcb = some d ∧ y.replySc = some sc
  caller : ∃ x, σ.kheap d = some (.tcb x) ∧ x.tcbState = .blockedOnReply r ∧ x.tcbSchedContext = none ∧ x.tcbFault = none
  replier : ∃ xp, σ.kheap p = some (.tcb xp)
  ctx : ∃ c n tl, σ.kheap sc = some (.schedContext c n) ∧ c.scReplies = r :: tl ∧ c.scTcb = some p ∧ c.scSporadic = false ∧
    (∀ r' rs, tl = r' :: rs → r' ≠ r ∧ ∃ y', σ.kheap r' = some (.reply y'))
  pin : ∀ q, (∃ y n, σ.kheap q = some (.schedContext y n) ∧ r ∈ y.scReplies) ↔ q = sc
  refillOk : ∀ c n, σ.kheap sc = some (.schedContext c n) →
    refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true
  xfer : p ≠ d ∧ ∀ xs xr, σ.kheap p = some (.tcb xs) → σ.kheap d = some (.tcb xr) →
    xs.tcbFault = none ∧ ipcBufOfA true xr = none ∧
      (grant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)
  quiet : NoSwitch σ
  dcur : d ≠ σ.curThread

theorem doReplyTransfer_sc_out {p r d sc : ObjRef} {g : Bool} {σ : State Unit} (h : ReplyScHead p r d sc g σ)
    {c : SchedContext} {n : Nat} {tl : List ObjRef} (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) :
    doReplyTransfer (Z := Unit) p r g σ = ({((), replyScStep σ p r d sc c n tl)}, False) := by
  obtain ⟨y, hy, hback, hys⟩ := h.reply
  obtain ⟨x, hx, hst, hnsc, hf⟩ := h.caller
  obtain ⟨xp, hp⟩ := h.replier
  obtain ⟨c0, n0, tl0, hsc0, hl0, hcp, hspor, hnx⟩ := h.ctx
  obtain ⟨hcc, hnn⟩ : c = c0 ∧ n = n0 := by rw [hsc] at hsc0; simpa using hsc0
  subst hcc
  subst hnn
  have htt : tl = tl0 := (List.cons.inj (hl.symm.trans hl0)).2
  subst htt
  have rd : r ≠ d := by intro e; rw [e, hx] at hy; cases hy
  have rp : r ≠ p := by intro e; rw [e, hp] at hy; cases hy
  have rsc : r ≠ sc := by intro e; rw [e, hsc] at hy; cases hy
  have sp : sc ≠ p := by intro e; rw [e, hp] at hsc; cases hsc
  have sd : sc ≠ d := by intro e; rw [e, hx] at hsc; cases hsc
  have pd : p ≠ d := h.xfer.1
  have r'sc : ∀ r' rs, tl = r' :: rs → r' ≠ sc := fun r' rs e e' => by
    obtain ⟨-, y', hy'⟩ := hnx r' rs e; rw [e', hsc] at hy'; cases hy'
  have r'p : ∀ r' rs, tl = r' :: rs → p ≠ r' := fun r' rs e e' => by
    obtain ⟨-, y', hy'⟩ := hnx r' rs e; rw [← e', hp] at hy'; cases hy'
  have r'd : ∀ r' rs, tl = r' :: rs → d ≠ r' := fun r' rs e e' => by
    obtain ⟨-, y', hy'⟩ := hnx r' rs e; rw [← e', hx] at hy'; cases hy'
  have rr' : ∀ r' rs, tl = r' :: rs → r ≠ r' := fun r' rs e e' => (hnx r' rs e).1 e'.symm
  -- the stack pop
  have k1sc := ush_sc (σ := σ) (r := r) (c := c) (n := n) (tl := tl) rsc r'sc
  have k1p : (unlinkScHead σ sc r c n tl).kheap p = some (.tcb xp) := by
    rw [ush_other sp.symm rp.symm r'p]; exact hp
  have k1d : (unlinkScHead σ sc r c n tl).kheap d = some (.tcb x) := by
    rw [ush_other sd.symm rd.symm r'd]; exact hx
  have k1r := ush_r (σ := σ) (sc := sc) (r := r) (c := c) (n := n) (tl := tl) rsc rr' hy
  have hq1 : NoSwitch (unlinkScHead σ sc r c n tl) := fun a => by rw [(ush_sa σ sc r c n tl).1]; exact h.quiet a
  have ep : tcbAt σ p = xp := by simp only [tcbAt, hp]
  have ed : tcbAt σ d = x := by simp only [tcbAt, hx]
  -- the donation
  have hdon : schedContextDonate (Z := Unit) sc d (unlinkScHead σ sc r c n tl) =
      ({((), donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x)}, False) :=
    schedContextDonate_eq k1sc hcp k1p k1d pd hq1
  have k2r : (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x).kheap r =
      some (.reply { y with replySc := none }) := by
    unfold donStep
    rw [updK_kheap, Function.update_of_ne rd, updK_kheap, Function.update_of_ne rsc, donMid_kheap, Function.update_of_ne rp, k1r]
  have k2d := donStep_kd (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x
  have hrr : replyRemove (Z := Unit) d r σ = ({((), replyScMid σ p r d sc c n tl)}, False) := by
    have hww : NonDet.gets (scWithReply r) σ = ({(some sc, σ)}, False) := by
      rw [← scWithReply_pin h.pin]; rfl
    have hll : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc) σ = ({(c.scReplies, σ)}, False) := by
      unfold NonDet.liftM
      rw [nd_bind_one' (getSchedContext_eq' hsc)]
      rfl
    have e1 : replyUnlinkTcb (Z := Unit) d r (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x) =
        ({((), replyScMid σ p r d sc c n tl)}, False) := by
      rw [replyUnlinkTcb_reply_eq k2r hback k2d hst, stsAct_unsched (ts := .inactive) (Or.inl rfl)]
      unfold replyScMid
      rw [ep, ed, unlinkStep_facts k2r k2d]
    unfold replyRemove
    rw [nd_bind_one (getReply_eq hy), nd_bind_one (assert_true hback σ), nd_bind_one hww]
    dsimp only
    rw [nd_bind_one hll, nd_bind_one (getTcbObjRef_eq hx), hnsc, hl]
    rw [nd_bind_one (replyUnlinkSc_head_eq hsc hl hy hys hnx)]
    unfold NonDet.when
    rw [if_pos ⟨rfl, rfl⟩, nd_bind_one hdon]
    exact e1
  -- the state after `replyRemove` and its facts
  have eM : replyScMid σ p r d sc c n tl =
      unlinkStep (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x) d r := by
    unfold replyScMid; rw [ep, ed]
  have d3 : (replyScMid σ p r d sc c n tl).kheap d =
      some (.tcb { { x with tcbSchedContext := some sc } with tcbState := .inactive }) := by
    rw [eM, unlinkStep_facts k2r k2d, blockStep_kheap, Function.update_self]
  have sc3 : (replyScMid σ p r d sc c n tl).kheap sc =
      some (.schedContext { scRepliesUpdate List.tail c with scTcb := some d } n) := by
    rw [eM, unl_other sd rsc.symm]
    unfold donStep
    rw [updK_kheap, Function.update_of_ne sd, updK_kheap, Function.update_self]
  have cur3 : (replyScMid σ p r d sc c n tl).curThread = σ.curThread := by
    rw [eM]; unfold unlinkStep; rw [blockStep_cur]
    show (donMid (unlinkScHead σ sc r c n tl) p xp).curThread = _
    rw [donMid_cur]; exact (ush_sa σ sc r c n tl).2.1
  have time3 : (replyScMid σ p r d sc c n tl).curTime = σ.curTime := by
    rw [eM]; unfold unlinkStep; rw [blockStep_curTime]
    show (donMid (unlinkScHead σ sc r c n tl) p xp).curTime = _
    rw [donMid_curTime]; exact (ush_sa σ sc r c n tl).2.2
  have nsw3 : NoSwitch (replyScMid σ p r d sc c n tl) := by
    rw [eM]; unfold unlinkStep
    exact blockStep_noSwitch (σ := updK (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x) r
      (.reply { replyAt (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x) r with replyTcb := none }))
      (donMid_noSwitch hq1 p xp) _ _ _
  have hp3 : (replyScMid σ p r d sc c n tl).kheap p = some (.tcb { xp with tcbSchedContext := none }) := by
    rw [eM, unl_other pd rp]
    unfold donStep
    rw [updK_kheap, Function.update_of_ne pd, updK_kheap, Function.update_of_ne sp.symm, donMid_kheap, Function.update_self]
  have hxf := h.xfer.2 xp x hp hx
  obtain ⟨xs, xr, hks, hkr, hxe⟩ := doIpcTransfer_regs_eq (σ := replyScMid σ p r d sc c n tl) (snd := p) (rcv := d) none 0 g
    ⟨pd, { xp with tcbSchedContext := none }, { { x with tcbSchedContext := some sc } with tcbState := .inactive }, hp3, d3,
      hxf.1, hxf.2.1, hxf.2.2⟩
  have hxr : xr = { { x with tcbSchedContext := some sc } with tcbState := .inactive } := by
    have := d3.symm.trans hkr
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at this
    exact this.symm
  have hxsc : (xferTcb xs xr 0).tcbSchedContext = some sc := by rw [(xferTcb_keep xs xr 0).2, hxr]
  have hd4 : (updK (replyScMid σ p r d sc c n tl) d (.tcb (xferTcb xs xr 0))).kheap d = some (.tcb (xferTcb xs xr 0)) := by
    rw [updK_kheap, Function.update_self]
  have hd4' : d ≠ (updK (replyScMid σ p r d sc c n tl) d (.tcb (xferTcb xs xr 0))).curThread := by
    show d ≠ (replyScMid σ p r d sc c n tl).curThread
    rw [cur3]; exact h.dcur
  have k5d : (updK (updK (replyScMid σ p r d sc c n tl) d (.tcb (xferTcb xs xr 0))) d
      (.tcb { xferTcb xs xr 0 with tcbState := .running })).kheap d = some (.tcb { xferTcb xs xr 0 with tcbState := .running }) := by
    rw [updK_kheap, Function.update_self]
  have sc5 : (updK (updK (replyScMid σ p r d sc c n tl) d (.tcb (xferTcb xs xr 0))) d
      (.tcb { xferTcb xs xr 0 with tcbState := .running })).kheap sc =
      some (.schedContext { scRepliesUpdate List.tail c with scTcb := some d } n) := by
    rw [updK_kheap, Function.update_of_ne sd, updK_kheap, Function.update_of_ne sd]; exact sc3
  have nsw5 : NoSwitch (updK (updK (replyScMid σ p r d sc c n tl) d (.tcb (xferTcb xs xr 0))) d
      (.tcb { xferTcb xs xr 0 with tcbState := .running })) := nsw3
  have time5 : (updK (updK (replyScMid σ p r d sc c n tl) d (.tcb (xferTcb xs xr 0))) d
      (.tcb { xferTcb xs xr 0 with tcbState := .running })).curTime = σ.curTime := time3
  have et4 : tcbAt (updK (replyScMid σ p r d sc c n tl) d (.tcb (xferTcb xs xr 0))) d = xferTcb xs xr 0 := by
    simp only [tcbAt, hd4]
  have exo : xferObj p d 0 (replyScMid σ p r d sc c n tl) = .tcb (xferTcb xs xr 0) := by
    unfold xferObj tcbOf; rw [hks, hkr]; rfl
  have hrf := h.refillOk c n hsc
  unfold doReplyTransfer
  rw [nd_bind_one (getReplyTcb_eq hy), hback]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (getThreadState_eq hx), hst]
  dsimp only
  rw [nd_bind_one (assert_true rfl σ), nd_bind_one hrr, nd_bind_one (getTcbObjRef_eq d3)]
  dsimp only
  rw [nd_bind_one (ifSporadic_nop sc3 hspor), nd_bind_one (threadGet_eq _ d3)]
  dsimp only
  rw [hf]
  dsimp only
  rw [nd_bind_one hxe, nd_bind_one (setRun_eq hd4 hd4'), nd_bind_one (getTcbObjRef_eq k5d), nd_bind_one (getThreadState_eq k5d)]
  rw [show ({ xferTcb xs xr 0 with tcbState := .running } : Tcb).tcbSchedContext = some sc from hxsc]
  unfold NonDet.when
  rw [if_pos ⟨Option.some_ne_none _, rfl⟩]
  rw [nd_bind_one (show NonDet.assertOpt (some sc) _ = ({(sc, _)}, False) from rfl)]
  refine (nd_bind_one (getSchedContext_eq' sc5) _).trans ?_
  rw [nd_gets_bind]
  split
  · refine (possibleSwitchTo_eq k5d nsw5).trans ?_
    unfold replyScStep runSwStep
    rw [exo, et4]
  · rename_i hc
    exfalso
    apply hc
    refine ⟨?_, ?_⟩
    · show refillReady (replyScMid σ p r d sc c n tl).curTime (refillHd c) = true
      rw [time3]; exact hrf.1
    · exact hrf.2

/-! ### The equivalence and the top -/

/-- The heap facts of the Reply that returns the context, at the intermediate states of `replyScStep`. -/
theorem replyScHead_k {p r d sc : ObjRef} {g : Bool} {σ : State Unit} (h : ReplyScHead p r d sc g σ) {c : SchedContext} {n : Nat}
    {tl : List ObjRef} (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) :
    ∃ (y : Reply) (x xp : Tcb), σ.kheap r = some (.reply y) ∧ σ.kheap d = some (.tcb x) ∧ σ.kheap p = some (.tcb xp) ∧
      p ≠ d ∧ y.replyTcb = some d ∧
      (unlinkScHead σ sc r c n tl).kheap sc = some (.schedContext (scRepliesUpdate List.tail c) n) ∧
      (unlinkScHead σ sc r c n tl).kheap p = some (.tcb xp) ∧ (unlinkScHead σ sc r c n tl).kheap d = some (.tcb x) ∧
      (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x).kheap r =
        some (.reply { y with replySc := none }) ∧
      (replyScMid σ p r d sc c n tl).kheap p = some (.tcb { xp with tcbSchedContext := none }) ∧
      (replyScMid σ p r d sc c n tl).kheap d =
        some (.tcb { { x with tcbSchedContext := some sc } with tcbState := .inactive }) := by
  obtain ⟨y, hy, hback, hys⟩ := h.reply
  obtain ⟨x, hx, -⟩ := h.caller
  obtain ⟨xp, hp⟩ := h.replier
  obtain ⟨c0, n0, tl0, hsc0, hl0, hcp, hspor, hnx⟩ := h.ctx
  obtain ⟨hcc, hnn⟩ : c = c0 ∧ n = n0 := by rw [hsc] at hsc0; simpa using hsc0
  subst hcc
  subst hnn
  have htt : tl = tl0 := (List.cons.inj (hl.symm.trans hl0)).2
  subst htt
  have rd : r ≠ d := by intro e; rw [e, hx] at hy; cases hy
  have rp : r ≠ p := by intro e; rw [e, hp] at hy; cases hy
  have rsc : r ≠ sc := by intro e; rw [e, hsc] at hy; cases hy
  have sp : sc ≠ p := by intro e; rw [e, hp] at hsc; cases hsc
  have sd : sc ≠ d := by intro e; rw [e, hx] at hsc; cases hsc
  have pd : p ≠ d := h.xfer.1
  have r'sc : ∀ r' rs, tl = r' :: rs → r' ≠ sc := fun r' rs e e' => by
    obtain ⟨-, y', hy'⟩ := hnx r' rs e; rw [e', hsc] at hy'; cases hy'
  have r'p : ∀ r' rs, tl = r' :: rs → p ≠ r' := fun r' rs e e' => by
    obtain ⟨-, y', hy'⟩ := hnx r' rs e; rw [← e', hp] at hy'; cases hy'
  have r'd : ∀ r' rs, tl = r' :: rs → d ≠ r' := fun r' rs e e' => by
    obtain ⟨-, y', hy'⟩ := hnx r' rs e; rw [← e', hx] at hy'; cases hy'
  have rr' : ∀ r' rs, tl = r' :: rs → r ≠ r' := fun r' rs e e' => (hnx r' rs e).1 e'.symm
  have k1r := ush_r (σ := σ) (sc := sc) (r := r) (c := c) (n := n) (tl := tl) rsc rr' hy
  have k1p : (unlinkScHead σ sc r c n tl).kheap p = some (.tcb xp) := by rw [ush_other sp.symm rp.symm r'p]; exact hp
  have k1d : (unlinkScHead σ sc r c n tl).kheap d = some (.tcb x) := by rw [ush_other sd.symm rd.symm r'd]; exact hx
  have k2r : (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x).kheap r =
      some (.reply { y with replySc := none }) := by
    unfold donStep
    rw [updK_kheap, Function.update_of_ne rd, updK_kheap, Function.update_of_ne rsc, donMid_kheap, Function.update_of_ne rp, k1r]
  have k2d := donStep_kd (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x
  have ep : tcbAt σ p = xp := by simp only [tcbAt, hp]
  have ed : tcbAt σ d = x := by simp only [tcbAt, hx]
  have eM : replyScMid σ p r d sc c n tl =
      unlinkStep (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x) d r := by
    unfold replyScMid; rw [ep, ed]
  refine ⟨y, x, xp, hy, hx, hp, pd, hback, ush_sc rsc r'sc, k1p, k1d, k2r, ?_, ?_⟩
  · rw [eM, unl_other pd rp]
    unfold donStep
    rw [updK_kheap, Function.update_of_ne pd, updK_kheap, Function.update_of_ne sp.symm, donMid_kheap, Function.update_self]
  · rw [eM, unlinkStep_facts k2r k2d, blockStep_kheap, Function.update_self]

/-- The outcome function of the Reply that returns the context. -/
def replyScOf (σ : State Unit) (p r d sc : ObjRef) : State Unit :=
  match σ.kheap sc with
  | some (.schedContext c n) => replyScStep σ p r d sc c n c.scReplies.tail
  | _ => σ

theorem replyScOf_eq {σ : State Unit} {p r d sc : ObjRef} {c : SchedContext} {n : Nat} {tl : List ObjRef}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) :
    replyScOf σ p r d sc = replyScStep σ p r d sc c n tl := by
  unfold replyScOf
  rw [hsc]
  dsimp only
  rw [hl]
  rfl

theorem upd_xfer_kd (u : State Unit) (p d : ObjRef) :
    (updK u d (xferObj p d 0 u)).kheap d = some (.tcb (tcbAt (updK u d (xferObj p d 0 u)) d)) := by
  unfold xferObj
  simp only [tcbAt, updK_kheap, Function.update_self]

set_option maxHeartbeats 1600000 in
/-- **The Reply that returns the context respects reads**: the replier `p`, the caller `d` and the context `sc` are readable. -/
theorem replySc_reads_respects (aag : PASA L) (l : L) (p r d sc : ObjRef) (g : Bool) (hp : aag.canRead p) (hd : aag.canRead d)
    (hsc : aag.canRead sc) : ReadsRespects aag l (ReplyScHead p r d sc g) (doReplyTransfer p r g : SMonad Unit Unit) := by
  refine ReadsRespects.of_outcome_unit aag l (fun σ => replyScOf σ p r d sc)
    (fun σ h => by
      obtain ⟨c, n, tl, hs, hl, -⟩ := h.ctx
      rw [replyScOf_eq hs hl]
      exact congrArg Prod.fst (doReplyTransfer_sc_out h hs hl)) (fun s t hI hA hs ht => ?_)
  obtain ⟨cs, ns, tls, hcs, hls, hcps, -, hnxs⟩ := hs.ctx
  obtain ⟨ct, nt, tlt, hct, hlt, hcpt, -, hnxt⟩ := ht.ctx
  have ecs : cs = ct ∧ ns = nt := by
    have e := kheap_eq_of_obs hI hA (Or.inl hsc : aag.canRead sc ∨ aag.canAffect l sc)
    rw [hcs, hct] at e
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    exact e
  obtain ⟨rfl, rfl⟩ := ecs
  have etl : tls = tlt := (List.cons.inj (hls.symm.trans hlt)).2
  subst etl
  rw [replyScOf_eq hcs hls, replyScOf_eq hct hlt]
  obtain ⟨ys, xs, xps, hys, hxs, hps, pd, hbs, k1sc, k1ps, k1ds, k2rs, -, -⟩ := replyScHead_k hs hcs hls
  obtain ⟨yt, xt, xpt, hyt, hxt, hpt, -, hbt, k1sct, k1pt, k1dt, k2rt, -, -⟩ := replyScHead_k ht hct hlt
  have U1 := unlinkScHead_equiv hI hA hsc hcs hct hys hyt (fun r' rs e => (hnxs r' rs e).imp_right fun h => h) 
    (fun r' rs e => (hnxt r' rs e).imp_right fun h => h)
  have D := donStep_equiv U1.1 U1.2 hp k1ps k1pt k1sc k1sct k1ds k1dt
  have Un := unlinkStep_equiv D.1 D.2 k2rs k2rt (donStep_kd _ _ _ _ _ _ _ _) (donStep_kd _ _ _ _ _ _ _ _)
  have T := writeStep_equiv aag l d (xferObj p d 0) (fun _ => NonArch.tcb _) (fun s' t' hI' hA' hobs => by
    have e1 := kheap_eq_of_obs hI' hA' (Or.inl hp : aag.canRead p ∨ aag.canAffect l p)
    have e2 := kheap_eq_of_obs hI' hA' hobs
    unfold xferObj tcbOf
    rw [e1, e2]) _ _ Un.1 Un.2
  have e1 : tcbAt s p = xps := by simp only [tcbAt, hps]
  have e2 : tcbAt s d = xs := by simp only [tcbAt, hxs]
  have e3 : tcbAt t p = xpt := by simp only [tcbAt, hpt]
  have e4 : tcbAt t d = xt := by simp only [tcbAt, hxt]
  unfold replyScStep replyScMid
  rw [e1, e2, e3, e4]
  exact runSw_equiv T.1 T.2 hd (upd_xfer_kd _ p d) (upd_xfer_kd _ p d)

/-! ### The post-state is a witness state -/

theorem unlinkScHead_witSt {σ : State Unit} (S : WitSt σ) {sc r : ObjRef} {c : SchedContext} {n : Nat} {tl : List ObjRef} {y : Reply}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) (hy : σ.kheap r = some (.reply y))
    (hnx : ∀ r' rs, tl = r' :: rs → r' ≠ r ∧ ∃ y', σ.kheap r' = some (.reply y')) : WitSt (unlinkScHead σ sc r c n tl) := by
  obtain ⟨hsc0, ht, hrs, hyf⟩ := S.scObj hsc
  obtain ⟨hr0, -, hyt⟩ := S.rep r y hy
  have rsc : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  have S1 := S.upd sc (ko := .schedContext (scRepliesUpdate List.tail c) n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, n, rfl, hsc0, ht, fun r' hr' => hrs r' (by
      have : r' ∈ tl := by simpa [scRepliesUpdate, hl] using hr'
      rw [hl]; exact List.mem_cons_of_mem _ this), hyf⟩))))))
  unfold unlinkScHead
  cases tl with
  | nil =>
    dsimp only
    have ey : replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r = y := by
      simp only [replyAt, updK_kheap, Function.update_of_ne rsc, hy]
    rw [ey]
    exact S1.upd r (ko := .reply { y with replySc := none })
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, fun s h => nomatch h, hyt⟩))))
  | cons r' rs =>
    obtain ⟨hr'r, y', hy'⟩ := hnx r' rs rfl
    obtain ⟨hr'0, -, hy't⟩ := S.rep r' y' hy'
    have r'sc : r' ≠ sc := fun e => by rw [e, hsc] at hy'; cases hy'
    have ey' : replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' = y' := by
      simp only [replyAt, updK_kheap, Function.update_of_ne r'sc, hy']
    dsimp only
    have S2 := S1.upd r' (ko := .reply { replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' with replySc := some sc })
      (by rw [ey']; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr'0, fun s h => by cases h; exact hsc0, hy't⟩))))
    have ey : replyAt (updK (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r'
        (.reply { replyAt (updK σ sc (.schedContext (scRepliesUpdate List.tail c) n)) r' with replySc := some sc })) r = y := by
      simp only [replyAt, updK_kheap, Function.update_of_ne rsc, Function.update_of_ne hr'r.symm, hy]
    rw [ey]
    exact S2.upd r (ko := .reply { y with replySc := none })
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, fun s h => nomatch h, hyt⟩))))

theorem replyScStep_witSt {σ : State Unit} (S : WitSt σ) {p r d sc : ObjRef} {g : Bool} (h : ReplyScHead p r d sc g σ)
    {c : SchedContext} {n : Nat} {tl : List ObjRef} (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) :
    WitSt (replyScStep σ p r d sc c n tl) := by
  obtain ⟨y, x, xp, hy, hx, hp, pd, hback, k1sc, k1p, k1d, k2r, hp3, d3⟩ := replyScHead_k h hsc hl
  obtain ⟨c0, n0, tl0, hsc0, hl0, hcp, hspor, hnx⟩ := h.ctx
  obtain ⟨hcc, hnn⟩ : c = c0 ∧ n = n0 := by rw [hsc] at hsc0; simpa using hsc0
  subst hcc
  subst hnn
  have htt : tl = tl0 := (List.cons.inj (hl.symm.trans hl0)).2
  subst htt
  obtain ⟨hs0, hst, hrs, hyf⟩ := S.scObj hsc
  have S1 := unlinkScHead_witSt S hsc hl hy hnx
  have S2 := donStep_witSt S1 (sc := sc) (d := d) (f := p) (c := scRepliesUpdate List.tail c) (n := n) k1p k1d hs0
    (fun r' hr' => hrs r' (by
      have : r' ∈ tl := by simpa [scRepliesUpdate, hl] using hr'
      rw [hl]; exact List.mem_cons_of_mem _ this)) hyf
  have ep : tcbAt σ p = xp := by simp only [tcbAt, hp]
  have ed : tcbAt σ d = x := by simp only [tcbAt, hx]
  have rd : r ≠ d := by intro e; rw [e, hx] at hy; cases hy
  obtain ⟨S3, -, -, -⟩ := S2.of_unlink (donStep_kd _ _ _ _ _ _ _ _) k2r rd.symm
  have eM : replyScMid σ p r d sc c n tl =
      unlinkStep (donStep (unlinkScHead σ sc r c n tl) sc d p (scRepliesUpdate List.tail c) n xp x) d r := by
    unfold replyScMid; rw [ep, ed]
  rw [← eM] at S3
  obtain ⟨hd0, wd⟩ := S3.tcb d _ d3
  have exo : xferObj p d 0 (replyScMid σ p r d sc c n tl) =
      .tcb (xferTcb { xp with tcbSchedContext := none } { { x with tcbSchedContext := some sc } with tcbState := .inactive } 0) := by
    unfold xferObj tcbOf; rw [hp3, d3]; rfl
  have S4 := S3.upd d (ko := xferObj p d 0 (replyScMid σ p r d sc c n tl))
    (by rw [exo]; exact Or.inr (Or.inl ⟨_, rfl, hd0, witTcb_xfer wd _ 0⟩))
  have et : tcbAt (updK (replyScMid σ p r d sc c n tl) d (xferObj p d 0 (replyScMid σ p r d sc c n tl))) d =
      xferTcb { xp with tcbSchedContext := none } { { x with tcbSchedContext := some sc } with tcbState := .inactive } 0 := by
    rw [exo]; simp only [tcbAt, updK_kheap, Function.update_self]
  unfold replyScStep
  rw [et]
  exact S4.of_runSw' hd0 (witTcb_xfer wd _ 0)

end

end Fl4ProofsA64.P4

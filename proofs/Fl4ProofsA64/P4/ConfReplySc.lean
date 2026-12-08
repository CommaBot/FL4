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
  xfer : ∀ c n tl, σ.kheap sc = some (.schedContext c n) → c.scReplies = r :: tl →
    TransferRegsPre p d grant (replyScMid σ p r d sc c n tl)
  quiet : NoSwitch σ
  dcur : d ≠ σ.curThread

theorem doReplyTransfer_sc_out {p r d sc : ObjRef} {g : Bool} {σ : State Unit} (h : ReplyScHead p r d sc g σ)
    {c : SchedContext} {n : Nat} {tl : List ObjRef} (hsc : σ.kheap sc = some (.schedContext c n)) (hl : c.scReplies = r :: tl) :
    doReplyTransfer (Z := Unit) p r g σ = ({((), replyScStep σ p r d sc c n tl)}, False) := by
  obtain ⟨y, hy, hback, hys⟩ := h.reply
  obtain ⟨x, hx, hst, hnsc, hf⟩ := h.caller
  obtain ⟨xp, hp⟩ := h.replier
  obtain ⟨c0, n0, tl0, hsc0, hl0, hcp, hspor, hnx⟩ := h.ctx
  have hcc : c = c0 ∧ n = n0 := by rw [hsc] at hsc0; simpa using hsc0
  have htt : tl = tl0 := by rw [hl] at hl0; exact (List.cons.inj hl0).2
  subst hcc.1
  subst hcc.2
  subst htt
  have rd : r ≠ d := by intro e; rw [e, hx] at hy; cases hy
  have rp : r ≠ p := by intro e; rw [e, hp] at hy; cases hy
  have rsc : r ≠ sc := by intro e; rw [e, hsc] at hy; cases hy
  have sp : sc ≠ p := by intro e; rw [e, hp] at hsc; cases hsc
  have sd : sc ≠ d := by intro e; rw [e, hx] at hsc; cases hsc
  have pd : p ≠ d := (h.xfer c n tl hsc hl).1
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
    dsimp only
    rw [nd_bind_one (replyUnlinkSc_head_eq hsc hl hy hys hnx)]
    unfold NonDet.when
    rw [if_pos ⟨rfl, rfl⟩, nd_bind_one hdon]
    exact e1
  sorry

end

end Fl4ProofsA64.P4

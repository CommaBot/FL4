/-
P4 (DESIGN.md §9), confidentiality **C3b, donation round 1: a Call that donates its scheduling context** (`replyPush … canDonate = true`):
`bindScReply` (the context's reply stack gets the Reply object) then `schedContextDonate` (`ConfDonate`), then the receiver runs
(`ConfSendDonate`). The receiver is the Call's partner `d` with its Reply object `r` (`CallHead`).

**Scope preconditions ([S], fields of `DonCallHead`)**: `quiet` = `NoSwitch` (removal line not yet set); `ctx`'s non-sporadic context
(**removed by round 2 `ConfRefill`**); `ctx`'s **`FreshStack`**: the context's Reply stack is empty (a non-empty one rewrites the
head Reply object, which needs the reply-stack read rule and its policy edges; removal line not yet set). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

theorem setReplySc_eq' {σ : State Unit} {p : ObjRef} {x : Reply} (v : Option ObjRef) (hk : σ.kheap p = some (.reply x)) :
    setReplyObjRef (Z := Unit) replyScUpdate p v σ = ({((), updK σ p (.reply { x with replySc := v }))}, False) := by
  show updateSkObjRef KernelObject.reply replyScUpdate p v σ = _
  unfold updateSkObjRef
  rw [nd_bind_one (getReply_eq hk)]
  exact setReply_eq _ hk

/-- `bindScReply sc r` on a context with an empty reply stack. -/
def bindStep (σ : State Unit) (sc r : ObjRef) (c : SchedContext) (n : Nat) (y : Reply) : State Unit :=
  updK (updK σ sc (.schedContext { c with scReplies := [r] } n)) r (.reply { y with replySc := some sc })

theorem bindScReply_eq {σ : State Unit} {sc r : ObjRef} {c : SchedContext} {n : Nat} {y : Reply}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hs : c.scReplies = []) (hy : σ.kheap r = some (.reply y)) :
    bindScReply (Z := Unit) sc r σ = ({((), bindStep σ sc r c n y)}, False) := by
  have rsc : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  have hl : NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc) σ = ({(c.scReplies, σ)}, False) := by
    unfold NonDet.liftM
    rw [nd_bind_one' (getSchedContext_eq' hsc)]
    rfl
  unfold bindScReply
  rw [nd_bind_one hl]
  dsimp only
  rw [hs]
  simp only [nd_pure_bind']
  refine (nd_bind_one (updateSchedContext_eq _ hsc) _).trans ?_
  have hy' : (updK σ sc (.schedContext (scRepliesUpdate (fun _ => [r]) c) n)).kheap r = some (.reply y) := by
    rw [updK_kheap, Function.update_of_ne rsc]; exact hy
  exact (setReplySc_eq' _ hy').trans rfl

theorem blockStep_noSwitch {σ : State Unit} (h : NoSwitch σ) (t : ObjRef) (x : Tcb) (ts : ThreadState) :
    NoSwitch (blockStep σ t x ts) := by
  intro a ha
  unfold blockStep at ha
  split_ifs at ha <;> first | exact h a ha | cases ha

theorem blockStep_cur (σ : State Unit) (t : ObjRef) (x : Tcb) (ts : ThreadState) : (blockStep σ t x ts).curThread = σ.curThread := by
  unfold blockStep
  split_ifs <;> rfl

/-! ### `replyPush` that donates -/

/-- The state after `replyPush p d r true` that donates the context `sc` (empty stack) of `p` to `d`; `xp`, `xd`, `y` the old TCBs and Reply. -/
def replyDonStep (σ : State Unit) (p d r sc : ObjRef) (c : SchedContext) (n : Nat) (xp xd : Tcb) (y : Reply) : State Unit :=
  donStep (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }) sc d p { c with scReplies := [r] } n
    { xp with tcbState := .blockedOnReply r } xd

theorem replyPush_don_eq {σ : State Unit} {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {xp xd : Tcb} {y : Reply}
    (hp : σ.kheap p = some (.tcb xp)) (hxp : xp.tcbSchedContext = some sc) (hd : σ.kheap d = some (.tcb xd))
    (hxd : xd.tcbSchedContext = none) (hy : σ.kheap r = some (.reply y)) (hsc : σ.kheap sc = some (.schedContext c n))
    (hcp : c.scTcb = some p) (hs : c.scReplies = []) (pd : p ≠ d) (hq : NoSwitch σ) :
    replyPush (Z := Unit) p d r true σ = ({((), replyDonStep σ p d r sc c n xp xd y)}, False) := by
  have pr : p ≠ r := fun e => by rw [e, hy] at hp; cases hp
  have dr : d ≠ r := fun e => by rw [e, hy] at hd; cases hd
  have sp : sc ≠ p := fun e => by rw [e, hp] at hsc; cases hsc
  have sd : sc ≠ d := fun e => by rw [e, hd] at hsc; cases hsc
  have sr : sc ≠ r := fun e => by rw [e, hy] at hsc; cases hsc
  have ex : tcbAt σ p = xp := by simp only [tcbAt, hp]
  have ey : replyAt σ r = y := by simp only [replyAt, hy]
  have k : (updK σ r (.reply { y with replyTcb := some p })).kheap p = some (.tcb xp) := by
    rw [updK_kheap, Function.update_of_ne pr, hp]
  have hS : replyPushStep σ p r = blockStep (updK σ r (.reply { y with replyTcb := some p })) p xp (.blockedOnReply r) := by
    unfold replyPushStep; rw [ex, ey]
  have k3sc : (replyPushStep σ p r).kheap sc = some (.schedContext c n) := by
    rw [hS, blockStep_kheap, Function.update_of_ne sp, updK_kheap, Function.update_of_ne sr]; exact hsc
  have k3r : (replyPushStep σ p r).kheap r = some (.reply { y with replyTcb := some p }) := by
    rw [hS, blockStep_kheap, Function.update_of_ne pr.symm, updK_kheap, Function.update_self]
  have k3p : (replyPushStep σ p r).kheap p = some (.tcb { xp with tcbState := .blockedOnReply r }) := by
    rw [hS, blockStep_kheap, Function.update_self]
  have k3d : (replyPushStep σ p r).kheap d = some (.tcb xd) := by
    rw [hS, blockStep_kheap, Function.update_of_ne pd.symm, updK_kheap, Function.update_of_ne dr]; exact hd
  have nq3 : NoSwitch (replyPushStep σ p r) := by
    rw [hS]; exact blockStep_noSwitch (σ := updK σ r (.reply { y with replyTcb := some p })) hq _ _ _
  have nq4 : NoSwitch (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }) := nq3
  have ksc4 : (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }).kheap sc =
      some (.schedContext { c with scReplies := [r] } n) := by
    unfold bindStep; rw [updK_kheap, Function.update_of_ne sr, updK_kheap, Function.update_self]
  have kp4 : (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }).kheap p =
      some (.tcb { xp with tcbState := .blockedOnReply r }) := by
    unfold bindStep; rw [updK_kheap, Function.update_of_ne pr, updK_kheap, Function.update_of_ne sp.symm]; exact k3p
  have kd4 : (bindStep (replyPushStep σ p r) sc r c n { y with replyTcb := some p }).kheap d = some (.tcb xd) := by
    unfold bindStep; rw [updK_kheap, Function.update_of_ne dr, updK_kheap, Function.update_of_ne sd.symm]; exact k3d
  unfold replyPush
  rw [nd_bind_one (getTcbObjRef_eq hp), nd_bind_one (getTcbObjRef_eq hd), nd_bind_one (setReplyTcb_eq (some p) hy),
    nd_bind_one (setThreadState_block_eq (ts := .blockedOnReply r) k rfl), hxp, hxd]
  unfold NonDet.when
  rw [if_pos ⟨Option.some_ne_none _, rfl, rfl⟩]
  rw [← hS]
  refine (nd_bind_one (bindScReply_eq k3sc hs k3r) _).trans ?_
  exact schedContextDonate_eq ksc4 hcp kp4 kd4 pd nq4

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), confidentiality **C3b, donation round 1: a Call that donates its scheduling context** (`replyPush … canDonate = true`):
`bindScReply` (the context's reply stack gets the Reply object) then `schedContextDonate` (`ConfDonate`), then the receiver runs
(`ConfSendDonate`). The receiver is the Call's partner `d` with its Reply object `r` (`CallHead`).

**Scope preconditions ([S], fields of `DonCallHead`)**: `quiet` = `NoSwitch` (scheduler line); `ctx`'s non-sporadic context
(**removed by round 2 `ConfRefill`**); `ctx`'s **`FreshStack`**: the context's Reply stack is empty (a non-empty one rewrites the
head Reply object, which needs the reply-stack read rule and its policy edges; not in round 1 or 2). No [J]/[P]/[W].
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

end

end Fl4ProofsA64.P4

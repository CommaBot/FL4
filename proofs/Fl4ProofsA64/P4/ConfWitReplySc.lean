/-
P4 (DESIGN.md §9), confidentiality **C3d witness W1: the Reply that returns the scheduling context** (one-label policy). The pre-state
is the state after the donating Call of `ConfWitDon` (`callDonStep`): the callee `5` holds the context `7` (stack `[3]`), the caller `1`
is blocked on the Reply object `3` and has no context; the scheduler action is reset (`NoSwitch`) and the callee `5` is current. The Reply
`5 → 1` gives the context back (`replySc_reads_respects`): the head `ReplyScHead` holds, the pre-state is `PasRefined`, both runs have an
outcome, the outcomes are `ReadsEquiv` and `PasRefined`. No premises.
-/
import Fl4ProofsA64.P4.ConfReplySc
import Fl4ProofsA64.P4.ConfWitReply

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem refill_scW (p : ObjRef) (t : Time) :
    refillReady t (refillHd (scW p)) = true ∧ refillSufficient 0 (refillHd (scW p)) = true := by
  simp [scW, refillHd, the, refillReady', refillSufficient, refillCapacity, BitVec.le_def]

theorem runSwStep_kheap_ne {σ : State Unit} {d y : ObjRef} {x : Tcb} (h : y ≠ d) : (runSwStep σ d x).kheap y = σ.kheap y := by
  unfold runSwStep; rw [swStep_kheap, updK_kheap, Function.update_of_ne h]

theorem runSwStep_kheap_d {σ : State Unit} {d : ObjRef} {x : Tcb} :
    (runSwStep σ d x).kheap d = some (.tcb { x with tcbState := .running }) := by
  unfold runSwStep; rw [swStep_kheap, updK_kheap, Function.update_self]

theorem replyDonStep_k {σ : State Unit} {p d r sc : ObjRef} {c : SchedContext} {n : Nat} {xp xd : Tcb} {y : Reply}
    (hp : σ.kheap p = some (.tcb xp)) (hd : σ.kheap d = some (.tcb xd)) (hy : σ.kheap r = some (.reply y))
    (hsc : σ.kheap sc = some (.schedContext c n)) (pd : p ≠ d) :
    (replyDonStep σ p d r sc c n xp xd y).kheap r = some (.reply { { y with replyTcb := some p } with replySc := some sc }) ∧
    (replyDonStep σ p d r sc c n xp xd y).kheap p =
      some (.tcb { { xp with tcbState := .blockedOnReply r } with tcbSchedContext := none }) ∧
    (replyDonStep σ p d r sc c n xp xd y).kheap d = some (.tcb { xd with tcbSchedContext := some sc }) ∧
    (replyDonStep σ p d r sc c n xp xd y).kheap sc =
      some (.schedContext { { c with scReplies := [r] } with scTcb := some d } n) := by
  have pr : p ≠ r := fun e => by rw [e, hy] at hp; cases hp
  have dr : d ≠ r := fun e => by rw [e, hy] at hd; cases hd
  have ps : p ≠ sc := fun e => by rw [e, hsc] at hp; cases hp
  have ds : d ≠ sc := fun e => by rw [e, hsc] at hd; cases hd
  have rs : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold replyDonStep donStep
  · rw [updK_kheap, Function.update_of_ne dr.symm, updK_kheap, Function.update_of_ne rs, donMid_kheap, Function.update_of_ne pr.symm]
    unfold bindStep; rw [updK_kheap, Function.update_self]
  · rw [updK_kheap, Function.update_of_ne pd, updK_kheap, Function.update_of_ne ps, donMid_kheap, Function.update_self]
  · rw [updK_kheap, Function.update_self]
  · rw [updK_kheap, Function.update_of_ne ds.symm, updK_kheap, Function.update_self]

end

end Fl4ProofsA64.P4

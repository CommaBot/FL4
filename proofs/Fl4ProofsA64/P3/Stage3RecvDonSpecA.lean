/-
P3 (aarch64, A64-P3 line RecvPreA): **the spec invariants across the tail of an active receive that donates** (the
notification's SC to a passive receiver: `maybe_donate_sc`, then the sporadic unblock check).

* **`specRecvTail_loopA`**: `LoopInvA` is kept.
* **`specRecvTail_fiaA`**: `FIA` and a frame predicate are kept when the receiver is `running`.

Used by the donating halves of `waitActiveA` (FL4 side: `Sched.recv_tail_frameA`). No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvActiveA
import Fl4ProofsA64.P3.Stage3WakeInvA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

theorem specRecvTail_loopA {m : McState} {n : Nat} (t np : ObjRef) {σ : State Unit} (h : LoopInvA σ m n)
    (ht : t ≠ σ.idleThread) {y : Notification} (hkn : σ.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr) (hnr : t ∉ σ.releaseQueue)
    (hsuf : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → scActive y = true →
      refillSufficient 0 (refillHd y) = true)
    {r : Unit × State Unit} (hr : r ∈ (specRecvTail t np σ).1) : LoopInvA r.2 m n := by
  unfold specRecvTail at hr
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have D := maybeDonateSc_stepA t np h ht hkn hsc hnr hsuf hu
  obtain ⟨o, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  exact D.inv.refK (ifCondRefillUnblockCheck_refK _ _ _ u.2 r hr)

theorem specRecvTail_fiaA (t np : ObjRef) (R : State Unit → Prop) (F : TFrame R) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ R σ ∧ StIs t .running σ) (specRecvTail t np) (fun _ σ => FIA σ ∧ R σ) := by
  unfold specRecvTail
  refine HT.bind (maybeDonateSc_fia t np R F) fun _ => ?_
  exact HT.ofTPres (by unfold getTcbObjRef ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres)
    R F.keep

end Fl4ProofsA64.P3

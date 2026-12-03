/-
P3 (AArch64, delete hooks W3 Reply): **the SC at the head of a reply stack is no idle SC** under [S]
`numNodes = 1` (`NotIdleScA`, a premise of the donation). The only core is `m.curCore`, whose idle SC `scNameA` renames
to `idle_sc_ptr`; and the idle SC has an empty reply list (`SIdleA.f4`).

No named premise beyond [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.DelNtfnRecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- **A SC object with a nonempty reply list is not idle** (module docstring). -/
theorem notIdleSc_of_repliesA {σ : State Unit} {m : McState} {n : Nat} (I : SIdleA σ m n) {sc : U64}
    (hcur : ∀ c < fl4A64Platform.numNodes, c = m.curCore) {y : SchedContext} {k : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext y k)) (hne : y.scReplies ≠ []) :
    NotIdleScA m (scNameA m sc) := by
  have h1 : scNameA m sc ≠ idleScPtr := fun e => hne (I.f4 y k (e ▸ hk))
  refine ⟨h1, fun c hc e => ?_⟩
  rw [hcur c hc] at e
  unfold scNameA at e h1
  split_ifs at e h1 with g
  · exact h1 rfl
  · exact g e

end

end Fl4ProofsA64.P3

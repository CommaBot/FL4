/-
P4 (DESIGN.md §9), confidentiality **C5 Slice B, time and budget at `Z = DetExt`**: `updateTimeStamp`, `checkBudget` and friends.
-/
import Fl4ProofsA64.P4.ConfInvSwOk

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- **`updateTimeStamp` respects the equivalence**: both runs compute the same clock arguments from `timeState`, `lastMachineTime`, `curTime`, `consumedTime`, `domainTime`. -/
theorem updateTimeStamp_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {x y : Unit × State DetExt} (hx : x ∈ ((updateTimeStamp : SMonad DetExt Unit) s).1) (hy : y ∈ ((updateTimeStamp : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have ex := uts_mem hx
  have ey := uts_mem hy
  have e : tsArgs s = tsArgs t := by
    unfold tsArgs
    simp only [hI.timeState, hI.lastMachineTime, hI.curTime, hI.consumedTime, hI.domainTime]
  rw [ex, ey]
  exact ⟨hI.ts, hA.ts e⟩

end

end Fl4ProofsA64.P4

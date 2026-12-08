/-
P4 (DESIGN.md §9), confidentiality **C4, the finaliser under `trunc`** (exploration: which leaves `finaliseCap` needs).
-/
import Fl4ProofsA64.P4.ConfTruncSim

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem tsl_finaliseCap (cap : Cap) (b : Bool) : TS (finaliseCap cap b : SMonad DetExt (Cap × Cap)) (finaliseCap cap b) := by
  cases cap <;> unfold finaliseCap <;> tsim

end

end Fl4ProofsA64.P4

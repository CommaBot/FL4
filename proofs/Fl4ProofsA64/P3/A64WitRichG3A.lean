/-
P3 (aarch64, A64 P7, line `rich`, E1 part 4): **group 3 (VSpace) of `RichRec`**, built up field by field.
Done so far: `pp`, `s1` (the root pool and tables are `w1`'s). Hypotheses: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichRecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

section g3
variable {kb ib : U64} {nc : Nat}

/-- `pp` at `w1r` (the record's `Pp` is `w1Pp`). -/
theorem rich_pp : (richZA kb ib nc).Pp = Fl4ProofsA64.P1.w1Pp := by
  unfold richZA w1vZA w1ZA; rfl

/-- `s1` at `w1r` (the record's `Tb` is `w1Tb`). -/
theorem rich_s1 : (richZA kb ib nc).S1 ⊆ Fl4ProofsA64.P1.w1Tb := by
  unfold richZA w1vZA w1ZA; exact fun _ h => h

end g3
end Fl4ProofsA64.P3.Wit

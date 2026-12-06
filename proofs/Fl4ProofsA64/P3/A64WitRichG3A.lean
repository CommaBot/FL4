/-
P3 (aarch64, A64 P7, line `rich`, E1 part 4): **group 3 (VSpace) of `RichRec`**, built up field by field.
Done so far: `pp`, `s1` (the root pool and tables are `w1`'s). Hypotheses: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichRecA
import Fl4ProofsA64.P3.A64WitRichG7A
import Fl4ProofsA64.P3.UtVsOkBootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

section g3
variable {kb ib : U64} {nc : Nat}

/-- `pp` at `w1r` (the record's `Pp` is `w1Pp`). -/
theorem rich_pp : (richZA kb ib nc).Pp = (w1ZA kb ib nc).Pp := by
  unfold richZA w1vZA w1ZA; rfl

/-- `s1` at `w1r` (the record's `Tb` is `w1Tb`). -/
theorem rich_s1 : (richZA kb ib nc).S1 ⊆ (w1ZA kb ib nc).S1 := by
  unfold richZA w1vZA w1ZA; exact fun _ h => h


section vs
variable {r now mt sl : U64} {uw : U64 → U64}

/-- **`vsOk` at `w1r`**: the reachable pages lie in `richPt`, where `rich_vrOK` places every word. -/
theorem rich_vsOk (P : BootLay1 kb ib nc) :
    UtVsOkA bst (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) richV w1Pp w1Tb w1Lv
      (richS kb ib nc r now mt sl uw) := by
  have sub : utVsPtA bst w1Pp w1Tb w1Lv (richS kb ib nc r now mt sl uw) ⊆ richPt := by
    rintro p (h | h)
    · have e0 : p.val = PLb := h.1
      have hw : p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := Or.inr (Or.inl e0)
      exact Set.mem_union_left _ (Set.mem_union_left _ hw)
    · have hw : p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := by
        rcases VsRt_sub h with g | g | g | g
        · exact Or.inl g
        · exact Or.inr (Or.inr (Or.inl g))
        · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr g)))
      exact Set.mem_union_left _ (Set.mem_union_left _ hw)
  exact ut_vrOK_monoA (rich_vrOK P) sub

end vs
end g3
end
end Fl4ProofsA64.P3.Wit

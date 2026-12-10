/-
P4 (DESIGN.md §9), S1, AArch64: **`IV.ite'` / `IV.when'`**: the conditional rules of `IV` with the `Decidable` instance taken
from the goal. No premises.
-/
import Fl4ProofsA64.P4.AcActivate2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `IV.ite` with the `Decidable` instance taken from the goal. -/
theorem IV.ite' {α : Type} {P : State Z → Prop} {Q : α → State Z → Prop} (c : Prop) (d : Decidable c)
    {m1 m2 : SMonad Z α} (h1 : c → IV aag P m1 Q) (h2 : ¬ c → IV aag P m2 Q) :
    IV aag P (@_root_.ite _ c d m1 m2) Q := by
  by_cases hc : c
  · letI := d; rw [if_pos hc]; exact h1 hc
  · letI := d; rw [if_neg hc]; exact h2 hc

theorem IV.when' {P : State Z → Prop} {Q : Unit → State Z → Prop} (c : Prop) (d : Decidable c) {m : SMonad Z Unit}
    (h : c → IV aag P m Q) (hn : ∀ s, P s → ¬ c → Q () s) : IV aag P (@NonDet.when _ c d m) Q := by
  unfold NonDet.when
  exact IV.ite' c d h fun hc => IV.pure () fun s hs => hn s hs hc

end

end Fl4ProofsA64.P4

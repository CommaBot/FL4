/-
P3 (aarch64, A64 P7, line `rich`, R2 part 2): **the `S1aR2` part of the rich J7** (`rich_J7R2A`), built in chunks.

Hypotheses: `BootLay1`, `BootLayA`, `BootKsA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichR2WalkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section r2
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- **Every cap of `richOS` at `w1r`**: an old `w1` cap (the slot's `w1` cap), one of the five `w1v` caps, a `Vcpu`, the
device Untyped, `Null` or the Thread cap. -/
theorem rich_cap_cases (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ richOS kb ib nc) :
    (y ∈ w1OS kb ib nc ∧ capA bst SR y = capA bst S1 y) ∨ (∃ k, k < 5 ∧ capA bst SR y = newC k) ∨
      (∃ k, k < 2 ∧ capA bst SR y = vcC k) ∨ capA bst SR y = devC ∨ capA bst SR y = .Null ∨
      capA bst SR y = tvC := by
  rcases capR_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy with
    ⟨hx, e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, -, -, e⟩ | ⟨-, e⟩
  · rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hx with e' | ⟨k, hk, -, e', -⟩
    · exact Or.inl ⟨hx, e.trans e'⟩
    · exact Or.inr (Or.inl ⟨k, hk, e.trans e'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))

end r2

end

end Fl4ProofsA64.P3.Wit

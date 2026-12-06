/-
P3 (aarch64, A64 P7, line `rich`, R2 part 8): **`rich_J7R2A`**, the `S1aR2` part of the rich J7 (`J7R2A` at `w1r`), from
`rich_J7R2A_hyp` (R2D) and `rich_vsLk` / `rich_ptFndAll` (R2LkA). Platform Stage-2 IPA width `n = 40`.
-/
import Fl4ProofsA64.P3.A64WitRichR2D
import Fl4ProofsA64.P3.A64WitRichR2LkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

section r2e
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw

/-- **The `S1aR2` part of the rich J7** at the platform width `n.val = 40`. -/
theorem rich_J7R2A {A : Type} (ar : machine.Arch A) (P : BootLay1 kb ib nc) (n : U64) (hn : n.val = 40)
    (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) :
    J7R2A bst (w1Ar ar) n richPt (richZA kb ib nc) (KtH (richH kb ib nc) {bwv KTb}) (richOS kb ib nc) SR σ m :=
  rich_J7R2A_hyp (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) ar P n (by omega) (rich_vsLk (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P) (rich_ptFndAll (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P n hn) σ m

end r2e

end

end Fl4ProofsA64.P3.Wit

#print axioms Fl4ProofsA64.P3.Wit.rich_J7R2A

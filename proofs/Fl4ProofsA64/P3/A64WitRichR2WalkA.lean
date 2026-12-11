/-
P3 (aarch64, A64 P7, line `rich`, R2 part 1): **word reads of `richS` in the VS block** (helper for `S1aR2` at `w1r`).

`richS`'s memory reads, at the two ASID-pool words of the Stage-2 root and the window, at the Stage-2 / window block
`[S2n, NEn)` and off every other new range, as `w1vM` does. Hypotheses: `nc ≤ 128`. Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG7A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

section rd
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw

/-- A word of the Stage-2 / window block or an ASID-pool word reads `w1vM`'s value: none of the new ranges and the
root TCB's bound word meets them. -/
theorem richVs_eq {b : U64} (hnc : nc ≤ 128) (hb : b.val = PLn + 16 ∨ b.val = PLn + 24 ∨ (S2n ≤ b.val ∧ b.val < NEn)) :
    bL.mem SR b = w1vM (w1M kb ib nc r now mt sl uw) b := by
  by_cases hal : Aligned b
  · rw [richMem hal, richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    unfold w1vFM
    rw [if_neg (by omega)]
  · have hn : ¬ b.val % 8 = 0 := hal
    refine (BS.m_un _ hal).trans ?_
    unfold w1vM
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]

end rd

end

end Fl4ProofsA64.P3.Wit

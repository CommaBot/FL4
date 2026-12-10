/-
P3 (aarch64, A64 P7, line `rich`, E5): **shared readings at `w1r` for the four VS arms** (transport from `w1vS` to `richS`).

* `richMemV_keep`: a word off every rich-new range (`vcLo`, `tsLo`..`dvLo`, `TVn`, `VRn`, `VBn`, `RTb + 3664`) reads its
  `w1vS` word (`bL.mem SR b = bL.mem SV b`);
* `richMem_new`: the word at offset `o` of the new slot `k` (Stage-2 root, HW, mapped T2, unmapped PT, Large frame);
* `capR_newAt`: the cap of the new slot `k` (`53 + nc + k`) at `richS` is `newC k`.

The page-table words of `S2n..NEn` and the window words are read through `richMemV_keep` and the `w1v` lemmas.
Hypotheses: none beyond `nc ≤ 128`. Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichRdA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

section vsrd
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "SV" => w1vS kb ib nc r now mt sl uw

/-- **A word off every rich-new range reads its `w1v` word.** -/
theorem richMemV_keep {b : U64} (h1 : b.val < vcLo nc ∨ vcLo nc + 64 ≤ b.val)
    (h2 : b.val < tsLo nc ∨ dvLo nc + 32 ≤ b.val) (h3 : b.val < TVn ∨ TVn + 4096 ≤ b.val)
    (h4 : b.val < VRn ∨ VRn + 4096 ≤ b.val) (h5 : b.val < VBn ∨ VBn + 4096 ≤ b.val)
    (h6 : b.val ≠ RTb + 3664) : bL.mem SR b = bL.mem SV b := by
  exact richMem_keepEq (fun _ => richFM_keep h1 h2 h3 h4 h5 h6)

/-- **The word at offset `o` of the new slot `k`** (read at `richS`). -/
theorem richMem_new {b : U64} {k o : Nat} (hk : k < 5) (ho : o < 32) (hnc : nc ≤ 128)
    (hb : b.val = newLo nc + (32 * k + o)) : bL.mem SR b = newSlotW (32 * k + o) := by
  rw [richMemV_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact memV_new hk ho hb

/-- **The cap of the new slot `k` at `richS`**: `newC k` (the Stage-2 root, `HW`, the mapped `T2`, the unmapped page table,
the `Large` frame). -/
theorem capR_newAt (hnc : nc ≤ 128) {x : U64} {k : Nat} (hk : k < 5) (hx : x.val = newLo nc + 32 * k) :
    capA bst SR x = newC k := by
  have h8 := wa8 (x := x) (by omega)
  rw [capA_w]
  show CapRt.decodeF (bL.mem SR x).bv (bL.mem SR (wa x 8#u64)).bv = _
  rw [richMem_new (k := k) (o := 0) hk (by omega) hnc (by omega),
    richMem_new (k := k) (o := 8) hk (by omega) hnc (by omega)]
  have w0 : newSlotW (32 * k + 0) = bwv (newW0 k) := by
    unfold newSlotW; rw [if_pos (by omega), show (32 * k + 0) / 32 = k by omega]
  have w1 : newSlotW (32 * k + 8) = bwv (newW1 k) := by
    unfold newSlotW; rw [if_neg (by omega), if_pos (by omega), show (32 * k + 8) / 32 = k by omega]
  rw [w0, w1]
  exact new_dec hk

end vsrd

end

end Fl4ProofsA64.P3.Wit

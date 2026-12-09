/-
P3 (aarch64, A64 P7, line `rich`, R2 part 5): **the shared parameter sets of `rich_J7R2A`** (`Tb`, `Lv`, `Te`, `Re`, `bits`),
so that `rich_vsLk` / `rich_ptFndAll` (E3) and `VsTyR` / `S2TyR` / `TeH` / `place` / `paths` (R2D) use one choice.
-/
import Fl4ProofsA64.P3.A64WitRichR2C
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- Stage-1 tables: the plain `w1` tables, the kernel table, the window root `HWn` and its link page `HWn + 4096`. -/
def richTb : Set U64 := insert (bwv HWn) (insert (wa (bwv HWn) 4096#u64) (insert (bwv KTb) w1Tb))

/-- Stage-1 levels: `w1Lv`, the kernel table at 1, the window root at 0 and its link page at 1. -/
def richLv : U64 → Nat :=
  Function.update (Function.update (Function.update w1Lv (bwv KTb) 1) (wa (bwv HWn) 4096#u64) 1) (bwv HWn) 0

/-- Stage-2 objects: the Stage-2 root and the mapped Stage-2 `PageTable`. -/
def richTe : Set U64 := {bwv S2n, bwv T2n}

/-- Stage-2 levels (`Re p + 1 = s2lv n` for the root): root 2, `T2n` 1. -/
def richRe (p : U64) : Nat := if p = bwv S2n then 2 else 1

/-- Stage-2 object sizes: the root is 13 bits (`n.val ≤ 42`), `T2n` 12. -/
def richBits (p : U64) : Nat := if p = bwv S2n then 13 else 12

end

end Fl4ProofsA64.P3.Wit

/-
P3 (aarch64, A64 P7, line `rich`, E3 part 3): **the non-R2 part of `RichG6.j7` at `w1r`.**

`J7A bst R` at `Z = richZA`, `H = KtH (richH …) {kt}`, `OS = richOS`, `s = richS`: `VrOK`, `PoolNamed`, `S1aArmCol`,
`S1aCapCol`, `VcCap`, `DevFrAl`, `HiCap511`, `SchedPageA ⊆ Pt`, the schedApart clause, `FrUb`, the `Ub` facts, with
the page set `richPt` and the user words `richUb` below. `R richPt …` (`J7R2A`, the `S1aR2` part) is an explicit
hypothesis of `rich_J7A_of`; the R2 executor's theorem fills it (handoff `a64p7-richR2.md`).
Hypotheses: `BootLay1`, `BootLayA`, `BootKsA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichG6A
import Fl4ProofsA64.P3.Stage3J7A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-- **The page-table pages `Pt` of the rich J7** (`w1Pt`, the kernel table, the Stage-2 root's two pages, the window's two
pages, the Stage-2 table and the unmapped table). -/
def richPt : Set U64 :=
  w1Pt ∪ {bwv KTb} ∪ {bwv S2n, bwv (S2n + 4096), bwv HWn, bwv H1n, bwv T2n, bwv UPn}

/-- **The user words `Ub` of the rich J7**: `w1Ub` and the aligned words of the 2 MiB frame. -/
def richUb : Set U64 := w1Ub ∪ {b | Aligned b ∧ FRn ≤ b.val ∧ b.val < FRn + 2097152}

end

end Fl4ProofsA64.P3.Wit

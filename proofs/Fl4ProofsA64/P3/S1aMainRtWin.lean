import Fl4ProofsA64.P1.S1aActUtPlaceN
import Fl4ProofsA64.P1.BootW1Items

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **the root Untyped lies in the kernel window** (`rtWin_utb`: `RtWin (bwv UTb) 20#u64`, the `TcbTgt.win` supply of main-line step 3).

`UTb` is the boot constant of the root Untyped's address, `2^20` its size: the window fact is two numeric inequalities (`PPTR_BASE ≤ UTb`, `UTb + 2^20 ≤ PPTR_BASE + 2^44`), not a fact read off a state; so it holds at every state of the line (the first two steps do not change the source Untyped's address or size, both are cap-word values the steps keep: `UtWinCapA` of `ut_utWin` is the state form of the same numbers).
This also discharges, at the root Untyped, the W35 premise "the Untyped lies in the kernel window" of the Notification Retype (`RtEN`, `[V?]` in `S1aActUtWin`): `RtWin` is the whole of it for this Untyped.
Premises: none. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P0.Consts

/-- **The root Untyped `[UTb, UTb + 2^20)` lies in the kernel window.** -/
theorem rtWin_utb : RtWin (bwv UTb) 20#u64 := by
  unfold RtWin
  rw [vUT, layout.PPTR_BASE.val_eq]
  refine ⟨by norm_num, ?_⟩
  show UTb + 2 ^ (20#u64 : U64).val ≤ _
  norm_num

end Fl4ProofsA64.P3

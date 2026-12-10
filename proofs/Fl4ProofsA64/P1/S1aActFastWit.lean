import Fl4ProofsA64.P1.S1aEntryFastDecA
import Fl4ProofsA64.P1.BootWit

/-!
P1 (aarch64, Wave 34 slot 1): **`StoreExt` holds at the witness store `bst`.**

`StoreExt st` (S1aEntryFastDecA / FastDecline) says two states with the same aligned words, kernel base and core are equal. Wave 32's `BootWit.BS`
was a function on *all* addresses, so `StoreExt bst` was false (`not_storeExt_bst`, deleted). Wave 34 makes `BS` the subtype of states whose
words at unaligned addresses are 0 (x86_64's `BootStore.BS`), with the smart constructor `BS.of`; **`BootWit.bs_ext : StoreExt bst`** is proved there
and re-stated here as **`storeExt_bst`**. The `fast = true` theorems that take [P] `StoreExt` (`syscall.syscall.fast_of_general`, `fast.exit`, `sysFast`)
can be instantiated at `bst`. No premise.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1 BootWit

/-- **`StoreExt` holds at the witness store** (module docstring). -/
theorem storeExt_bst : StoreExt (L := bL) bst := bs_ext

end Fl4ProofsA64.P1.W7.R.ST

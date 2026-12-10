import Fl4ProofsA64.P1.S1aEntryFastDecA
import Fl4ProofsA64.P1.BootWit

/-!
P1 (aarch64, Wave 32 slot 1): **`StoreExt` is false at the witness store `bst`.**

`StoreExt st` (S1aEntryFastDecA / FastDecline) says two states with the same aligned words, kernel base and core are equal. The witness store
`BootWit.bst` is a function on *all* addresses (`BS.m : U64 → U64`), so two states differing at an unaligned address are a counterexample:
**`not_storeExt_bst`**. Consequence: the `fast = true` theorems that take [P] `StoreExt` (`syscall.syscall.fast_of_general`, `fast.exit`, `sysFast`)
cannot be instantiated at `bst`; a closed `fast = true` witness needs a store whose memory is the aligned words only. No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1 BootWit

/-- **`StoreExt` fails at the witness store** (module docstring). -/
theorem not_storeExt_bst : ¬ StoreExt (L := bL) bst := by
  intro h
  have e := h ⟨fun _ => 0#u64, 0#u64, 0#u64⟩ ⟨Function.update (fun _ => 0#u64) 1#u64 5#u64, 0#u64, 0#u64⟩
    (fun x hx => by
      show (0#u64 : U64) = Function.update (fun _ => 0#u64) 1#u64 5#u64 x
      have : x ≠ 1#u64 := fun e => by subst e; exact absurd hx (by decide)
      rw [Function.update_of_ne this])
    rfl rfl
  have := congrArg (fun q : BS => q.m 1#u64) e
  simp at this

end Fl4ProofsA64.P1.W7.R.ST

import Fl4ProofsA64.P1.QueueInv
import Fl4ProofsA64.P1.MdbA64

/-!
P1 (aarch64, Wave 36 slot 5): **the words a CDT insert writes** (`InsFoot`), the old successor of a slot (`nxA`) and the two-word slot read (`RdW`) — definitions only, upstream of the retype footprint (`MdbTreeL`) and of the `TCBConfigure` value leaves (`S1aCfgTVal`).

`InsFoot D src nx`: the destination's four words, the source's `NEXT`, the old successor's `PREV` (when there is one). Premises: none. Not covered: values (`S1aCfgTVal.insW`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- **A slot's words** `x`, `x+8` (its cap). -/
def RdW (x b : U64) : Prop := b = x ∨ b = wa x 8#u64

/-- **The words a CDT insert writes**: the destination's four words, the source's `NEXT`, the old successor's `PREV` (when there is one). -/
def InsFoot (D src nx b : U64) : Prop :=
  b = D ∨ b = wa D 8#u64 ∨ b = wa D 16#u64 ∨ b = wa D 24#u64 ∨ b = wa src 24#u64 ∨ (nx ≠ 0#u64 ∧ b = wa nx 16#u64)

/-- **`InsFoot` is among six words** (the unconditional form: the old successor's `PREV` word is `wa nx 16` whether or not `nx = 0`). -/
theorem InsFoot.six {D src nx b : U64} (h : InsFoot D src nx b) :
    b = D ∨ b = wa D 8#u64 ∨ b = wa D 16#u64 ∨ b = wa D 24#u64 ∨ b = wa src 24#u64 ∨ b = wa nx 16#u64 := by
  rcases h with h | h | h | h | h | ⟨-, h⟩ <;> simp [h]

/-- The source's old successor, as the kernel reads it. -/
abbrev nxA (st : machine.Store S) [L : LawfulStore st] (s : S) (src : U64) : U64 := sxF (L.mem s (wa src 24#u64))

theorem al_wa {x k : U64} (hx : Aligned x) (hk : k.val % 8 = 0) : Aligned (wa x k) := by
  unfold Aligned at *
  rw [core.num.U64.wrapping_add_val_eq]
  simp [U64.size_def, U64.numBits]; omega


end

end Fl4ProofsA64.P1.W7.R.ST

/-
P1 (aarch64, A64-S1A gen 13, trimmed gen 15): **`DecArmKK3`**, the `kk` of S1aStepH's `armQH_s1a`.

* **`DecArmKK3`** := S1aArmZ2's `DecArmKK ∨ TCB SetPriority` (the non-deleting arms that keep the `OS` words).

Gen 15 (Architect ruling 11:01Z) retired the transitional tops of this module (`armQZ3_s1a`, `DecArmS1a3`,
`s1aStep3`), superseded by S1aStepH's `s1aStepH`; `DecArmKK3` stays because `armQH_s1a`'s post uses it.

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.S1aStep
import Fl4ProofsA64.P1.MdbArmQZ3
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

namespace W7
namespace R
namespace ST

/-- **`DecArmKK` and TCB SetPriority** (module docstring). -/
def DecArmKK3 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmKK cap lbl ∨ ∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetPriority

end ST
end R
end W7

end Fl4ProofsA64.P1

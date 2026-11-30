/-
P1 (aarch64, A64-S1A gen 2): **`KsBridge` built from the a64 line's block facts** (Architect ruling 03:05Z, item 2;
a64 gen 136 on `par/a64-next`, `74020e7e6` / `4609e7d1c`, merged into `par/a64-s1a`).

S1aNonUser's `KsBridge st H OS Ub s` (gen 1, a thin [J] bridge, each field verbatim S1b gen 10's `PlaceA.ks` /
`ksIn` / `slotKs`, `UbA.ksU`, `omegaUb_eq`'s `hT`) now follows field by field from a64's facts at `kb = L.ksb s`:

* `ks`, `ksIn` — the two halves of S1aPlace's restated `HeapKsOff` (x86 `JKern.hks` / `hksIn` shape, the `other`
  half tightened to the globals and the ASID table);
* `slotKs` — S1aKsGlob's `SlotKs` (case fact, ruled 02:53Z);
* `ksU` — S1aKsGlob's `KsU` (case fact, ruled 02:53Z);
* `hT` — S1aKsGlob's `TabOm` (derived from `VrOK` at `H.omega`, `tabOm_of_vrOK`) through S1aNonUser's
  `asW_iff_atAF`.

**`KsBridge.of`** (the four facts) and **`KsBridge.of_vrOK`** (`TabOm` from the decode's / `DelIn`'s `VrOK`). So
`KsBridge` is no longer a premise of its own: it is these case facts (plus `VrOK`), and its consumers
`KsBridge.omega_asW` / `KsBridge.userKsOff` read only them.

Named premises: none. Case facts: a64's `HeapKsOff`, `SlotKs`, `KsU` (as ruled).
-/
import Fl4ProofsA64.P1.S1aKsGlob
import Fl4ProofsA64.P1.S1aNonUser
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {OS : Set U64}

namespace W7
namespace R
namespace ST

/-- **`KsBridge` from a64's block facts** (module docstring). -/
theorem KsBridge.of {Ub : Set U64} {s : S} (hks : HeapKsOff H (L.ksb s)) (hS : SlotKs OS (L.ksb s))
    (hU : KsU Ub (L.ksb s)) (hT : TabOm H (L.ksb s)) : KsBridge st H OS Ub s :=
  ⟨hks.1, hks.2, hS, hU, fun hi h => hT _ (asW_iff_atAF.2 ⟨hi, h, rfl⟩)⟩

/-- **`KsBridge` with `TabOm` from `VrOK` at `H.omega`** (the decode's / `DelIn`'s record). -/
theorem KsBridge.of_vrOK {Sg Scs OS' Vc Ub Pt : Set U64} {Z : U64 → Nat} {s : S} (hks : HeapKsOff H (L.ksb s))
    (hS : SlotKs OS (L.ksb s)) (hU : KsU Ub (L.ksb s)) (hvr : VrOK H.omega Sg Scs Z OS' Vc Ub (L.ksb s) Pt) :
    KsBridge st H OS Ub s :=
  KsBridge.of hks hS hU (tabOm_of_vrOK hvr)

end ST
end R
end W7

end

end Fl4ProofsA64.P1

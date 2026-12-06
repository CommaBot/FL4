/-
P3 (aarch64, A64-P3 Stage 5, line witvs, spike S3.0): **the model arch serves the VS arms unchanged.**

The arms `frameMapS2`, `ptMapHi`, `ptMapS2`, `ptUnmapT2` ask the arch for `ArchKeepsA` and `S2IpaE`; both hold at
the witness world's `AR1` (`P3/A64Wit2ArchA`) with the trivial arch relation. None of the four arms mentions
`fl4A64Virt` or `Arch::virtualization` (only `untyped::decode` and the Retype arms do), so a VS top needs neither
value of `fl4A64Virt`: no `OpaqueVsWA` and no second arch, and no clash with witSu's `OpaqueUtWA`
(`fl4A64Virt = false`). A clash would arise only if the VS objects were *created* by Retype (types 12 / 13 need
`fl4A64Virt = true`); `w1v` builds them in the initial state.

Named premises: `OpaqueWA` [P] (`ipaBits`). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64Wit2ArchA
import Fl4ProofsA64.P3.VsMapJA
import Fl4ProofsA64.P3.ExtVsTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

theorem wit_archKeeps : ArchKeepsA AR1 (fun (_ : WA) (_ : HwRootA) => True) :=
  ⟨fun _ _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ _ _ _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ => rfl⟩

theorem wit_s2Ipa (O : OpaqueWA) (a : WA) : S2IpaE AR1 a := ⟨40#u64, rfl, by rw [O.ipaBits]; rfl⟩

end Fl4ProofsA64.P3.Wit

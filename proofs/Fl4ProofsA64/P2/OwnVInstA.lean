/-
# P2 (AArch64 integration): **the `VMapA` instance of the rule-7/8 map** (`OwnMapV.ownV`)

P2-A64E's stage-2 chain (`P2/OwnVA.lean`, `P2/E2EVA.lean`, `P2/E2EFl4VA.lean`) is stated over a map instance
`M : E2EVA.VMapA`, whose `spec` field asks `OwnVSpec` of the map. With rule 8 widened by the FP/SIMD image
(`OwnMapV.GuestOff` = `AvoidWA.GuestOffA`, the Architect's ruling of 21:29Z), P2-A64V's `OwnMapV.ownV`
(`P2/OwnMapVcpu.lean`) is such a map:

* **`OwnMapV.special_iff`**: `Special K b ↔ SpecA K.toKLayout K.vcpus K.vcpuOf b` (`Iff.rfl`: `InVcpu` is `InVcA`'s
  member form, `GuestW` is `GuestWA`);
* **`OwnMapV.ownV_spec`**: `OwnVSpec K.toKLayout K.vcpus K.vcpuOf (ownV K)` under `RegionOKV` / `UserOKV`: `off` =
  `ownV_off`, `mem` = `ownV_on_mem`, `vbase` = `ownV_vtcb`, `v7` = `ownV_data`, `gstate` / `greg` = `ownV_guest`
  (`guestOwner`), `mh` = `moveHeldV`, `od` = `ownDepV`;
* **`OwnMapV.vmapV`**: the instance `KV := KLayoutV`, `toK := toKLayout`, `Vc := vcpus`, `vcpuOf`, `ow := ownV`,
  `ROK K := RegionOKV K ∧ UserOKV K`; `base` / `user` / `vn` are `RegionOKV.base` / `UserOKV.base` /
  `RegionOKV.none`.

Premises: `RegionOKV` / `UserOKV` [J] (`OwnMapVcpu`'s module docstring), carried as `vmapV.ROK`. No new premise.
-/
import Fl4ProofsA64.P2.E2EVA
import Fl4ProofsA64.P2.OwnMapVcpu
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.OwnMapV
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InW region)
open Fl4ProofsA64.P2.AvoidWA (SpecA OwnVSpec RegOffA FpOffA)

noncomputable section

variable {K : KLayoutV}

/-- Rules 7 and 8 decide exactly P2-A64E's `SpecA` words. -/
theorem special_iff {b : U64} : Special K b ↔ SpecA K.toKLayout K.vcpus K.vcpuOf b := Iff.rfl

/-- **`ownV` satisfies `OwnVSpec`** (module docstring). -/
theorem ownV_spec (hK : RegionOKV K) (hU : UserOKV K) :
    OwnVSpec K.toKLayout K.vcpus K.vcpuOf (ownV K) where
  off m b h := ownV_off (special_iff.not.mpr h)
  mem m m' b h := ownV_on_mem hK (special_iff.mpr h)
  vbase m v hv := ownV_vtcb hK hv m
  v7 m v b hv hb ho := ownV_data hK ⟨hv, hb⟩ ho
  gstate m t b hr hv ho := by
    rw [ownV_guest hK hr hv (Or.inr ho), ho]
    simp [guestOwner]
  greg m t b hr hv ho := by
    rw [ownV_guest hK hr hv (Or.inl ho)]
    unfold guestOwner
    unfold RegOffA FpOffA at ho
    exact if_neg (by omega)
  mh := moveHeldV hK
  od := ownDepV hK hU

/-- **The `VMapA` instance of `ownV`** (module docstring). -/
def vmapV : E2EVA.VMapA where
  KV := KLayoutV
  toK := KLayoutV.toKLayout
  Vc := KLayoutV.vcpus
  vcpuOf := KLayoutV.vcpuOf
  ow := ownV
  ROK K := RegionOKV K ∧ UserOKV K
  base _ h := h.1.base
  user _ h := h.2.base
  vn _ h := fun v hv b hb => h.1.none v b ⟨hv, hb⟩
  spec _ h := ownV_spec h.1 h.2

theorem vmapV_ow (K : KLayoutV) : vmapV.ow K = ownV K := rfl

theorem vmapV_toK (K : KLayoutV) : vmapV.toK K = K.toKLayout := rfl

end

end Fl4ProofsA64.P2.OwnMapV

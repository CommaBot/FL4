/-
# P2 (AArch64, A64-P3 gens 2–4, stage S1b): the `ARMVCPURun` layout facts at the bridge layout

`layoutVA`: `layoutA` (`P2/S1bLay.lean`) with P1's VCPU set `Vc` and the `VCPU` words read off memory `m`. At it,
P2-A64V gen 3's conventions and its premises `VmLayA` / `RegionOK` become theorems:

* (gen 3: at the seven-slot `layoutA`, slots = `OS`) `vcLink_of_P1`: `VcLink` [J] (P2-A64V's layout convention) holds by construction (user words `U`);
* `vxLay_of_P1`: `VxLay` [J] from `EntryInvA`, `PlaceA` and P1's VCPU typing `VcOK` / `VcTy` (`vxLayA_of`);
* `regionOKV_of_P1`: `RegionOKV` [J] from the same and `hVH` (P2-A64V's `VcpuHeapA` convention: the VCPUs are
  4 KiB `other` heap objects; not an A64 P1 fact on this base, the held `QueueVcTy` edits);
* `vcpuOfOK_of`: `VcpuOfOK` at the entry memory.

`VcOK` / `VcTy` / `hVH` are hypotheses (P1's VCPU typing is under the held `QueueVcTy` edits; it is not part of
`EntryInvA` here).
-/
import Fl4ProofsA64.P2.S1bLay
import Fl4ProofsA64.P2.VcpuLayJ
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P1.W7.R.ST (VcOK VcTy)
open Fl4ProofsA64.P2.OwnMap (KLayout fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV RegionOKV VcpuOfOK)
open Fl4ProofsA64.P2.PathObl (VxLay VcLink VcpuHeapA vxLayA_of regionOKVA_of)

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs OS U Ac Pp Tb Vc : Set U64} {Lv : U64 → Nat} {s : S} {n : Nat}

/-- **The bridge layout with VCPUs** (module docstring). -/
def layoutVA (H : Heap) (ksb : U64) (n : Nat) (OS U Vc : Set U64) (m : U64 → U64) : KLayoutV where
  toKLayout := layoutA H ksb n OS U
  vcpus := Vc
  vcpuOf := fun t => m (fld t OwnMap.oVCPU)

/-- `VcLink` [J] holds by construction. -/
theorem vcLink_of_P1 (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (m : U64 → U64) :
    VcLink (layoutVA H (L.ksb s) n OS U Vc m) Cs H.ntfns OS Vc U :=
  ⟨rfl, fun _ h => h, fun _ h => h, fun c hc => (hcs c).2 hc, rfl⟩  -- gen 4: P2-A64X's `user : K.user = Ub`

/-- **`VxLay` of the layout** [J] discharged, from P1's VCPU typing. -/
theorem vxLay_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (m : U64 → U64)
    (hF : VcOK H.tcbs H.scs H.scBits OS Vc U)
    (hT : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc U s) :
    VxLay (layoutVA H (L.ksb s) n OS U Vc m) :=
  vxLayA_of (vmLayA_of_P1 E P hcs hn) E.heap (vcLink_of_P1 hcs m) hF hT rfl

/-- **`RegionOKV` of the layout** [J] discharged, from P1's VCPU typing and `hVH`. -/
theorem regionOKV_of_P1 (E : EntryInvA st H Cs OS U Ac Pp Tb Lv s) (P : PlaceA st H OS U Pp s)
    (hcs : ∀ c : U64, c ∈ Cs ↔ c.val < n) (hn : n ≤ 128) (m : U64 → U64)
    (hVH : ∀ v ∈ Vc, H v = some (.other 12)) (hF : VcOK H.tcbs H.scs H.scBits OS Vc U)
    (hT : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc U s) :
    RegionOKV (layoutVA H (L.ksb s) n OS U Vc m) :=
  regionOKVA_of (regionOK_of_P1 E P hcs hn fun _ h => h) (vmLayA_of_P1 E P hcs hn) E.heap hVH (vcLink_of_P1 hcs m) hF hT
    E.sq rfl

/-- `VcpuOfOK` at the memory the layout's record is read from. -/
theorem vcpuOfOK_of (m : U64 → U64) : VcpuOfOK (layoutVA H (L.ksb s) n OS U Vc m) m := fun _ _ => rfl

end

end

end Fl4ProofsA64.P2.S1b

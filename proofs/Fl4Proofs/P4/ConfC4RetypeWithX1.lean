/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, `retypeRegionWith`** (FL4's `retype_region` with `obj_bits_api` as a parameter,
`Fl4Spec/Ext/TcbSize.lean`; with `fl4ObjBitsApi` a TCB is 4 KiB).

`xc4_ptrsOf` is `ptrsOf` with the size function as a parameter; `xc4_retypeRegionWith_mem` is `retypeRegion_mem`; the body of the retype arm
with that parameter (`xc4_retypeBody`) respects the equivalence for every non-architecture type, as `retypeBody_rr` (`ConfUtRetypeX`).
Premises: `hna` (no architecture type, the TCB included) and those of `retypeBody_rr`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfUtRetypeX
import Fl4Spec.Ext.TcbSize

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The addresses of the new objects, the size function a parameter. -/
def xc4_ptrsOf (bits : ApiObjectType → Nat → Nat) (ptr : ObjRef) (n oBits : Nat) (type : ApiObjectType) : List ObjRef :=
  (List.range n).map fun p => ptrAdd ptr (p * 2 ^ bits type oBits)

theorem xc4_retypeRegionWith_mem {bits : ApiObjectType → Nat → Nat} {ptr : ObjRef} {n oBits : Nat} {type : ApiObjectType} {dev : Bool}
    {σ : State DetExt} {x : List ObjRef × State DetExt}
    (h : x ∈ ((retypeRegionWith bits ptr n oBits type dev : SMonad DetExt (List ObjRef)) σ).1) :
    x.1 = xc4_ptrsOf bits ptr n oBits type ∧ ((type = .untyped ∧ x.2 = σ) ∨
      (type ≠ .untyped ∧ x.2 = rgSt σ (xc4_ptrsOf bits ptr n oBits type) (defaultObject type dev oBits σ.curDomain))) := by
  unfold retypeRegionWith at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨u3, s3⟩, hy3, h3⟩ := bind_mem h2
  have hx := pure_mem h3
  subst hx
  refine ⟨rfl, ?_⟩
  rcases when_memS hy3 with ⟨hc, hm⟩ | ⟨hc, e⟩
  · right
    refine ⟨hc, ?_⟩
    obtain ⟨y4, hy4, h4⟩ := bind_mem hm
    have e4 : y4 = (σ.kheap, σ) := hy4
    subst e4
    obtain ⟨y5, hy5, h5⟩ := bind_mem h4
    have e5 : y5 = (σ.curDomain, σ) := hy5
    subst e5
    obtain ⟨y6, hy6, h6⟩ := bind_mem h5
    have e6 := pure_mem hy6
    subst e6
    have e7 : (u3, s3) = ((), { σ with kheap := (xc4_ptrsOf bits ptr n oBits type).foldr (fun p kh => Function.update kh p (some (defaultObject type dev oBits σ.curDomain))) σ.kheap }) := h6
    exact (Prod.mk.inj e7).2
  · left
    exact ⟨not_not.mp hc, (Prod.mk.inj e).2⟩

end

end Fl4Proofs.P4

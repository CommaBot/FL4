/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 polish: `invokeUntyped` for every object type**, PML4 included
(l4v `invoke_untyped_reads_respects_g`; `invokeUntyped_rr` without `hna`, closing review item X-C1 P2-1).

Premises beyond `invokeUntyped_rr`: `GlobalsEquivX` of the start states; when the invocation resets, `XugFar` in both
([S], seL4 `valid_global_refs`); for a PML4 retype, 4 KiB alignment of the global PML4 and of the new objects. No [J]/[W].
-/
import Fl4Proofs.P4.ConfUtTopX
import Fl4Proofs.P4.ConfUtArchX
import Fl4Proofs.P4.ConfUtGlobalsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem invokeUntyped_rr_any (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hG : GlobalsEquivX s t)
    {p : ObjRef} {cref : CnodeIndex} {reset : Bool} {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {isDevice : Bool} (hp : aag.canRead p) (hc : aag.canRead s.curSc)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs p = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hfar : reset = true → XugFar s (p, cref) ∧ XugFar t (p, cref))
    (hgal : newType = .archObject .pml4Obj → s.archState.x64GlobalPml4.toNat % 4096 = 0)
    (hal : newType = .archObject .pml4Obj → ∀ r ∈ ptrsOf retypeBase slots.length objSz newType, r.toNat % 4096 = 0) :
    ERun aag l (invokeUntyped (.retype (p, cref) reset base retypeBase newType objSz slots isDevice) : PMonad DetExt Unit) s t := by
  unfold invokeUntyped
  refine err_bind (fun x hx y hy => ?_) (fun _ s1 t1 h1 g1 hI1 hA1 => ?_)
  · by_cases hr : reset = true
    · subst hr
      unfold NonDetE.whenE at hx hy
      rw [if_pos rfl] at hx hy
      exact resetUntypedCap_rr aag l hI hA hp hc x hx y hy
    · unfold NonDetE.whenE at hx hy
      rw [if_neg hr] at hx hy
      obtain rfl := returnOkE_mem hx
      obtain rfl := returnOkE_mem hy
      exact ⟨rfl, hI, hA⟩
  · have k1 : s1.cdt = s.cdt := KVE.whenE (K := fun σ : State DetExt => σ.cdt = s.cdt) _ (fun _ => resetUntypedCap_cdt _ _) s rfl _ h1
    have k2 : t1.cdt = t.cdt := KVE.whenE (K := fun σ : State DetExt => σ.cdt = t.cdt) _ (fun _ => resetUntypedCap_cdt _ _) t rfl _ g1
    have cs1 : CdtLab aag s1 := fun a q h => cs a q (by have h' : s1.cdt a = some q := h; rw [k1] at h'; exact h')
    have ct1 : CdtLab aag t1 := fun a q h => ct a q (by have h' : t1.cdt a = some q := h; rw [k2] at h'; exact h')
    have fr : XugK s s1 ∧ XugK t t1 := by
      by_cases hr : reset = true
      · unfold NonDetE.whenE at h1 g1
        rw [if_pos hr] at h1 g1
        exact ⟨xug_reset (hfar hr).1 h1, xug_reset (hfar hr).2 g1⟩
      · unfold NonDetE.whenE at h1 g1
        rw [if_neg hr] at h1 g1
        have e1 := (Prod.mk.inj (returnOkE_mem h1)).2
        have e2 := (Prod.mk.inj (returnOkE_mem g1)).2
        rw [e1, e2]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hG1 : GlobalsEquivX s1 t1 := xug_globals hG fr.1 fr.2
    have hgal1 : newType = .archObject .pml4Obj → s1.archState.x64GlobalPml4.toNat % 4096 = 0 := fun h => by
      rw [fr.1.1]; exact hgal h
    exact liftE_rr (fun a ha b hb => ⟨rfl, retypeBody_rr_any hI1 hA1 hG1 hp hdest cs1 ct1 hgal1 hal ha hb⟩)

end

end Fl4Proofs.P4

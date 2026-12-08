/-
P4 (DESIGN.md §9), S2f, x86 line `x86-AcVs-map`: **`PasRefined` across a map that adds leaf frames** (l4v `store_pte_pas_refined` for a PTE that maps a frame).

`PasRefined.of_vsLeaf`: replacing one VSpace object `ko` by `ko'` that has no more reach than `ko` (`VsObjReach`: no new table edge, no new pool entry) keeps
`PasRefined` when every new `VsEdge` (a frame the entry maps) is already in the policy at the table's label. The map direction of `AcVsShrink.of_vsGrow` for
the case that cannot change reachability; linking a table (a new `VsTable` edge) is separate and needs `[J-x86-link]`.
-/
import Fl4Proofs.P4.AcInvArch

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem PasRefined.of_vsLeaf {σ σ' : State Z} {p : ObjRef} {ko ko' : KernelObject} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some ko) (hk : σ'.kheap = Function.update σ.kheap p (some ko'))
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (h : VsObjReach ko ko')
    (hedge : ∀ x ∈ VsEdge ko', x ∈ VsEdge ko ∨ (aag.objAbs p, x.2, aag.objAbs x.1) ∈ aag.policy) :
    PasRefined aag σ' := by
  have nv : NvEq σ σ' := fun q ko0 hn => by
    by_cases hq : q = p
    · subst hq
      rw [hk, Function.update_self, hold]
      constructor
      · intro e; exact absurd (Option.some.inj e ▸ h.vs.2) hn
      · intro e; exact absurd (Option.some.inj e ▸ h.vs.1) hn
    · rw [hk, Function.update_of_ne hq]
  refine PasRefined.of_vsGrow hp nv hc hi (fun q x hx => ?_)
    (fun hi' p0 hp0 => Or.inl (by rw [← ha]; exact hp0)) (fun asid pp root f ht hf he => ?_)
  · obtain ⟨ko0, hr, hq, hxe⟩ := hx
    have hr0 := hr.of_objShrink hold hk ha h
    by_cases hqp : q = p
    · subst hqp
      rw [hk, Function.update_self] at hq
      cases hq
      rcases hedge x hxe with h1 | h1
      · exact Or.inl ⟨ko, hr0, hold, h1⟩
      · exact Or.inr h1
    · rw [hk, Function.update_of_ne hqp] at hq
      exact Or.inl ⟨ko0, hr0, hq, hxe⟩
  · refine Or.inl ⟨by rw [← ha]; exact ht, ?_⟩
    by_cases hpp : pp = p
    · subst hpp
      rw [hk, Function.update_self] at hf
      have e := (Option.some.inj hf).symm
      obtain ⟨f0, e0⟩ := h.isPool f e.symm
      refine ⟨f0, by rw [hold, e0], ?_⟩
      cases hf1 : f (asidLowBitsOf asid) with
      | none => rw [hf1] at he; simp [nativeAsidRoot] at he
      | some w =>
        rw [h.pool f f0 e.symm e0 _ w hf1]
        rw [hf1] at he
        exact he
    · rw [hk, Function.update_of_ne hpp] at hf
      exact ⟨f, hf, he⟩

end

end Fl4Proofs.P4

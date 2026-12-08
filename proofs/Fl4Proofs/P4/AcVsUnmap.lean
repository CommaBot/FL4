/-
P4 (DESIGN.md §9), S4a, x86: **replacing a VSpace object by a smaller one keeps `PasRefined`** (the object-level core of l4v
`unmap_page_pas_refined`, `unmap_page_table_pas_refined`, `delete_asid_pas_refined`, `delete_asid_pool_pas_refined`; the x86 twin
of the A64 `AcVsUnmap`, whose `PteShrink` is about A64's two PT shapes and `rootShift`, which x86 does not have).

* `VsObjShrink ko ko'`: the VSpace object `ko'` has only table pointers, frame leaves and ASID pool entries `ko` has.
* `PasRefined.of_vsObjShrink`: replacing one VSpace object by a `VsObjShrink`-smaller one (the rest of the heap, the ASID table, the
  CDT and the IRQ nodes unchanged) keeps `PasRefined` (`PasRefined.of_vsShrink`, with the reach / edge inclusion proved here).

No premises.
-/
import Fl4Proofs.P4.AcVsShrink

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] {aag : PASX L}

/-- The VSpace object `ko'` has the reach of `ko` or less (tables, pool entries; frames not constrained). -/
structure VsObjReach (ko ko' : KernelObject) : Prop where
  vs : IsVsObj ko ∧ IsVsObj ko'
  table : ∀ p, VsTable ko' p → VsTable ko p
  poolEnt : ∀ r, PoolEnt ko' r → PoolEnt ko r
  pool : ∀ f' f, ko' = .archObj (.asidPool f') → ko = .archObj (.asidPool f) → ∀ lo v, f' lo = some v → f lo = some v
  isPool : ∀ f', ko' = .archObj (.asidPool f') → ∃ f, ko = .archObj (.asidPool f)

/-- The VSpace object `ko'` is `ko` with entries removed (module docstring). -/
structure VsObjShrink (ko ko' : KernelObject) : Prop extends VsObjReach ko ko' where
  frame : ∀ p n r, VsFrame ko' p n r → VsFrame ko p n r

theorem VsObjShrink.edge {ko ko' : KernelObject} (h : VsObjShrink ko ko') {x : ObjRef × Auth} (hx : x ∈ VsEdge ko') :
    x ∈ VsEdge ko := by
  rcases hx with ⟨r, hr, e⟩ | ⟨p, hp, e⟩ | ⟨p, n, r, hf, hm, ha⟩
  · exact Or.inl ⟨r, h.poolEnt r hr, e⟩
  · exact Or.inr (Or.inl ⟨p, h.table p hp, e⟩)
  · exact Or.inr (Or.inr ⟨p, n, r, h.frame p n r hf, hm, ha⟩)

/-- **The reach after replacing one VSpace object by a smaller one is smaller.** -/
theorem VsReach.of_objShrink {σ σ' : State Z} {p : ObjRef} {ko ko' : KernelObject} (hold : σ.kheap p = some ko)
    (hk : σ'.kheap = Function.update σ.kheap p (some ko')) (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable)
    (h : VsObjReach ko ko') {q : ObjRef} (hr : VsReach σ' q) : VsReach σ q := by
  have back : ∀ q ko0, σ'.kheap q = some ko0 → σ.kheap q = some ko0 ∨ (q = p ∧ ko0 = ko') := by
    intro q ko0 hq
    by_cases hqp : q = p
    · subst hqp; rw [hk, Function.update_self] at hq; exact Or.inr ⟨rfl, (Option.some.inj hq).symm⟩
    · left; rw [hk, Function.update_of_ne hqp] at hq; exact hq
  induction hr with
  | pool hi p0 f hp0 hf =>
    rcases back p0 _ hf with hf' | ⟨rfl, e⟩
    · exact .pool hi p0 f (by rw [← ha]; exact hp0) hf'
    · obtain ⟨f0, e0⟩ := h.isPool f e.symm
      exact .pool hi p0 f0 (by rw [← ha]; exact hp0) (by rw [hold, e0])
  | root pl r ko0 hr' hk' hpe ih =>
    rcases back pl _ hk' with hk'' | ⟨rfl, e⟩
    · exact .root pl r ko0 ih hk'' hpe
    · subst e; exact .root pl r ko ih hold (h.poolEnt r hpe)
  | child q0 p0 ko0 hr' hk' ht ih =>
    rcases back q0 _ hk' with hk'' | ⟨rfl, e⟩
    · exact .child q0 p0 ko0 ih hk'' ht
    · subst e; exact .child q0 p0 ko ih hold (h.table p0 ht)

theorem stateVrefs_of_objShrink {σ σ' : State Z} {p : ObjRef} {ko ko' : KernelObject} (hold : σ.kheap p = some ko)
    (hk : σ'.kheap = Function.update σ.kheap p (some ko')) (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable)
    (h : VsObjShrink ko ko') (q : ObjRef) : stateVrefs σ' q ⊆ stateVrefs σ q := by
  rintro x ⟨ko0, hr, hq, hx⟩
  by_cases hqp : q = p
  · subst hqp
    rw [hk, Function.update_self] at hq
    cases hq
    exact ⟨ko, hr.of_objShrink hold hk ha h.toVsObjReach, hold, h.edge hx⟩
  · rw [hk, Function.update_of_ne hqp] at hq
    exact ⟨ko0, hr.of_objShrink hold hk ha h.toVsObjReach, hq, hx⟩

/-- **`PasRefined` after replacing a VSpace object by a smaller one.** -/
theorem PasRefined.of_vsObjShrink {σ σ' : State Z} {p : ObjRef} {ko ko' : KernelObject} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some ko) (hk : σ'.kheap = Function.update σ.kheap p (some ko'))
    (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (h : VsObjShrink ko ko') : PasRefined aag σ' := by
  refine hp.of_vsShrink (fun q ko0 hn => ?_) hc hi (stateVrefs_of_objShrink hold hk ha h)
    (fun hi p0 hp0 => by rw [← ha]; exact hp0) (fun asid pp root f hf he => ?_)
  · by_cases hqp : q = p
    · subst hqp
      rw [hk, Function.update_self, hold]
      constructor
      · intro e; exact absurd (Option.some.inj e ▸ h.vs.2) hn
      · intro e; exact absurd (Option.some.inj e ▸ h.vs.1) hn
    · rw [hk, Function.update_of_ne hqp]
  · by_cases hpp : pp = p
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

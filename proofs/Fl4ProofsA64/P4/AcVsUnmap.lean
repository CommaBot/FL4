/-
P4 (DESIGN.md §9), S4a, AArch64: **clearing an entry of a page table keeps `PasRefined`** (l4v `store_InvalidPTE_state_objs_in_policy`,
`store_InvalidPTE_state_asids_to_policy`, `store_pte_pas_refined` for the unmap direction; the object-level core of
`unmap_page_pas_refined` and `unmap_page_table_pas_refined`).

* `PteShrink ko ko'`: the VSpace object `ko'` has only entries `ko` has, or invalid ones, the same pool entries (entry for
  entry), and the same root shift.
* `PasRefined.of_vsObjShrink`: replacing one VSpace object by a `PteShrink`-smaller one keeps `PasRefined` (it is
  `PasRefined.of_vsShrink` with the reach/edge inclusion proved here).
* `ptUpd_invalid_shrink`: `ptUpd pt idx .invalidPTE` is a `PteShrink` of `pt`.

No premises.
-/
import Fl4ProofsA64.P4.AcVsShrink
import Fl4ProofsA64.P4.AcCsPol

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} {aag : PASA L}

/-- The VSpace object `ko'` is `ko` with entries removed (module docstring). -/
structure PteShrink (ko ko' : KernelObject) : Prop where
  pte : ∀ e, PteIn ko' e → PteIn ko e ∨ e = .invalidPTE
  poolEnt : ∀ r, PoolEnt ko' r → PoolEnt ko r
  pool : ∀ f' f, ko' = .archObj (.asidPool f') → ko = .archObj (.asidPool f) → ∀ lo v, f' lo = some v → f lo = some v
  isPool : ∀ f', ko' = .archObj (.asidPool f') → ∃ f, ko = .archObj (.asidPool f)
  shift : rootShift (some ko') = rootShift (some ko)

theorem PteShrink.edge {ko ko' : KernelObject} (h : PteShrink ko ko') {sh : Nat} {x : ObjRef × Auth}
    (hx : x ∈ VsEdge ko' sh) : x ∈ VsEdge ko sh := by
  simp only [VsEdge, Set.mem_setOf_eq] at hx ⊢
  rcases hx with ⟨r, hr, e⟩ | ⟨e, he, hsh, hc⟩
  · exact Or.inl ⟨r, h.poolEnt r hr, e⟩
  · rcases h.pte e he with he' | rfl
    · exact Or.inr ⟨e, he', hsh, hc⟩
    · exfalso
      rcases hc with ⟨pa, sm, ab, rt, h1, -⟩ | ⟨h1, -⟩ <;> simp_all [PTE.isPageTablePTE]

/-- **The reach after replacing one VSpace object by a smaller one is smaller.** -/
theorem VsReach.of_pteShrink {σ σ' : State Z} {p : ObjRef} {ko ko' : KernelObject} (hold : σ.kheap p = some ko)
    (hk : σ'.kheap = Function.update σ.kheap p (some ko')) (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (h : PteShrink ko ko') {q : ObjRef} {sh : Nat} (hr : VsReach σ' q sh) : VsReach σ q sh := by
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
  | root pl sh0 r ko0 hr' hk' hpe ih =>
    have hs : rootShift (σ'.kheap r) = rootShift (σ.kheap r) := by
      by_cases hrp : r = p
      · subst hrp; rw [hk, Function.update_self, hold]; exact h.shift
      · rw [hk, Function.update_of_ne hrp]
    rw [hs]
    rcases back pl _ hk' with hk'' | ⟨rfl, e⟩
    · exact .root pl sh0 r ko0 ih hk'' hpe
    · subst e; exact .root pl sh0 r ko ih hold (h.poolEnt r hpe)
  | child q0 sh0 ko0 e p0 hr' hk' hpe ht2 hsh hpp ih =>
    rcases back q0 _ hk' with hk'' | ⟨rfl, e'⟩
    · exact .child q0 sh0 ko0 e p0 ih hk'' hpe ht2 hsh hpp
    · subst e'
      rcases h.pte e hpe with hpe' | rfl
      · exact .child q0 sh0 ko e p0 ih hold hpe' ht2 hsh hpp
      · simp [PTE.isPageTablePTE] at ht2

theorem stateVrefs_of_pteShrink {σ σ' : State Z} {p : ObjRef} {ko ko' : KernelObject} (hold : σ.kheap p = some ko)
    (hk : σ'.kheap = Function.update σ.kheap p (some ko')) (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (h : PteShrink ko ko') (q : ObjRef) : stateVrefs σ' q ⊆ stateVrefs σ q := by
  rintro x ⟨sh, ko0, hr, hq, hx⟩
  refine ⟨sh, ?_⟩
  by_cases hqp : q = p
  · subst hqp
    rw [hk, Function.update_self] at hq
    cases hq
    exact ⟨ko, hr.of_pteShrink hold hk ha h, hold, h.edge hx⟩
  · rw [hk, Function.update_of_ne hqp] at hq
    exact ⟨ko0, hr.of_pteShrink hold hk ha h, hq, hx⟩

/-- **`PasRefined` after replacing a VSpace object by a smaller one.** -/
theorem PasRefined.of_vsObjShrink {σ σ' : State Z} {p : ObjRef} {ko ko' : KernelObject} (hp : PasRefined aag σ)
    (hold : σ.kheap p = some ko) (hk : σ'.kheap = Function.update σ.kheap p (some ko'))
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) (hc : σ'.cdt = σ.cdt)
    (hi : σ'.interruptIrqNode = σ.interruptIrqNode) (hv : IsVsObj ko) (hv' : IsVsObj ko') (h : PteShrink ko ko') :
    PasRefined aag σ' := by
  refine hp.of_vsShrink (fun q ko0 hn => ?_) hc hi (stateVrefs_of_pteShrink hold hk ha h)
    (fun hi p0 hp0 => by rw [← ha]; exact hp0) (fun asid pp root f hf he => ?_)
  · by_cases hqp : q = p
    · subst hqp
      rw [hk, Function.update_self, hold]
      constructor
      · intro e; exact absurd (Option.some.inj e ▸ hv') hn
      · intro e; exact absurd (Option.some.inj e ▸ hv) hn
    · rw [hk, Function.update_of_ne hqp]
  · by_cases hpp : pp = p
    · subst hpp
      rw [hk, Function.update_self] at hf
      have e := (Option.some.inj hf).symm
      obtain ⟨f0, e0⟩ := h.isPool f e.symm
      exact ⟨f0, by rw [hold, e0], h.pool f f0 e.symm e0 _ _ he⟩
    · rw [hk, Function.update_of_ne hpp] at hf
      exact ⟨f, hf, he⟩

/-- Clearing one entry of a page table shrinks it. -/
theorem ptUpd_invalid_shrink (pt : PT) (idx : Word) :
    PteShrink (.archObj (.pageTable pt)) (.archObj (.pageTable (ptUpd pt idx .invalidPTE))) where
  pte e he := by
    cases pt with
    | vsRootPT f =>
      simp only [ptUpd, PteIn] at he ⊢
      obtain ⟨i, rfl⟩ := he
      by_cases hi : i = ucast vsIndexLen idx
      · subst hi; right; simp
      · left; exact ⟨i, by simp [Function.update_of_ne hi]⟩
    | normalPT f =>
      simp only [ptUpd, PteIn] at he ⊢
      obtain ⟨i, rfl⟩ := he
      by_cases hi : i = ucast ptIndexLen idx
      · subst hi; right; simp
      · left; exact ⟨i, by simp [Function.update_of_ne hi]⟩
  poolEnt r hr := by simp [PoolEnt] at hr
  pool f' f h1 h2 := by cases h1
  isPool f' h1 := by cases h1
  shift := by simp [rootShift]

end

end Fl4ProofsA64.P4

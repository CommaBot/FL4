/-
P4 (DESIGN.md §9), S4c, AArch64: **clearing an entry of an Ext root keeps `PasRefined`** (FL4's `storeExtSlot (.root r i)
.invalidPTE`, the root half of `extUnmapPage` / `extUnmapTable`): the Ext analogue of `PteShrink` for a Stage-2 root or a
HighVSpace window's level-1 table. Only the monotone direction: the entries of the new object are the old ones or
`invalidPTE`, which has no edge, the pool entries and the root shift are unchanged, so `stateVrefs` shrinks and
`PasRefined.of_vsShrink` applies. No premises.
-/
import Fl4ProofsA64.P4.AcVsShrink

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} {aag : PASA L}

/-- The entries of an Ext root with one entry replaced are that entry or old entries. -/
theorem PteIn_extSetEntry {o : ExtArchObj PTE} {i : Nat} {pte e : PTE}
    (h : PteIn (.archObj (.ext (o.setEntry i pte))) e) : e = pte ∨ PteIn (.archObj (.ext o)) e := by
  cases o with
  | stage2Root f =>
    obtain ⟨j, hj⟩ := h
    simp only [ExtArchObj.setEntry] at hj
    by_cases hji : j.val = i
    · left; rw [← hj, if_pos hji]
    · right; exact ⟨j, by rw [← hj, if_neg hji]⟩
  | highVSpace f =>
    obtain ⟨j, hj⟩ := h
    simp only [ExtArchObj.setEntry] at hj
    by_cases hji : j.val = i
    · left; rw [← hj, if_pos hji]
    · right; exact ⟨j, by rw [← hj, if_neg hji]⟩

theorem not_poolEnt_ext {o : ExtArchObj PTE} {r : ObjRef} : ¬ PoolEnt (.archObj (.ext o)) r := by
  intro h; simp [PoolEnt] at h

theorem rootShift_extSetEntry (o : ExtArchObj PTE) (i : Nat) (pte : PTE) :
    rootShift (some (.archObj (.ext (o.setEntry i pte)))) = rootShift (some (.archObj (.ext o))) := by
  cases o <;> rfl

/-- The edges of the cleared root are edges of the old one. -/
theorem VsEdge.of_extClear {o : ExtArchObj PTE} {i : Nat} {sh : Nat} {x : ObjRef × Auth}
    (h : x ∈ VsEdge (.archObj (.ext (o.setEntry i .invalidPTE))) sh) : x ∈ VsEdge (.archObj (.ext o)) sh := by
  simp only [VsEdge, Set.mem_setOf_eq] at h ⊢
  rcases h with ⟨r, hr, -⟩ | ⟨e, he, hsh, hx⟩
  · exact absurd hr not_poolEnt_ext
  · right
    rcases PteIn_extSetEntry he with rfl | he'
    · rcases hx with ⟨pa, sm, ab, rt, hp, -⟩ | ⟨hpt, -⟩
      · cases hp
      · simp [PTE.isPageTablePTE] at hpt
    · exact ⟨e, he', hsh, hx⟩

/-- **`PasRefined` across clearing an entry of an Ext root.** -/
theorem PasRefined.of_extClear {σ σ' : State Z} (hp : PasRefined aag σ) {p : ObjRef} {o : ExtArchObj PTE} {i : Nat}
    (hold : σ.kheap p = some (.archObj (.ext o)))
    (hk : σ'.kheap = Function.update σ.kheap p (some (.archObj (.ext (o.setEntry i .invalidPTE)))))
    (hc : σ'.cdt = σ.cdt) (hi : σ'.interruptIrqNode = σ.interruptIrqNode)
    (ha : σ'.archState.armAsidTable = σ.archState.armAsidTable) : PasRefined aag σ' := by
  have hp' : σ'.kheap p = some (.archObj (.ext (o.setEntry i .invalidPTE))) := by
    rw [hk, Function.update_self]
  have other : ∀ q, q ≠ p → σ'.kheap q = σ.kheap q := fun q hq => by rw [hk, Function.update_of_ne hq]
  have reach : ∀ {q : ObjRef} {sh : Nat}, VsReach σ' q sh → VsReach σ q sh := by
    intro q sh hr
    induction hr with
    | pool hi' p' f hp1 hf =>
      have hne : p' ≠ p := by
        intro e; rw [e, hp'] at hf; cases hf
      exact .pool hi' p' f (by rw [← ha]; exact hp1) (by rw [← other p' hne]; exact hf)
    | root pl sh r ko hr hk' hpe ih =>
      have hne : pl ≠ p := by
        intro e; rw [e, hp'] at hk'; cases hk'; exact not_poolEnt_ext hpe
      have e1 : rootShift (σ'.kheap r) = rootShift (σ.kheap r) := by
        by_cases hr' : r = p
        · subst hr'; rw [hp', hold, rootShift_extSetEntry]
        · rw [other r hr']
      rw [e1]
      exact .root pl sh r ko ih (by rw [← other pl hne]; exact hk') hpe
    | child q sh ko e p' hr hk' hpe ht2 hsh hpp ih =>
      by_cases hq : q = p
      · subst hq
        rw [hp'] at hk'
        cases hk'
        rcases PteIn_extSetEntry hpe with rfl | hpe'
        · simp [PTE.isPageTablePTE] at ht2
        · exact .child q sh _ e p' ih hold hpe' ht2 hsh hpp
      · exact .child q sh ko e p' ih (by rw [← other q hq]; exact hk') hpe ht2 hsh hpp
  refine PasRefined.of_vsShrink hp ?_ hc hi ?_ (fun hi' p' h => by rw [← ha]; exact h) ?_
  · intro q ko0 hv
    by_cases hq : q = p
    · subst hq
      rw [hp', hold]
      constructor
      · intro h; cases h; exact absurd trivial hv
      · intro h; cases h; exact absurd trivial hv
    · rw [other q hq]
  · intro q x ⟨sh, ko0, hr, hk', hx⟩
    refine ⟨sh, ko0, reach hr, ?_, ?_⟩
    · by_cases hq : q = p
      · subst hq
        rw [hp'] at hk'
        cases hk'
        exact hold
      · rw [← other q hq]; exact hk'
    · by_cases hq : q = p
      · subst hq
        rw [hp'] at hk'
        cases hk'
        exact VsEdge.of_extClear hx
      · exact hx
  · intro asid pp root f hf he
    have hne : pp ≠ p := by
      intro e; rw [e, hp'] at hf; cases hf
    exact ⟨f, by rw [← other pp hne]; exact hf, he⟩

end

end Fl4ProofsA64.P4

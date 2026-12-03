/-
P1 (aarch64): live cap and pool invariants across a root publication.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignPaths

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

/-- The publication changes the mapping metadata of a single root. -/
theorem S1aAssignWrite.selectedCaps
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) :
    (∃ a, capA st s x = .Pml4 root false a ∧ capA st q x = .Pml4 root true asid) ∨
    (∃ a, capA st s x = .HighVSpace root false a ∧ capA st q x = .HighVSpace root true asid) ∨
    (∃ a v v', capA st s x = .Ept root 0#u64 false a v ∧ capA st q x = .Ept root 0#u64 true asid v') := by
  rcases event.before with ⟨old, a, before⟩ | ⟨old, a, before⟩ | ⟨old, a, v, before⟩ <;>
    rcases event.after with ⟨new, after⟩ | ⟨new, v', after⟩ | ⟨new, after⟩ <;>
    rw [old] at new
  all_goals cases new
  · exact Or.inl ⟨a, before, after⟩
  · exact Or.inr (Or.inl ⟨a, before, after⟩)
  · exact Or.inr (Or.inr ⟨a, v, v', before, after⟩)

private theorem S1aAssignWrite.refUpdate
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) :
    ∃ key, s1aTableKey (capA st s x) = some key ∧ s1aTableKey (capA st q x) = some key ∧
      s1aTableRef (capA st s x) = none ∧ s1aTableRef (capA st q x) ≠ none := by
  rcases event.selectedCaps with ⟨_, before, after⟩ | ⟨_, before, after⟩ | ⟨_, _, _, before, after⟩ <;>
    simp [before, after, s1aTableKey, s1aTableRef]

/-- The selected slot is the only change; ordinary caps may be transported in either direction. -/
theorem S1aAssignWrite.capIff
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y : U64} (member : y ∈ OS) {c : capability.Cap}
    (before : ¬ S1aUnassignedRoot c root tag) (after : ¬ MappedAsidRoot c root asid tag) :
    capA st q y = c ↔ capA st s y = c := by
  by_cases same : y = x
  · subst y
    exact ⟨fun eq => (after (eq ▸ event.after)).elim, fun eq => (before (eq ▸ event.before)).elim⟩
  · rw [event.write.other y member same]

local macro "assignBefore" : tactic => `(tactic|
  (intro eq; rcases eq with ⟨_, _, bad⟩ | ⟨_, _, bad⟩ | ⟨_, _, _, bad⟩ <;> cases bad))

local macro "assignAfter" : tactic => `(tactic|
  (intro eq; rcases eq with ⟨_, bad⟩ | ⟨_, _, bad⟩ | ⟨_, bad⟩ <;> cases bad))

private theorem S1aAssignWrite.poolCapIff
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p base : U64} (member : y ∈ OS) :
    capA st q y = .AsidPool p base ↔ capA st s y = .AsidPool p base := by
  exact event.capIff member (by assignBefore) (by assignAfter)

/-- Assign leaves all PageTable capability metadata intact. -/
theorem S1aAssignWrite.pageTableIff
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p a v : U64} {m : Bool} (member : y ∈ OS) :
    capA st q y = .PageTable p m a v ↔ capA st s y = .PageTable p m a v := by
  exact event.capIff member (by assignBefore) (by assignAfter)

private theorem S1aAssignWrite.frameIff
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p r a v : U64} {sz : capability.FrameSize} {d m e : Bool} (member : y ∈ OS) :
    capA st q y = .Frame p sz r d m e a v ↔ capA st s y = .Frame p sz r d m e a v := by
  exact event.capIff member (by assignBefore) (by assignAfter)

theorem S1aAssignWrite.poolCaps
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (named : PoolNamed st OS s) (table : TabKeep st s q) : S1aPoolCaps st H OS Pt Pp q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi p reads hp
    rw [table.2 i] at reads
    obtain ⟨a, b, c, y, hy, base, cap, value⟩ := h.poolCaps.present i hi p reads hp
    exact ⟨a, b, c, y, hy, base, (event.poolCapIff hy).mpr cap, value⟩
  · intro y hy p base cap
    obtain ⟨i, hi, value, hp, reads⟩ := h.poolCaps.cap y hy p base ((event.poolCapIff hy).mp cap)
    exact ⟨i, hi, value, hp, (table.2 i).trans reads⟩
  · intro i j p hi hj hp left right
    exact h.poolCaps.index i j p hi hj hp ((table.2 i).symm.trans left) ((table.2 j).symm.trans right)
  · intro raw entry
    rcases event.entry h heap named table entry with prior | ⟨eq, _⟩
    · exact h.poolCaps.noZero raw prior
    · exact event.asidNonzero eq.symm

/-- The root publication preserves every table key, with only the selected reference changing. -/
theorem S1aAssignWrite.referenceAgreement
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) (refs : S1aTableCaps st OS s) :
    (∀ y ∈ OS, ∀ z ∈ OS, ∀ k, s1aTableKey (capA st q y) = some k →
      s1aTableKey (capA st q z) = some k → s1aTableRef (capA st q y) = s1aTableRef (capA st q z)) ∧
    (∀ y ∈ OS, ∀ z ∈ OS, ∀ k, s1aTableKey (capA st q y) = some k →
      s1aTableKey (capA st q z) = some k → s1aTableRef (capA st q y) = none → z = y) := by
  obtain ⟨key, oldKey, newKey, oldRef, newRef⟩ := event.refUpdate
  have keys (y : U64) (hy : y ∈ OS) : s1aTableKey (capA st q y) = s1aTableKey (capA st s y) := by
    by_cases same : y = x
    · rw [same, oldKey, newKey]
    · rw [event.write.other y hy same]
  have unique (y : U64) (hy : y ∈ OS) (atKey : s1aTableKey (capA st q y) = some key) : y = x :=
    refs.unique x event.rootSlot y hy key oldKey ((keys y hy).symm.trans atKey) oldRef
  have atSelected (y : U64) (hy : y ∈ OS) {z : U64} {k : Nat × U64}
      (there : z = x) (cy : s1aTableKey (capA st q y) = some k)
      (cz : s1aTableKey (capA st q z) = some k) : y = x := by
    rw [there, newKey] at cz
    exact unique y hy (cy.trans cz.symm)
  refine ⟨?_, ?_⟩
  · intro y hy z hz k cy cz
    by_cases here : y = x
    · have eq := atSelected z hz here cz cy
      rw [here, eq]
    · by_cases there : z = x
      · exact (here (atSelected y hy there cy cz)).elim
      · rw [event.write.other y hy here, event.write.other z hz there]
        exact refs.references y hy z hz k ((keys y hy).symm.trans cy) ((keys z hz).symm.trans cz)
  · intro y hy z hz k cy cz empty
    by_cases here : y = x
    · exact (newRef (here ▸ empty)).elim
    · by_cases there : z = x
      · exact (here (atSelected y hy there cy cz)).elim
      · rw [event.write.other y hy here] at empty
        exact refs.unique y hy z hz k ((keys y hy).symm.trans cy) ((keys z hz).symm.trans cz) empty

/-- Old paths retain their exact PageTable and frame caps. A new root has no child or leaf. -/
theorem S1aAssignWrite.pathBacking
    (event : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (named : PoolNamed st OS s) (kinds : KindA st OS s) (table : TabKeep st s q)
    {Tb' Te' : Set U64} {Lv' Re' bits' : U64 → Nat}
    (geometry : ∀ k a sh b t, S1aPath st Pp n q k a sh b t →
      if k = 1#u64 then t ∈ Te' ∧ sh = 12 + 9 * Re' t ∧ s1aTableWidth k n sh ≤ 2 ^ bits' t
      else t ∈ Tb' ∧ sh + 9 * Lv' t = 39) :
    S1aPathBacking st H OS Pp Tb' Te' Lv' Re' bits' n q := by
  refine ⟨geometry, ?_, ?_⟩
  · intro k a sh b t path deep
    rcases event.pathCases h heap named kinds table path with old | ⟨stage, _, level, _, _⟩
    · obtain ⟨y, hy, va, cap, addr⟩ := h.paths.children k a sh b t old deep
      exact ⟨y, hy, va, (event.pageTableIff hy).mpr cap, addr⟩
    · rw [stage, level] at deep
      exact (Nat.lt_irrefl _ deep).elim
  · intro k a sh b t path o width aligned inside valid
    rcases event.pathCases h heap named kinds table path with old | fresh
    · rw [event.oldPathWord h heap kinds old width aligned] at valid ⊢
      obtain ⟨y, hy, sz, r, d, va, size, cap, addr, storage⟩ :=
        h.paths.leaves k a sh b t old o width aligned inside valid
      exact ⟨y, hy, sz, r, d, va, size, (event.frameIff hy).mpr cap, addr, storage⟩
    · rw [event.assignedEmpty h heap kinds fresh width aligned] at valid
      rcases valid with ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad

end Fl4ProofsA64.P1.W7.R.ST

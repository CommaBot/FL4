/-
P1 (aarch64): raw table backing after a root publication.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignLive

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

private theorem S1aAssignWrite.keepNames
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p : U64} (hy : y ∈ OS) : NamesV (capA st q y) p ↔ NamesV (capA st s y) p := by
  by_cases same : y = x
  · subst y
    rcases ev.selectedCaps with ⟨_, old, new⟩ | ⟨_, old, new⟩ | ⟨_, _, _, old, new⟩ <;>
      rw [old, new] <;> simp [NamesV]
  · rw [ev.write.other y hy same]

private theorem S1aAssignWrite.keepMapped
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p : U64} (hy : y ∈ OS) (cap : MapV (capA st s y) p) :
    MapV (capA st q y) p := by
  have different : y ≠ x := by
    intro same
    subst y
    rcases ev.before with ⟨_, _, old⟩ | ⟨_, _, old⟩ | ⟨_, _, _, old⟩ <;> simp [old, MapV] at cap
  rw [ev.write.other y hy different]
  exact cap

private theorem S1aAssignWrite.unmappedSource
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p : U64} {size : Nat} (hy : y ∈ OS) (cap : UnmCap (capA st q y) p size) :
    UnmCap (capA st s y) p size ∧ y ≠ x := by
  have different : y ≠ x := by
    intro same
    subst y
    rcases ev.after with ⟨_, new⟩ | ⟨_, _, new⟩ | ⟨_, new⟩ <;> simp [new, UnmCap] at cap
  exact ⟨by simpa only [ev.write.other y hy different] using cap, different⟩

private theorem S1aAssignWrite.stage1NewBacking
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {p : U64} (new : S1aAssignRawStage1 tag root Kt p) (nok : p ∉ Kt) :
    MapV (capA st q x) p ∧ S1GranuleH st H OS q p := by
  rcases new with ⟨tg, eq⟩ | ⟨tg, side⟩
  · obtain ⟨a, old⟩ := ev.nativeCap tg
    rcases ev.after with ⟨_, cap⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
    · subst p
      exact ⟨Or.inr (Or.inl ⟨asid, cap⟩), Or.inl (h.nativeRoots x ev.rootSlot root false a old).1⟩
    · rw [tg] at bad
      cases bad
    · rw [tg] at bad
      cases bad
  · obtain ⟨a, old⟩ := ev.highCap tg
    rcases ev.after with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, cap⟩
    · rw [tg] at bad
      cases bad
    · rw [tg] at bad
      cases bad
    · have actual : p = root ∨ p = wa root 4096#u64 := side.elim Or.inl (fun right => Or.inr (right.resolve_right nok))
      refine ⟨?_, Or.inr ⟨root, h.highObjects x ev.rootSlot root false a old, actual, x, ev.rootSlot, asid, cap⟩⟩
      rcases actual with eq | eq
      · subst p
        exact Or.inr (Or.inr (Or.inl ⟨asid, cap⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨root, asid, cap, eq⟩)))

private theorem S1aAssignWrite.noUnmappedOverlap
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {y p : U64} {size : Nat} (hy : y ∈ OS) (different : y ≠ x) (unm : UnmCap (capA st s y) p size)
    (mapped : MapV (capA st q x) p) : False := by
  have unf := h.core.lookup.vh.1 y hy p size unm
  have selectedKey := ev.before.rangeKey
  have unmKey : RngKeyA (capA st s y) ∧ ptrA (capA st s y) = p ∧
      (kindA (capA st s y) = 14 ∨ kindA (capA st s y) = 19) := by
    rcases unm with ⟨_, a, v, cap⟩ | ⟨_, a, v, cap⟩
    · rw [cap]
      exact ⟨RngKeyA.pt _ _ _ _, ptrA_pt _ _ _ _, Or.inl rfl⟩
    · rw [cap]
      exact ⟨RngKeyA.ept _ _ _ _ _, ptrA_ept _ _ _ _ _, Or.inr rfl⟩
  have sameKind (equal : root = p) : kindA (capA st s x) = kindA (capA st s y) :=
    kinds.kind x ev.rootSlot y hy selectedKey.1 unmKey.1 (by rw [selectedKey.2, unmKey.2.1, equal])
  rcases ev.selectedCaps with ⟨a, old, cap⟩ | ⟨a, old, cap⟩ | ⟨a, v, v', old, cap⟩
  · have kind := sameKind (by simpa [cap, MapV] using mapped)
    have choices := unmKey.2.2
    rw [← kind, old] at choices
    simp [kindA] at choices
  · have base : root = p ∨ p = wa root 4096#u64 := by simpa [cap, MapV, and_comm] using mapped
    rcases base with equal | privateTable
    · have kind := sameKind equal
      have choices := unmKey.2.2
      rw [← kind, old] at choices
      simp [kindA] at choices
    · obtain ⟨z, _, obj⟩ := unf
      have high := h.highObjects x ev.rootSlot root false a old
      have noSame : p ≠ root := by
        intro equal
        have fits := heap.fits root _ high
        simp only [HKind.bits] at fits
        have grow : (wa root 4096#u64).val = root.val + 4096 := by
          have within : root.val + (4096#u64 : U64).val < 2 ^ 64 := by change root.val + 4096 < 2 ^ 64; omega
          exact wadd_val within
        have vals := congrArg UScalar.val (privateTable.symm.trans equal)
        omega
      have apart := tableWordsNe heap obj high (o := 0#u64) (o' := 4096#u64) noSame
        (by simpa using Nat.two_pow_pos z) (by decide)
      exact apart (by rw [← privateTable]; apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_add_val_eq])
  · have equal : root = p := by simpa [cap, MapV] using mapped
    subst p
    rcases unm with ⟨_, id, va, e⟩ | ⟨_, id, va, e⟩
    · have kind := sameKind rfl
      simp [old, e, kindA] at kind
    · exact different (h.capRefs.unique x ev.rootSlot y hy (2, root)
        (by rw [old]; rfl) (by rw [e]; rfl) (by rw [old]; rfl))

set_option maxHeartbeats 3700000 in
/-- Every new reachable non-kernel table belongs to the assigned root.
All other exact backing and unmapped-object facts carry through the write. -/
theorem S1aAssignWrite.lookup
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    (table : TabKeep st s q) (teHeap : TeH H (s1aAssignEpt tag root Te)
      (s1aAssignRe tag root n Re) (s1aAssignBits tag root bits) n) :
    VsLk st H OS Pp (s1aAssignTables tag root Tb) (s1aAssignEpt tag root Te) Kt
      (s1aAssignLv tag root Lv) (s1aAssignRe tag root n Re) (s1aAssignBits tag root bits) q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p reach _ nok
    rcases ev.rawStage1 h heap kinds table reach with old | fresh
    · obtain ⟨y, hy, map⟩ := h.core.lookup.bk1 p old (h.core.stage1.reachableMember old) nok
      exact ⟨y, hy, ev.keepMapped hy map⟩
    · exact ⟨x, ev.rootSlot, (ev.stage1NewBacking h fresh nok).1⟩
  · intro p reach _
    rcases ev.rawStage2 h heap table reach with old | ⟨tg, eq⟩
    · obtain ⟨y, hy, map⟩ := h.core.lookup.bk2 p old (h.core.stage2.reachableMember old)
      exact ⟨y, hy, ev.keepMapped hy map⟩
    · subst p
      rcases ev.after with ⟨bad, _⟩ | ⟨_, va, cap⟩ | ⟨bad, _⟩
      · rw [tg] at bad
        cases bad
      · exact ⟨x, ev.rootSlot, Or.inr (Or.inr (Or.inr (Or.inr ⟨0#u64, asid, va, cap⟩)))⟩
      · rw [tg] at bad
        cases bad
  · exact fun p hp y hy named => h.core.lookup.kt p hp y hy ((ev.keepNames hy).mp named)
  · intro y hy z hz p size unm mapped
    obtain ⟨prior, different⟩ := ev.unmappedSource hy unm
    by_cases here : z = x
    · subst z
      exact ev.noUnmappedOverlap h heap kinds hy different prior mapped
    · exact h.core.lookup.ex y hy z hz p size prior (by simpa only [ev.write.other z hz here] using mapped)
  · exact fun y hy p size cap o width al => ev.unmappedZero h heap kinds hy (ev.unmappedSource hy cap).1 width al
  · refine ⟨?_, ?_, fun p _ hp => (teHeap p hp).1⟩
    · exact fun y hy p size cap => h.core.lookup.vh.1 y hy p size (ev.unmappedSource hy cap).1
    · intro p reach _ nok
      rcases ev.rawStage1 h heap kinds table reach with old | fresh
      · rcases h.core.lookup.vh.2.1 p old (h.core.stage1.reachableMember old) nok with object | high
        · exact Or.inl object
        · obtain ⟨r, obj, place, y, hy, a, cap⟩ := high
          have different : y ≠ x := by
            intro same
            subst y
            rcases ev.before with ⟨_, _, old⟩ | ⟨_, _, old⟩ | ⟨_, _, _, old⟩ <;> rw [old] at cap <;> cases cap
          exact Or.inr ⟨r, obj, place, y, hy, a, (ev.write.other y hy different).trans cap⟩
      · exact (ev.stage1NewBacking h fresh nok).2

end Fl4ProofsA64.P1.W7.R.ST

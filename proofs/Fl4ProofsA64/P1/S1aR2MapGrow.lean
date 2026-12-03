/-
P1 (aarch64): placement of the one table inserted by PageTable Map.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapCaps

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S}
  {slot ptr ad va : U64}

private theorem liveHighObject (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    {r : U64} (live : r ∈ Hr) : H r = some (.other 13) := by
  rw [h.highRoots] at live
  obtain ⟨x, hx, mapped, asid, cap⟩ := live
  exact h.highObjects x hx r mapped asid cap

private theorem pageOffHighHeader (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (member : slot ∈ OS) (cap : capA st s slot = .PageTable ptr false ad va)
    {root o : U64} (live : root ∈ Hr) (width : o.val < 4096) : wa ptr o ≠ wa root 4088#u64 := by
  have page := h.pageObjects slot member ptr false ad va cap
  have high := liveHighObject h live
  have ne : ptr ≠ root := by
    rintro rfl
    rw [page] at high
    cases high
  exact tableWordsNe heap page high ne width (by decide)

set_option maxHeartbeats 2100000 in
/-- The new Stage-1 child is in the shared footprint and off every HighVSpace header. -/
theorem S1aR2.growStage1Place (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (member : slot ∈ OS) (cap : capA st s slot = .PageTable ptr false ad va)
    (depth : Nat) :
    S1aR2Place Pt (PoolSet st Pp s) (insert ptr Tb) Hr Te (Function.update Lv ptr depth) bits (L.ksb s) := by
  have page := h.pageObjects slot member ptr false ad va cap
  have placed := h.pageTables slot member ptr false ad va cap
  refine ⟨h.place.pools, ?_, h.place.granules, ?_, h.place.stage2⟩
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | prior
    · exact placed
    · exact h.place.tables prior
  · refine ⟨(fun r hr => Set.mem_insert_of_mem _ (h.place.high.sub hr)), ?_, ?_, h.place.high.pp, h.place.high.asw⟩
    · intro r hr
      have ne : r ≠ ptr := by
        rintro rfl
        have high := liveHighObject h hr
        rw [page] at high
        cases high
      rw [Function.update_of_ne ne]
      exact h.place.high.lv r hr
    · intro t ht o bound al r hr eq
      rcases Set.mem_insert_iff.mp ht with rfl | prior
      · exact (pageOffHighHeader h heap member cap hr bound eq).elim
      · exact h.place.high.tb t prior o bound al r hr eq

set_option maxHeartbeats 2400000 in
/-- The Stage-2 child adds one 4 KiB object within the shared footprint. -/
theorem S1aR2.growStage2Place (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (member : slot ∈ OS) (cap : capA st s slot = .PageTable ptr false ad va) :
    S1aR2Place Pt (PoolSet st Pp s) Tb Hr (insert ptr Te) Lv (Function.update bits ptr 12) (L.ksb s) := by
  have placed := h.pageTables slot member ptr false ad va cap
  refine ⟨h.place.pools, h.place.tables, ?_, h.place.high, ?_⟩
  · rintro g ⟨p, hp, here | ⟨size, next⟩⟩
    · by_cases eq : p = ptr
      · rw [here, eq]
        exact placed
      · rw [here]
        exact h.place.granules ⟨p, (Set.mem_insert_iff.mp hp).resolve_left eq, Or.inl rfl⟩
    · by_cases eq : p = ptr
      · rw [eq, Function.update_self] at size
        cases size
      · rw [Function.update_of_ne eq] at size
        exact h.place.granules ⟨p, (Set.mem_insert_iff.mp hp).resolve_left eq, Or.inr ⟨size, next⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro p hp
      by_cases eq : p = ptr
      · rw [eq, Function.update_self]
        exact Or.inl rfl
      · rw [Function.update_of_ne eq]
        exact h.place.stage2.sz p ((Set.mem_insert_iff.mp hp).resolve_left eq)
    · intro p hp
      by_cases eq : p = ptr
      · rw [eq, Function.update_self]
        exact Nat.dvd_of_mod_eq_zero (h.footprint ptr placed).1
      · rw [Function.update_of_ne eq]
        exact h.place.stage2.al p ((Set.mem_insert_iff.mp hp).resolve_left eq)
    · rintro _ ⟨p, hp, o, bound, al, rfl⟩ r hr
      by_cases eq : p = ptr
      · rw [eq, Function.update_self] at bound
        rw [eq]
        exact pageOffHighHeader h heap member cap hr bound
      · rw [Function.update_of_ne eq] at bound
        exact h.place.stage2.hr _ ⟨p, (Set.mem_insert_iff.mp hp).resolve_left eq, o, bound, al, rfl⟩ r hr

/-- A mapped Stage-2 child has the exact 4 KiB allocation and lies below the IPA root. -/
theorem S1aR2.growStage2Heap (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (member : slot ∈ OS) (cap : capA st s slot = .PageTable ptr false ad va)
    {asid addr : U64} {value level : Nat}
    (path : S1aSlotAt st Pp n s 1#u64 asid value level addr) (deep : 12 < level) :
    TeH H (insert ptr Te) (Function.update Re ptr ((level - 12) / 9 - 1)) (Function.update bits ptr 12) n := by
  obtain ⟨_, _, _, walk, _⟩ := path.entry
  have levelBound := walk.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)
  have levels := path.levels
  have childLevel : (level - 12) / 9 - 1 + 1 < s2lv n := by
    simp only [s1aTopShift, show (1#u64 : U64) ≠ 0#u64 by decide, show (1#u64 : U64) ≠ 2#u64 by decide,
      ite_false] at levelBound
    by_cases small : n.val ≤ 42 <;> simp only [s2lv, small, ite_true, ite_false] at levelBound ⊢
    all_goals rcases levels with e | e | e | e <;> omega
  intro p hp
  by_cases eq : p = ptr
  · rw [eq, Function.update_self, Function.update_self]
    exact ⟨h.pageObjects slot member ptr false ad va cap, fun impossible => (Nat.ne_of_lt childLevel impossible).elim⟩
  · rw [Function.update_of_ne eq, Function.update_of_ne eq]
    exact h.core.heap p ((Set.mem_insert_iff.mp hp).resolve_left eq)

end Fl4ProofsA64.P1.W7.R.ST

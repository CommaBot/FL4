/-
P1 (aarch64): placement and exact path typing of an assigned root.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignStage1

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

theorem S1aAssignWrite.stage2Placement
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s) :
    let Te' := s1aAssignEpt tag root Te
    let bits' := s1aAssignBits tag root bits
    Gran Te' bits' ⊆ Pt ∧ S2OK Te' bits' Hr ∧ TeH H Te' (s1aAssignRe tag root n Re) bits' n := by
  by_cases stage : tag = 1#u64
  · have cap := ev.unmappedStage2 stage
    obtain ⟨_, a, va, eq⟩ := cap.resolve_left (by rintro ⟨bad, _⟩; omega)
    have ⟨object, placed⟩ := h.eptRoots x ev.rootSlot root 0#u64 false a va eq
    simp only [s1aAssignEpt, s1aAssignRe, s1aAssignBits, if_pos stage]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro g ⟨p, hp, side⟩
      by_cases same : p = root
      · subst p
        rw [Function.update_self] at side
        exact placed ⟨root, Set.mem_singleton root, side⟩
      · rcases side with here | ⟨size, next⟩
        · exact h.place.granules ⟨p, (Set.mem_insert_iff.mp hp).resolve_left same, Or.inl here⟩
        · rw [Function.update_of_ne same] at size
          exact h.place.granules ⟨p, (Set.mem_insert_iff.mp hp).resolve_left same, Or.inr ⟨size, next⟩⟩
    · intro p hp
      by_cases same : p = root
      · simp [same]
      · rw [Function.update_of_ne same]
        exact h.place.stage2.sz p ((Set.mem_insert_iff.mp hp).resolve_left same)
    · intro p hp
      by_cases same : p = root
      · subst p
        rw [Function.update_self]
        exact Nat.dvd_of_mod_eq_zero (heap.align root _ object)
      · rw [Function.update_of_ne same]
        exact h.place.stage2.al p ((Set.mem_insert_iff.mp hp).resolve_left same)
    · rintro _ ⟨p, hp, o, width, al, rfl⟩ r hr
      by_cases same : p = root
      · subst p
        rw [Function.update_self] at width
        have capless := h.highRoots ▸ hr
        obtain ⟨y, hy, m, id, c⟩ := capless
        have high := h.highObjects y hy r m id c
        have key := ev.before.rangeKey
        have different : root ≠ r := by
          intro same
          have matchKind := kinds.kind x ev.rootSlot y hy key.1 (c ▸ RngKeyA.hv r m id)
            (by rw [key.2, c, ptrA_hv, same])
          simp [eq, c, kindA] at matchKind
        exact tableWordsNe heap object high different width (by decide)
      · rw [Function.update_of_ne same] at width
        exact h.place.stage2.hr _ ⟨p, (Set.mem_insert_iff.mp hp).resolve_left same, o, width, al, rfl⟩ r hr
    · intro p hp
      by_cases same : p = root
      · subst p
        rw [Function.update_self]
        exact ⟨object, fun _ => rfl⟩
      · rw [Function.update_of_ne same, Function.update_of_ne same]
        exact h.core.heap p ((Set.mem_insert_iff.mp hp).resolve_left same)
  · simpa only [s1aAssignEpt, s1aAssignRe, s1aAssignBits, if_neg stage] using
      ⟨h.place.granules, h.place.stage2, h.core.heap⟩

theorem S1aAssignWrite.stage1Placement
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) :
    let Tb' := s1aAssignTables tag root Tb
    let Lv' := s1aAssignLv tag root Lv
    Tb' ⊆ Pt ∧ HrOK (L.ksb s) (PoolSet st Pp s) Tb' Lv' Hr := by
  by_cases stage : tag = 0#u64
  · obtain ⟨a, cap⟩ := ev.nativeCap stage
    obtain ⟨object, placed⟩ := h.nativeRoots x ev.rootSlot root false a cap
    have high (r : U64) (live : r ∈ Hr) : H r = some (.other 13) := by
      rw [h.highRoots] at live
      obtain ⟨y, hy, m, id, cap⟩ := live
      exact h.highObjects y hy r m id cap
    have different (r : U64) (live : r ∈ Hr) : root ≠ r := by
      intro eq
      have obj := high r live
      rw [← eq, object] at obj
      cases obj
    simp only [s1aAssignTables, s1aAssignLv, if_pos stage]
    refine ⟨?_, ⟨fun _ live => Set.mem_insert_of_mem _ (h.place.high.sub live), ?_, ?_, h.place.high.pp, h.place.high.asw⟩⟩
    · intro p hp
      exact (Set.mem_insert_iff.mp hp).elim (fun eq => eq.symm ▸ placed) (fun hp => h.place.tables hp)
    · intro r live
      rw [Function.update_of_ne (different r live).symm]
      exact h.place.high.lv r live
    · intro t ht o width al r live equal
      rcases Set.mem_insert_iff.mp ht with eq | prior
      · subst t
        exact (tableWordsNe heap object (high r live) (different r live) width (by decide) equal).elim
      · exact h.place.high.tb t prior o width al r live equal
  · simpa only [s1aAssignTables, s1aAssignLv, if_neg stage] using ⟨h.place.tables, h.place.high⟩

set_option maxHeartbeats 3300000 in
theorem S1aAssignWrite.geometry
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (named : PoolNamed st OS s) (kinds : KindA st OS s) (table : TabKeep st s q)
    (ty : VsTy st (L.ksb s) Pp Tb Lv s)
    {k a t : U64} {sh b : Nat} (path : S1aPath st Pp n q k a sh b t) :
    if k = 1#u64 then
      t ∈ s1aAssignEpt tag root Te ∧ sh = 12 + 9 * s1aAssignRe tag root n Re t ∧
        s1aTableWidth k n sh ≤ 2 ^ s1aAssignBits tag root bits t
    else t ∈ s1aAssignTables tag root Tb ∧ sh + 9 * s1aAssignLv tag root Lv t = 39 := by
  rcases ev.pathCases h heap named kinds table path with old | fresh
  · have typed := h.paths.tables k a sh b t old
    by_cases stage : k = 1#u64
    · subst k
      rw [if_pos rfl] at typed ⊢
      have reach := old.toStage2 fun sh' b' t' earlier =>
        (show _ ∧ _ ∧ _ from h.paths.tables 1#u64 a sh' b' t' earlier).2
      obtain ⟨m, depth, storage⟩ := ev.stage2KeepType h reach
      rw [depth, storage]
      exact ⟨m, typed.2⟩
    · rw [if_neg stage] at typed ⊢
      have priorDepth (sh' b' : Nat) (t' : U64) (earlier : S1aPath st Pp n s k a sh' b' t') :
          sh' + 9 * Lv t' = 39 := by
        have geom := h.paths.tables k a sh' b' t' earlier
        rw [if_neg stage] at geom
        exact geom.2
      have highDepth (id raw : U64) (entry : ActiveAsidRoot st Pp s id raw) (tg : raw &&& 3#u64 = 2#u64) :
          Lv (raw &&& ~~~3#u64) = 0 := by
        obtain ⟨_, o, _, width, al, _, p, hp, _, word, nz⟩ := entry
        rw [← word] at tg ⊢
        exact ((h.core.stage1.pool p hp o width al (fun zero => nz (word ▸ zero))).2 tg).2
      have reach := old.toStage1 stage priorDepth highDepth
      obtain ⟨m, depth⟩ := ev.stage1KeepType h heap kinds reach
      rw [depth]
      exact ⟨m, typed.2⟩
  · obtain ⟨stage, id, depth, _, base⟩ := fresh
    subst k a sh t
    rcases ev.before with ⟨tg, _⟩ | ⟨tg, _⟩ | ⟨tg, _⟩
    · subst tag
      norm_num [s1aAssignTables, s1aAssignLv, s1aTopShift,
        show (0#u64 : U64) ≠ 1#u64 by decide, show (0#u64 : U64) ≠ 2#u64 by decide]
    · obtain ⟨member, level⟩ := ev.highChild h ty tg
      simp [tg, s1aAssignTables, s1aAssignLv, s1aTopShift, member, level]
    · subst tag
      have width := s1aTableWidth.leStorage 1#u64 n (s1aTopShift 1#u64 n)
      simp only [s1aTableStorage, and_self, ite_true] at width
      have top : s1aTopShift 1#u64 n = 12 + 9 * (s2lv n - 1) := by
        simp only [s1aTopShift, s2lv, show (1#u64 : U64) ≠ 0#u64 by decide,
          show (1#u64 : U64) ≠ 2#u64 by decide, ite_false]
        split <;> decide
      simpa [s1aAssignEpt, s1aAssignRe, s1aAssignBits, top] using width

end Fl4ProofsA64.P1.W7.R.ST

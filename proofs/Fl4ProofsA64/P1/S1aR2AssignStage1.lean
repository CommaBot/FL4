/-
P1 (aarch64): the Native and HighVSpace raw graph after ASIDPool Assign.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignStage2
import Fl4ProofsA64.P1.S1aHiDel

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

/-- Only a native Assign needs a new Stage-1 table witness. The all-live
HighVSpace header and its private L1 already have their exact levels. -/
def s1aAssignTables (tag root : U64) (Tb : Set U64) : Set U64 :=
  if tag = 0#u64 then insert root Tb else Tb

def s1aAssignLv (tag root : U64) (Lv : U64 → Nat) : U64 → Nat :=
  if tag = 0#u64 then Function.update Lv root 0 else Lv

theorem S1aAssignWrite.nativeCap
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) (tg : tag = 0#u64) :
    ∃ a, capA st s x = .Pml4 root false a := by
  rcases ev.before with ⟨_, a, cap⟩ | ⟨eq, _⟩ | ⟨eq, _⟩
  · exact ⟨a, cap⟩
  · rw [tg] at eq
    cases eq
  · rw [tg] at eq
    cases eq

theorem S1aAssignWrite.highCap
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) (tg : tag = 2#u64) :
    ∃ a, capA st s x = .HighVSpace root false a := by
  rcases ev.before with ⟨eq, _⟩ | ⟨_, a, cap⟩ | ⟨eq, _⟩
  · rw [tg] at eq
    cases eq
  · exact ⟨a, cap⟩
  · rw [tg] at eq
    cases eq

private theorem S1aAssignWrite.nativeNotKernel
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (tg : tag = 0#u64) : root ∉ Kt := by
  obtain ⟨a, cap⟩ := ev.nativeCap tg
  exact fun member => h.core.lookup.kt root member x ev.rootSlot (Or.inr (Or.inl ⟨false, a, cap⟩))

private theorem S1aAssignWrite.nativeNotBacked
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (kinds : KindA st OS s) (tg : tag = 0#u64)
    {y : U64} (hy : y ∈ OS) (backed : MapV (capA st s y) root) : False := by
  obtain ⟨a, cap⟩ := ev.nativeCap tg
  have own := (h.nativeRoots x ev.rootSlot root false a cap).1
  have key := ev.before.rangeKey
  have sameKind (k : RngKeyA (capA st s y)) (p : ptrA (capA st s y) = root) :
      kindA (capA st s y) = 17 := by
    have equal := kinds.kind y hy x ev.rootSlot k key.1 (p.trans key.2.symm)
    simpa [cap, kindA] using equal
  rcases backed with ⟨b, va, table⟩ | ⟨b, native⟩ | ⟨b, high⟩ | ⟨r, b, high, place⟩ | ⟨lev, b, va, ept⟩
  · have eq := sameKind (table ▸ RngKeyA.pt _ _ _ _) (table ▸ ptrA_pt _ _ _ _)
    simp [table, kindA] at eq
  · exact ev.fresh h.capRefs kinds y hy b 0#u64 (Or.inl ⟨rfl, native⟩)
  · have obj := h.highObjects y hy root true b high
    rw [own] at obj
    cases obj
  · have obj := h.highObjects y hy r true b high
    have ne : root ≠ r := by
      rintro rfl
      rw [own] at obj
      cases obj
    have apart := tableWordsNe heap own obj (o := 0#u64) (o' := 4096#u64) ne (by decide) (by decide)
    exact apart (by rw [place]; apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_add_val_eq])
  · have eq := sameKind (ept ▸ RngKeyA.ept _ _ _ _ _) (ept ▸ ptrA_ept _ _ _ _ _)
    simp [ept, kindA] at eq

theorem S1aAssignWrite.stage1KeepType
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {p : U64} (old : VsReach st (PoolSet st Pp s) ∅ Lv s p) :
    p ∈ s1aAssignTables tag root Tb ∧ s1aAssignLv tag root Lv p = Lv p := by
  have prior := h.core.stage1.reachableMember old
  by_cases tg : tag = 0#u64
  · have different : p ≠ root := by
      intro eq
      subst p
      obtain ⟨y, hy, backed⟩ := h.core.lookup.bk1 root old prior (ev.nativeNotKernel h tg)
      exact ev.nativeNotBacked h heap kinds tg hy backed
    simp [s1aAssignTables, s1aAssignLv, tg, Function.update_of_ne different, prior]
  · simp [s1aAssignTables, s1aAssignLv, tg, prior]

theorem S1aAssignWrite.highMember
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (tg : tag = 2#u64) : root ∈ Hr := by
  obtain ⟨a, cap⟩ := ev.highCap tg
  rw [h.highRoots]
  exact ⟨x, ev.rootSlot, false, a, cap⟩

/-- The existing typing of the all-live header fixes the depth of its private table. -/
theorem S1aAssignWrite.highChild
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (ty : VsTy st (L.ksb s) Pp Tb Lv s) (tg : tag = 2#u64) :
    wa root 4096#u64 ∈ Tb ∧ Lv (wa root 4096#u64) = 1 := by
  have member := ev.highMember h tg
  have level := h.place.high.lv root member
  have edge := h.core.stage2.hi root member
  have child := ty.desc root (h.place.high.sub member) (by omega) 4088#u64 (by decide) (by decide) edge
  simpa only [h.highLink root member, level, Nat.zero_add] using child

/-- The raw graph gains the assigned root and, for HighVSpace, its private L1
and any newly reachable copied kernel tables. -/
def S1aAssignRawStage1 (tag root : U64) (Kt : Set U64) (p : U64) : Prop :=
  (tag = 0#u64 ∧ p = root) ∨
    (tag = 2#u64 ∧ (p = root ∨ p = wa root 4096#u64 ∨ p ∈ Kt))

private theorem S1aAssignWrite.nativeNoEdge
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (tg : tag = 0#u64)
    {o : U64} (width : o.val < 4096) (al : o.val % 8 = 0)
    (edge : L.mem q (wa root o) &&& 3#u64 = 3#u64) : False := by
  obtain ⟨a, cap⟩ := ev.nativeCap tg
  have loc : PtW Pt (wa root o) := ⟨root, (h.nativeRoots x ev.rootSlot root false a cap).2, o, width, al, rfl⟩
  rw [ev.edgeKept h heap loc edge, h.capRefs.nativeEmpty x ev.rootSlot root a cap o width al] at edge
  cases edge

private theorem S1aAssignWrite.highPrivateNoEdge
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (tg : tag = 2#u64)
    {o : U64} (width : o.val < 4096) (al : o.val % 8 = 0)
    (edge : L.mem q (wa (wa root 4096#u64) o) &&& 3#u64 = 3#u64) : False := by
  obtain ⟨a, cap⟩ := ev.highCap tg
  have loc : PtW Pt (wa (wa root 4096#u64) o) :=
    ⟨_, h.highFootprint ⟨root, ev.highMember h tg, Or.inr ⟨rfl, rfl⟩⟩, o, width, al, rfl⟩
  rw [ev.edgeKept h heap loc edge, h.capRefs.highEmpty x ev.rootSlot root a cap o width al] at edge
  cases edge

set_option maxHeartbeats 3500000 in
theorem S1aAssignWrite.rawStage1
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (kinds : KindA st OS s) (table : TabKeep st s q)
    {p : U64} (reach : VsReach st (PoolSet st Pp q) ∅ (s1aAssignLv tag root Lv) q p) :
    VsReach st (PoolSet st Pp s) ∅ Lv s p ∨ S1aAssignRawStage1 tag root Kt p := by
  have ⟨value, low⟩ := ev.value h heap
  induction reach with
  | hr live => exact (Set.notMem_empty _ live).elim
  | @root0 p o live width al nz kind =>
    rw [table.poolSet_eq] at live
    rcases ev.poolWord h heap live width al with old | added
    · rw [old] at nz kind ⊢
      exact Or.inl (.root0 live width al nz kind)
    · rw [added, low] at kind
      rw [added, kind, show root ||| 0#u64 = root by apply UScalar.eq_of_val_eq; simp [UScalar.val_or]]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | @root2 p o live width al kind =>
    rw [table.poolSet_eq] at live
    rcases ev.poolWord h heap live width al with old | added
    · rw [old] at kind ⊢
      exact Or.inl (.root2 live width al kind)
    · rw [added, low] at kind
      rw [added, value]
      exact Or.inr (Or.inr ⟨kind, Or.inl rfl⟩)
  | @step p o _ level width al edge ih =>
    rcases ih with old | ⟨tg, native⟩ | ⟨tg, header | privateTable | kernel⟩
    · have placed := h.place.tables (h.core.stage1.reachableMember old)
      have kept := ev.edgeKept h heap (⟨p, placed, o, width, al, rfl⟩ : PtW Pt (wa p o)) edge
      rw [(ev.stage1KeepType h heap kinds old).2] at level
      rw [kept] at edge ⊢
      exact Or.inl (.step old level width al edge)
    · subst p
      exact (ev.nativeNoEdge h heap tg width al edge).elim
    · subst p
      obtain ⟨a, cap⟩ := ev.highCap tg
      rw [ev.highHeader h heap kinds root (ev.highMember h tg) o width al] at edge ⊢
      by_cases copies : o.val < 4088
      · exact Or.inr (Or.inr ⟨tg, Or.inr (Or.inr (h.rootSlots.highCopies x ev.rootSlot root false a cap o copies al edge))⟩)
      · have last : o = 4088#u64 := UScalar.eq_of_val_eq (by change o.val = 4088; omega)
        rw [last, h.highLink root (ev.highMember h tg)]
        exact Or.inr (Or.inr ⟨tg, Or.inr (Or.inl rfl)⟩)
    · subst p
      exact (ev.highPrivateNoEdge h heap tg width al edge).elim
    · have placed := h.place.tables (h.kernelTables.1 kernel)
      have kept := ev.edgeKept h heap (⟨p, placed, o, width, al, rfl⟩ : PtW Pt (wa p o)) edge
      rw [kept] at edge ⊢
      have depth : Lv p < 3 := by
        simpa only [s1aAssignLv, tg, show (2#u64 : U64) ≠ 0#u64 by decide, ite_false] using level
      exact Or.inr (Or.inr ⟨tg, Or.inr (Or.inr (h.kernelClosed p kernel depth o width al edge))⟩)

private theorem S1aAssignWrite.stage1RootTyping
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {p o : U64} (live : p ∈ PoolSet st Pp s) (width : o.val < 4096) (al : o.val % 8 = 0)
    (nz : L.mem q (wa p o) ≠ 0#u64) :
    ((L.mem q (wa p o) &&& 3#u64) = 0#u64 →
      L.mem q (wa p o) ∈ s1aAssignTables tag root Tb ∧
        s1aAssignLv tag root Lv (L.mem q (wa p o)) = 0) ∧
    ((L.mem q (wa p o) &&& 3#u64) = 2#u64 →
      (L.mem q (wa p o) &&& ~~~3#u64) ∈ s1aAssignTables tag root Tb ∧
        s1aAssignLv tag root Lv (L.mem q (wa p o) &&& ~~~3#u64) = 0) := by
  rcases ev.poolWord h heap live width al with old | added
  · rw [old] at nz ⊢
    obtain ⟨native, high⟩ := h.core.stage1.pool p live o width al nz
    refine ⟨fun tg => ?_, fun tg => ?_⟩
    · obtain ⟨member, same⟩ := ev.stage1KeepType h heap kinds (.root0 live width al nz tg)
      exact ⟨member, same.trans (native tg).2⟩
    · obtain ⟨member, same⟩ := ev.stage1KeepType h heap kinds (.root2 live width al tg)
      exact ⟨member, same.trans (high tg).2⟩
  · have ⟨value, low⟩ := ev.value h heap
    rw [added, value, low]
    refine ⟨fun tg => ?_, fun tg => ?_⟩
    · rw [tg, show root ||| 0#u64 = root by apply UScalar.eq_of_val_eq; simp [UScalar.val_or]]
      simp [s1aAssignTables, s1aAssignLv, tg]
    · have member := ev.highMember h tg
      simpa [s1aAssignTables, s1aAssignLv, tg] using ⟨h.place.high.sub member, h.place.high.lv root member⟩

set_option maxHeartbeats 3500000 in
/-- The narrowed Stage-1 typing at the same post state as the exact Assign write. -/
theorem S1aAssignWrite.stage1Typing
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    (table : TabKeep st s q) (ty : VsTy st (L.ksb s) Pp Tb Lv s) :
    VsTyR st (L.ksb q) (PoolSet st Pp q) ∅ (s1aAssignTables tag root Tb) (s1aAssignLv tag root Lv) q := by
  refine ⟨?_, ?_, ?_⟩
  · intro o lo hi al nz
    have kept := table.off lo hi al
    rw [kept] at nz ⊢
    exact table.poolSet_eq.symm ▸ h.core.stage1.tbl o lo hi al nz
  · intro p live o width al nz
    rw [table.poolSet_eq] at live
    exact ev.stage1RootTyping h heap kinds live width al nz
  · intro p member path level o width al edge
    rcases ev.rawStage1 h heap kinds table path with prior | ⟨tg, rfl⟩ | ⟨tg, _⟩
    · have priorMember := h.core.stage1.reachableMember prior
      have loc : PtW Pt (wa p o) := ⟨p, h.place.tables priorMember, o, width, al, rfl⟩
      have kept := ev.edgeKept h heap loc edge
      rw [(ev.stage1KeepType h heap kinds prior).2] at level
      have parentDepth := (ev.stage1KeepType h heap kinds prior).2
      rw [parentDepth]
      rw [kept] at edge ⊢
      obtain ⟨child, same⟩ := ev.stage1KeepType h heap kinds (.step prior level width al edge)
      exact ⟨child, same.trans (h.core.stage1.desc p priorMember prior level o width al edge).2⟩
    · exact (ev.nativeNoEdge h heap tg width al edge).elim
    · have unchanged : s1aAssignLv tag root Lv = Lv := by simp [s1aAssignLv, tg]
      have sameTables : s1aAssignTables tag root Tb = Tb := by simp [s1aAssignTables, tg]
      rw [sameTables] at member
      rw [unchanged] at level
      have loc : PtW Pt (wa p o) := ⟨p, h.place.tables member, o, width, al, rfl⟩
      have kept := ev.edgeKept h heap loc edge
      rw [kept] at edge
      rw [kept, unchanged, sameTables]
      exact ty.desc p member level o width al edge

end Fl4ProofsA64.P1.W7.R.ST

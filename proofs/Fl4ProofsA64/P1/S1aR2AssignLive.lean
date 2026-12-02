/-
P1 (aarch64): all-live root memory is disjoint from ASIDPool Assign.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AssignPlace

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {pool x root tag asid index off : U64}

theorem S1aAssignWrite.nativeSource
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p a : U64} {m : Bool} (hy : y ∈ OS) (cap : capA st q y = .Pml4 p m a) :
    ∃ m' a', capA st s y = .Pml4 p m' a' := by
  by_cases same : y = x
  · subst y
    rcases ev.selectedCaps with ⟨_, before, after⟩ | ⟨_, _, after⟩ | ⟨_, _, _, _, after⟩ <;>
      rw [after] at cap <;> cases cap
    exact ⟨false, _, before⟩
  · exact ⟨m, a, (ev.write.other y hy same).symm.trans cap⟩

theorem S1aAssignWrite.highSource
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p a : U64} {m : Bool} (hy : y ∈ OS) (cap : capA st q y = .HighVSpace p m a) :
    ∃ m' a', capA st s y = .HighVSpace p m' a' := by
  by_cases same : y = x
  · subst y
    rcases ev.selectedCaps with ⟨_, _, after⟩ | ⟨_, before, after⟩ | ⟨_, _, _, _, after⟩ <;>
      rw [after] at cap <;> cases cap
    exact ⟨false, _, before⟩
  · exact ⟨m, a, (ev.write.other y hy same).symm.trans cap⟩

theorem S1aAssignWrite.eptSource
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    {y p l a v : U64} {m : Bool} (hy : y ∈ OS) (cap : capA st q y = .Ept p l m a v) :
    ∃ m' a' v', capA st s y = .Ept p l m' a' v' := by
  by_cases same : y = x
  · subst y
    rcases ev.selectedCaps with ⟨_, _, after⟩ | ⟨_, _, after⟩ | ⟨_, _, _, before, after⟩ <;>
      rw [after] at cap <;> cases cap
    exact ⟨false, _, _, before⟩
  · exact ⟨m, a, v, (ev.write.other y hy same).symm.trans cap⟩

theorem S1aAssignWrite.highSet
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) :
    HvRt st OS s = HvRt st OS q := by
  ext p
  constructor <;> rintro ⟨y, hy, m, a, cap⟩
  · by_cases same : y = x
    · subst y
      rcases ev.selectedCaps with ⟨_, before, _⟩ | ⟨_, before, after⟩ | ⟨_, _, _, before, _⟩ <;>
        rw [before] at cap <;> cases cap
      exact ⟨x, hy, true, asid, after⟩
    · exact ⟨y, hy, m, a, (ev.write.other y hy same).trans cap⟩
  · obtain ⟨m', a', old⟩ := ev.highSource hy cap
    exact ⟨y, hy, m', a', old⟩

theorem S1aAssignWrite.kindPost
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off) (kinds : KindA st OS s) :
    KindA st OS q := by
  apply kinds.keep
  intro y hy
  by_cases same : y = x
  · subst y
    rcases ev.selectedCaps with ⟨a, before, after⟩ | ⟨a, before, after⟩ | ⟨a, v, v', before, after⟩
    · rw [before, after, (assignNativeKey root false a).2, (assignNativeKey root true asid).2]
      exact ⟨⟨fun _ => (assignNativeKey root false a).1, fun _ => (assignNativeKey root true asid).1⟩, fun _ => ⟨rfl, rfl⟩⟩
    · rw [before, after, ptrA_hv, ptrA_hv]
      exact ⟨⟨fun _ => RngKeyA.hv _ _ _, fun _ => RngKeyA.hv _ _ _⟩, fun _ => ⟨rfl, rfl⟩⟩
    · rw [before, after, ptrA_ept, ptrA_ept]
      exact ⟨⟨fun _ => RngKeyA.ept _ _ _ _ _, fun _ => RngKeyA.ept _ _ _ _ _⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rw [ev.write.other y hy same]
    exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem S1aAssignWrite.nativeWord
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {y p a o : U64} {m : Bool} (hy : y ∈ OS) (cap : capA st s y = .Pml4 p m a)
    (bound : o.val < 4096) (al : o.val % 8 = 0) :
    L.mem q (wa p o) = L.mem s (wa p o) := by
  obtain ⟨obj, placed⟩ := h.nativeRoots y hy p m a cap
  exact ev.write.memory _ (Or.inl ⟨p, placed, o, bound, al, rfl⟩)
    (ev.offObject h heap kinds hy obj (cap ▸ (assignNativeKey p m a).1) (cap ▸ (assignNativeKey p m a).2)
      (by simp [cap, kindA]) bound)

private theorem S1aAssignWrite.eptWord
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {y p a v o : U64} {m : Bool} (hy : y ∈ OS) (cap : capA st s y = .Ept p 0#u64 m a v)
    (bound : o.val < 8192) (al : o.val % 8 = 0) :
    L.mem q (wa p o) = L.mem s (wa p o) := by
  obtain ⟨obj, placed⟩ := h.eptRoots y hy p 0#u64 m a v cap
  have loc := ptw_mono placed (ptwb_gran (fun _ _ => Or.inr rfl)
    (show PtWb {p} (fun _ => 13) (wa p o) from ⟨p, Set.mem_singleton p, o, bound, al, rfl⟩))
  exact ev.write.memory _ (Or.inl loc)
    (ev.offObject h heap kinds hy obj (cap ▸ RngKeyA.ept _ _ _ _ _) (cap ▸ ptrA_ept _ _ _ _ _)
      (by simp [cap, kindA]) bound)

private theorem S1aAssignWrite.highPrivateWord
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {y p a o : U64} {m : Bool} (hy : y ∈ OS) (cap : capA st s y = .HighVSpace p m a)
    (bound : o.val < 4096) (al : o.val % 8 = 0) :
    L.mem q (wa (wa p 4096#u64) o) = L.mem s (wa (wa p 4096#u64) o) := by
  have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨y, hy, m, a, cap⟩
  have point := h.highFootprint ⟨p, live, Or.inr ⟨rfl, rfl⟩⟩
  have fits : (4096#u64 : U64).val + o.val < 2 ^ 64 := by change 4096 + o.val < 2 ^ 64; omega
  have inside : (wa 4096#u64 o).val < 2 ^ 13 := by rw [wadd_val fits]; change 4096 + o.val < 8192; omega
  refine ev.write.memory _ (Or.inl ⟨_, point, o, bound, al, rfl⟩) ?_
  rw [waddA_assoc p 4096#u64 o fits]
  exact ev.offObject h heap kinds hy (h.highObjects y hy p m a cap)
    (cap ▸ RngKeyA.hv _ _ _) (cap ▸ ptrA_hv _ _ _) (by simp [cap, kindA]) inside

theorem S1aAssignWrite.rootSlots
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s) :
    S1aRootSlots st OS Kt n q where
  native y hy p m a cap o bound al := by
    obtain ⟨m', a', old⟩ := ev.nativeSource hy cap
    rw [ev.nativeWord h heap kinds hy old bound.2 al]
    exact h.rootSlots.native y hy p m' a' old o bound al
  stage2 y hy p m a v cap o bound al := by
    obtain ⟨m', a', v', old⟩ := ev.eptSource hy cap
    rw [ev.eptWord h heap kinds hy old bound.2 al]
    exact h.rootSlots.stage2 y hy p m' a' v' old o bound al
  highCopies y hy p m a cap o bound al edge := by
    obtain ⟨m', a', old⟩ := ev.highSource hy cap
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨y, hy, m', a', old⟩
    rw [ev.highHeader h heap kinds p live o (by omega) al] at edge ⊢
    exact h.rootSlots.highCopies y hy p m' a' old o bound al edge
  highPrivate y hy p m a cap o bound al := by
    obtain ⟨m', a', old⟩ := ev.highSource hy cap
    rw [ev.highPrivateWord h heap kinds hy old bound.1 al]
    exact h.rootSlots.highPrivate y hy p m' a' old o bound al

theorem S1aAssignWrite.tableCaps
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s) :
    S1aTableCaps st OS q := by
  obtain ⟨agree, unique⟩ := ev.referenceAgreement h.capRefs
  have different (y : U64) (cap :
      (∃ p a, capA st q y = .Pml4 p false a) ∨ (∃ p a, capA st q y = .HighVSpace p false a)) : y ≠ x := by
    intro same
    subst y
    rcases ev.selectedCaps with ⟨_, _, new⟩ | ⟨_, _, new⟩ | ⟨_, _, _, _, new⟩ <;>
      rw [new] at cap <;> rcases cap with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
  refine ⟨agree, unique, ?_, ?_⟩
  · intro y hy p a cap o bound al
    have old := (ev.write.other y hy (different y (Or.inl ⟨p, a, cap⟩))).symm.trans cap
    rw [ev.nativeWord h heap kinds hy old bound al]
    exact h.capRefs.nativeEmpty y hy p a old o bound al
  · intro y hy p a cap o bound al
    have old := (ev.write.other y hy (different y (Or.inr ⟨p, a, cap⟩))).symm.trans cap
    rw [ev.highPrivateWord h heap kinds hy old bound al]
    exact h.capRefs.highEmpty y hy p a old o bound al

/-- The pool write is disjoint from the complete allocation of every cap
that stays unmapped. -/
theorem S1aAssignWrite.unmappedZero
    (ev : S1aAssignWrite st OS Pt Pp s q pool x root tag asid index off)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H) (kinds : KindA st OS s)
    {y p o : U64} {size : Nat} (hy : y ∈ OS) (unmapped : UnmCap (capA st s y) p size)
    (bound : o.val < size) (al : o.val % 8 = 0) :
    L.mem q (wa p o) = 0#u64 := by
  have old := h.core.lookup.zr y hy p size unmapped o bound al
  rcases unmapped with ⟨rfl, a, v, cap⟩ | ⟨rfl, a, v, cap⟩
  · have obj := h.pageObjects y hy p false a v cap
    have loc : PtW Pt (wa p o) := ⟨p, h.pageTables y hy p false a v cap, o, bound, al, rfl⟩
    exact (ev.write.memory _ (Or.inl loc)
      (ev.offObject h heap kinds hy obj (cap ▸ RngKeyA.pt _ _ _ _) (cap ▸ ptrA_pt _ _ _ _)
        (by simp [cap, kindA]) bound)).trans old
  · exact (ev.eptWord h heap kinds hy cap bound al).trans old

end Fl4ProofsA64.P1.W7.R.ST

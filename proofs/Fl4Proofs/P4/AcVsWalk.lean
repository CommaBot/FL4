/-
P4 (DESIGN.md §9), S4a, x86: **the x86 table accessors** (`getPml4/getPdpt/getPd/getPt`, the four `store*e`) as memberships, and the
clearing of one table entry as a `VsObjShrink` (the x86 twin of the A64 `AcVsPt`/`AcVsAlign`, which are about A64's two PT shapes).

No premises.
-/
import Fl4Proofs.P4.AcVsDel
import Fl4Proofs.P3.UntypedPml4

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem upd_inv_eq {α : Type} (f : BitVec 9 → α) (idx i : BitVec 9) (inv x : α) (hne : inv ≠ x)
    (h : Function.update f idx inv i = x) : f i = x := by
  by_cases hi : i = idx
  · subst hi
    simp only [Function.update_self] at h
    exact absurd h hne
  · simpa [Function.update_of_ne hi] using h

theorem getPml4_mem {σ : State Z} {ptr : ObjRef} {y : (BitVec 9 → PML4E) × State Z}
    (h : y ∈ ((getPml4 ptr : SMonad Z (BitVec 9 → PML4E)) σ).1) :
    σ.kheap ptr = some (.archObj (.pageMapL4 y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getPml4 at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | pageMapL4 t =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- `storePml4e`: the write is of the table at the aligned base of the slot. -/
theorem storePml4e_mem {σ : State Z} {p : ObjRef} {e : PML4E} {x : Unit × State Z}
    (h : x ∈ ((storePml4e p e : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap (p &&& ~~~(mask pml4Bits)) = some (.archObj (.pageMapL4 t)) ∧
      x = ((), updHeap σ (p &&& ~~~(mask pml4Bits))
        (.archObj (.pageMapL4 (Function.update t (ucast 9 ((p &&& mask pml4Bits) >>> wordSizeBits)) e)))) := by
  unfold Fl4Spec.storePml4e at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPml4_mem hy3
  dsimp only at hk es3 h3
  subst es3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  unfold Fl4Spec.setPml4 at h4
  obtain ⟨old, hold, e5⟩ := setObject_memC h4
  exact ⟨t, hk, e5⟩

/-- Clearing one entry of a pageMapL4: `VsObjShrink`. -/
theorem pageMapL4_clear_shrink (f : BitVec 9 → PML4E) (idx : BitVec 9) :
    VsObjShrink (.archObj (.pageMapL4 f)) (.archObj (.pageMapL4 (Function.update f idx .invalidPML4E))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q h => by
    obtain ⟨i, t, at', r, hu, hf, hq⟩ := h
    exact ⟨i, t, at', r, hu, upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq⟩
  frame := fun q n r h => by simp [VsFrame] at h
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h


theorem getPdpt_mem {σ : State Z} {ptr : ObjRef} {y : (BitVec 9 → PDPTE) × State Z}
    (h : y ∈ ((getPdpt ptr : SMonad Z (BitVec 9 → PDPTE)) σ).1) :
    σ.kheap ptr = some (.archObj (.pdPointerTable y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getPdpt at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | pdPointerTable t =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- `storePdpte`: the write is of the table at the aligned base of the slot. -/
theorem storePdpte_mem {σ : State Z} {p : ObjRef} {e : PDPTE} {x : Unit × State Z}
    (h : x ∈ ((storePdpte p e : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap (p &&& ~~~(mask pdptBits)) = some (.archObj (.pdPointerTable t)) ∧
      x = ((), updHeap σ (p &&& ~~~(mask pdptBits))
        (.archObj (.pdPointerTable (Function.update t (ucast 9 ((p &&& mask pdptBits) >>> wordSizeBits)) e)))) := by
  unfold Fl4Spec.storePdpte at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPdpt_mem hy3
  dsimp only at hk es3 h3
  subst es3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  unfold Fl4Spec.setPdpt at h4
  obtain ⟨old, hold, e5⟩ := setObject_memC h4
  exact ⟨t, hk, e5⟩

/-- Clearing one entry of a pdPointerTable: `VsObjShrink`. -/
theorem pdPointerTable_clear_shrink (f : BitVec 9 → PDPTE) (idx : BitVec 9) :
    VsObjShrink (.archObj (.pdPointerTable f)) (.archObj (.pdPointerTable (Function.update f idx .invalidPDPTE))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q h => by
    obtain ⟨i, t, at', r, hf, hq⟩ := h
    exact ⟨i, t, at', r, upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq⟩
  frame := fun q n r h => by
    obtain ⟨i, fr, at', hf, hq, hn⟩ := h
    exact ⟨i, fr, at', upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq, hn⟩
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h


theorem getPd_mem {σ : State Z} {ptr : ObjRef} {y : (BitVec 9 → PDE) × State Z}
    (h : y ∈ ((getPd ptr : SMonad Z (BitVec 9 → PDE)) σ).1) :
    σ.kheap ptr = some (.archObj (.pageDirectory y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getPd at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | pageDirectory t =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- `storePde`: the write is of the table at the aligned base of the slot. -/
theorem storePde_mem {σ : State Z} {p : ObjRef} {e : PDE} {x : Unit × State Z}
    (h : x ∈ ((storePde p e : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap (p &&& ~~~(mask pdBits)) = some (.archObj (.pageDirectory t)) ∧
      x = ((), updHeap σ (p &&& ~~~(mask pdBits))
        (.archObj (.pageDirectory (Function.update t (ucast 9 ((p &&& mask pdBits) >>> wordSizeBits)) e)))) := by
  unfold Fl4Spec.storePde at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPd_mem hy3
  dsimp only at hk es3 h3
  subst es3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  unfold Fl4Spec.setPd at h4
  obtain ⟨old, hold, e5⟩ := setObject_memC h4
  exact ⟨t, hk, e5⟩

/-- Clearing one entry of a pageDirectory: `VsObjShrink`. -/
theorem pageDirectory_clear_shrink (f : BitVec 9 → PDE) (idx : BitVec 9) :
    VsObjShrink (.archObj (.pageDirectory f)) (.archObj (.pageDirectory (Function.update f idx .invalidPDE))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q h => by
    obtain ⟨i, t, at', r, hf, hq⟩ := h
    exact ⟨i, t, at', r, upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq⟩
  frame := fun q n r h => by
    obtain ⟨i, fr, at', hf, hq, hn⟩ := h
    exact ⟨i, fr, at', upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq, hn⟩
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h


theorem getPt_mem {σ : State Z} {ptr : ObjRef} {y : (BitVec 9 → PTE) × State Z}
    (h : y ∈ ((getPt ptr : SMonad Z (BitVec 9 → PTE)) σ).1) :
    σ.kheap ptr = some (.archObj (.pageTable y.1)) ∧ y.2 = σ := by
  unfold Fl4Spec.getPt at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨ko, hk, rfl⟩ := getObject_memC hy1
  cases ko with
  | archObj a =>
    cases a with
    | pageTable t =>
      have e := pure_mem h1
      subst e
      exact ⟨hk, rfl⟩
    | _ => simp [NonDet.fail] at h1
  | _ => simp [NonDet.fail] at h1

/-- `storePte`: the write is of the table at the aligned base of the slot. -/
theorem storePte_mem {σ : State Z} {p : ObjRef} {e : PTE} {x : Unit × State Z}
    (h : x ∈ ((storePte p e : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap (p &&& ~~~(mask ptBits)) = some (.archObj (.pageTable t)) ∧
      x = ((), updHeap σ (p &&& ~~~(mask ptBits))
        (.archObj (.pageTable (Function.update t (ucast 9 ((p &&& mask ptBits) >>> wordSizeBits)) e)))) := by
  unfold Fl4Spec.storePte at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, es3⟩ := getPt_mem hy3
  dsimp only at hk es3 h3
  subst es3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  unfold Fl4Spec.setPt at h4
  obtain ⟨old, hold, e5⟩ := setObject_memC h4
  exact ⟨t, hk, e5⟩

/-- Clearing one entry of a pageTable: `VsObjShrink`. -/
theorem pageTable_clear_shrink (f : BitVec 9 → PTE) (idx : BitVec 9) :
    VsObjShrink (.archObj (.pageTable f)) (.archObj (.pageTable (Function.update f idx .invalidPTE))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q h => by simp [VsTable] at h
  frame := fun q n r h => by
    obtain ⟨i, fr, at', hf, hq, hn⟩ := h
    exact ⟨i, fr, at', upd_inv_eq f idx i _ _ (by intro e; cases e) hf, hq, hn⟩
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h

end

end Fl4Proofs.P4

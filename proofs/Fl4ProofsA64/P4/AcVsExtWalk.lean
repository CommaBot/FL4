/-
P4 (DESIGN.md §9), S4c, AArch64: **FL4's walks stay inside the subject's tables** (the Ext analogue of S4a's
`ptWalkN ∈ VsReach`, l4v `pt_walk_is_subject`). The walks of `Ext/Stage2` (`extWalkN`, `extFindTableN`, started at the
top slot of a root by `extTopPos`) visit only slots of tables that are `VsReach`ed from the ASID table with the shift the
walk is at; when the root is subject-owned, so is every table a step enters (`owned_child`: the `pageTablePTE` edge is a
`control` edge, which is label-preserving). The `.pt` slots lie in the table their address is aligned in
(`tableBase_slot`, `isAligned_pptrFromPte`, an offset below `2^12`).

* `ExtPosOK σ P pos`: the slot of `pos` is a slot of a table `q` with `VsReach σ q pos.shift` and `P q`.
* `extWalkN_ok` / `extFindTableN_ok`: the result of a walk from an `ExtPosOK` position is again one (resp. the slot found
  is in a `P` table).
* `extTopPos_ok`: the top slot of a root of kind `k` reached with its shift.
No premises: the alignment of the Ext roots is not needed (only child tables are entered).
-/
import Fl4ProofsA64.P4.AcVsUnmapOps
import Fl4ProofsA64.P4.AcVsAlign
import Fl4ProofsA64.P4.AcVsWalk
import Fl4ProofsA64.P4.AcVsAsid
import Fl4ProofsA64.P4.AcVsExtShrink

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} {aag : PASA L}

/-- The table object an Ext slot is in. -/
def extSlotObj : ExtSlot → ObjRef
  | .root r _ => r
  | .pt a => tableBase .normalPtT a

/-- The slot of `pos` is a slot of a table `q` reached with the shift of the position, with `P q`. -/
def ExtPosOK (σ : State Z) (P : ObjRef → Prop) (pos : ExtPos) : Prop :=
  VsReach σ (extSlotObj pos.slot) pos.shift ∧ P (extSlotObj pos.slot)

theorem ptBits_normal : ptBits .normalPtT = 12 := by
  unfold ptBits tableSize ptTranslationBits pteBits wordSizeBits; simp

theorem ptTranslationBits_normal : ptTranslationBits .normalPtT = 9 := by
  unfold ptTranslationBits; simp

theorem extOff_lt (x : Word) : (((x &&& mask 9) <<< pteBits : Word)).toNat < 2 ^ 12 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, mask_toNat9]
  have := Nat.and_le_right (n := x.toNat) (m := 2 ^ 9 - 1)
  simp only [pteBits, wordSizeBits, Nat.shiftLeft_eq, Nat.reducePow] at this ⊢
  omega

theorem entry_pteIn (o : ExtArchObj PTE) (i : Nat) (h : (o.entry i).isPageTablePTE = true) :
    PteIn (.archObj (.ext o)) (o.entry i) := by
  cases o with
  | stage2Root f =>
    by_cases hi : i < 1024
    · simp only [ExtArchObj.entry, dif_pos hi]; exact ⟨_, rfl⟩
    · simp only [ExtArchObj.entry, dif_neg hi] at h; simp [PTE.isPageTablePTE] at h
  | highVSpace f =>
    by_cases hi : i < 512
    · simp only [ExtArchObj.entry, dif_pos hi]; exact ⟨_, rfl⟩
    · simp only [ExtArchObj.entry, dif_neg hi] at h; simp [PTE.isPageTablePTE] at h

/-- **A table descriptor read from a slot is an entry of the slot's table.** -/
theorem extSlot_read_pteIn {σ : State Z} {sl : ExtSlot} (ht : (sl.read σ).isPageTablePTE = true) :
    ∃ ko, σ.kheap (extSlotObj sl) = some ko ∧ PteIn ko (sl.read σ) := by
  cases sl with
  | root r i =>
    show ∃ ko, σ.kheap r = some ko ∧ PteIn ko ((ExtSlot.root r i).read σ)
    cases hx : extObjAt σ r with
    | none =>
      exfalso
      have : (ExtSlot.root r i).read σ = .invalidPTE := by simp [ExtSlot.read, hx]
      rw [this] at ht
      simp [PTE.isPageTablePTE] at ht
    | some o =>
      have hk : σ.kheap r = some (.archObj (.ext o)) := by
        unfold extObjAt at hx
        split at hx
        · rename_i o' hk'; cases hx; exact hk'
        · cases hx
      have hrd : (ExtSlot.root r i).read σ = o.entry i := by simp [ExtSlot.read, hx]
      rw [hrd] at ht ⊢
      exact ⟨_, hk, entry_pteIn o i ht⟩
  | pt a =>
    show ∃ ko, σ.kheap (tableBase .normalPtT a) = some ko ∧ PteIn ko ((ExtSlot.pt a).read σ)
    cases hp : ptesOf σ .normalPtT a with
    | none =>
      exfalso
      have : (ExtSlot.pt a).read σ = .invalidPTE := by simp [ExtSlot.read, hp]
      rw [this] at ht
      simp [PTE.isPageTablePTE] at ht
    | some e0 =>
      have hrd : (ExtSlot.pt a).read σ = e0 := by simp [ExtSlot.read, hp]
      rw [hrd]
      unfold ptesOf at hp
      obtain ⟨pt, hpt, hpe⟩ := levelPteOf_some hp
      refine ⟨_, ptsOf_some hpt, ?_⟩
      rw [← hpe]
      exact ptApply_pteIn pt _

/-- **One step of an Ext walk** keeps the position OK (`hP`: a `pageTablePTE` of a `P` table names a `P` table). -/
theorem extPos_step {σ : State Z} {P : ObjRef → Prop}
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh →
      pageBits < sh → P q → P (pptrFromPte e))
    {pos : ExtPos} (va : Word) (hpos : ExtPosOK σ P pos) (ht : extIsTable (pos.slot.read σ) pos.shift = true) :
    ExtPosOK σ P ⟨extNextSlot va (pos.slot.read σ) pos.shift, pos.shift - ptTranslationBits .normalPtT⟩ := by
  unfold extIsTable at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hsh, htab⟩ := ht
  obtain ⟨ko, hk, hpe⟩ := extSlot_read_pteIn (sl := pos.slot) htab
  have hobj : (extSlotObj (extNextSlot va (pos.slot.read σ) pos.shift)) = pptrFromPte (pos.slot.read σ) := by
    unfold extNextSlot extSlotObj
    exact tableBase_slot (by rw [ptBits_normal]; exact isAligned_pptrFromPte htab)
      (by rw [ptBits_normal]; exact extOff_lt _)
  show VsReach σ (extSlotObj (extNextSlot va (pos.slot.read σ) pos.shift)) (pos.shift - ptTranslationBits .normalPtT) ∧
    P (extSlotObj (extNextSlot va (pos.slot.read σ) pos.shift))
  rw [hobj, ptTranslationBits_normal]
  exact ⟨.child (extSlotObj pos.slot) pos.shift ko _ _ hpos.1 hk hpe htab hsh rfl,
    hP _ _ ko _ hk hpe htab hpos.1 hsh hpos.2⟩

/-- **`extWalkN` stays OK.** -/
theorem extWalkN_ok {σ : State Z} {P : ObjRef → Prop}
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh →
      pageBits < sh → P q → P (pptrFromPte e))
    (va : Word) : ∀ (n : Nat) (pos : ExtPos), ExtPosOK σ P pos → ExtPosOK σ P (extWalkN σ va n pos) := by
  intro n
  induction n with
  | zero => intro pos h; exact h
  | succ n ih =>
    intro pos h
    unfold extWalkN
    by_cases ht : extIsTable (pos.slot.read σ) pos.shift = true
    · simp only [ht, if_true]
      exact ih _ (extPos_step hP va h ht)
    · simp only [ht, if_false]
      exact h

/-- **The slot `extFindTableN` finds is in a `P` table.** -/
theorem extFindTableN_ok {σ : State Z} {P : ObjRef → Prop}
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh →
      pageBits < sh → P q → P (pptrFromPte e))
    (va pt : Word) : ∀ (n : Nat) (pos : ExtPos) (sl : ExtSlot), ExtPosOK σ P pos →
      extFindTableN σ va pt n pos = some sl → P (extSlotObj sl) := by
  intro n
  induction n with
  | zero => intro pos sl h e; simp [extFindTableN] at e
  | succ n ih =>
    intro pos sl h e
    unfold extFindTableN at e
    by_cases ht : extIsTable (pos.slot.read σ) pos.shift = true
    · simp only [ht, not_true_eq_false, if_false] at e
      by_cases hp : pptrFromPte (pos.slot.read σ) = pt
      · rw [if_pos hp] at e
        cases e
        exact h.2
      · rw [if_neg hp] at e
        exact ih _ sl (extPos_step hP va h ht) e
    · simp only [ht, not_false_eq_true, if_true] at e
      cases e

/-- The top slot of a root reached with its geometry's shift is OK. -/
theorem extTopPos_ok {σ : State Z} {P : ObjRef → Prop} (g : ExtGeom) {r : ObjRef} (va : Word)
    (hr : VsReach σ r g.topShift) (hP : P r) : ExtPosOK σ P (extTopPos g r va) :=
  ⟨hr, hP⟩

/-- A root of FL4 kind `k` has the shift of its geometry. -/
theorem rootShift_of_kind {σ : State Z} {r : ObjRef} {k : ExtRootKind} (hk : k ≠ .stage1)
    (h : rootKindAt σ r = k) : rootShift (σ.kheap r) = k.geom.topShift := by
  cases hx : extObjAt σ r with
  | none =>
    unfold rootKindAt at h
    rw [hx] at h
    exact absurd h.symm hk
  | some o =>
    have hk' : σ.kheap r = some (.archObj (.ext o)) := by
      unfold extObjAt at hx
      split at hx
      · rename_i o' hk''
        cases hx
        exact hk''
      · cases hx
    unfold rootKindAt at h
    rw [hx] at h
    cases o with
    | stage2Root f => cases h; rw [hk']; rfl
    | highVSpace f => cases h; rw [hk']; rfl

end

end Fl4ProofsA64.P4

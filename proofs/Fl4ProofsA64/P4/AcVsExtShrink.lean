/-
P4 (DESIGN.md §9), S4c, AArch64: **clearing an entry of an Ext root is a `PteShrink`** (FL4's `storeExtSlot (.root r i)
.invalidPTE`, the root half of `extUnmapPage` / `extUnmapTable`): the Ext analogue of `ptUpd_invalid_shrink` for a Stage-2
root or a HighVSpace window's level-1 table. With S4a's `PasRefined.of_vsObjShrink` it gives `PasRefined` across the clear.
No premises.
-/
import Fl4ProofsA64.P4.AcVsUnmap

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- The entries of an Ext root with one entry replaced are that entry or old entries. -/
theorem PteIn_extSetEntry {o : ExtArchObj PTE} {i : Nat} {pte e : PTE}
    (h : PteIn (.archObj (.ext (o.setEntry i pte))) e) : e = pte ∨ PteIn (.archObj (.ext o)) e := by
  cases o with
  | stage2Root f =>
    obtain ⟨j, hjm, hj⟩ := h
    simp only [ExtArchObj.setEntry] at hj
    by_cases hji : j.val = i
    · left; rw [← hj, if_pos hji]
    · right; exact ⟨j, hjm, by rw [← hj, if_neg hji]⟩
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

/-- **Clearing one entry of an Ext root shrinks it.** -/
theorem extSetEntry_invalid_shrink (o : ExtArchObj PTE) (i : Nat) :
    PteShrink (.archObj (.ext o)) (.archObj (.ext (o.setEntry i .invalidPTE))) where
  pte e he := by
    rcases PteIn_extSetEntry he with h | h
    · right; exact h
    · left; exact h
  poolEnt r hr := absurd hr not_poolEnt_ext
  pool f' f h1 := by cases h1
  isPool f' h1 := by cases h1
  shift := rootShift_extSetEntry o i .invalidPTE

end

end Fl4ProofsA64.P4

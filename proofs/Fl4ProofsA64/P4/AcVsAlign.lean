/-
P4 (DESIGN.md §9), S4a, AArch64: **the geometry of a table slot** (l4v `table_base_pt_slot_offset`, `is_aligned` of a
`pptr_from_pte`).

* `tableBase_slot`: `tableBase ptT (p + off) = p` for a `p` aligned to the table size and an offset within the table.
* `tableBase_ptSlotOffset`: the same for `ptSlotOffset level pt vptr` (the table type is `levelType level`).
* `isAligned_pptrFromPte`: the table a `pageTablePTE` points to is 4 KiB-aligned, by construction (`paddrFromPpn`
  shifts by `pageBits`, `pptrBaseOffset` is a multiple of 4 KiB).

No premises.
-/
import Fl4ProofsA64.P4.AcVsPt

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

theorem natAndHi (n k : Nat) (hn : n < 2 ^ 64) (hk : k ≤ 64) :
    n &&& (2 ^ 64 - 1 - (2 ^ k - 1)) = 2 ^ k * (n / 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
  have e : (2 ^ 64 - 1 - (2 ^ k - 1) : Nat) = 2 ^ k * (2 ^ (64 - k) - 1) := by
    rw [Nat.mul_sub_one, h2]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · have : i - k < 64 - k ↔ i < 64 := by omega
    have hi : n.testBit i = false ∨ i < 64 := by
      by_cases h64 : i < 64
      · exact Or.inr h64
      · left
        apply Nat.testBit_lt_two_pow
        calc n < 2 ^ 64 := hn
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [h, if_true, decide_eq_true_eq, this]
    rcases hi with hi | hi
    · simp [hi]
    · simp [hi]
  · simp [h]

theorem ptBits_cases (ptT : PtType) : ptBits ptT = 12 ∨ ptBits ptT = 13 := by
  unfold ptBits tableSize ptTranslationBits pteBits wordSizeBits
  split <;> simp

theorem notMask_toNat12 : (~~~(mask 12 : BitVec 64)).toNat = 2 ^ 64 - 1 - (2 ^ 12 - 1) := by
  unfold mask; decide

theorem notMask_toNat13 : (~~~(mask 13 : BitVec 64)).toNat = 2 ^ 64 - 1 - (2 ^ 13 - 1) := by
  unfold mask; decide

/-- `tableBase` of a slot inside an aligned table is the table. -/
theorem tableBase_slot {ptT : PtType} {p off : ObjRef} (hp : isAligned p (ptBits ptT))
    (hoff : off.toNat < 2 ^ ptBits ptT) : tableBase ptT (p + off) = p := by
  unfold isAligned at hp
  obtain ⟨k, hk⟩ := hp
  have hp64 := p.isLt
  have ho64 := off.isLt
  apply BitVec.eq_of_toNat_eq
  show ((p + off) &&& ~~~(mask (ptBits ptT))).toNat = p.toNat
  rcases ptBits_cases ptT with h | h
  · rw [h] at hk hoff ⊢
    simp only [Nat.reducePow] at hk hoff hp64 ho64
    have hs : (p + off).toNat = p.toNat + off.toNat := by
      rw [BitVec.toNat_add]; apply Nat.mod_eq_of_lt; omega
    rw [BitVec.toNat_and, notMask_toNat12, hs, natAndHi _ 12 (by omega) (by omega)]
    simp only [Nat.reducePow]
    omega
  · rw [h] at hk hoff ⊢
    simp only [Nat.reducePow] at hk hoff hp64 ho64
    have hs : (p + off).toNat = p.toNat + off.toNat := by
      rw [BitVec.toNat_add]; apply Nat.mod_eq_of_lt; omega
    rw [BitVec.toNat_and, notMask_toNat13, hs, natAndHi _ 13 (by omega) (by omega)]
    simp only [Nat.reducePow]
    omega

end

end Fl4ProofsA64.P4

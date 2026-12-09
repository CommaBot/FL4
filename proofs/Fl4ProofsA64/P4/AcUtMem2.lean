/-
P4 (DESIGN.md §9), S2b, AArch64: **`clearMemory` / `freeMemory` change only bytes of the range** (continues
`AcUtMem`): for `ptr .. ptr+len-1` with `8 ∣ len`, `8 ≤ len` and no wraparound, every byte the operation changes `x`
has `ptr ≤ x < ptr + len` (as naturals) and `MemOnly` holds.
-/
import Fl4ProofsA64.P4.AcUtMem

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

theorem uptoEnumStep_bound {a c : Word} {L : Nat} (hL8 : 8 ∣ L) (hL : 8 ≤ L) (hno : a.toNat + L ≤ 2 ^ 64)
    (hLlt : L < 2 ^ 64) (hc : c = a + BitVec.ofNat 64 L - 1) {p : Word}
    (hp : p ∈ uptoEnumStep a (a + BitVec.ofNat 64 wordSize) c) :
    a.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ a.toNat + L := by
  unfold uptoEnumStep at hp
  by_cases hlt : c < a
  · rw [if_pos hlt] at hp; simp at hp
  · rw [if_neg hlt] at hp
    simp only [List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have hb2 : a + BitVec.ofNat 64 wordSize - a = 8#64 := by unfold wordSize; bv_omega
    have hca : (c - a).toNat = L - 1 := by subst hc; bv_omega
    rw [hb2] at hx ⊢
    unfold uptoEnum at hx
    simp only [List.mem_map, List.mem_range'_1] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hdiv : ((c - a) / 8#64).toNat = (L - 1) / 8 := by
      rw [BitVec.toNat_udiv, hca]; rfl
    rw [hdiv] at hk
    have hk' : k * 8 + 8 ≤ L := by
      obtain ⟨m, hm⟩ := hL8
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      rw [h0] at hk
      omega
    have hkl : k < 2 ^ 64 := by omega
    have hm : (BitVec.ofNat 64 k * 8#64).toNat = k * 8 := by
      rw [BitVec.toNat_mul]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkl]; omega
    have hp : (a + BitVec.ofNat 64 k * 8#64).toNat = a.toNat + k * 8 := by
      rw [BitVec.toNat_add, hm]; omega
    rw [hp]
    omega

theorem clearMemory_spec {ptr : Word} {L : Nat} (hL8 : 8 ∣ L) (hL : 8 ≤ L) (hno : ptr.toNat + L ≤ 2 ^ 64)
    (hLlt : L < 2 ^ 64)
    {ms ms' : MachineState} {a : Unit} (h : (a, ms') ∈ (clearMemory ptr L ms).1) :
    MemOnly ms ms' ∧ ∀ x, ms'.underlyingMemory x ≠ ms.underlyingMemory x →
      ptr.toNat ≤ x.toNat ∧ x.toNat < ptr.toNat + L := by
  unfold clearMemory at h
  obtain ⟨hk, hw⟩ := mapMx_storeWord _ h
  refine ⟨hk, fun x hx => ?_⟩
  obtain ⟨p, hp, i, hi, rfl⟩ := hw x hx
  obtain ⟨h1, h2⟩ := uptoEnumStep_bound hL8 hL hno hLlt rfl hp
  have hpi : p.toNat + i < 2 ^ 64 := by omega
  have : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    exact Nat.mod_eq_of_lt hpi
  rw [this]
  omega

theorem freeMemory_spec {ptr : Word} {b : Nat} (hb3 : 3 ≤ b) (hb : b < 64) (hno : ptr.toNat + 2 ^ b ≤ 2 ^ 64)
    {ms ms' : MachineState} {a : Unit} (h : (a, ms') ∈ (freeMemory ptr b ms).1) :
    MemOnly ms ms' ∧ ∀ x, ms'.underlyingMemory x ≠ ms.underlyingMemory x →
      ptr.toNat ≤ x.toNat ∧ x.toNat < ptr.toNat + 2 ^ b := by
  have hL8 : 8 ∣ 2 ^ b := by
    have : 2 ^ b = 2 ^ 3 * 2 ^ (b - 3) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]; exact Nat.dvd_mul_right _ _
  have hL : 8 ≤ 2 ^ b := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb3
  have hpow : (2 : BitVec 64) ^ b = BitVec.ofNat 64 (2 ^ b) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_pow]
  unfold freeMemory at h
  obtain ⟨hk, hw⟩ := mapMx_storeWord _ h
  refine ⟨hk, fun x hx => ?_⟩
  obtain ⟨p, hp, i, hi, rfl⟩ := hw x hx
  have hLlt : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hb
  obtain ⟨h1, h2⟩ := uptoEnumStep_bound hL8 hL hno hLlt (by rw [hpow]) hp
  have hpi : p.toNat + i < 2 ^ 64 := by omega
  have : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    exact Nat.mod_eq_of_lt hpi
  rw [this]
  omega

end

end Fl4ProofsA64.P4

/-
P3 (AArch64, delete hooks W1): **the spec's page-table unmap reads only bits below 48 of the address**, so the two
abstract forms of a mapped page table cap (`CapEqA`: `va.bv = va'` or `va.bv = unpack48A va'`) finalise alike:
**`fl4FinaliseCap_pt_unpackA`**. No named premise. New module.
-/
import Fl4ProofsA64.P3.CapRelA
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P3.ExtVsWalkA

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64

noncomputable section

theorem unpack48A_fieldA (v : BitVec 64) (n k : Nat) (h : n + k ≤ 48) :
    ((unpack48A v).toNat >>> n) % 2 ^ k = (v.toNat >>> n) % 2 ^ k := by
  unfold unpack48A
  split
  · rfl
  · have hb : ∀ j, j < 48 → (0xffff000000000000 : Nat).testBit j = false := by
      intro j hj
      have e : (0xffff000000000000 : Nat) % 2 ^ 48 = 0 := by norm_num
      have := Nat.testBit_mod_two_pow (0xffff000000000000 : Nat) 48 j
      rw [e, Nat.zero_testBit] at this
      simpa [hj] using this.symm
    rw [BitVec.toNat_or]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_or]
    by_cases hi : i < k
    · have e : (0xffff000000000000#64 : BitVec 64).toNat = 0xffff000000000000 := rfl
      rw [e, hb (n + i) (by omega), Bool.or_false]
    · simp [hi]

theorem unpack48A_maskA (v : BitVec 64) (n : Nat) (h : n + 9 ≤ 48) :
    ((unpack48A v) >>> n) &&& (511#64) = (v >>> n) &&& (511#64) := by
  apply BitVec.eq_of_toNat_eq
  have e : (511#64 : BitVec 64).toNat = 2 ^ 9 - 1 := rfl
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, e,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  exact unpack48A_fieldA v n 9 h

theorem ptSlotOffset_unpackA (level : VmLevel) (hl : level.val ≤ 3) (p : ObjRef) (v : BitVec 64) :
    ptSlotOffset level p (unpack48A v) = ptSlotOffset level p v := by
  have h : ptIndex level (unpack48A v) = ptIndex level v := by
    have key : ∀ l : VmLevel, l.val ≤ 3 → ptBitsLeft l + 9 ≤ 48 ∧ mask (ptTranslationBits (levelType l)) = (511#64) := by
      decide
    unfold ptIndex
    rw [(key level hl).2]
    exact unpack48A_maskA v _ (key level hl).1
  unfold ptSlotOffset
  rw [h]

theorem ptLookupN_unpackA : ∀ (n : Nat) (level : VmLevel), level.val ≤ 3 → ∀ (pt : ObjRef) (v : BitVec 64) (t : ObjRef),
    ptLookupFromLevelN (Z := Unit) n level pt (unpack48A v) t = ptLookupFromLevelN (Z := Unit) n level pt v t
  | 0, level, _, pt, v, t => by rw [ptLookupFromLevelN, ptLookupFromLevelN]
  | n + 1, level, hl, pt, v, t => by
    rw [ptLookupFromLevelN, ptLookupFromLevelN]
    by_cases h0 : 0 < level
    · have h1 : (level - 1).val ≤ 3 := by
        have key : ∀ l : VmLevel, l.val ≤ 3 → 0 < l → (l - 1).val ≤ 3 := by decide
        exact key level hl h0
      have ih := fun p => ptLookupN_unpackA n (level - 1) h1 p v t
      simp only [ptSlotOffset_unpackA level hl, ih]
    · have e : ∀ {α β : Type} (f g : α → NonDetE (State Unit) LookupFailure β),
          (NonDetE.throwError .invalidRoot >>= f) = (NonDetE.throwError .invalidRoot >>= g) := by
        intro α β f g
        apply ExceptT.ext
        funext s
        rw [ExceptT.run_bind, ExceptT.run_bind]
        rw [nd_bind_oneD (m := (NonDetE.throwError .invalidRoot : NonDetE (State Unit) LookupFailure α).run)
          (a := .error .invalidRoot) (s' := s) rfl,
          nd_bind_oneD (m := (NonDetE.throwError .invalidRoot : NonDetE (State Unit) LookupFailure α).run)
          (a := .error .invalidRoot) (s' := s) rfl]
      unfold NonDetE.unlessE
      rw [if_neg h0]
      exact e _ _

theorem extNextSlot_unpackA (v : BitVec 64) (pte : PTE) (shift : Nat) (h : shift ≤ 48) (h9 : 9 ≤ shift) :
    extNextSlot (unpack48A v) pte shift = extNextSlot v pte shift := by
  unfold extNextSlot
  have e9 : ptTranslationBits .normalPtT = 9 := by decide
  have m9 : mask 9 = (511#64) := by decide
  rw [e9, m9, unpack48A_maskA v _ (by omega)]

theorem extFindTableN_unpackA (s : State Unit) (v : BitVec 64) (pt : ObjRef) :
    ∀ (n : Nat) (p : ExtPos), p.shift ≤ 48 →
      extFindTableN s (unpack48A v) pt n p = extFindTableN s v pt n p
  | 0, _, _ => by rw [extFindTableN, extFindTableN]
  | n + 1, p, hp => by
    rw [extFindTableN, extFindTableN]
    try dsimp only
    split
    · rfl
    · rename_i ht
      split
      · rfl
      · have h9 : 9 ≤ p.shift := by
          have ht' : extIsTable (p.slot.read s) p.shift = true := by simpa using ht
          unfold extIsTable at ht'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
          have : pageBits = 12 := by decide
          omega
        rw [extNextSlot_unpackA v _ _ hp h9]
        exact extFindTableN_unpackA s v pt n _ (by dsimp only; omega)

theorem extFindTableSlot_unpackA (s : State Unit) (k : ExtRootKind) (r : ObjRef) (v : BitVec 64) (pt : ObjRef) :
    extFindTableSlot s k.geom r (unpack48A v) pt = extFindTableSlot s k.geom r v pt := by
  have g : ∃ j, k.geom.topShift + j ≤ 48 ∧ k.geom.topMask + 1 = 2 ^ j := by
    have s2 : ∃ j, s2Geom.topShift + j ≤ 48 ∧ s2Geom.topMask + 1 = 2 ^ j := by
      unfold s2Geom s2GeomOf
      split
      · exact ⟨10, by decide, by decide⟩
      · split
        · exact ⟨5, by decide, by decide⟩
        · exact ⟨9, by decide, by decide⟩
    cases k with
    | high => exact ⟨9, by decide, by decide⟩
    | stage1 => exact s2
    | stage2 => exact s2
  obtain ⟨j, h1, h2⟩ := g
  have top : extTopPos k.geom r (unpack48A v) = extTopPos k.geom r v := by
    unfold extTopPos
    rw [h2, unpack48A_fieldA v _ j h1]
  unfold extFindTableSlot
  rw [top]
  exact extFindTableN_unpackA s v pt _ _ (show k.geom.topShift ≤ 48 by omega)

theorem unmapPageTable_unpackA (asid : Asid) (v : BitVec 64) (pt : ObjRef) :
    unmapPageTable (Z := Unit) asid (unpack48A v) pt = unmapPageTable (Z := Unit) asid v pt := by
  unfold unmapPageTable ptLookupFromLevel
  have h : (maxPtLevel : VmLevel).val ≤ 3 := by decide
  simp only [ptLookupN_unpackA _ _ h]

theorem extUnmapTable_unpackA (k : ExtRootKind) (asid : Asid) (v : BitVec 64) (pt : ObjRef) :
    extUnmapTable (Z := Unit) k asid (unpack48A v) pt = extUnmapTable (Z := Unit) k asid v pt := by
  unfold extUnmapTable
  simp only [extFindTableSlot_unpackA]

/-- **The finalisation of a mapped page table cap does not see `unpack48A`.** -/
theorem fl4FinaliseCap_pt_unpackA (p : ObjRef) (asid : Asid) (v : BitVec 64) (final : Bool) :
    fl4FinaliseCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, unpack48A v)))) final =
      fl4FinaliseCap (Z := Unit) (.archObjectCap (.pageTableCap p .normalPtT (some (asid, v)))) final := by
  cases final <;>
    simp only [fl4FinaliseCap, finaliseCap, archFinaliseCap, unmapPageTable_unpackA, extUnmapTable_unpackA]

end

end Fl4ProofsA64.P3

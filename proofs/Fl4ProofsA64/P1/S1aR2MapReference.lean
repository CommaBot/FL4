/-
P1 (aarch64): exact reference metadata written by PageTable Map.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapStage2
import Fl4ProofsA64.P1.S1aR2UnmapAddress
import Fl4ProofsA64.P1.S1aR2PathReference

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "ws" => core.num.U64.wrapping_sub

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S}
  {Pp : Set U64} {n tag asid slot : U64} {level address : Nat}

/-- The walk returns one of the concrete page-table levels. -/
theorem S1aSlotAt.levels (atSlot : S1aSlotAt st Pp n s tag asid address level slot) :
    level = 12 ∨ level = 21 ∨ level = 30 ∨ level = 39 := by
  obtain ⟨_, _, _, path, _⟩ := atSlot.entry
  exact path.geometry.1

/-- Aligning the walked address to the returned level gives the slot's exact base. -/
theorem S1aSlotAt.alignedAddress (atSlot : S1aSlotAt st Pp n s tag asid address level slot) :
    ∃ p b o, S1aPath st Pp n s tag asid level b p ∧
      o.val < s1aTableWidth tag n level ∧ o.val % 8 = 0 ∧
      slot = core.num.U64.wrapping_add p o ∧
      address / 2 ^ level * 2 ^ level = b + o.val / 8 * 2 ^ level ∧
      s1aUserRange tag n (b + o.val / 8 * 2 ^ level) (2 ^ level) := by
  obtain ⟨p, b, o, path, width, al, whereAt, baseAligned, low, high, valid⟩ := atSlot.entry
  let span : Nat := 2 ^ level
  have nonzero : 0 < span := by dsimp [span]; positivity
  have divide : span ∣ b + o.val / 8 * span :=
    Nat.dvd_add ((Nat.pow_dvd_pow 2 (by omega : level ≤ level + 9)).trans (Nat.dvd_of_mod_eq_zero baseAligned))
      ((dvd_refl _).mul_left _)
  obtain ⟨page, paged⟩ := divide
  have bounds : page * span ≤ address ∧ address < (page + 1) * span := by
    have e : b + o.val / 8 * span = page * span := paged.trans (Nat.mul_comm _ _)
    change b + o.val / 8 * span ≤ address at low
    change address < b + o.val / 8 * span + span at high
    rw [e] at low high
    refine ⟨low, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    exact high
  have pageEq : address / span = page := by
    have lower := (Nat.le_div_iff_mul_le nonzero).2 bounds.1
    have upper := (Nat.div_lt_iff_lt_mul nonzero).2 bounds.2
    omega
  refine ⟨p, b, o, path, width, al, whereAt, ?_, valid⟩
  change address / span * span = b + o.val / 8 * span
  rw [pageEq, paged, Nat.mul_comm]

/-- The shift-and-mask expression used by Map saves the selected address prefix.
The bit-vector argument is the same one as x86 IpcBuf's `and_not_mask_toNat`. -/
theorem s1aMapBase (v scale : U64) {k : Nat}
    (bits : k = 12 ∨ k = 21 ∨ k = 30 ∨ k = 39) (scaled : scale.val = 2 ^ k) :
    (v &&& ~~~(ws scale 1#u64)).val = v.val / 2 ^ k * 2 ^ k := by
  have positive : 0 < scale.val := by rw [scaled]; positivity
  have mask : (ws scale 1#u64).val = 2 ^ k - 1 := by
    rw [wsub1_le (by omega), scaled]
  have shape : (ws scale 1#u64).bv = BitVec.ofNat 64 (2 ^ k - 1) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat]
    have small : k < 64 := by rcases bits with e | e | e | e <;> omega
    have power := Nat.pow_lt_pow_right (by decide : 1 < 2) small
    exact mask.trans (Nat.mod_eq_of_lt (by omega)).symm)
  have e : ~~~(BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.allOnes 64 <<< k := by
    rcases bits with rfl | rfl | rfl | rfl <;> decide
  change (v.bv &&& ~~~(ws scale 1#u64).bv).toNat = _
  rw [shape, e, ← BitVec.shiftLeft_ushiftRight]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change (v.val / 2 ^ k * 2 ^ k) % 2 ^ 64 = _
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) v.bv.isLt)

/-- The ASID selected by an active path fits the capability's saved field. -/
theorem S1aPath.asidFits {p : U64} {base : Nat}
    (route : S1aPath st Pp n s tag asid level base p) : asid.val < 2 ^ 20 := by
  obtain ⟨_, active, _⟩ := route.rootEntry
  obtain ⟨i, o, hi, ho, _, value, _⟩ := active
  rw [value]
  omega

/-- The Stage-2 bounds check uses the same IPA width as the exact walk. -/
theorem ept.ipa_limit.exact (n : U64) :
    ept.ipa_limit n ⦃ max => max.val + 1 = 2 ^ s1aIpaWidth n ⦄ := by
  unfold ept.ipa_limit ept.geom
  by_cases small : n ≤ 42#u64
  · rw [ite_eq_left small, bind_ok]
    have h : n.val ≤ 42 := small
    rw [s1aIpaWidth, ite_eq_left h]
    refine WP.spec_bind (U64.ShiftLeft_spec 1#u64 40#u64 (by decide)) fun k hk => ?_
    have e : k = 1099511627776#u64 := UScalar.eq_of_val_eq (by
      rw [hk.1]
      simp only [show (1#u64 : U64).val = 1 from rfl,
        show (40#u64 : U64).val = 40 from rfl, Nat.one_shiftLeft, U64.size, U64.numBits]
      norm_num)
    subst k
    exact (WP.spec_ok _).2 (by decide)
  · rw [ite_eq_right small]
    by_cases mid : n = 44#u64
    · rw [ite_eq_left mid, bind_ok]
      have h : ¬ n.val ≤ 42 := small
      have e : n.val = 44 := congrArg UScalar.val mid
      rw [s1aIpaWidth, ite_eq_right h, ite_eq_left e]
      refine WP.spec_bind (U64.ShiftLeft_spec 1#u64 44#u64 (by decide)) fun k hk => ?_
      have e : k = 17592186044416#u64 := UScalar.eq_of_val_eq (by
        rw [hk.1]
        simp only [show (1#u64 : U64).val = 1 from rfl,
          show (44#u64 : U64).val = 44 from rfl, Nat.one_shiftLeft, U64.size, U64.numBits]
        norm_num)
      subst k
      exact (WP.spec_ok _).2 (by decide)
    · rw [ite_eq_right mid, bind_ok]
      have h : ¬ n.val ≤ 42 := small
      have e : n.val ≠ 44 := fun q => mid (UScalar.eq_of_val_eq q)
      rw [s1aIpaWidth, ite_eq_right h, ite_eq_right e]
      refine WP.spec_bind (U64.ShiftLeft_spec 1#u64 48#u64 (by decide)) fun k hk => ?_
      have e : k = 281474976710656#u64 := UScalar.eq_of_val_eq (by
        rw [hk.1]
        simp only [show (1#u64 : U64).val = 1 from rfl,
          show (48#u64 : U64).val = 48 from rfl, Nat.one_shiftLeft, U64.size, U64.numBits]
        norm_num)
      subst k
      exact (WP.spec_ok _).2 (by decide)

end Fl4ProofsA64.P1.W7.R.ST

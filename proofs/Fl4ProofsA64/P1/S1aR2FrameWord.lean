/-
P1 (aarch64): exact leaf descriptor tags for the Frame Map decoders.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapWalk
import Fl4ProofsA64.P1.MdbArmVsV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

private theorem leafBitsUnion (x y : Nat) :
    (x ||| y) &&& 3 = (x &&& 3) ||| (y &&& 3) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> cases (3 : Nat).testBit i <;> rfl

private theorem leafBitsAddress (x mask : Nat) (hm : mask &&& 3 = 0) :
    (x &&& mask) &&& 3 = 0 := by
  rw [Nat.and_assoc, hm, Nat.and_zero]

private theorem leafBitsShift (x i : Nat) (hi : 2 ≤ i) :
    ((x <<< i) % 2 ^ 64) &&& 3 = 0 := by
  rw [show 3 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [show 2 ^ 64 = 4 * 2 ^ 62 by decide, Nat.mod_mul_right_mod]
  rw [Nat.shiftLeft_eq, show i = 2 + (i - 2) by omega, pow_add]
  rw [Nat.mul_left_comm x]
  simp

private theorem validOfLeafBits {v sh : U64}
    (h : v.val &&& 3 = if sh.val = 12 then 3 else 1) :
    s1aLeafValid v sh.val := by
  by_cases isPage : sh.val = 12
  · left
    refine ⟨isPage, UScalar.eq_of_val_eq ?_⟩
    simpa only [UScalar.val_and, show (3#u64 : U64).val = 3 by rfl, isPage, ite_true] using h
  · right
    refine ⟨isPage, UScalar.eq_of_val_eq ?_⟩
    simpa only [UScalar.val_and, show (3#u64 : U64).val = 3 by rfl,
      show (1#u64 : U64).val = 1 by rfl, isPage, ite_false] using h

private theorem pageShift {shift tag : U64} (bits : tag.val = 12) :
    shift = tag ↔ shift.val = 12 :=
  ⟨fun h => (congrArg UScalar.val h).trans bits, fun h => UScalar.eq_of_val_eq (h.trans bits.symm)⟩

private theorem pageBits {shift k : U64}
    (h : k.val = if shift.val = 12 then 3 else 1) :
    k.val &&& 3 = if shift.val = 12 then 3 else 1 := by
  by_cases page : shift.val = 12 <;> simp only [h, page, ite_true, ite_false] <;> decide

set_option maxHeartbeats 1800000 in
/-- Stage-1 leaf descriptors set precisely the page or block tag for the requested shift. -/
theorem vspace.make_user_page.leafValid (pa vm : U64) (read : Bool) (attr shift : U64) :
    vspace.make_user_page pa vm read attr shift ⦃ v => s1aLeafValid v shift.val ⦄ := by
  unfold vspace.make_user_page
  rw [eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec,
    eq_of_spec_fd P0.Consts.vspace.D_SH_INNER.spec, eq_of_spec_fd P0.Consts.vspace.D_AF.spec,
    eq_of_spec_fd P0.Consts.vspace.D_NG.spec, eq_of_spec_fd P0.Consts.vspace.D_PXN.spec,
    eq_of_spec_fd P0.Consts.vspace.D_UXN.spec]
  simp only [lift, bind_ok]
  refine WP.spec_bind (P0.vspace.exec_never.p0 _ _) fun xn _ => ?_
  refine WP.spec_bind (Pₘ := fun p : U64 × U64 => p.2.val &&& 3 = 0) ?_ ?_
  · split <;> exact (WP.spec_ok _).2 (by decide)
  rintro ⟨idx, sh⟩ shLow
  try dsimp only
  have page := pageShift (shift := shift) P0.Consts.vspace.PAGE_BITS.val_eq
  refine WP.spec_bind (Pₘ := fun v : U64 => v.val = if shift.val = 12 then 3 else 1) ?_ fun i2 tag => ?_
  · split
    · rename_i eq
      exact (WP.spec_ok _).2 (by rw [if_pos (page.mp eq)]; decide)
    · rename_i ne
      exact (WP.spec_ok _).2 (by rw [if_neg (page.not.mp ne)]; decide)
  refine WP.spec_bind (U64.ShiftLeft_spec idx vspace.D_ATTR_SHIFT (by simp)) fun atShift hAt => ?_
  refine WP.spec_bind (P0.vspace.ap_bits.p0 vm) fun ap _ => ?_
  refine WP.spec_bind (U64.ShiftLeft_spec ap vspace.D_AP_SHIFT (by simp)) fun apShift hAp => ?_
  refine WP.spec_bind (Pₘ := fun v : U64 => v.val &&& 3 = 0) ?_ fun i16 xnLow => ?_
  · split <;> exact (WP.spec_ok _).2 (by decide)
  have atLow : atShift.val &&& 3 = 0 := by
    rw [hAt.1, P0.Consts.vspace.D_ATTR_SHIFT.val_eq, U64.size_def, U64.numBits]
    exact leafBitsShift idx.val 2 (by decide)
  have apLow : apShift.val &&& 3 = 0 := by
    rw [hAp.1, P0.Consts.vspace.D_AP_SHIFT.val_eq, U64.size_def, U64.numBits]
    exact leafBitsShift ap.val 6 (by decide)
  refine (WP.spec_ok _).2 (validOfLeafBits ?_)
  simp only [UScalar.val_or, UScalar.val_and, leafBitsUnion, P0.Consts.vspace.ADDR_MASK.val_eq,
    leafBitsAddress pa.val _ (by decide : (281474976706560 : Nat) &&& 3 = 0),
    pageBits tag, atLow, apLow, shLow, xnLow,
    show (1024#u64 : U64).val &&& 3 = 0 by decide,
    show (2048#u64 : U64).val &&& 3 = 0 by decide,
    show (9007199254740992#u64 : U64).val &&& 3 = 0 by decide,
    Nat.zero_or, Nat.or_zero]

set_option maxHeartbeats 1800000 in
/-- Stage-2 Frame Map emits zero for denied rights and a valid leaf otherwise. -/
theorem ept.make_s2_leaf.leafValid (pa vm : U64) (read : Bool) (attr shift : U64) :
    ept.make_s2_leaf pa vm read attr shift ⦃ v => v = 0#u64 ∨ s1aLeafValid v shift.val ⦄ := by
  unfold ept.make_s2_leaf
  rw [eq_of_spec_fd P0.Consts.ept.S2_AP_RW.spec, eq_of_spec_fd P0.Consts.ept.S2_AP_RO.spec,
    eq_of_spec_fd P0.Consts.ept.S2_MEMATTR_NORMAL_WB.spec, eq_of_spec_fd P0.Consts.ept.S2_MEMATTR_DEVICE.spec,
    eq_of_spec_fd P0.Consts.ept.S2_SH_INNER.spec, eq_of_spec_fd P0.Consts.ept.S2_AF.spec,
    eq_of_spec_fd P0.Consts.ept.S2_XN.spec, eq_of_spec_fd P0.Consts.ept.D_VALID.spec,
    eq_of_spec_fd P0.Consts.ept.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  refine spec_ite (fun _ => ?_) (fun _ => spec_ite (fun _ => ?_) (fun _ => (WP.spec_ok _).2 (Or.inl rfl)))
  all_goals
    refine WP.spec_bind (P0.vspace.exec_never.p0 attr read) fun xn _ => ?_
    refine WP.spec_bind (Pₘ := fun p : U64 × U64 => p.1.val &&& 3 = 0 ∧ p.2.val &&& 3 = 0)
      (by split <;> exact (WP.spec_ok _).2 ⟨by decide, by decide⟩) ?_
    rintro ⟨memAttr, sh⟩ ⟨memLow, shLow⟩
    try dsimp only
    try simp only [lift, bind_ok]
    have page := pageShift (shift := shift) P0.Consts.ept.PAGE_BITS.val_eq
    refine WP.spec_bind (Pₘ := fun v : U64 => v.val = if shift.val = 12 then 3 else 1) ?_ fun i2 tag => ?_
    · split
      · rename_i eq
        exact (WP.spec_ok _).2 (by rw [if_pos (page.mp eq)]; decide)
      · rename_i ne
        exact (WP.spec_ok _).2 (by rw [if_neg (page.not.mp ne)]; decide)
    try simp only [lift, bind_ok]
    refine WP.spec_bind (Pₘ := fun v : U64 => v.val &&& 3 = 0) ?_ fun xnBits xnLow => ?_
    · split <;> exact (WP.spec_ok _).2 (by decide)
    refine (WP.spec_ok _).2 (Or.inr (validOfLeafBits ?_))
    simp only [UScalar.val_or, UScalar.val_and, leafBitsUnion, P0.Consts.ept.ADDR_MASK.val_eq,
      leafBitsAddress pa.val _ (by decide : (281474976706560 : Nat) &&& 3 = 0),
      pageBits tag, memLow, shLow, xnLow,
      show (64#u64 : U64).val &&& 3 = 0 by decide,
      show (192#u64 : U64).val &&& 3 = 0 by decide,
      show (1024#u64 : U64).val &&& 3 = 0 by decide,
      Nat.zero_or, Nat.or_zero]

end Fl4ProofsA64.P1.W7.R.ST

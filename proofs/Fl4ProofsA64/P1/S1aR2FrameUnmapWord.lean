/-
P1 (aarch64): exact leaf recognition and output address for Frame Unmap.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FrameMapWrite

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "ws" => core.num.U64.wrapping_sub

/-- The executable leaf test agrees with the descriptor tag at each level. -/
theorem ept.is_leaf.exact (e shift : U64) :
    ept.is_leaf e shift ⦃ b => b = true ↔ s1aLeafValid e shift.val ⦄ := by
  unfold ept.is_leaf
  rw [eq_of_spec_fd P0.Consts.ept.D_VALID.spec, eq_of_spec_fd P0.Consts.ept.D_TABLE_OR_PAGE.spec]
  have page : shift = ept.PAGE_BITS ↔ shift.val = 12 :=
    ⟨fun h => (congrArg UScalar.val h).trans P0.Consts.ept.PAGE_BITS.val_eq,
     fun h => UScalar.eq_of_val_eq (h.trans P0.Consts.ept.PAGE_BITS.val_eq.symm)⟩
  have combined : (1#u64 ||| 2#u64) = 3#u64 := by decide
  refine spec_ite (fun same => ?_) (fun different => ?_)
  · simp only [lift, bind_ok, combined]
    exact (WP.spec_ok _).2 (by simp [s1aLeafValid, page.mp same])
  · simp only [lift, bind_ok, combined]
    exact (WP.spec_ok _).2 (by simp [s1aLeafValid, page.not.mp different])

theorem vspace.is_page.exact (e shift : U64) :
    vspace.is_page e shift ⦃ b => b = true ↔ s1aLeafValid e shift.val ⦄ := by
  have same : vspace.is_page e shift = ept.is_leaf e shift := by
    unfold vspace.is_page ept.is_leaf vspace.PAGE_BITS ept.PAGE_BITS vspace.D_VALID ept.D_VALID
      vspace.D_TABLE_OR_PAGE ept.D_TABLE_OR_PAGE
    rfl
  rw [same]
  exact ept.is_leaf.exact e shift

private theorem s1aLeafAddress (e shift : U64) {scale : U64} (scaleEq : scale.val = 2 ^ shift.val)
    (limit : shift.val ≤ 30) :
    s1aLeafTarget e shift.val =
      wa ((e &&& vspace.ADDR_MASK) &&& ~~~(ws scale 1#u64)) layout.PPTR_BASE := by
  have small := Nat.pow_lt_pow_right (by decide : (1 : Nat) < 2) (by omega : shift.val < 64)
  have positive : 0 < scale.val := by rw [scaleEq]; positivity
  have valEq : (ws scale 1#u64).val = 2 ^ shift.val - 1 := by
    rw [wsub1_le (by omega), scaleEq]
  have mask : (⟨BitVec.ofNat 64 (2 ^ shift.val - 1)⟩ : U64) = ws scale 1#u64 := by
    apply UScalar.eq_of_val_eq
    change (2 ^ shift.val - 1) % 2 ^ 64 = (ws scale 1#u64).val
    rw [valEq, Nat.mod_eq_of_lt (by omega)]
  unfold s1aLeafTarget
  rw [mask]

/-- The leaf-base guard succeeds when the active descriptor names the cap's frame. -/
theorem ept.leaf_base.exact {size : capability.FrameSize} {e ptr shift : U64}
    (sh : size.bits = ok shift) (target : s1aLeafTarget e shift.val = ptr) :
    ept.leaf_base e shift = ok (ws ptr layout.PPTR_BASE) := by
  have levels := s1aFrameShift sh
  have masks : ept.ADDR_MASK = vspace.ADDR_MASK :=
    UScalar.eq_of_val_eq (by simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
  have spec : ept.leaf_base e shift ⦃ physical => wa physical layout.PPTR_BASE = ptr ⦄ := by
    unfold ept.leaf_base
    simp only [lift, bind_ok, masks]
    refine WP.spec_bind (s1aFrameScale sh) fun scale eq => ?_
    exact (WP.spec_ok _).2 ((s1aLeafAddress e shift eq (by omega)).symm.trans target)
  obtain ⟨out, okOut, addr⟩ := spec_exists_u spec
  rw [okOut]
  congr 1
  apply UScalar.eq_of_val_eq
  have h := congrArg UScalar.val addr
  have size64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [UScalar.size_def, UScalarTy.numBits]
  rw [core.num.U64.wrapping_add_val_eq, size64] at h
  rw [core.num.U64.wrapping_sub_val_eq, size64]
  have pBound := out.bv.isLt
  change out.val < 2 ^ 64 at pBound
  have base : layout.PPTR_BASE.val < 2 ^ 64 := layout.PPTR_BASE.bv.isLt
  change (out.val + layout.PPTR_BASE.val) % 2 ^ 64 = ptr.val at h
  change out.val = (ptr.val + (2 ^ 64 - layout.PPTR_BASE.val)) % 2 ^ 64
  omega

theorem vspace.page_base.exact {size : capability.FrameSize} {e ptr shift : U64}
    (sh : size.bits = ok shift) (target : s1aLeafTarget e shift.val = ptr) :
    vspace.page_base e shift = ok (ws ptr layout.PPTR_BASE) := by
  have masks : ept.ADDR_MASK = vspace.ADDR_MASK :=
    UScalar.eq_of_val_eq (by simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
  have same : vspace.page_base e shift = ept.leaf_base e shift := by
    unfold vspace.page_base ept.leaf_base
    rw [masks]
  rw [same]
  exact ept.leaf_base.exact sh target

end Fl4ProofsA64.P1.W7.R.ST

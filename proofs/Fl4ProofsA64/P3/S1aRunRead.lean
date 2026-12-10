import Fl4ProofsA64.P3.S1aRunCtx
import Fl4ProofsA64.P3.A64WitReadA

/-!
P3 (aarch64, W36 slot 4): **the generic reads of a `RunCtx` state**: `rc_resolve` / `rc_lookupSlot` (the CSpace walk of a cptr below `8192` through any thread's slot-0 CNode cap
`.CNode cn 13 51 0`, at any state: `A64WitReadA.wit_resolve` / `wit_lookupSlot` for every `cn` and `c`, from the cap word instead of the witness state).
Premise: `cn.val + 32 * 8192 ≤ 2 ^ 64` (the CNode's slots do not wrap). No [S]/[J].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The CSpace walk of a root CNode `cn`** (13 radix bits behind a 51-bit zero guard) at any state; `wit_resolve` for any CNode. -/
theorem rc_resolve {s : BS} {cn : U64} (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = cn.val + 32 * cptr.val) :
    cspace.resolve_address_bits bst s (.CNode cn 13#u64 51#u64 0#u64) cptr 64#u64 = ok (.Ok { slot := slot, bits_left := 0#u64 }) := by
  have body : cspace.resolve_address_bits_loop.body bst s cptr (.CNode cn 13#u64 51#u64 0#u64) 64#u64 65#u64 =
      ok (ControlFlow.done (.Ok { slot := slot, bits_left := 0#u64 })) := by
    have l : core.num.U64.wrapping_add 13#u64 51#u64 = 64#u64 := by rfl
    have f : (65#u64 : U64) - 1#u64 = ok 64#u64 := by rfl
    have sh : (core.num.U64.wrapping_sub 64#u64 51#u64) &&& 63#u64 = 13#u64 := by rfl
    have c13 : cptr >>> (13#u64 : U64) = ok 0#u64 := by
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.ShiftRight_spec cptr 13#u64 (by simp))
      rw [hz]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      rw [hv.1]
      simp [Nat.shiftRight_eq_div_pow]
      omega
    have m51 : cspace.mask 51#u64 = ok 2251799813685247#u64 := by
      have a : (51#u64 : U64) &&& 63#u64 = 51#u64 := by rfl
      have b : (1#u64 : U64) <<< (51#u64 : U64) = ok 2251799813685248#u64 := by rfl
      unfold cspace.mask
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_ok, a]
      rw [b, bind_ok]
      rfl
    have g : (0#u64 : U64) &&& 2251799813685247#u64 = 0#u64 := by rfl
    have s64 : (64#u64 : U64) - 64#u64 = ok 0#u64 := by rfl
    have z63 : (0#u64 : U64) &&& 63#u64 = 0#u64 := by rfl
    have c0 : cptr >>> (0#u64 : U64) = ok cptr := by
      obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.ShiftRight_spec cptr 0#u64 (by simp))
      rw [hz]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      rw [hv.1]
      simp
    have m13 : cspace.mask 13#u64 = ok 8191#u64 := by
      have a : (13#u64 : U64) &&& 63#u64 = 13#u64 := by rfl
      have b : (1#u64 : U64) <<< (13#u64 : U64) = ok 8192#u64 := by rfl
      unfold cspace.mask
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_ok, a]
      rw [b, bind_ok]
      rfl
    have off : cptr &&& 8191#u64 = cptr := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      have : (8191#u64 : U64).val = 2 ^ 13 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have idx : obj.Slot.index cn cptr = ok slot := by
      unfold obj.Slot.index
      simp only [lift, bind_ok]
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      have z : layout.cte.SIZE.val = 32 := by simp [layout.cte.SIZE]
      have : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [wa_valm, core.num.U64.wrapping_mul_val_eq, z, this, hs, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    unfold cspace.resolve_address_bits_loop.body
    simp only [lift, bind_ok, l, f, sh, c13, m51, g, s64, z63, c0, m13, off, idx]
    simp
  unfold cspace.resolve_address_bits
  rw [rabLoop_unfold, body, bind_ok]

/-- **`lookup_slot` of a cptr below `8192` through the slot-0 CNode cap of thread `c`** (`wit_lookupSlot` at any state). -/
theorem rc_lookupSlot {s : BS} {c cn : U64} (h0 : capA bst s (slotIdx c 0#u64) = .CNode cn 13#u64 51#u64 0#u64)
    (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) {cptr : U64} (hc : cptr.val < 8192) {slot : U64} (hs : slot.val = cn.val + 32 * cptr.val) :
    cspace.lookup_slot bst s c cptr = ok (.Ok { slot := slot, bits_left := 0#u64 }) := by
  have ct : layout.tcb.SLOT_CTABLE = 0#u64 := by simp [layout.tcb.SLOT_CTABLE]
  have w : cspace.WORD_BITS = 64#u64 := by simp [cspace.WORD_BITS]
  unfold cspace.lookup_slot
  rw [ct, tcb_slot_val c 0#u64, bind_ok, capA_eq, h0, bind_ok, w]
  exact rc_resolve hcn hc hs

end

end Fl4ProofsA64.P3.Wit

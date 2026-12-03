/-
P1 (aarch64): exact native Map walks.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapWalk

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

section walk
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {Pp : Set U64} {n tag asid : U64} {s : S} {address : Nat}

/-- A native walk starts at a user slot in the lower half of the root. -/
theorem vspace.lookup_pt_slot.nativeStop (root va : U64)
    (path : S1aPath st Pp n s 0#u64 asid 39 0 root)
    (lower : va.val < 2 ^ 47) :
    vspace.lookup_pt_slot st s root va ⦃ result =>
      S1aSlotAt st Pp n s 0#u64 asid va.val result.shift.val result.slot ∧
        (12 < result.shift.val → (L.mem s result.slot &&& 3#u64) ≠ 3#u64) ⦄ := by
  unfold vspace.lookup_pt_slot
  rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl]
  refine WP.spec_bind (vspace.entry_addr.exactOffset root va 39#u64 (by decide)) ?_
  rintro slot ⟨off, index, location⟩
  have shift : (39#u64 : U64).val = 39 := rfl
  have small : va.val / 2 ^ 39 < 256 := by norm_num at lower ⊢; omega
  rw [shift, Nat.shiftRight_eq_div_pow, show (511 : Nat) = 2 ^ 9 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : va.val / 2 ^ 39 < 2 ^ 9)] at index
  have start : S1aSlotAt st Pp n s 0#u64 asid va.val 39 slot := by
    refine ⟨root, 0, off, path, ?_, by omega, location, by decide, ?_⟩
    · simp [s1aTableWidth, s1aTopShift]
      omega
    · have base : off.val / 8 = va.val / 2 ^ 39 := by omega
      simp only [Nat.zero_add, base, s1aUserRange, P0.Consts.fl4_abi.consts.USER_TOP.val_eq]
      norm_num at *
      omega
  refine WP.spec_bind (vspace.lookup_pt_slot_loop.exactStop (tag := 0#u64) va 39#u64 slot 3#u64
    (show _ from ⟨by simp only; decide, by simp only; decide, start⟩)) ?_
  rintro ⟨_, _⟩ exactSlot
  exact (WP.spec_ok _).2 exactSlot

/-- A native walk selects an exact slot in the lower half. -/
theorem vspace.lookup_pt_slot.nativePath (root va : U64)
    (path : S1aPath st Pp n s 0#u64 asid 39 0 root)
    (lower : va.val < 2 ^ 47) :
    vspace.lookup_pt_slot st s root va ⦃ result =>
      S1aSlotAt st Pp n s 0#u64 asid va.val result.shift.val result.slot ⦄ :=
  WP.spec_mono (vspace.lookup_pt_slot.nativeStop root va path lower) fun _ found => found.1

/-- A native address whose L0 index is outside the lower half cannot reach
a slot at any frame's mapping level. -/
theorem vspace.lookup_pt_slot.nativeUpper (root va : U64)
    (empty : S1aRootZero st s root (fun o => 2048 ≤ o ∧ o < 4096))
    (upper : 256 ≤ (va.val >>> 39) &&& 511) :
    vspace.lookup_pt_slot st s root va ⦃ result => result.shift.val = 39 ⦄ := by
  unfold vspace.lookup_pt_slot
  rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl]
  refine WP.spec_bind (vspace.entry_addr.exactOffset root va 39#u64 (by decide)) ?_
  rintro slot ⟨off, index, position⟩
  have limit : (va.val >>> 39) &&& 511 ≤ 511 := Nat.and_le_right
  rw [show (39#u64 : U64).val = 39 from rfl] at index
  have zero := empty off ⟨by omega, by omega⟩ (by omega)
  have word : L.mem s slot = 0#u64 := position ▸ zero
  have notTable : vspace.is_table 0#u64 39#u64 = ok false := by
    unfold vspace.is_table vspace.PAGE_BITS
    rw [ite_eq_left (by decide : (39#u64 : U64) > 12#u64),
      eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
    simp only [lift, bind_ok]
    exact congrArg ok (by decide)
  have step : vspace.lookup_pt_slot_loop.body st s va 39#u64 slot 3#u64 =
      ok (.done (39#u64, slot)) := by
    unfold vspace.lookup_pt_slot_loop.body
    rw [ite_eq_left (by decide : (3#u64 : U64) > 0#u64), L.read_eq, bind_ok, word,
      notTable, bind_ok]
    rfl
  rw [vspace.lookup_pt_slot_loop.unfoldOnce, step, bind_ok, bind_ok]
  exact (WP.spec_ok _).2 rfl

end walk

end Fl4ProofsA64.P1.W7.R.ST

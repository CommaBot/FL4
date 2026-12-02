/-
P1 (aarch64): Select the private HighVSpace table at the first walk step.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapWalk

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {Pp : Set U64} {n asid : U64} {s : S}

theorem highLookupIndex {v : U64}
    (lo : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ v.val)
    (hi : v.val < fl4_abi.consts.HIGH_VSPACE_TOP.val) :
    (v.val >>> 39) &&& 511 = 511 := by
  rw [Nat.shiftRight_eq_div_pow, show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [P0.Consts.fl4_abi.consts.HIGH_VSPACE_BASE.val_eq] at lo
  rw [P0.Consts.fl4_abi.consts.HIGH_VSPACE_TOP.val_eq] at hi
  norm_num at lo hi ⊢
  omega

theorem highLookupHeader (p v : U64) (idx : (v.val >>> 39) &&& 511 = 511) :
    vspace.entry_addr p v 39#u64 = ok (wa p 4088#u64) := by
  obtain ⟨slot, step, off, index, place⟩ :=
    spec_exists_u (vspace.entry_addr.exactOffset p v 39#u64 (by decide))
  have address : off = 4088#u64 := UScalar.eq_of_val_eq (by
    rw [index, show (39#u64 : U64).val = 39 from rfl, idx]; rfl)
  rw [step, place, address]

private theorem highHeaderIsTable {word : U64} (h : word &&& 3#u64 = 3#u64) :
    vspace.is_table word 39#u64 = ok true := by
  unfold vspace.is_table vspace.PAGE_BITS
  rw [ite_eq_left (by decide : (39#u64 : U64) > 12#u64),
    eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok, show (1#u64 ||| 2#u64) = 3#u64 by decide, h]
  rfl

theorem vspace.lookup_pt_slot_loop.highHeaderStep (v slot next : U64)
    (tag : L.mem s slot &&& 3#u64 = 3#u64)
    (addr : vspace.entry_addr (wa (L.mem s slot &&& vspace.ADDR_MASK) layout.PPTR_BASE) v 30#u64 = ok next) :
    vspace.lookup_pt_slot_loop st s v 39#u64 slot 3#u64 =
      vspace.lookup_pt_slot_loop st s v 30#u64 next 2#u64 := by
  have one : vspace.lookup_pt_slot_loop.body st s v 39#u64 slot 3#u64 =
      ok (.cont (30#u64, next, 2#u64)) := by
    unfold vspace.lookup_pt_slot_loop.body
    rw [ite_eq_left (by decide : (3#u64 : U64) > 0#u64), L.read_eq, bind_ok, highHeaderIsTable tag, bind_ok]
    simp only [ite_eq_left rfl, lift, bind_ok, vspace.table_of, layout.pptr]
    rw [show (3#u64 : U64) - 1#u64 = ok 2#u64 by rfl, bind_ok]
    have sh : core.num.U64.wrapping_sub 39#u64 9#u64 = 30#u64 := rfl
    rw [sh, addr, bind_ok, ite_true]
  conv_lhs =>
    rw [vspace.lookup_pt_slot_loop.unfoldOnce, one, bind_ok]


end Fl4ProofsA64.P1.W7.R.ST

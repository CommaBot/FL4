/-
P1 (aarch64): exact HighVSpace Map walks.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapHighEntry

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {Pp : Set U64} {n asid : U64} {s : S}

private theorem highSlotRange (v o : Nat)
    (index : o = ((v >>> 30) &&& 511) * 8)
    (lo : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ v)
    (hi : v < fl4_abi.consts.HIGH_VSPACE_TOP.val) :
    o < 4096 ∧ o % 8 = 0 ∧
      let first := (2 ^ 64 - 2 ^ 39) + o / 8 * 2 ^ 30
      first ≤ v ∧ v < first + 2 ^ 30 ∧ s1aUserRange 2#u64 n first (2 ^ 30) := by
  rw [P0.Consts.fl4_abi.consts.HIGH_VSPACE_BASE.val_eq] at lo
  rw [P0.Consts.fl4_abi.consts.HIGH_VSPACE_TOP.val_eq] at hi
  have left : (2 ^ 64 - 2 ^ 39) ≤ v := le_trans (by decide) lo
  have right : v < (2 ^ 64 - 2 ^ 39) + 2 ^ (30 + 9) := lt_trans hi (by decide)
  rw [s1aChildIndex v (2 ^ 64 - 2 ^ 39) 30 (Or.inr (Or.inr rfl)) (by decide) left right] at index
  simp only [s1aUserRange, show (2#u64 : U64) ≠ 0#u64 by decide, ite_false, ite_true,
    P0.Consts.fl4_abi.consts.HIGH_VSPACE_BASE.val_eq, P0.Consts.fl4_abi.consts.HIGH_VSPACE_TOP.val_eq]
  norm_num at lo hi index right ⊢
  omega

private theorem highFirstSlot {t v next off : U64}
    (path : S1aPath st Pp n s 2#u64 asid 30 (2 ^ 64 - 2 ^ 39) t)
    (index : off.val = ((v.val >>> 30) &&& 511) * 8)
    (place : next = wa t off)
    (lo : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ v.val)
    (hi : v.val < fl4_abi.consts.HIGH_VSPACE_TOP.val) :
    S1aSlotAt st Pp n s 2#u64 asid v.val 30 next := by
  obtain ⟨bound, aligned, range⟩ := highSlotRange (n := n) _ _ index lo hi
  exact ⟨t, _, off, path, bound, aligned, place, by decide, range⟩

set_option maxHeartbeats 900000 in
/-- A HighVSpace walk enters its private table through L0[511]. -/
theorem vspace.lookup_pt_slot.highStop (root va : U64)
    (header : L.mem s (wa root 4088#u64) &&& 3#u64 = 3#u64)
    (path : S1aPath st Pp n s 2#u64 asid 30 (2 ^ 64 - 2 ^ 39)
      (wa (L.mem s (wa root 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE))
    (lo : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ va.val)
    (hi : va.val < fl4_abi.consts.HIGH_VSPACE_TOP.val) :
    vspace.lookup_pt_slot st s root va ⦃ result =>
      S1aSlotAt st Pp n s 2#u64 asid va.val result.shift.val result.slot ∧
        (12 < result.shift.val → (L.mem s result.slot &&& 3#u64) ≠ 3#u64) ⦄ := by
  let t := wa (L.mem s (wa root 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE
  obtain ⟨next, nextOk, off, index, position⟩ :=
    spec_exists_u (vspace.entry_addr.exactOffset t va 30#u64 (by decide))
  have first : S1aSlotAt st Pp n s 2#u64 asid va.val 30 next :=
    highFirstSlot path index position lo hi
  have start : ExactSlot (st := st) (Pp := Pp) (n := n) (s := s) (tag := 2#u64)
      (asid := asid) (address := va.val) (30#u64, next, 2#u64) :=
    ⟨by simp only; decide, by simp only; decide, first⟩
  unfold vspace.lookup_pt_slot
  rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl]
  have entry : vspace.entry_addr root va 39#u64 = ok (wa root 4088#u64) :=
    highLookupHeader root va (highLookupIndex lo hi)
  have loopEq : vspace.lookup_pt_slot_loop st s va 39#u64 (wa root 4088#u64) 3#u64 =
      vspace.lookup_pt_slot_loop st s va 30#u64 next 2#u64 :=
    vspace.lookup_pt_slot_loop.highHeaderStep va (wa root 4088#u64) next header nextOk
  simp only [entry, bind_ok, loopEq]
  refine WP.spec_bind (vspace.lookup_pt_slot_loop.exactStop va 30#u64 next 2#u64 start) ?_
  rintro ⟨_, _⟩ exactSlot
  exact (WP.spec_ok _).2 exactSlot

/-- A HighVSpace walk selects an exact slot in the private walk. -/
theorem vspace.lookup_pt_slot.highPath (root va : U64)
    (header : L.mem s (wa root 4088#u64) &&& 3#u64 = 3#u64)
    (path : S1aPath st Pp n s 2#u64 asid 30 (2 ^ 64 - 2 ^ 39)
      (wa (L.mem s (wa root 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE))
    (lo : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ va.val)
    (hi : va.val < fl4_abi.consts.HIGH_VSPACE_TOP.val) :
    vspace.lookup_pt_slot st s root va ⦃ result =>
      S1aSlotAt st Pp n s 2#u64 asid va.val result.shift.val result.slot ⦄ :=
  WP.spec_mono (vspace.lookup_pt_slot.highStop root va header path lo hi) fun _ found => found.1


end Fl4ProofsA64.P1.W7.R.ST

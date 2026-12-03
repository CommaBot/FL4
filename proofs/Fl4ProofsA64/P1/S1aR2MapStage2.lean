/-
P1 (aarch64): exact Stage-2 Map walks.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapWalk

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

section walk
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {Pp : Set U64} {n tag asid : U64} {s : S} {address : Nat}

theorem ept.geom.exact (n : U64) :
    ept.geom n ⦃ g => g.top_shift.val = s1aTopShift 1#u64 n ∧
      g.top_shift.val ≤ s1aIpaWidth n ∧
      g.top_mask.val = 2 ^ (s1aIpaWidth n - g.top_shift.val) - 1 ∧
      g.top_mask.val ≤ 1023 ∧ (g.levels.val = 3 ∧ g.top_shift.val = 30 ∨
        g.levels.val = 4 ∧ g.top_shift.val = 39) ⦄ := by
  unfold ept.geom
  split
  · rename_i small
    have h : n.val ≤ 42 := by scalar_tac
    exact (WP.spec_ok _).2 (by simp [s1aTopShift, s1aIpaWidth, h] <;> decide)
  · rename_i large
    have h : ¬ n.val ≤ 42 := by scalar_tac
    split
    · rename_i bits
      have w : n.val = 44 := by scalar_tac
      exact (WP.spec_ok _).2 (by simp [s1aTopShift, s1aIpaWidth, h, w] <;> decide)
    · rename_i bits
      have w : n.val ≠ 44 := by scalar_tac
      exact (WP.spec_ok _).2 (by simp [s1aTopShift, s1aIpaWidth, h, w] <;> decide)

private theorem s1aRootBlock (value count unit : Nat) (countPos : 0 < count) (unitPos : 0 < unit) :
    let index := (value / unit) % count
    let start := index * unit
    start ≤ value % (count * unit) ∧ value % (count * unit) < start + unit ∧ start + unit ≤ count * unit := by
  let index := value / unit % count
  let start := index * unit
  have iBound : index < count := Nat.mod_lt _ countPos
  have remBound : value % unit < unit := Nat.mod_lt _ unitPos
  have last : start + unit ≤ count * unit := by
    have bound := Nat.mul_le_mul_right unit (show index + 1 ≤ count by omega)
    simpa [Nat.add_mul, start] using bound
  have interval : start + value % unit < count * unit := by omega
  have decompose : value = value / unit / count * (count * unit) + (start + value % unit) := by
    have q := Nat.div_add_mod (value / unit) count
    calc
      value = value / unit * unit + value % unit := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
      _ = (count * (value / unit / count) + index) * unit + value % unit := by rw [q]
      _ = _ := by dsimp only [start]; ring
  have normal : value % (count * unit) = start + value % unit := by
    conv_lhs => lhs; rw [decompose]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt interval
  change start ≤ value % (count * unit) ∧ value % (count * unit) < start + unit ∧ start + unit ≤ count * unit
  rw [normal]
  omega

/-- A Stage-2 walk uses all and only the selected IPA bits from its root onwards. -/
theorem ept.lookup_slot.exactStop (root ipa : U64)
    (path : S1aPath st Pp n s 1#u64 asid (s1aTopShift 1#u64 n) 0 root) :
    ept.lookup_slot st s root ipa n ⦃ result =>
      S1aSlotAt st Pp n s 1#u64 asid (s1aCapAddress 1#u64 n ipa) result.shift.val result.slot ∧
        (12 < result.shift.val → (L.mem s result.slot &&& 3#u64) ≠ 3#u64) ⦄ := by
  unfold ept.lookup_slot
  refine WP.spec_bind (ept.geom.exact n) fun g ⟨top, width, mask, maskBound, levels⟩ => ?_
  have shBound : g.top_shift.val < 64 := by omega
  refine WP.spec_bind (ept.entry_addr.exactOffset root ipa g.top_shift g.top_mask shBound maskBound) ?_
  rintro slot ⟨off, offset, location⟩
  simp only [lift, bind_ok]
  let count := 2 ^ (s1aIpaWidth n - g.top_shift.val)
  let unit := 2 ^ g.top_shift.val
  have countPos : 0 < count := by dsimp [count]; positivity
  have unitPos : 0 < unit := by dsimp [unit]; positivity
  have total : count * unit = 2 ^ s1aIpaWidth n := by
    dsimp only [count, unit]
    rw [← Nat.pow_add, Nat.sub_add_cancel width]
  have offsetEq : off.val = ipa.val / unit % count * 8 := by
    rw [offset, mask, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have slotIndex : off.val / 8 = ipa.val / unit % count := by omega
  have below := Nat.mod_lt (ipa.val / unit) countPos
  have covers := s1aRootBlock ipa.val count unit countPos unitPos
  have base : S1aSlotAt st Pp n s 1#u64 asid (s1aCapAddress 1#u64 n ipa) g.top_shift.val slot := by
    refine ⟨root, 0, off, top ▸ path, ?_, by omega, location, by simp, ?_⟩
    · unfold s1aTableWidth
      rw [ite_eq_left top]
      change off.val < 8 * count
      omega
    · simp only [Nat.zero_add, slotIndex, s1aCapAddress, s1aUserRange, ↓reduceIte]
      change (ipa.val / unit % count) * unit ≤ ipa.val % 2 ^ s1aIpaWidth n ∧
        ipa.val % 2 ^ s1aIpaWidth n < (ipa.val / unit % count) * unit + unit ∧
        (ipa.val / unit % count) * unit + unit ≤ 2 ^ s1aIpaWidth n
      rw [← total]
      exact covers
  let rem := core.num.U64.wrapping_sub g.levels 1#u64
  have remVal : rem.val = g.levels.val - 1 := by
    dsimp only [rem]
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
    omega
  refine WP.spec_bind (ept.lookup_slot_loop.exactStop (tag := 1#u64) (asid := asid)
    (address := s1aCapAddress 1#u64 n ipa) ipa g.top_shift slot rem
    (fun k h => by simpa [s1aCapAddress] using s1aIpaChildIndex n ipa.val k h)
    (show _ from ⟨by simp only; omega, by simp only; omega, base⟩)) ?_
  rintro ⟨_, _⟩ exactSlot
  exact (WP.spec_ok _).2 exactSlot

/-- A Stage-2 walk selects an exact slot at the effective IPA. -/
theorem ept.lookup_slot.exactPath (root ipa : U64)
    (path : S1aPath st Pp n s 1#u64 asid (s1aTopShift 1#u64 n) 0 root) :
    ept.lookup_slot st s root ipa n ⦃ result =>
      S1aSlotAt st Pp n s 1#u64 asid (s1aCapAddress 1#u64 n ipa) result.shift.val result.slot ⦄ :=
  WP.spec_mono (ept.lookup_slot.exactStop root ipa path) fun _ found => found.1

end walk

end Fl4ProofsA64.P1.W7.R.ST

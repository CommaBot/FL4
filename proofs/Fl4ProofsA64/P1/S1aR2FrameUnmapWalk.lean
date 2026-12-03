/-
P1 (aarch64): a leaf on the active path is the executable lookup's stopping word.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2SlotUnique
import Fl4ProofsA64.P1.S1aR2FrameUnmapWord

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S}
  {Pp : Set U64} {n tag asid addr : U64} {address level higher : Nat}

private theorem s1aWindowEnd {shift off base : Nat} (width : off < 4096) :
    base + off / 8 * 2 ^ shift + 2 ^ shift ≤ base + 2 ^ (shift + 9) := by
  have le := Nat.mul_le_mul_right (2 ^ shift) (show off / 8 + 1 ≤ 512 by omega)
  rw [Nat.add_mul, Nat.one_mul] at le
  rw [pow_add, Nat.mul_comm (2 ^ shift) (2 ^ 9)]
  simpa only [← Nat.add_assoc, show (2 : Nat) ^ 9 = 512 from rfl] using Nat.add_le_add_left le base

set_option maxHeartbeats 2300000 in
/-- Above the selected slot, the same address crosses a table descriptor
at every intermediate translation level. -/
theorem S1aSlotAt.ancestor (chosen : S1aSlotAt st Pp n s tag asid address level addr)
    (higherLevel : higher = 12 ∨ higher = 21 ∨ higher = 30 ∨ higher = 39)
    (depth : level < higher) (top : higher ≤ s1aTopShift tag n) :
    ∃ word, S1aSlotAt st Pp n s tag asid address higher word ∧ L.mem s word &&& 3#u64 = 3#u64 := by
  obtain ⟨t, base, o, path, bound, offsetAl, located, baseAl, low, high, range⟩ := chosen.entry
  clear chosen offsetAl located baseAl range
  induction path generalizing o with
  | native =>
    have cap : s1aTopShift 0#u64 n = 39 := rfl
    omega
  | high =>
    have cap : s1aTopShift 2#u64 n = 30 := rfl
    omega
  | stage2 => omega
  | @child k a p parentOff sh parentBase parent deep parentWidth parentAl parentRange table ih =>
    obtain ⟨shapes, hsh⟩ := parent.geometry
    have topOfParent := hsh.elim (fun e => e.1.le) (fun e => e.1.le)
    have childBelow : sh - 9 < s1aTopShift k n := by omega
    have within : o.val < 4096 := by
      simpa only [s1aTableWidth, if_neg childBelow.ne] using bound
    have endOfChild := s1aWindowEnd (shift := sh - 9) (base := parentBase + parentOff.val / 8 * 2 ^ sh) within
    rw [Nat.sub_add_cancel (by omega : 9 ≤ sh)] at endOfChild
    have parentLow : parentBase + parentOff.val / 8 * 2 ^ sh ≤ address := by omega
    have parentHigh : address < parentBase + parentOff.val / 8 * 2 ^ sh + 2 ^ sh := by omega
    by_cases exactLevel : sh = higher
    · subst higher
      exact ⟨wa p parentOff, ⟨p, parentBase, parentOff, parent, parentWidth, parentAl, rfl,
        Nat.mod_eq_zero_of_dvd parent.baseAligned, parentLow, parentHigh, parentRange⟩, table⟩
    · have higherThanParent : sh < higher := by omega
      apply ih (o := parentOff) <;> assumption

/-- Two terminal slots for the same ASID and effective address have the
same level and location. -/
theorem S1aSlotAt.sameStop {level' : Nat} {addr' : U64}
    (p : S1aSlotAt st Pp n s tag asid address level addr)
    (q : S1aSlotAt st Pp n s tag asid address level' addr')
    (pStop : 12 < level → L.mem s addr &&& 3#u64 ≠ 3#u64)
    (qStop : 12 < level' → L.mem s addr' &&& 3#u64 ≠ 3#u64) :
    level = level' ∧ addr = addr' := by
  have pLevels := p.levels
  have qLevels := q.levels
  have pLimit : level ≤ s1aTopShift tag n := by
    obtain ⟨_, _, _, path, _⟩ := p.entry
    exact path.geometry.2.elim (fun e => e.1.le) (fun e => e.1.le)
  have qLimit : level' ≤ s1aTopShift tag n := by
    obtain ⟨_, _, _, path, _⟩ := q.entry
    exact path.geometry.2.elim (fun e => e.1.le) (fun e => e.1.le)
  have size : level = level' := by
    rcases lt_trichotomy level level' with smaller | equal | larger
    · obtain ⟨word, atWord, table⟩ := p.ancestor qLevels smaller qLimit
      exact (qStop (by omega) (atWord.unique q ▸ table)).elim
    · exact equal
    · obtain ⟨word, atWord, table⟩ := q.ancestor pLevels larger pLimit
      exact (pStop (by omega) (atWord.unique p ▸ table)).elim
  exact ⟨size, p.unique (size.symm ▸ q)⟩

/-- An existing leaf at an active slot is the unique terminal descriptor. -/
theorem S1aSlotAt.leafStop {level' : Nat} {addr' : U64}
    (leafSlot : S1aSlotAt st Pp n s tag asid address level addr)
    (lookup : S1aSlotAt st Pp n s tag asid address level' addr')
    (leaf : s1aLeafValid (L.mem s addr) level)
    (stop : 12 < level' → L.mem s addr' &&& 3#u64 ≠ 3#u64) :
    level = level' ∧ addr = addr' :=
  leafSlot.sameStop lookup (fun deep => s1aLeafNotTable (Or.inr leaf) deep) stop

end Fl4ProofsA64.P1.W7.R.ST

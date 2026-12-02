/-
P1 (aarch64): recover an executable slot from its exact walk interval.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapWalk

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {s : S}
  {Pp : Set U64} {n tag asid table : U64} {shift base : Nat}

def s1aWalkWord (x : Nat) : U64 := ⟨BitVec.ofNat 64 x⟩

theorem s1aWalkWord.val {x : Nat} (small : x < 2 ^ 64) : (s1aWalkWord x).val = x := by
  change x % (2 ^ 64) = x
  exact Nat.mod_eq_of_lt small

/-- Every exact table path starts at an address aligned to a full table span. -/
theorem S1aPath.baseAligned (p : S1aPath st Pp n s tag asid shift base table) :
    2 ^ (shift + 9) ∣ base := by
  induction p with
  | native => exact dvd_zero _
  | high => decide
  | stage2 => exact dvd_zero _
  | @child k a t o sh v path deep w al r e ih =>
    rw [Nat.sub_add_cancel (by omega : 9 ≤ sh)]
    have parentAligned : (2 : Nat) ^ sh ∣ v := (Nat.pow_dvd_pow 2 (by omega)).trans ih
    exact Nat.dvd_add parentAligned ((dvd_refl _).mul_left _)

private theorem intervalIndex {address base unit count i : Nat}
    (p : 0 < unit) (aligned : unit * count ∣ base) (idx : i < count)
    (lo : base + i * unit ≤ address) (hi : address < base + i * unit + unit) :
    address / unit % count = i := by
  obtain ⟨k, hk⟩ := aligned
  have eq : base + i * unit = (count * k + i) * unit := by
    rw [hk]
    ring
  have lower : count * k + i ≤ address / unit := (Nat.le_div_iff_mul_le p).2 (by rwa [eq] at lo)
  have upper : address / unit < count * k + i + 1 := (Nat.div_lt_iff_lt_mul p).2 (by
    rw [Nat.add_mul, Nat.one_mul, ← eq]
    exact hi)
  rw [show address / unit = count * k + i by omega, Nat.add_mod,
    Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt idx]

/-- A masked index recovers the word that covers the address. For the first
Stage-2 table the number of slots is the geometry's selected top-level width. -/
theorem ept.entry_addr.ofInterval {table va sh mask o : U64} {base width : Nat}
    (shift : sh.val < 64) (maskBound : mask.val ≤ 1023) (shape : mask.val = 2 ^ width - 1)
    (span : 2 ^ (sh.val + width) ∣ base) (range : o.val < 8 * 2 ^ width) (aligned : o.val % 8 = 0)
    (low : base + o.val / 8 * 2 ^ sh.val ≤ va.val)
    (high : va.val < base + o.val / 8 * 2 ^ sh.val + 2 ^ sh.val) :
    ept.entry_addr table va sh mask = ok (wa table o) := by
  obtain ⟨slot, eq, u, hu, atWord⟩ := spec_exists_u (ept.entry_addr.exactOffset table va sh mask shift maskBound)
  have unit : 0 < (2 : Nat) ^ sh.val := by positivity
  have divides : (2 : Nat) ^ sh.val * 2 ^ width ∣ base := by rwa [← pow_add]
  have idx := intervalIndex unit divides (show o.val / 8 < 2 ^ width by omega) low high
  rw [shape, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, idx] at hu
  have same : u = o := UScalar.eq_of_val_eq (by omega)
  rw [eq, atWord, same]

/-- High bits of a saved Stage-2 PageTable reference do not affect a slot
when all index bits lie within the platform IPA width. -/
theorem ept.entry_addr.ofIpaInterval {table va sh mask o : U64} {base width : Nat}
    (shift : sh.val < 64) (maskBound : mask.val ≤ 1023) (shape : mask.val = 2 ^ width - 1)
    (fits : sh.val + width ≤ s1aIpaWidth n) (span : 2 ^ (sh.val + width) ∣ base)
    (range : o.val < 8 * 2 ^ width) (aligned : o.val % 8 = 0)
    (low : base + o.val / 8 * 2 ^ sh.val ≤ s1aCapAddress 1#u64 n va)
    (high : s1aCapAddress 1#u64 n va < base + o.val / 8 * 2 ^ sh.val + 2 ^ sh.val) :
    ept.entry_addr table va sh mask = ok (wa table o) := by
  let excess := 2 ^ s1aIpaWidth n * (va.val / 2 ^ s1aIpaWidth n)
  have covers := Nat.div_add_mod va.val (2 ^ s1aIpaWidth n)
  change excess + va.val % 2 ^ s1aIpaWidth n = va.val at covers
  rw [s1aCapAddress, ite_eq_left rfl] at low high
  have lifted : (2 : Nat) ^ (sh.val + width) ∣ excess :=
    (Nat.pow_dvd_pow 2 fits).mul_right _
  exact ept.entry_addr.ofInterval shift maskBound shape (Nat.dvd_add span lifted) range aligned
    (by omega : (base + excess) + o.val / 8 * 2 ^ sh.val ≤ va.val)
    (by omega : va.val < (base + excess) + o.val / 8 * 2 ^ sh.val + 2 ^ sh.val)

/-- The Stage-1 walk recovers a word using its fixed nine-bit level index. -/
theorem vspace.entry_addr.ofInterval {table va sh o : U64} {base : Nat}
    (shift : sh.val < 64) (span : 2 ^ (sh.val + 9) ∣ base)
    (range : o.val < 4096) (aligned : o.val % 8 = 0)
    (low : base + o.val / 8 * 2 ^ sh.val ≤ va.val)
    (high : va.val < base + o.val / 8 * 2 ^ sh.val + 2 ^ sh.val) :
    vspace.entry_addr table va sh = ok (wa table o) := by
  change ept.entry_addr table va sh 511#u64 = ok (wa table o)
  exact ept.entry_addr.ofInterval shift (by decide) (show (511#u64 : U64).val = 2 ^ 9 - 1 by decide)
    span range aligned low high

end Fl4ProofsA64.P1.W7.R.ST

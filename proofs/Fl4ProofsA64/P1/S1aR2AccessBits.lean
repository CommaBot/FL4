/-
P1 (aarch64): descriptor tags and address bits are invariant under AF clearing.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AccessWrite

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add
local notation "clearAF" => (fun w : U64 => w &&& ~~~1024#u64)

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {s q : S} {n : U64}

private theorem clearAF_and (w mask : U64) (keeps : (~~~1024#u64) &&& mask = mask) :
    clearAF w &&& mask = w &&& mask := by
  apply eq_of_bv
  let bits : BitVec 64 := (~~~1024#u64).bv
  change (w.bv &&& bits) &&& mask.bv = w.bv &&& mask.bv
  have keepBits : bits &&& mask.bv = mask.bv := congrArg (fun u : U64 => u.bv) keeps
  rw [BitVec.and_assoc, keepBits]

theorem S1aAccessWrite.mask (edit : S1aAccessWrite st OS Pt Hr s q)
    {word : U64} (loc : PtW Pt word) (mask : U64) (keeps : (~~~1024#u64) &&& mask = mask) :
    L.mem q word &&& mask = L.mem s word &&& mask := by
  rcases edit.memory word loc with eq | clear
  · rw [eq]
  · rw [clear, clearAF_and _ _ keeps]

theorem s1aAccessMaskStage1 : (~~~1024#u64) &&& vspace.ADDR_MASK = vspace.ADDR_MASK := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, P0.Consts.vspace.ADDR_MASK.val_eq]
  decide

theorem s1aAccessMaskStage2 : (~~~1024#u64) &&& ept.ADDR_MASK = ept.ADDR_MASK := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, P0.Consts.ept.ADDR_MASK.val_eq]
  decide

theorem S1aAccessWrite.zero (edit : S1aAccessWrite st OS Pt Hr s q)
    {word : U64} (loc : PtW Pt word) (zero : L.mem s word = 0#u64) : L.mem q word = 0#u64 := by
  rcases edit.memory word loc with same | clear
  · exact same.trans zero
  · rw [clear, zero]
    decide

theorem S1aAccessWrite.leaf (edit : S1aAccessWrite st OS Pt Hr s q)
    {word : U64} (loc : PtW Pt word) (level : Nat) :
    (s1aLeafValid (L.mem q word) level ↔ s1aLeafValid (L.mem s word) level) ∧
      s1aLeafTarget (L.mem q word) level = s1aLeafTarget (L.mem s word) level := by
  constructor
  · unfold s1aLeafValid
    rw [edit.mask loc 3#u64 (by decide)]
  · unfold s1aLeafTarget
    rw [edit.mask loc vspace.ADDR_MASK s1aAccessMaskStage1]

private theorem clearAF_zeroBit (v : U64) (zero : v.bv.getLsbD 10 = false) : clearAF v = v := by
  apply eq_of_bv
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (1024#u64).bv.getLsbD i = decide (i = 10) := by
    change (1024 : Nat).testBit i = decide (i = 10)
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, Nat.testBit_two_pow]
    by_cases eq : i = 10 <;> simp [eq, eq_comm]
  simp only [UScalar.bv_and, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_not, mask]
  by_cases eq : i = 10
  · subst i
    have clear : v.bv[10] = false := by simpa using zero
    simp [clear]
  · simp [eq, hi]

private theorem alignedClearBit (v : U64) (al : v.val % 4096 = 0) : v.bv.getLsbD 10 = false := by
  change v.val.testBit 10 = false
  have bit := Nat.testBit_mod_two_pow v.val 12 10
  rw [show (2 : Nat) ^ 12 = 4096 from rfl, al] at bit
  simpa using bit.symm

private theorem alignTaggedBit (v : U64) (al : (v &&& ~~~3#u64).val % 4096 = 0) :
    v.bv.getLsbD 10 = false := by
  have bit := alignedClearBit (v &&& ~~~3#u64) al
  simpa only [UScalar.bv_and, BitVec.getLsbD_and,
    show (~~~3#u64).bv.getLsbD 10 = true by decide, Bool.and_true] using bit

/-- Stage tags and allocator alignment put every active ASID entry outside
the bit affected by the access-flag mask. -/
theorem S1aAccessWrite.pool (edit : S1aAccessWrite st OS Pt Hr s q)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (p : U64) (live : p ∈ PoolSet st Pp s) (o : U64) (bound : o.val < 4096) (al : o.val % 8 = 0) :
    L.mem q (wa p o) = L.mem s (wa p o) := by
  have loc : PtW Pt (wa p o) := ⟨p, h.place.pools live, o, bound, al, rfl⟩
  by_cases empty : L.mem s (wa p o) = 0#u64
  · exact (edit.zero loc empty).trans empty.symm
  have bit : (L.mem s (wa p o)).bv.getLsbD 10 = false := by
    rcases h.core.stage2.tag p live o bound al empty with ⟨native, _⟩ | ⟨_, high⟩ | ⟨_, stage2, _⟩
    · have belongs := ((h.core.stage1.pool p live o bound al empty).1 native).1
      exact alignedClearBit _ (h.footprint _ (h.place.tables belongs)).1
    · exact alignTaggedBit _ (h.footprint _ (h.place.tables (h.place.high.sub high))).1
    · apply alignTaggedBit
      have divides := h.place.stage2.al _ stage2
      rcases h.place.stage2.sz _ stage2 with size | size <;> rw [size] at divides <;> omega
  exact (edit.memory _ loc).elim id (fun eq => eq.trans (clearAF_zeroBit _ bit))

end Fl4ProofsA64.P1.W7.R.ST

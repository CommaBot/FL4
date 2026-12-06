/-
P3 (aarch64, A64 P7, line `rich`, E1 part G2-j): **shared helpers** of the two halves of `RichG2.j`
(`P3/A64WitRichJaA`: state / CDT / caps; `P3/A64WitRichJbA`: scheduler / VSpace / VCPU).

Memory below the root CNode is `w1`'s (the new ranges are all above it), the typed heap's three overrides, and
the `w1` typed heap's `tcb`s. Hypotheses: `BootLay1` and `nc ≤ 128`. Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichG2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp

noncomputable section
open Classical

section jh
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

local notation "SR" => richS kb ib nc r now mt sl uw
local notation "S1" => w1S kb ib nc r now mt sl uw

/-- A word below the root CNode is `w1`'s. -/
theorem richMem_lo (hnc : nc ≤ 128) {b : U64} (hb : b.val < RRn) : bL.mem SR b = bL.mem S1 b := by
  rw [richMem]
  show richFM nc (w1M kb ib nc r now mt sl uw) b = w1M kb ib nc r now mt sl uw b
  rw [richFM_keep (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    w1vFM_out (by omega)]
  exact w1vM_keep (by omega) (by omega) (by omega)

/-- A node word of the kernel-state block (`K < 4288`) is `w1`'s. -/
theorem richMem_node (P : BootLay1 kb ib nc) {c K : U64} (hc : c.val < nc) (hK : K.val < 4288) :
    bL.mem SR (bL.nodeAt SR c K) = bL.mem S1 (bL.nodeAt S1 c K) := by
  have h128 := P.w0.nc128
  have hk := P.kbR
  have hv := nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := c) (by omega) hK
  exact richMem_lo h128 (b := bL.nodeAt (bootS kb ib nc r now mt) c K) (by rw [hv]; omega)

/-- `tv` is a thread of the P1 heap. -/
theorem richH_tv : richH kb ib nc (bwv TVn) = some .tcb := by
  unfold richH; rw [vTV, if_pos rfl]

/-- Every object of the typed heap is `tv`, a new VCPU page, or `w1v`'s (off the three). -/
theorem richTh_casesS {p : U64} {k : ObjKindA} (h : richThA kb ib nc p = some k) :
    (p = bwv TVn ∧ k = .tcb) ∨ ((p = bwv VRn ∨ p = bwv VBn) ∧ k = .other 4096) ∨
      (p ≠ bwv TVn ∧ p ≠ bwv VRn ∧ p ≠ bwv VBn ∧ w1vThA kb ib nc p = some k) := by
  unfold richThA at h
  split_ifs at h with h1 h2
  · cases h; exact Or.inl ⟨h1, rfl⟩
  · cases h; exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, fun e => h2 (Or.inl e), fun e => h2 (Or.inr e), h⟩)

/-- A thread of `w1v`'s typed heap is `w1`'s. -/
theorem w1vTh_tcb {p : U64} (h : w1vThA kb ib nc p = some .tcb) : w1ThA kb ib nc p = some .tcb := by
  unfold w1vThA at h
  split_ifs at h
  · cases h
  · exact h

end jh

end

end Fl4ProofsA64.P3.Wit

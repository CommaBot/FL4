/-
P3 (aarch64, A64-P3 Stage-3 integration; queue item 2): **the boot witnesses of the J12 fields** `nullOrig` (a null spec
slot is not original), `thPos` (every `other` object is nonempty) at `w0` / `w1`.

* `w1_nullOrigA`: at `w1` the original caps are the non-null root CNode slots (`w1OrigA`: `cw0 ≠ 0`), and a root slot
  with `cw0 ≠ 0` holds a non-null cap (`cw0_zero_of_nullA`).
* `thPos_bootA` / `thPos_w1A`: the boot typed heap has no `other` object; `w1` adds the 4 KiB IPC buffer.

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.JBootW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

theorem thPos_bootA {kb ib : U64} {nc : Nat} {p : U64} {z : Nat} (h : bootThA kb ib nc p = some (.other z)) : 0 < z := by
  unfold bootThA at h
  split_ifs at h <;> cases h

theorem thPos_w1A {kb ib : U64} {nc : Nat} {p : U64} {z : Nat} (h : w1ThA kb ib nc p = some (.other z)) : 0 < z := by
  rcases w1ThA_cases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e
  · cases e
  · cases e
  · cases e; decide
  · exact thPos_bootA e

set_option maxHeartbeats 2000000 in
theorem fixC_nullA {i : Nat} (h : absCapA (fixC i).1 = .nullCap) : (fixC i).2.1 = 0 := by
  unfold fixC at h ⊢
  split_ifs at h ⊢ <;> first | rfl | exact absurd h (by simp [absCapA, frC])

set_option maxHeartbeats 2000000 in
theorem tailC_nullA {k : Nat} (h : absCapA (tailC k).1 = .nullCap) : (tailC k).2.1 = 0 := by
  unfold tailC at h ⊢
  split_ifs at h ⊢ <;> first | rfl | exact absurd h (by simp [absCapA, frC])

theorem cw0_zero_of_nullA {nc j : Nat} (h : absCapA (capOf nc j) = .nullCap) : cw0 nc j = 0 := by
  unfold capOf slotC at h
  unfold cw0 slotC
  by_cases h1 : j < 16
  · rw [if_pos h1] at h ⊢; exact fixC_nullA h
  · rw [if_neg h1] at h ⊢
    by_cases h2 : j < 16 + nc
    · rw [if_pos h2] at h ⊢; exact absurd h (by simp [absCapA, frC])
    · rw [if_neg h2] at h ⊢; exact tailC_nullA h

theorem w1_nullOrigA {kb ib : U64} {nc : Nat} {σ : Fl4SpecA64.State Unit} (C : W1CsA kb ib nc σ) :
    ∀ sl, specCapAtA σ sl = some .nullCap → σ.isOriginalCap sl = false := by
  rintro ⟨q, idx⟩ h
  rw [C.orig]
  unfold w1OrigA
  by_cases hx : q = specPtr (bwv RRb) ∧ idx.length = 13
  · rw [if_pos hx]
    obtain ⟨hq, hl⟩ := hx
    subst hq
    unfold specCapAtA at h
    rw [C.cn] at h
    simp only [rootCsA_wf nc, if_true] at h
    unfold rootCsA at h
    rw [if_pos hl] at h
    have := cw0_zero_of_nullA (Option.some.inj h)
    simp [this]
  · rw [if_neg hx]

end

end Fl4ProofsA64.P3

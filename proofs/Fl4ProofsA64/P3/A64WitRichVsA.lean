/-
P3 (aarch64, A64 P7, line `rich`, E5): **the VS arms `ptUnmapT2A` and `frameMapS2A` at `w1r`** (the arms `ptMapHiA` /
`ptMapS2A` are E5b's, `P3/A64WitRichVsMapA`).

* `hnoRich`: `hno` of `JStage3A.ptUnmapT2A`: no slot of `richOS` other than slot `55 + nc` holds a cap to the mapped Stage-2
  table `T2n`.

Hypotheses: `BootLayA`, `BootKsA`, `BootLay1`. Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichVsRdA
import Fl4ProofsA64.P3.A64WitVsArmsA
import Fl4ProofsA64.P3.A64WitRichStage3A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

section arms
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P

local notation "SR" => richS kb ib nc r now mt sl uw

/-- **`hno` at `w1r`**: no other slot of `richOS` holds a cap to the mapped Stage-2 table. -/
theorem hnoRich : ∀ y ∈ richOS kb ib nc, y ≠ rsV (53 + nc + 2) → ∀ (mp : Bool) (a0 v0' : U64),
    capA bst SR y ≠ .PageTable (bwv T2n) mp a0 v0' := by
  intro y hy hne mp a0 v0' h
  have h128 := P.w0.nc128
  rcases capR_split P hy with ⟨hy', e⟩ | ⟨k, hk, -, e⟩ | ⟨-, e⟩ | ⟨i, hi, -, e⟩ | ⟨-, e⟩
  · rw [e] at h
    rcases capV_split (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hy' with e | ⟨k, hk, hx, e, -⟩
    · rw [e] at h
      rcases w1OS_val P hy' with ⟨t, c, i, hT, hc, et, hi, ex, -⟩ | ⟨i, hi, ex, -⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, ex, -⟩
      · have : y ∈ bootOS kb ib nc := Or.inl ⟨t, hT, i, hi, ex⟩
        rw [cap_idle P this] at h
        cases h
      · rw [ex, cap_rt P hi] at h
        split_ifs at h <;> cases h
      · rw [cap_root P hi ex] at h
        exact capOf_ne_t2 hL hK P i mp a0 v0' h
      · have : y ∈ bootOS kb ib nc := Or.inr ⟨j, hj, ex⟩
        rw [cap_idle P this] at h
        cases h
    · rw [e] at h
      have k2 : k ≠ 2 := fun k2 => hne (UScalar.eq_of_val_eq (by rw [rsV_val (by omega), hx, k2]; omega))
      interval_cases k
      · cases h
      · cases h
      · exact k2 rfl
      · have := (capability.Cap.PageTable.inj h).1
        have := congrArg UScalar.val this
        rw [vUP, vT2] at this
        omega
      · cases h
  · rw [e] at h
    interval_cases k <;> first | cases h | (simp [vcC] at h)
  · rw [e] at h
    first | cases h | (simp [devC] at h)
  · rw [e] at h
    cases h
  · rw [e] at h
    first | cases h | (simp [tvC] at h)

end arms

end

end Fl4ProofsA64.P3.Wit

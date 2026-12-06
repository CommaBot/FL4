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
import Fl4ProofsA64.P3.A64WitRichPostA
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

namespace Fl4ProofsA64.P3.Wit.RP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit

noncomputable section
open Classical

section s2
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S1" => richS KB IB 1 r now mt sl uw
local notation "S2" => richWS c0 1 r now mt sl uw

/-- **`hnvm` at the post-`schedule` rich state**: the current thread is the root TCB, `TS_RUNNING`, not `RUNNING_VM`. -/
theorem hnvmS2 : bL.mem S2 (stA (bL.curW S2)) ≠ sched.TS_RUNNING_VM := by
  rw [curW2, stA2 rtMem1, rt_stA1]
  intro h
  have := congrArg UScalar.val h
  simp [sched.TS_RUNNING_VM] at this

/-- **`hno` at the post-`schedule` rich state** (the caps of `OS` are kept by the nine witness words). -/
theorem hnoS2 {ar : machine.Arch Unit} {n : U64}
    (J : JStage3EntryA bst (A := Unit) (fun _ _ => True) (richZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1)
      w1U (richH KB IB 1).scs w1Pp richTbS richLvS
      (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => [])
      (w1SchedScCoreA IB) 1 (J5A bst) (J7A bst (J7R2A bst (w1Ar ar) n)) (richS KB IB 1 r now mt sl uw) ()
      (richSUA KB IB 1 now mt sl uw) (richMA IB 1)) :
    ∀ y ∈ richOS KB IB 1, y ≠ rsV (53 + 1 + 2) → ∀ (mp : Bool) (a0 v0' : U64),
      capA bst S2 y ≠ .PageTable (bwv T2n) mp a0 v0' := by
  intro y hy hne mp a0 v0'
  rw [(osk2 (c0 := c0) J).capA hy]
  exact hnoRich layA layK lay1 y hy hne mp a0 v0'

end s2

end

end Fl4ProofsA64.P3.Wit.RP

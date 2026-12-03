/-
P3 (aarch64, A64-P3 Untyped; lead 10:53:55Z item 3): **D1b's `vsOk` holds at both boot witnesses.**

`UtVsOkA` places the words of the installed pools and the tables reachable from them. At `w1` the record's table set
is the root task's four tables (`w1Tb`, no kernel table) and the installed pool is `PLb`, so the reachable set lies in
A64 P1's `w1Pt`, where `w1_vrOK` places every word. At `w0` the pool and table sets are empty (`boot_vrOK`).

* `ut_vrOK_monoA`: `VrOK` over a smaller table set, with no excluded user word.
* **`w0_vsOkA`**, **`w1_vsOkA`**.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtD1bA
import Fl4ProofsA64.P3.Stage3J7A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P2.BootEpB

theorem ut_vrOK_monoA {Ω Sg Scs : Set U64} {Z : U64 → Nat} {OS Vc Ub : Set U64} {kb : U64} {Pt Pt' : Set U64}
    (h : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (sub : Pt' ⊆ Pt) : VrOK Ω Sg Scs Z OS Vc ∅ kb Pt' := by
  have m : ∀ b, VsR kb Pt' b → VsR kb Pt b := fun b hb =>
    hb.imp (fun ⟨p, hp, r⟩ => ⟨p, sub hp, r⟩) id
  exact
    { al := fun b hb => h.al b (m b hb)
      om := fun b hb => h.om b (m b hb)
      sg := fun b hb => h.sg b (m b hb)
      sc := fun b hb => h.sc b (m b hb)
      os := fun b hb => h.os b (m b hb)
      vc := fun b hb => h.vc b (m b hb)
      ub := fun _ _ => Set.notMem_empty _
      ks := fun b hb => h.ks b (m b hb) }

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- **`vsOk` at `w0`.** -/
theorem w0_vsOkA (P : BootLay kb ib nc) (Lv : U64 → Nat) :
    UtVsOkA bst (bootH kb ib nc) (bootOS kb ib nc) (bootZA kb ib nc).V ∅ ∅ Lv (bootS kb ib nc r now mt) := by
  have e : utVsPtA bst ∅ ∅ Lv (bootS kb ib nc r now mt) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p h => ?_
    rcases h with h | h
    · exact h.1
    · exact VsRt_sub h
  unfold UtVsOkA
  rw [e]
  exact boot_vrOK P

/-- **`vsOk` at `w1`.** -/
theorem w1_vsOkA (P : BootLay1 kb ib nc) :
    UtVsOkA bst (w1H kb ib nc) (w1OS kb ib nc) (w1ZA kb ib nc).V
      (Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv (w1S kb ib nc r now mt sl uw) := by
  have sub : utVsPtA bst (Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw) w1Tb w1Lv
      (w1S kb ib nc r now mt sl uw) ⊆ w1Pt := by
    rintro p (h | h)
    · rw [w1_pp P h.1]
      exact Or.inr (Or.inl (bwv_val (by norm_num)))
    · rcases VsRt_sub h with g | g | g | g
      · exact Or.inl g
      · exact Or.inr (Or.inr (Or.inl g))
      · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr g)))
  exact ut_vrOK_monoA (w1_vrOK P) sub

end Fl4ProofsA64.P3

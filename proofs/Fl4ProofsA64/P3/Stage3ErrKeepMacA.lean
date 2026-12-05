/-
P3 (aarch64, A64-P3 Lift 1b, batch a): tactic macros of the generated arch `errKA` modules (`gen_errk3.py`). New module.
-/
import Fl4ProofsA64.P3.Stage3ErrKeep2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0

noncomputable section

/-- `errk_steps2` with `dsimp only` (let-pairs of constants) and `lift`. -/
macro "errk_steps3" : tactic =>
  `(tactic| ((try step*); all_goals (repeat' (first | step | (simp only [uncurry_apply_pair]) | split | (simp (maxSteps := 4000000) only [bind_tc_ok, bind_ok, lift]) | p0_ite_head | p0_cases_prod))))

/-- `errk_close` with the error constructors unfolded and arithmetic side goals. -/
macro "errk_close3" : tactic => `(tactic| first
  | errk_close
  | scalar_tac
  | (simp only [uncurry_apply_pair, lift, bind_ok, WP.spec_ok, error.range, error.invalid_arg, error.invalid_cap, error.truncated,
       error.illegal, ErrKeepA, ErrKeep2A]
     intros
     first | rfl | trivial | (simp_all; done)))


/-- A decode `Err` other than `Preempted` keeps the store and an arch state related by `AR` to the hardware root `hw`
(for the decoders that stall a VCPU's threads before an `Err`, whose arch state `vcpu_flush` may change). -/
def VKeepA {S A Hw : Type} (AR : A → Hw → Prop) (hw : Hw) (s : S)
    (x : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∀ e, x.1 = .Err e → e ≠ .Preempted → x.2.1 = s ∧ AR x.2.2 hw

theorem VKeepA.of_keep {S A Hw : Type} {AR : A → Hw → Prop} {hw : Hw} {s : S} {a : A}
    {x : core.result.Result Unit error.Exc × S × A} (h0 : AR a hw) (h : ErrKeepA s a x) : VKeepA AR hw s x :=
  fun e he hne => by
    have := h e he hne
    rw [this]
    exact ⟨rfl, h0⟩

set_option hygiene false in
/-- Close a leaf of a decoder with a `VKeepA` post (the stall's post and `hAR0` are in the context). -/
macro "vk_close" : tactic => `(tactic| (
  (try simp only [WP.spec_ok, VKeepA])
  first
  | done
  | exact ⟨trivial, hAR0⟩
  | exact ⟨rfl, hAR0⟩
  | (constructor <;> assumption)
  | (intro e he hne; first | exact ⟨rfl, hAR0⟩ | (cases he) | (simp_all; done))
  | (intros; simp_all; done)))

end

end Fl4ProofsA64.P3

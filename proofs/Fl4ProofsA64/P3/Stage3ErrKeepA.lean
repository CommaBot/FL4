/-
P3 (aarch64, A64-P3 Lift 1b): **an `Err` other than `Preempted` of a non-arch decoder keeps the state** (pilot).

* `ErrKeepA s a x` / `ErrKeep2A s x`: an `Err` result other than `Preempted` comes with the entry state.
* `domain.decode.errKA`, `cnode.decode.errKA` (pilot).

[S] `hst`: the remote stall of every thread is a no-op at the entry state (as the Lift 3 arms). New module.
-/
import Fl4ProofsA64.P3.Stage3ErrPreA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0

noncomputable section

/-- An `Err` other than `Preempted` comes with the entry state and arch state. -/
def ErrKeepA {S A : Type} (s : S) (a : A) (x : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∀ e, x.1 = .Err e → e ≠ .Preempted → x.2 = (s, a)

/-- The same for a decoder that returns no arch state. -/
def ErrKeep2A {S : Type} (s : S) (x : core.result.Result Unit error.Exc × S) : Prop :=
  ∀ e, x.1 = .Err e → e ≠ .Preempted → x.2 = s

/-- Close a leaf of a decoder with an `ErrKeepA` post. -/
macro "errk_close" : tactic => `(tactic| (
  (try simp only [WP.spec_ok, ErrKeepA, ErrKeep2A])
  first
  | done
  | (intros; trivial)
  | (intros; rfl)
  | (intros; simp_all [PreOnlyA, ErrKeepA, ErrKeep2A]; done)
  | (intros; (try subst_vars); pre_cases_res; all_goals (simp_all [PreOnlyA, ErrKeepA, ErrKeep2A]; done))))

/-- Step through a decoder (`step*`, then `pre_steps`). -/
macro "errk_steps" : tactic =>
  `(tactic| ((try step*); all_goals (repeat' (first | step | (simp only [bind_tc_ok, bind_ok]) | split | p0_cases_prod))))

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : Fl4ProofsA64.P1.LawfulStore st]

set_option maxHeartbeats 4000000 in
theorem domain.decode.errKA (s : S) (a : A) (lbl len buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hst : ∀ t, smp.remote_tcb_stall st ar s a t ⦃ x => x = (s, a) ⦄) :
    domain.decode st ar s a lbl len buf extra ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  unfold domain.decode
  step*
  all_goals (try errk_close)

theorem cnode.decode_copy.errKA (s : S) (lbl len buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (dest : obj.Slot) : cnode.decode_copy st s lbl len buf extra dest ⦃ ErrKeep2A s ⦄ := by
  have hS : StoreTotal st := L.total
  unfold cnode.decode_copy
  pre_steps
  all_goals (try errk_close)

theorem cnode.decode_cancel_badged_sends.errKA (s : S) (dest : obj.Slot) :
    cnode.decode_cancel_badged_sends st s dest ⦃ ErrKeep2A s ⦄ := by
  have hS : StoreTotal st := L.total
  unfold cnode.decode_cancel_badged_sends
  pre_steps
  all_goals (try errk_close)

theorem cnode.decode_rotate.errKA (s : S) (len buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (dest : obj.Slot) : cnode.decode_rotate st s len buf extra dest ⦃ ErrKeep2A s ⦄ := by
  have hS : StoreTotal st := L.total
  unfold cnode.decode_rotate
  pre_steps
  all_goals (try errk_close)

set_option maxHeartbeats 4000000 in
theorem cnode.decode.errKA (hA : ArchTotal ar) (s : S) (a : A) (lbl len : U64) (cap : capability.Cap) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    cnode.decode st ar s a lbl len cap buf extra ⦃ ErrKeepA s a ⦄ := by
  have hS : StoreTotal st := L.total
  have hdel := fun s a slot => cdt.delete.preA (st := st) hA s a slot true
  have hrev := fun s a slot => cdt.revoke.preA (st := st) hA s a slot
  have hcp := fun lbl len buf extra dest => cnode.decode_copy.errKA (st := st) s lbl len buf extra dest
  have hcb := fun dest => cnode.decode_cancel_badged_sends.errKA (st := st) s dest
  have hro := fun len buf extra dest => cnode.decode_rotate.errKA (st := st) s len buf extra dest
  unfold cnode.decode
  pre_steps
  all_goals (try errk_close)

end

end

end Fl4ProofsA64.P3

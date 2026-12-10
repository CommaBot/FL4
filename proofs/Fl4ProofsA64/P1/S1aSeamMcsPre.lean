import Fl4ProofsA64.P1.S1aEntrySysSendA
import Fl4ProofsA64.P1.S1aSnDecMin
import Fl4ProofsA64.P1.S1aCurRunEnt
import Fl4ProofsA64.P1.S1aActRunExh

/-!
P1 (aarch64, Wave 36 slot 3): **the preemption point at an entry state: the current thread is schedulable, so nothing happens.**

At a chain state where the current thread is not idle and `CurRun` holds, the current thread is schedulable
(`sched.is_schedulable.cur_entry`): it is runnable and not in the release queue (`CurRun`), has an SC that is active
(the bound invariant and the SC invariant). Hence:

* `McsPre.ofEntry`: with `BudgetSuff`, the per-run premise `McsPre` of `mcs_preemption_point` holds;
* `syscall.mcs_preemption_point.entry_id`: the preemption point returns the same state and arch state;
* `SnRun.errAt`: the `Err` clause of `SnRun`, for an invocation whose `Err` returns leave the state and arch state unchanged.
  So an arm's `snRun` only has to show `r = Ok` or (`Err` ⇒ unchanged).

Premises: [P] `P0.ArchTotal` (`errAt` only); the chain at `s`, `CurRun`, `idle ≠ cur`, `BudgetSuff`; `errAt` also [J]
`RunVcpuInv` and the entry's `SysPlace`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **The current thread is schedulable at an entry state** (module docstring). -/
theorem sched.is_schedulable.cur_entry {s : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) :
    sched.is_schedulable st s (L.curW s) = ok true := by
  have hm : L.curW s ∈ H.tcbs := BlkOK.curMem D.ch.blk
  obtain ⟨-, hB, hX, hS, -⟩ := D.ch.blk
  obtain ⟨act, run, -, -, -, nr, hcsc⟩ := hC ni
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := hB.resume act
  have hac := (cur_ac hB hm act hcsc).1 hsc
  have hscs := (hX.2.2.bound _ hm hsc).1
  exact eq_of_spec_fd (sched.is_schedulable.true_of s (L.curW s) run hsc nr ((hS.act _ hscs).1 hac))

/-- **`McsPre` at an entry state with budget.** -/
theorem McsPre.ofEntry {s : S} {a : A}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hsuff : BudgetSuff st ar s a) : McsPre st ar H Ac s a := by
  unfold McsPre
  rw [cur_thread_ok]
  refine (WP.spec_ok _).2 ?_
  rw [sched.is_schedulable.cur_entry D hC ni]
  exact (WP.spec_ok _).2 ⟨fun _ => hsuff, fun h => absurd h (by simp)⟩

/-- **At an entry state with budget the preemption point changes nothing.** -/
theorem syscall.mcs_preemption_point.entry_id {s : S} {a : A}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hsuff : BudgetSuff st ar s a) :
    syscall.mcs_preemption_point st ar s a ⦃ s' a' => s' = s ∧ a' = a ⦄ := by
  unfold syscall.mcs_preemption_point
  rw [cur_thread_ok, bind_ok, sched.is_schedulable.cur_entry D hC ni, bind_ok]
  simp only [↓reduceIte]
  refine WP.spec_bind (sched.check_budget.suff hsuff) ?_
  rintro ⟨x, s1, a1⟩ ⟨e1, e2⟩
  change s1 = s at e1
  change a1 = a at e2
  simp only [Aeneas.Std.uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨e1, e2⟩

/-- **The `Err` clause of `SnRun` when an `Err` return leaves the state unchanged** (module docstring). -/
theorem SnRun.errAt (hA : P0.ArchTotal ar) {s s1 : S} {a a1 : A} {r : core.result.Result Unit error.Exc}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (hRV : RunVcpuInv st H.tcbs s) (hsuff : BudgetSuff st ar s a)
    (same : ∀ e, r = core.result.Result.Err e → s1 = s ∧ a1 = a) :
    ∀ e, r = core.result.Result.Err e → McsPre st ar H Ac s1 a1 ∧
      syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq _ =>
        (irq != syscall.NO_IRQ) = true →
          SysPlace st H Cs H.frame H.replies H.ntfns OS s1' extra slot ∧ RunVcpuInv st H.tcbs s1' ⦄ ⦄ := by
  intro e he
  obtain ⟨es, ea⟩ := same e he
  subst es ea
  refine ⟨McsPre.ofEntry D hC ni hsuff, ?_⟩
  refine WP.spec_mono (syscall.mcs_preemption_point.entry_id D hC ni hsuff) ?_
  rintro ⟨s', a'⟩ ⟨es, -⟩
  simp only [WP.uncurry'_pair] at es ⊢
  subst es
  refine WP.spec_mono (P0.ArchTotal.take_pending_irq_spec hA a') ?_
  rintro ⟨irq, a2⟩ -
  simp only [WP.uncurry'_pair]
  exact fun _ => ⟨Pz, hRV⟩

end Fl4ProofsA64.P1.W7.R.ST

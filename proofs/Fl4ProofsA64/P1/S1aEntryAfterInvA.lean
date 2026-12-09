/-
P1 (aarch64, A64-P1 entry composition, Wave 14 slot 1): **`after_invocation.chainD`**, the core precondition of every call-class `syscall` `.chain` / `.ent`.

`syscall.after_invocation st ar s a r` answers `(true, s, a)` on `Ok`, and on `Err` runs `mcs_preemption_point`, `take_pending_irq`, `check_interrupt`.
Each stage maps a chain state with the deletion inputs (`S1aChainD`) to one:
* **`syscall.mcs_preemption_point.chainD`**: three arms. A schedulable current thread runs `check_budget`; its per-run premise is the nested `BudgetSuff`
  (the budget suffices, so the run is not the timeout-fault path and `check_budget.suff` keeps the state). An active SC runs `charge_budget` without a
  timeout fault (`sched.charge_budget.sw`, S1aEntrySysYieldA). Otherwise the node's `CONSUMED` word is zeroed: a `DMD 0` step (`nodeW_step`, `SW.dmd0`).
* **`syscall.check_interrupt.chainD`**: `irq != NO_IRQ` runs `interrupt.handle_interrupt.chainD` (S1aEntryStagesB); else the state is kept.
* **`syscall.after_invocation.chainD`**: `Ok` keeps the chain state; `Err` composes the three.
Named premises: [P] `P0.ArchTotal`; every per-run fact is a nested `⦃ ⦄` fact (or an implication on a value this very run computed) about the states this run
reaches (`McsPre`), as `S1aEntrySysYieldA`. No new [S] / [J] / [W]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntrySysYieldA
import Fl4ProofsA64.P1.S1aEntryStagesB

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The per-run premise of `mcs_preemption_point`** (module docstring): a schedulable current thread has budget (`BudgetSuff`); an active SC
that is not the schedulable one satisfies `charge_budget.sw`'s state facts. -/
def McsPre (H : Heap) (Ac : Set U64) (s : S) (a : A) : Prop :=
  sched.cur_thread st s ⦃ ct => sched.is_schedulable st s ct ⦃ b =>
    (b = true → BudgetSuff st ar s a) ∧
    (b = false → sched.cur_sc st s ⦃ sc => sporadic.sc_active st s sc ⦃ b1 =>
      b1 = true → (Runnable (L.mem s (stA (L.curW s))) →
          L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))) ∧
        L.actionW s ≠ L.curW s ∧ L.cscW s ∈ Ac ∧
        (Runnable (L.mem s (stA (L.curW s))) → CanBlock st H.tcbs Ac s (L.curW s)) ∧
        RunVcpuInv st H.tcbs s ⦄ ⦄) ⦄ ⦄

set_option maxHeartbeats 16000000 in
/-- **`mcs_preemption_point` maps a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.mcs_preemption_point.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hpre : McsPre st ar H Ac s a) :
    syscall.mcs_preemption_point st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have h := D.ch.blk
  have h0 := D.ch.sys.ly.h0
  unfold syscall.mcs_preemption_point
  refine WP.spec_bind hpre ?_
  intro ct hct
  refine WP.spec_bind hct ?_
  intro b ⟨h1, h2⟩
  split
  · rename_i hb
    refine WP.spec_bind (sched.check_budget.suff (h1 hb)) ?_
    rintro ⟨x, s1, a1⟩ ⟨e1, e2⟩
    change s1 = s at e1
    subst e1
    exact (WP.spec_ok _).2 ⟨Ub, fun _ hx => hx, D⟩
  · rename_i hb
    refine WP.spec_bind (h2 (by simpa using hb)) ?_
    intro sc hsc
    refine WP.spec_bind hsc ?_
    intro b1 hq
    split
    · rename_i hb1
      obtain ⟨hcsc, hna, hcA, hcb, hRV⟩ := hq hb1
      step with sched.consumed.spec as ⟨c⟩
      refine WP.spec_mono (sched.charge_budget.sw hA a c D.I D.ch.sys D.ch.sym h Pz D.ch.hks hcsc hna hcA hcb hRV) fun r W => ?_
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at W ⊢
      exact D.ofSW W
    · step with LawfulStore.cur_cpu_spec as ⟨cpu, ecpu⟩
      step with obj.node_set.spec as ⟨s2, e2⟩
      try simp only [WP.spec_ok, WP.uncurry'_pair]
      subst e2 ecpu
      have q := h.1.choose_spec.choose_spec
      have cv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
      obtain ⟨d, b2⟩ := nodeW_step 0#u64 h h0 D.ch.sym D.ch.sys.vr (by rw [cv]; unfold LowFree; omega) (by rw [cv]; omega)
        (by rw [cv]; omega) (writesIn_wr (nodeAt_aligned (q.nodes _ q.cur) (by rw [cv]; omega) (by rw [cv])))
      have X := D.ofSW (SW.dmd0 D.I Pz.core0 D.ch.hks (SW.start D.ch.sys D.ch.sym h) d b2)
      first | exact X | exact (WP.spec_ok _).2 X

/-- **`check_interrupt` maps a chain state with `DelIn` to one** (module docstring; the premise is a fact about the value `irq` this run holds). -/
theorem syscall.check_interrupt.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hpre : (irq != syscall.NO_IRQ) = true →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot ∧ RunVcpuInv st H.tcbs s) :
    syscall.check_interrupt st ar s a irq ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  unfold syscall.check_interrupt
  split
  · rename_i hn
    obtain ⟨Pz, hRV⟩ := hpre hn
    exact interrupt.handle_interrupt.chainD hA a irq D Pz hRV
  · exact (WP.spec_ok _).2 ⟨Ub, fun _ hx => hx, D⟩

set_option maxHeartbeats 8000000 in
/-- **`after_invocation` maps a chain state with `DelIn` to one** (module docstring). On `Err e` the per-run premise `hpre e` is `McsPre` at `s`
and, at the state and `irq` the preemption point and `take_pending_irq` reach, `check_interrupt`'s facts. -/
theorem syscall.after_invocation.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (r : core.result.Result Unit error.Exc)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : ∀ e, r = core.result.Result.Err e → McsPre st ar H Ac s a ∧
      syscall.mcs_preemption_point st ar s a ⦃ s1 a1 => ar.take_pending_irq a1 ⦃ irq a2 =>
        (irq != syscall.NO_IRQ) = true →
          SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ ⦄) :
    syscall.after_invocation st ar s a r ⦃ _ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  rcases r with u | e
  · unfold syscall.after_invocation
    exact (WP.spec_ok _).2 ⟨Ub, fun _ hx => hx, D⟩
  · unfold syscall.after_invocation
    obtain ⟨hm, hq⟩ := hpre e rfl
    refine WP.spec_bind (WP.spec_and (syscall.mcs_preemption_point.chainD hA a D Pz hm) hq) ?_
    rintro ⟨s1, a1⟩ ⟨⟨Ub1, hs1, D1⟩, hq1⟩
    refine WP.spec_bind hq1 ?_
    rintro ⟨irq, a2⟩ hirq
    refine WP.spec_bind (syscall.check_interrupt.chainD hA a2 irq D1 hirq) ?_
    rintro ⟨s2, a3⟩ ⟨Ub2, hs2, D2⟩
    exact (WP.spec_ok _).2 ⟨Ub2, fun x hx => hs1 (hs2 hx), D2⟩

end Fl4ProofsA64.P1.W7.R.ST

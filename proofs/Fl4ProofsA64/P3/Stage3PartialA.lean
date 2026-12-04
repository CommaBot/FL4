/-
P3 (aarch64, A64-P3 Stage-3 integration; queue item 1): **the partial-invocation successor with its footprint**.
`afterInvocationPreempt_stepA` is a sibling of `afterInvocationPreempt_refinesA` (`P3/OuterEntryA`, statement unchanged;
generic in `Rel` / `Final`) that also exports `PartFrA`: `WritesIn s s' (SchedStepNWA N E Rp Z m σ s)` and the spec frame
`SchedFrameA σ τ`, so `JStage3A.of_schedWrN` applies at the successor.

* `charge_budget … false`: the premise carries `MFrA` (`charge_budget_falseFrA`, `P3/ScEntryBudgetA`); the spec frame is
  `SPresInst (fl4ChargeBudget c false)` (`P3/Stage3PartialSpecA`).
* `clear`: the node CONSUMED word (`SchedSRB.clearConsumedA`, `SchedSRN.node_sks`) and a record update.
* `check_budget` (runnable branch) carries the timeout-send frame `SchedStepNWA` as a premise (ruling 00:33Z C), and the IRQ
  arm (`take_pending_irq` + `check_interrupt`, which signals notifications) is an explicit frame premise.

Edits to `P3/ScEntryEndA` / `P3/ScEntryBudgetA`: new theorems `end_timeslice_noSendA`, `entryRescheduleFrA`,
`charge_budget_falseFrA` (statements of the ratified theorems unchanged).
-/
import Fl4ProofsA64.P3.OuterEntryA
import Fl4ProofsA64.P3.ScEntryBudgetA
import Fl4ProofsA64.P3.Stage3PartialSpecA
import Fl4ProofsA64.P3.Stage3SchedWrNA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.OuterEntry

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The footprint bundle of a (composite) scheduler / IPC-object step: concrete writes and the spec frame. -/
structure PartFrA (N E Rp : Set U64) (Z : XSetsA) (m : McState) (s s' : S) (σ τ : State Unit) : Prop where
  wr : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)
  fr : SchedFrameA σ τ

theorem PartFrA.refl (N E Rp : Set U64) (Z : XSetsA) (m : McState) (s : S) (σ : State Unit) :
    PartFrA (st := st) N E Rp Z m s s σ σ := ⟨WritesIn.refl _ _, PreO.refl σ⟩

theorem schedStepN_backA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s s1 : S} {σ σ1 : State Unit}
    (hz : SSzA σ σ1) (hk : L.ksb s1 = L.ksb s) {b : U64}
    (h : SchedStepNWA (st := st) N E Rp Z m σ1 s1 b) : SchedStepNWA (st := st) N E Rp Z m σ s b := by
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (mwr_back rfl rfl hz hk h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem PartFrA.trans {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s s1 s2 : S} {σ σ1 σ2 : State Unit}
    (F1 : PartFrA (st := st) N E Rp Z m s s1 σ σ1) (F2 : PartFrA (st := st) N E Rp Z m s1 s2 σ1 σ2) :
    PartFrA (st := st) N E Rp Z m s s2 σ σ2 :=
  ⟨(F1.wr.trans F2.wr).mono fun _ hb => hb.elim id (schedStepN_backA F1.fr.2.1 F1.wr.1),
    PreO.trans F1.fr F2.fr⟩

/-- A scheduler-frame step (`MFrA`) with its spec frame. -/
theorem PartFrA.of_mfr {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s s' : S} {σ τ : State Unit}
    (F : MFrA (st := st) Z m s s' σ τ) (G : SchedFrameA σ τ) : PartFrA (st := st) N E Rp Z m s s' σ τ :=
  ⟨F.wr.mono fun _ h => Or.inl (Or.inl h), G⟩

/-- Clearing the CONSUMED word as `afterInvocationPreempt`'s `clear` step does. -/
theorem clearConsumedWriteA (s : S) (a : A) :
    (do let cpu ← st.cur_cpu s
        let s' ← obj.node_set st s cpu layout.node.CONSUMED 0#u64
        ok (s', a)) ⦃ r => r.1 = L.wr s (L.nodeA s layout.node.CONSUMED) 0#u64 ∧ r.2 = a ⦄ := by
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_set.spec s _ _ _), bind_ok]
  exact (WP.spec_ok _).2 ⟨rfl, rfl⟩

/-- **`afterInvocationPreempt_refinesA` with its footprint** (module docstring). -/
theorem afterInvocationPreempt_stepA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} {pending : SMonad Unit Unit} {Rel Final : S → A → State Unit → Prop}
    {t u : U64} (H : SchedSRB st Z m κ s σ u) (thread : sched.cur_thread st s = ok t)
    (eligible : sched.is_schedulable st s t = ok (schedulable σ.curThread σ))
    (check : schedulable σ.curThread σ = true → sched.check_budget st ar s a ⦃ r =>
      ∃ τ, (r.1, τ) ∈ (fl4CheckBudget σ).1 ∧ Rel r.2.1 r.2.2 τ ∧
        PartFrA (st := st) N E Rp Z m s r.2.1 σ τ ⦄)
    (readSC : schedulable σ.curThread σ = false → ∃ (sc : U64) (active : Bool),
      sched.cur_sc st s = ok sc ∧ sporadic.sc_active st s sc = ok active ∧
        getScActive σ.curSc σ = ({(active, σ)}, False))
    (consumed : sched.consumed st s = ok ⟨σ.consumedTime⟩)
    (charge : schedulable σ.curThread σ = false →
      getScActive σ.curSc σ = ({(true, σ)}, False) →
      sched.charge_budget st ar s a ⟨σ.consumedTime⟩ false ⦃ r =>
        StepPostA (fun s' a' τ => Rel s' a' τ ∧ MFrA (st := st) Z m s s' σ τ)
          (fl4ChargeBudget σ.consumedTime false) σ r ⦄)
    (clear : schedulable σ.curThread σ = false →
      getScActive σ.curSc σ = ({(false, σ)}, False) →
      (do let cpu ← st.cur_cpu s
          let s' ← obj.node_set st s cpu layout.node.CONSUMED 0#u64
          ok (s', a)) ⦃ r => Rel r.1 r.2 {σ with consumedTime := 0} ⦄)
    (take : ∀ r τ, syscall.mcs_preemption_point st ar s a = ok r → Rel r.1 r.2 τ →
      PartFrA (st := st) N E Rp Z m s r.1 σ τ →
      (do let (irq, a') ← ar.take_pending_irq r.2
          syscall.check_interrupt st ar r.1 a' irq) ⦃ out =>
        ∃ υ, ((), υ) ∈ (pending τ).1 ∧ Final out.1 out.2 υ ∧ PartFrA (st := st) N E Rp Z m s out.1 σ υ ⦄) :
    syscall.after_invocation st ar s a (.Err .Preempted) ⦃ r =>
      r.1 = false ∧ ∃ υ, ((), υ) ∈ (fl4PreemptionPath pending σ).1 ∧ Final r.2.1 r.2.2 υ ∧
        PartFrA (st := st) N E Rp Z m s r.2.1 σ υ ⦄ := by
  refine WP.spec_mono (afterInvocationPreempt_refinesA (pending := pending)
    (Rel := fun s' a' τ => Rel s' a' τ ∧ PartFrA (st := st) N E Rp Z m s s' σ τ)
    (Final := fun s' a' τ => Final s' a' τ ∧ PartFrA (st := st) N E Rp Z m s s' σ τ)
    thread eligible ?_ readSC consumed ?_ ?_ ?_) ?_
  · intro hs
    exact WP.spec_mono (check hs) fun r ⟨τ, mem, rel, F⟩ => ⟨τ, mem, rel, F⟩
  · intro hs ha
    refine WP.spec_mono (charge hs ha) ?_
    rintro r ⟨τ, mem, rel, F⟩
    exact ⟨τ, mem, rel, PartFrA.of_mfr F
      ((inferInstance : SPresInst (fl4ChargeBudget (Z := Unit) σ.consumedTime false)).pres σ _ mem)⟩
  · intro hs ha
    refine WP.spec_mono (spec_andA (clear hs ha) (clearConsumedWriteA (st := st) s a)) ?_
    rintro r ⟨rel, hr, -⟩
    refine ⟨rel, ?_, SchedFrameA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl⟩
    rw [hr]
    refine H.clearConsumedA.2.mono fun b hb => Or.inl (Or.inl (Or.inr (Or.inl ?_)))
    rw [hb]
    exact H.toSchedSRN.node_sks H.sch.cpuCs (by unfold layout.node.CONSUMED; decide)
  · intro r τ mem ⟨rel, F⟩
    exact WP.spec_mono (take r τ mem rel F) fun out ⟨υ, h1, h2, h3⟩ => ⟨υ, h1, h2, h3⟩
  · rintro r ⟨hr, υ, mem, fin, F⟩
    exact ⟨hr, υ, mem, fin, F⟩

end

end Fl4ProofsA64.P3.Sched

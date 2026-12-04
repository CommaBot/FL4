/-
P3 (aarch64, A64-P3 Stage-3 integration; queue item 1): **the schedule footprint**. `schedule_stepA` is a sibling of
`schedule_refinesA` (`P3/ScScheduleA`, statement unchanged). After the timer pass (whose frame `FF` the [J] `timer.fire`
premise supplies: ledger G2, producer "JOIN ntfn signal"), the rest of the local scheduler exports
`MFrDA Z m s1 s' σ1 τ` (release walk, select, switch-context / timer tail chained by `MFrA.trans`) and `SchedFrameA σ1 τ`
(`P3/SpecFrameSchedA`: `awaken_presA`, `fl4SelectAction_presA`, `fl4ScAndTimer_presA`).

Edit to `P3/ScScheduleA`: `selectResultA`, `select_action_refinesA`, `scheduleTailA`, `schedule_tail_refinesA` and
`reachedResultA` lose `private`. No new premise.
-/
import Fl4ProofsA64.P3.Stage3SchedAwakenA
import Fl4ProofsA64.P3.ScScheduleA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`schedule_refinesA` with its footprint and spec frame after the timer pass** (module docstring). -/
theorem schedule_stepA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {tm : A → Nat → DeadlineViewA}
    {AR : A → HwRootA → Prop} (P : ArchSwFA st ar) (view : State Unit → Fl4TimerView)
    (inputs : ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    {FF : S → S → State Unit → State Unit → Prop}
    (fireF : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      FF s r.1 σ σ1 ⦄) :
    sched.schedule st ar s a ⦃ r => ∃ s1 σ1 τ Q R Tcur Ccur,
      FF s s1 σ σ1 ∧ fl4TimerFires σ σ1 ∧
      ((), τ) ∈ (fl4Schedule layout.NUM_DOMAIN_SCHEDULES.val view σ).1 ∧
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ ∧
      MFrDA (st := st) Z m s1 r.1 σ1 τ ∧ SchedFrameA σ1 τ ⦄ := by
  rw [schedule_phasesA]
  refine WP.spec_bind (reachedResultA (awaken_stepA fireF)) ?_
  rintro ⟨sA, aA⟩ ⟨wake, sF, σ1, σ2, Q, R, FFh, fires, waking, wakeRel, Fa, Sa⟩
  simp only [uncurry_apply_pair]
  have steps := inputs.selection (sA, aA) σ1 σ2 Q R wake fires waking wakeRel
  refine WP.spec_bind (reachedResultA (select_action_refinesA wakeRel P steps.action steps.domain steps.roots)) ?_
  rintro ⟨s2, a2⟩ ⟨selected, σ3, Q', _, selection, _, H2, frame, _⟩
  simp only [uncurry_apply_pair]
  have ready := inputs.tail (sA, aA) (s2, a2) σ1 σ2 σ3 Q R Q' wake selected fires waking selection frame H2
  refine WP.spec_mono (schedule_tail_refinesA H2 view inputs.oneDomain inputs.minAgree ready) ?_
  rintro r ⟨τ, C, tail, H3, Ftail⟩
  refine ⟨sF, σ1, τ, Q', R, _, C, FFh, fires, ?_, H3, ?_, ?_⟩
  · unfold fl4Schedule
    apply mem_bindA.2
    refine ⟨((), σ1), mem_fl4Awaken.2 fires, ?_⟩
    rw [nd_bind_oneSc waking, nd_bind_oneSc (checkDomainTime_single_specA σ2 inputs.oneDomain)]
    unfold fl4SelectThread
    rw [nd_bind_assocSc, nd_bind_oneSc selection]
    exact tail
  · exact (Fa.transD frame rfl rfl).transA Ftail rfl rfl
  · have Sb : SchedFrameA σ2 σ3 := by
      have hm : ((), σ3) ∈ (fl4SelectAction (Z := Unit) layout.NUM_DOMAIN_SCHEDULES.val σ2).1 := by
        rw [selection]; exact Set.mem_singleton _
      exact fl4SelectAction_presA _ σ2 _ hm
    have Sc : SchedFrameA σ3 τ :=
      (inferInstance : SPresInst (setSchedulerAction (Z := Unit) .resumeCurThread >>= fun _ => fl4ScAndTimer view)).pres
        σ3 _ tail
    exact PreO.trans Sa (PreO.trans Sb Sc)


end

end Fl4ProofsA64.P3.Sched

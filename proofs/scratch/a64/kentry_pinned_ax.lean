import Fl4ProofsA64.P3.ScScheduleA

/-! SCRATCH (untracked, out of the PR). Each narrowed premise follows from facts at one state, so the framing
refutations (`silent_falseA`, `timer_falseA`) have nothing left to vary. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- `silent` is the two words at the one state the concrete steps produce. -/
theorem silentField_of_atA {s s0 s1 : S} {a : A}
    (e0 : sched.set_action st s sched.ACTION_RESUME_CURRENT = ok s0)
    (e1 : sched.switch_sched_context st ar s0 a = ok (s1, a)) (q : SilentScheduleIpiA (st := st) s1) :
    ∀ t0 t1, sched.set_action st s sched.ACTION_RESUME_CURRENT = ok t0 →
      sched.switch_sched_context st ar t0 a = ok (t1, a) → SilentScheduleIpiA (st := st) t1 := by
  intro t0 t1 f0 f1
  rw [e0] at f0
  cases ok_inj_ff f0
  rw [e1] at f1
  have := ok_inj_ff f1
  cases this
  exact q

/-- `timer` is its conclusion at the one concrete and spec state the steps produce. -/
theorem timerField_of_atA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s0 s1 : S} {a : A}
    {σ σ0 σ1 : State Unit} {timer : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (e0 : sched.set_action st s sched.ACTION_RESUME_CURRENT = ok s0)
    (e1 : sched.switch_sched_context st ar s0 a = ok (s1, a))
    (sw : fl4SwitchSchedContext (Z := Unit) σ0 = ({((), σ1)}, False))
    (q : ScheduleTimerInputsA (st := st) s1 σ1 view ∧ SniHypA ar timer a (L.cpu s1).val) :
    ∀ C τ0 t0 t1 τ1, sched.set_action st s sched.ACTION_RESUME_CURRENT = ok t0 →
      sched.switch_sched_context st ar t0 a = ok (t1, a) →
      fl4SwitchSchedContext (Z := Unit) τ0 = ({((), τ1)}, False) → τ0 = σ0 → MFrA (st := st) Z m s t1 σ τ1 →
      YieldQueueRelA (st := st) {Z with curScOf := C} m κ t1 τ1 → τ1.reprogramTimer = true →
      ScheduleTimerInputsA (st := st) t1 τ1 view ∧ SniHypA ar timer a (L.cpu t1).val := by
  intro C τ0 t0 t1 τ1 f0 f1 f2 same _ _ _
  rw [e0] at f0
  cases ok_inj_ff f0
  rw [e1] at f1
  cases ok_inj_ff f1
  subst τ0
  rw [sw] at f2
  have : σ1 = τ1 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst f2))).2
  subst this
  exact q

/-- `domain` follows from `NdOKA` at the selector's input state. -/
theorem domainField_of_atA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (N : NdOKA (st := st) s σ) :
    ∀ Q s1 σ1, YieldQueueRelA (st := st) {Z with Q := Q} m κ s1 σ1 → MFrA (st := st) Z m s s1 σ σ1 →
      SchedFrameA σ σ1 → DomKeepA σ σ1 → DomWordsA (st := st) s s1 → σ1.domainTime = 0 → NdOKA (st := st) s1 σ1 := by
  intro Q s1 σ1 _ _ _ D W _
  obtain ⟨n, _, hn, cs⟩ := H.sched.csN
  have : (L.cpu s).val < 128 := by have := (cs _).1 H.sched.sch.cpuCs; omega
  exact N.keep D W H.sched.ksFit H.sched.toSchedSRN.ksb_al this

#print axioms silentField_of_atA
#print axioms timerField_of_atA
#print axioms domainField_of_atA
#print axioms NdOKA.keep
#print axioms SilentScheduleIpiA.wr_timer

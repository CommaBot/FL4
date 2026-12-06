/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 3): **`syscall.finish` at the record**.

Every kernel entry is a body followed by `syscall.finish` (`P3/Stage3KEntryTopA`); this is the one `finish`
theorem all of them use. From the record `JStage3A` and `SwA` at the body's state, FL4's `finish` returns, the spec
`fl4Finish` has the outcome, and the next entry's record holds (`KExitA`): `JStage3EntryA`, and `JSyscallA` when the
current thread is not the idle thread. The timer pass is `JStage3A.fire_recA`; the syscall record is
`JSyscallA.ofSchedExitAt` at the actual post-fire state.

Named premises (owners in `handoff/a64p3-kentry.md`):
* The record `finish` theorem is `JStage3A.finishVmEA` (`P3/Stage3KEntryFinishVmA`); this module keeps the exit records
  (`KExitAt`, `KExitVmAt`, `KExitA`).

New module.
-/
import Fl4ProofsA64.P3.Stage3FireRecordA
import Fl4ProofsA64.P3.Stage3SchedSchedA
import Fl4ProofsA64.P3.Stage3ExitAtA
import Fl4ProofsA64.P3.McGrowA
import Fl4ProofsA64.P3.OuterEntryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The local scheduler's table bound, as a `Nat`. -/
abbrev kLimitA : Nat := layout.NUM_DOMAIN_SCHEDULES.val

/-- **The scheduler with its post-fire state**: `schedule_stepA`'s sibling that keeps the tail run from the same
post-fire state `σ1` which the timer premise names. -/
theorem schedule_tailMemA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {tm : A → Nat → DeadlineViewA}
    {AR : A → HwRootA → Prop} (P : ArchSwFA st ar) (view : State Unit → Fl4TimerView)
    (inputs : ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    {FF : S → S → State Unit → State Unit → Prop}
    (fireF : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      FF s r.1 σ σ1 ⦄) :
    sched.schedule st ar s a ⦃ r => ∃ s1 σ1 τ Q R Tcur Ccur,
      FF s s1 σ σ1 ∧ fl4TimerFires σ σ1 ∧ ((), τ) ∈ (SchedTail kLimitA view σ1).1 ∧
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ ⦄ := by
  rw [schedule_phasesA]
  refine WP.spec_bind (reachedResultA (awaken_stepA fireF)) ?_
  rintro ⟨sA, aA⟩ ⟨wake, sF, σ1, σ2, Q, R, FFh, fires, waking, wakeRel, _, _⟩
  simp only [uncurry_apply_pair]
  have steps := inputs.selection (sA, aA) σ1 σ2 Q R wake fires waking wakeRel
  refine WP.spec_bind (reachedResultA (select_action_refinesA wakeRel P steps.action steps.domain steps.roots)) ?_
  rintro ⟨s2, a2⟩ ⟨selected, σ3, Q', _, selection, _, H2, frame, _⟩
  simp only [uncurry_apply_pair]
  have ready := inputs.tail (sA, aA) (s2, a2) σ1 σ2 σ3 Q R Q' wake selected fires waking selection frame H2
  refine WP.spec_mono (schedule_tail_refinesA H2 view inputs.oneDomain inputs.minAgree ready) ?_
  rintro r ⟨τ, C, tail, H3, _⟩
  refine ⟨sF, σ1, τ, Q', R, _, C, FFh, fires, ?_, H3⟩
  unfold SchedTail
  rw [nd_bind_oneSc waking, nd_bind_oneSc (checkDomainTime_single_specA σ2 inputs.oneDomain)]
  unfold fl4SelectThread
  rw [nd_bind_assocSc, nd_bind_oneSc selection]
  exact tail

/-- **`SActA` with a guest-running current thread** (A64 P6 guest-A, A1a; E3's interrupt entry reuses it): F1 as
`SActA.f1`, and F2 widened by `runningVM`. `SActA` itself is not edited (87 files). -/
structure SActVmA (σ : Fl4SpecA64.State Unit) : Prop where
  f1 : ∀ u, σ.schedulerAction = .switchThread u → u ≠ σ.curThread ∧ u ≠ σ.idleThread
  f2 : ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
    (x.tcbState = .running ∨ x.tcbState = .restart ∨ x.tcbState = .inactive ∨ x.tcbState = .idleThreadState ∨
      x.tcbState = .ext .runningVM)

theorem SActA.toVm {σ : Fl4SpecA64.State Unit} (h : SActA σ) : SActVmA σ :=
  ⟨h.f1, by
    obtain ⟨x, hx, hs⟩ := h.f2
    exact ⟨x, hx, by rcases hs with h | h | h | h <;> simp [h]⟩⟩

section
variable (st) (ar)

/-- **The next entry's record**: `JStage3EntryA` at some ghost sets, and `JSyscallA` when the current thread is not
the idle thread. -/
def KExitAt (AR : A → HwRootA → Prop) (nA : U64) (m : McState) (s : S) (a : A) (σ : State Unit) : Prop :=
  ∃ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64),
    JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m ∧
    (σ.curThread ≠ σ.idleThread →
      JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s a σ m)

/-- **The next entry's record when the current thread resumes its guest** (A64 P6 guest-A, A1a): the guest-resume
`finish` leaves the current thread in `TS_RUNNING_VM`, which `SActA.f2` (hence `JStage3EntryA`) excludes. This is
`JStage3EntryA`'s fields with `SActVmA` in place of `sact`: the unified record `JStage3A`, the timing facts of the
entry, and the current thread's `runningVM` state. It is what a guest trap run-link entry (`VcpuExitInA`: `runExit` / `runVppi`) starts
from. (The guest-B bound-VCPU entries, VGIC / vPPI / fault, start from a `running` thread with a bound VCPU, not from this
record.) No [J]: every conjunct is a field of `JStage3EntryA`. -/
def KExitVmAt (AR : A → HwRootA → Prop) (nA : U64) (m : McState) (s : S) (a : A) (σ : State Unit) : Prop :=
  ∃ (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64),
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m ∧
    CurInvA σ ∧ OffOKA σ ∧ OffReadyA σ ∧ ActIdleA σ ∧ (σ.curSc ≠ Fl4SpecA64.idleScPtr → Sched.NotIdleScA m σ.curSc) ∧
    Sched.ValidMachineTimeA σ ∧ SActVmA σ ∧
    (∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ x.tcbState = .ext .runningVM ∧ x.tcbExt.tcbRunVcpu ≠ none) ∧
    σ.schedulerAction = .resumeCurThread

/-- **The next entry's record at some grown view** (R1): `KExitAt` at a `McGrowA`-grown `m'`. A Retype that creates
a TCB changes the ghost `McState`; every other body keeps it (`McGrowA.refl`). -/
def KExitA (AR : A → HwRootA → Prop) (nA : U64) (m : McState) (s : S) (a : A) (σ : State Unit) : Prop :=
  ∃ m' : McState, McGrowA m m' ∧ (KExitAt st ar AR nA m' s a σ ∨ KExitVmAt st ar AR nA m' s a σ)

theorem KExitA.ofAt {AR : A → HwRootA → Prop} {nA : U64} {m m' : McState} {s : S} {a : A} {σ : State Unit}
    (hg : McGrowA m m') (h : KExitAt st ar AR nA m' s a σ) : KExitA st ar AR nA m s a σ := ⟨m', hg, Or.inl h⟩

theorem KExitA.ofSame {AR : A → HwRootA → Prop} {nA : U64} {m : McState} {s : S} {a : A} {σ : State Unit}
    (h : KExitAt st ar AR nA m s a σ) : KExitA st ar AR nA m s a σ := ⟨m, McGrowA.refl m, Or.inl h⟩

theorem KExitA.ofVmAt {AR : A → HwRootA → Prop} {nA : U64} {m m' : McState} {s : S} {a : A} {σ : State Unit}
    (hg : McGrowA m m') (h : KExitVmAt st ar AR nA m' s a σ) : KExitA st ar AR nA m s a σ := ⟨m', hg, Or.inr h⟩

theorem KExitA.ofVmSame {AR : A → HwRootA → Prop} {nA : U64} {m : McState} {s : S} {a : A} {σ : State Unit}
    (h : KExitVmAt st ar AR nA m s a σ) : KExitA st ar AR nA m s a σ := ⟨m, McGrowA.refl m, Or.inr h⟩

end

end

end Fl4ProofsA64.P3.Sched

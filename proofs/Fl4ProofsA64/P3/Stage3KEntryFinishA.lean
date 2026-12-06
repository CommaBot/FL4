/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 3): **`syscall.finish` at the record**.

Every kernel entry is a body followed by `syscall.finish` (`P3/Stage3KEntryTopA`); this is the one `finish`
theorem all of them use. From the record `JStage3A` and `SwA` at the body's state, FL4's `finish` returns, the spec
`fl4Finish` has the outcome, and the next entry's record holds (`KExitA`): `JStage3EntryA`, and `JSyscallA` when the
current thread is not the idle thread. The timer pass is `JStage3A.fire_recA`; the syscall record is
`JSyscallA.ofSchedExitAt` at the actual post-fire state.

Named premises (owners in `handoff/a64p3-kentry.md`):
* `hSig` [J] (Lift 2a): the record-level `send_signal` on a bound notification (`fire_recA`'s, verbatim).
* `hSched` [J]: the scheduler's selection and tail inputs (`ScheduleInputsA`), given its `fire` field, which is proved
  here.
* `hAct` [J]: `ScheduleFinishInputsA` (activation, VCPU check) at the actual scheduler successor.
* `hExit` [J]: the record after the schedule tail and the activation, from the record at the actual post-fire state.
* `hNative` [S]: the activated thread is not `TS_RUNNING_VM` (guest resume is S4's).
* [P] `ArchTotal`, `ArchPlat`, `ArchSwFA`, `hCs`.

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

/-- The VCPU check of a thread that is not running a guest changes nothing. -/
theorem fl4VcpuCheck_native (t : ObjRef) (τ : State Unit)
    (h : ∀ y, τ.kheap t = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    HT (fun σ => σ = τ) (fl4VcpuCheck (Z := Unit) t) (fun _ σ => σ = τ) := by
  unfold Fl4SpecA64.fl4VcpuCheck Fl4SpecA64.getThreadState
  refine HT.bind (Q := fun v σ => σ = τ ∧ v ≠ .ext .runningVM)
    (HT.threadGet _ t fun σ hσ x hx => ⟨hσ, h x (hσ ▸ hx)⟩) fun v => ?_
  exact HT.when (fun hv σ hσ => absurd hv hσ.2) (fun _ σ hσ => hσ.1)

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

/-- **`syscall.finish` at the record** (module docstring). -/
theorem JStage3A.finishA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSw : SwA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄)
    (hSched : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
        fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ⦄ →
      ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR)
    (hAct : ∀ (r : S × A) τ Q R Tcur Ccur,
      sched.schedule st ar s a = ok r → ((), τ) ∈ (fl4Schedule kLimitA view σ).1 →
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ →
      ScheduleFinishInputsA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 r.2 τ ar)
    (hNative : ∀ τ1 τ2, ((), τ1) ∈ (fl4Schedule kLimitA view σ).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM)
    (hExit : ∀ (f out : S × A) σ1 τ1 τ2 Q Rl,
      timer.fire st ar s a = ok f → syscall.finish st ar s a = ok out →
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m →
      fl4TimerFires σ σ1 → ((), τ1) ∈ (SchedTail kLimitA view σ1).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∃ (Z' : XSetsA) (H' : Heap) (OS' U' Ac' Pp' Tb' : Set U64) (Lv' : U64 → Nat) (ia' ie' : Nat)
        (N' E' Rp' : Set U64) (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64) (κ' : U64 → U64),
        JStage3EntryA st AR Z' H' OS' U' Ac' Pp' Tb' Lv' ia' ie' N' E' Rp' Bf' stack' κ' fl4A64Platform.numNodes
          (J5A st) (J7A st (J7R2A st ar hPl.ipa)) out.1 out.2 τ2 m ∧
        (τ2.curThread ≠ τ2.idleThread →
          ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState ≠ .idleThreadState)) :
    syscall.finish st ar s a ⦃ r =>
      StepPostA (KExitAt st ar AR hPl.ipa m) (fl4Finish kLimitA view) σ r ⦄ := by
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have F := JStage3A.fire_recA hA hPl J hcore hSw hSig
  have F0 : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
      fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ∧
      (∃ f : S × A, timer.fire st ar s a = ok f ∧
        JStage3A st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
          fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m ∧ FireRecA σ1) ⦄ := by
    refine WP.spec_mono (reachedResultA F) ?_
    rintro r ⟨er, σ1, Q, Rl, hf, J1, R1⟩
    refine ⟨σ1, Q, Rl, hf, J1.yieldQueueA, fun c hc x hx => ?_, r, er, J1, R1⟩
    obtain ⟨y, hy, hs⟩ := J1.sidle.f3 c hc
    rw [hy] at hx
    have := KernelObject.tcb.inj (Option.some.inj hx)
    subst this
    rw [hs]; rfl
  have inputs := hSched (WP.spec_mono F0 fun _ ⟨σ1, Q, R, h1, h2, h3, _⟩ => ⟨σ1, Q, R, h1, h2, h3⟩)
  have T := schedule_tailMemA arch view inputs
    (FF := fun _ _ _ σ1 => ∃ (f : S × A) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      timer.fire st ar s a = ok f ∧
      JStage3A st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m ∧ FireRecA σ1)
    (WP.spec_mono F0 fun _ ⟨σ1, Q, R, h1, h2, h3, f, ef, J1, R1⟩ => ⟨σ1, Q, R, h1, h2, h3, f, Q, R, ef, J1, R1⟩)
  have W : syscall.finish st ar s a ⦃ r => ∃ σ1 τ1 τ2 f Q Rl,
      timer.fire st ar s a = ok f ∧
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
        fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) f.1 f.2 σ1 m ∧ FireRecA σ1 ∧
      fl4TimerFires σ σ1 ∧ ((), τ1) ∈ (SchedTail kLimitA view σ1).1 ∧
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 ∧
      ((), τ2) ∈ (fl4Finish kLimitA view σ).1 ∧
      (∀ y, τ1.kheap τ1.curThread = some (.tcb y) → ActivateStateOKA y.tcbState) ⦄ := by
    unfold syscall.finish
    refine WP.spec_bind (reachedResultA T) ?_
    rintro ⟨s1, a1⟩ ⟨scheduled, _, σ1, τ1, Q, R, Tcur, Ccur, ⟨f, Qf, Rf, ef, J1, R1⟩, hf, tail, H3⟩
    simp only [uncurry_apply_pair]
    have step := fl4Schedule_of_tail kLimitA view hf tail
    obtain ⟨nonnull, ticks, ⟨x, htcb, legal, pc⟩, guest⟩ := hAct (s1, a1) τ1 Q R Tcur Ccur scheduled step H3
    refine WP.spec_mono (finish_after_schedule_refinesA H3 a1 nonnull ticks htcb legal pc guest) ?_
    rintro r ⟨ρ, abs, _⟩
    have mem : ((), ρ) ∈ (fl4FinishAfterSchedule (Z := Unit) τ1).1 := abs.symm ▸ Set.mem_singleton _
    have mem' := mem
    unfold Fl4SpecA64.fl4FinishAfterSchedule at mem'
    obtain ⟨⟨⟨⟩, τ2⟩, hact, rest⟩ := mem_bindA.1 mem'
    obtain ⟨⟨ct, τg⟩, hg, check⟩ := mem_bindA.1 rest
    have eg : ct = τ2.curThread ∧ τg = τ2 := by
      have := Set.mem_singleton_iff.1 hg
      exact ⟨(Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩
    obtain ⟨rfl, rfl⟩ := eg
    have eρ : ρ = τg :=
      fl4VcpuCheck_native _ _ (hNative τ1 τg step hact) τg rfl _ check
    subst eρ
    refine ⟨σ1, τ1, ρ, f, Qf, Rf, ef, J1, R1, hf, tail, hact, mem_bindA.2 ⟨((), τ1), step, mem⟩, fun y hy => ?_⟩
    rw [htcb] at hy
    have := KernelObject.tcb.inj (Option.some.inj hy)
    subst this
    exact legal
  refine WP.spec_mono (reachedResultA W) ?_
  rintro out ⟨eout, σ1, τ1, τ2, f, Q, Rl, ef, J1, R1, hf, tail, hact, hfin, legal⟩
  obtain ⟨Z', H', OS', U', Ac', Pp', Tb', Lv', ia', ie', N', E', Rp', Bf', stack', κ', J2, hn⟩ :=
    hExit f out σ1 τ1 τ2 Q Rl ef eout J1 hf tail hact
  refine ⟨τ2, hfin, Z', H', OS', U', Ac', Pp', Tb', Lv', ia', ie', N', E', Rp', Bf', stack', κ', J2, fun hni => ?_⟩
  exact JSyscallA.ofSchedExitAt kLimitA view hf R1 tail hact J2 J2.scNZ hni legal (hn hni)

end

end Fl4ProofsA64.P3.Sched

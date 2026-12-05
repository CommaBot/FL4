/-
P3 (aarch64, A64-P3 sysfront): **the unified top for entries whose body changes the ghost sets** (system calls).

`kernelEntry_recA` fixes the ghost sets (`H`, `OS`, `U`, …) of the record at the body's end, which is right for the fault
entries and false for an invocation (Retype / delete / insert change them). Architect ruling (2026-12-05): fixed are
`st`, `ar`, `AR'`, `hPl.ipa`, `m` and `Z.Cs`; the ghost sets float existentially, 1:1 with `A64RelS3` / `KExitA`.

* `SchedGapFreeA`: `SchedGapA` without the ghost sets (`Z` unused, `κ` only in a hypothesis).
* `A64RelS3.finishA`: `syscall.finish` from a record at some ghost sets, with `BodyOKA`.
* `kernelEntry_recGA`: the unified top with `hbody` ending in `A64RelS3`. The three fault entries stay as they are.

Named premises: those of `kernelEntry_recA` ([P] `ArchTotal`, `ArchPlat`, `ArchSwFA`, `FinPlatA`, [S] `hCs`);
`hGap` (`SchedGapFreeA` at the body's reached record `A64RelS3`: [S] `oneDomain`, [P] `minAgree`, [P] `ticks`, [J] `timer`, guarded by the run awaken → select → `switch_sched_context`); `hNat` ([S4]
`hNative`, ghost-free).
New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFaultFinA
import Fl4ProofsA64.P3.Stage3DispBaseA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **`SchedGapA` without the ghost sets** (module docstring): the same premises on the scheduler's inputs, `κ` only in
the hypothesis `YieldQueueRelA`. Tags: [S] `oneDomain`, [P] `minAgree`, [P] `ticks`, [J] `timer` (guarded by the run:
awaken → select the action → `switch_sched_context`). -/
structure SchedGapFreeA (st : machine.Store S) [L : LawfulStore st] (m : McState) (s : S) (a : A) (σ : State Unit)
    (ar : machine.Arch A) (tm : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView) : Prop where
  /-- [S] one scheduling domain -/
  oneDomain : numDomains = 1
  /-- [P] FL4's minimum budget is the spec's -/
  minAgree : fl4MinBudget = MIN_BUDGET
  /-- [P] the tick conversions of a scheduling-context configuration agree -/
  ticks : ∀ a', ScCfgTimeAgreeA ar a'
  /-- [J] the timer inputs and `SniHypA` after `switch_sched_context`, guarded by the run that reaches it -/
  timer : ∀ (start selected : S × A) (Z3 : XSetsA) σ3, sched.awaken st ar s a = ok start →
    scheduleSelectActionA (st := st) (ar := ar) start.1 start.2 = ok selected →
    ∀ C σ0 s0 s4 σ4, sched.set_action st selected.1 sched.ACTION_RESUME_CURRENT = ok s0 →
      sched.switch_sched_context st ar s0 selected.2 = ok (s4, selected.2) →
      fl4SwitchSchedContext (Z := Unit) σ0 = ({((), σ4)}, False) →
      σ0 = { σ3 with schedulerAction := .resumeCurThread } → MFrA (st := st) Z3 m selected.1 s4 σ3 σ4 →
      (∃ κ : U64 → U64, YieldQueueRelA (st := st) { Z3 with curScOf := C } m κ s4 σ4) → σ4.reprogramTimer = true →
      ScheduleTimerInputsA (st := st) s4 σ4 view ∧ SniHypA ar tm selected.2 (L.cpu s4).val

theorem SchedGapFreeA.toGap {m : McState} {s : S} {a : A} {σ : State Unit} {tm : A → Nat → DeadlineViewA}
    {view : State Unit → Fl4TimerView} (G : SchedGapFreeA st m s a σ ar tm view) (Z : XSetsA) (κ : U64 → U64) :
    SchedGapA (st := st) Z m κ s a σ ar tm view :=
  ⟨G.oneDomain, G.minAgree, G.ticks, by
    intro start selected Z3 σ3 h1 h2 C σ0 s0 s4 σ4 h3 h4 h5 h6 h7 hY h8
    exact G.timer start selected Z3 σ3 h1 h2 C σ0 s0 s4 σ4 h3 h4 h5 h6 h7 ⟨κ, hY⟩ h8⟩

section
variable {AR' : A → HwRootA → Prop} {m : McState} {Cs : Set U64} {s : S} {a : A} {σ : State Unit}
  {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}

set_option maxHeartbeats 2000000 in
/-- **`syscall.finish` from a record at some ghost sets** (module docstring): `FaultRelA.finishA` for `A64RelS3`. -/
theorem A64RelS3.finishA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (G : ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s a σ m m' → SchedGapFreeA st m' s a σ ar tm view)
    (hNat : ∀ τ1 τ2, ((), τ1) ∈ (fl4Schedule kLimitA view σ).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM)
    (R : A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s a σ m) :
    syscall.finish st ar s a ⦃ r => StepPostA (KExitA st ar AR' hPl.ipa m) (fl4Finish kLimitA view) σ r ⦄ := by
  obtain ⟨m', hg, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, hZ, J, B⟩ := R
  have G' := G m' ⟨hg, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, hZ, J, B⟩
  have hCs' : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes := fun c hc => hCs c (hZ ▸ hc)
  have hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄ := fun a =>
    WP.spec_mono (G'.ticks a).minBudget fun _ h => h.trans G'.minAgree
  refine WP.spec_mono (JStage3A.finishEA hA hPl arch hCs' P.h1 J B.sw B.toBodyExitA
    (JStage3A.fireSigA hA hPl hCs' P.h1 hmb P.hmax P.htu)
    (G'.toGap Z κ) P.arK P.toUs hNat) ?_
  rintro r ⟨τ, hm, k⟩
  exact ⟨τ, hm, KExitA.ofAt st ar hg k⟩

/-- **The unified kernel-entry top for entries whose body changes the ghost sets** (module docstring).

Coverage (s4w): the VCPU labels 60-69, including `ARMVCPU_Run`, refine at the body / dispatch level (`VcpuScopeA`);
the VM-exit entries `runExit` and `runVppi` refine end to end (`P3/Stage3VcpuExitWireA`, which supplies `hbody`,
`hGap` and `hNat` for them). The `finish` carries [S4] `hNat` (`hNative`), so a Run that resumes the guest (the caller
stays current in `runningVM`) is outside this top. `vgic`, `vppi`, `vcpuExit` and `vcpuFault` are deferred to the S4
guest-lifecycle follow-up. -/
theorem kernelEntry_recGA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR')
    (s : S) (a : A) (σ : State Unit) (e : KEventA) (run : kRuns st s e)
    (hbody : kBodyA st ar s a e ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m) (kOpA e) σ r ⦄)
    (hGap : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (hNat : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    kCodeA st ar s a e ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (kOpA e >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_stage3A s a σ e run hbody fun r τ eb op RB =>
    A64RelS3.finishA hA hPl arch hCs P (hGap r.1 r.2 τ eb op) (hNat r.1 r.2 τ eb op RB) RB

end

end

end Fl4ProofsA64.P3

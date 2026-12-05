/-
P3 (aarch64, A64-P3 Stage 3, s4w checkpoint c): **the VM-exit guest entries `runExit` / `runVppi` wired into
`kernelEntry_recGA`**.

`JStage3A.vcpuRunExitA` / `vcpuRunVppiA` (`P3/Stage3VcpuExitA`) conclude the spec equation and `JStage3A` only; they now
also export the time-stamp state `σ1` and `DrA σ1 σ'` (the exit's `complete_run` is a current-thread frame).
This module adds the part `kernelEntry_recGA`'s `hbody` owes: `Sched.BodyOKA` at the exit, hence `A64RelS3`.

* `VcpuEntryA σ m`: [J] the entry facts `JStage3EntryA` holds besides `SActA` (vacuous for a guest entry): `CurInvA`,
  `OffReadyA`, `ActIdleA`, a non-idle current SC is no core's idle SC, and the current thread's state is one
  activation accepts (`runningVM`).
* `VcpuExitInA`: the premises of the exit theorems (state/record-level) and [P] `hMin : fl4MinBudget = MIN_BUDGET`
  (`SchedGapFreeA.minAgree`'s fact, needed for `OffOKA` at the exit).
* `Sched.BodyOKA.ofExitA`: `BodyOKA` after a time stamp and a `DrA` step. Entry facts at `σ1` come from
  `update_timestamp_refinesA` (`tsFactsA`).
* `kBody_runExitA` / `kBody_runVppiA`: `hbody` of `kernelEntry_recGA` for the two bodies, and
  `kernelEntry_runExitA` / `kernelEntry_runVppiA`: the entry tops, with `hGap` and `hNat` (the ratified [S4]
  `hNative`) as `kernelEntry_recGA`'s.

`hE : CurEntryGA σ` is `CurEntryGA.of_cur` of `VcpuEntryA`'s `CurInvA` / `OffReadyA` (as `Stage3KEntryBudgetRecA`).
Named premises: none new ([J] entry facts as `JStage3EntryA`'s, [P] `minAgree`). New module.
-/
import Fl4ProofsA64.P3.Stage3VcpuExitA
import Fl4ProofsA64.P3.Stage3SysTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ σ1 σ' : State Unit} {m : McState} {Cs : Set U64} {Clock : A → MachineState → Prop}

/-- [J] **The entry facts every entry kind shares**: `JStage3EntryA`'s fields without `offOK`, `validTime` and `sact`
(`JStage3EntryA.toBase`). -/
structure EntryBaseA (σ : State Unit) (m : McState) : Prop where
  curInv : CurInvA σ
  offReady : OffReadyA σ
  actIdle : ActIdleA σ
  curScNotIdle : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc

/-- The shared entry facts of a unified entry record. -/
theorem JStage3EntryA.toBase {J5 J7 : JSlotA S} {n : Nat}
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : EntryBaseA σ m :=
  ⟨J.curInv, J.offReady, J.actIdle, J.curScNotIdle⟩

/-- [J] **The entry facts of a guest entry** (module docstring): `EntryBaseA` and the activation-legal state. -/
structure VcpuEntryA (σ : State Unit) (m : McState) : Prop extends EntryBaseA σ m where
  ctAct : ∀ x, σ.kheap σ.curThread = some (.tcb x) → ActivateStateOKA x.tcbState

/-- **The premises of the VM-exit bodies** (module docstring): those of `JStage3A.vcpuRunExitA` / `vcpuRunVppiA`. -/
structure VcpuExitInA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) : Prop where
  en : VcpuEntryA σ m
  hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u
  hNow : NowAgreeA ar Clock
  hNowAR : ∀ a0 h, AR a0 h → ar.now a0 ⦃ r => AR r.2 h ⦄
  hClock : Clock a σ.machineState
  hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄
  hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄
  hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
    ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms'
  hnd : numDomains = 1
  hVMT : ValidMachineTimeA σ
  hCS : CounterStepA σ
  hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState
  hP : VcpuPlatAgreeA ar
  hAK : VcpuArchKeepsA ar AR
  hVR : VcpuVmRootA st ar AR
  hMin : fl4MinBudget = MIN_BUDGET
  /-- [J] the budget facts after the exit's `complete_run`, guarded by the run: the FL4 `complete_run` that produced
  `(s2, a2)` and the spec time-stamp and `DrA` steps from the entry state `σ`. -/
  hScPost : ∀ (sp : S) (ap : A) (ct stop w1 w2 w3 : U64) (s2 : S) (a2 : A) (hw2 : HwRootA)
      (σ1 σa σ2 : State Unit) (ss : RunStop),
    vcpu.complete_run st ar sp ap ct stop w1 w2 w3 = ok (s2, a2) →
    updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) →
    fl4CompleteRun (Z := Unit) (specPtr ct) ss w1.bv w2.bv w3.bv σa = ({((), σ2)}, False) → DrA σ1 σ2 →
    JStage3A st AR { Z with hw := hw2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s2 a2 σ2 m →
    ScStateRelA st Z.C m s2 σ2 ∧
    (∃ xsc nsc, σ2.kheap σ2.curSc = some (.schedContext xsc nsc) ∧ scActive xsc = true) ∧
    sporadic.min_budget ar a2 ⦃ mb => mb.bv = MIN_BUDGET ⦄ ∧
    getScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = ({(true, σ2)}, False)

/-- **The time-stamp state's facts** (`update_timestamp_refinesA` at the entry record, `σ1` by determinism). -/
theorem tsFactsA {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ)
    (hts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False)) :
    ValidMachineTimeA σ1 ∧ CurInvA σ1 ∧ OffReadyA σ1 ∧ σ1.kheap = σ.kheap ∧ σ1.curThread = σ.curThread ∧
      σ1.curSc = σ.curSc ∧ σ1.schedulerAction = σ.schedulerAction := by
  have E0 : YieldQueueRelA (st := st) Z m κ s σ := ⟨J.sr, fun _ ht _ hx => (J.ep.at_tcb ht hx).st, J.mcp, J.yieldRel⟩
  obtain ⟨v, -, τ, hτ, -, -, V1, CI1, R1, -, -, -, -⟩ :=
    spec_ex_fd (update_timestamp_refinesA E0 a I.hNow I.hClock I.hnd I.hVMT I.hCS I.en.curInv I.en.offReady I.en.actIdle)
  have eτ := fl4UpdateTimestamp_eqA σ
  rw [hτ] at eτ
  have eτ' : τ = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  rw [fl4UpdateTimestamp_eq_l4vA σ I.hnd I.hNowEq, hts] at hτ
  have e1 : σ1 = τ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hτ))).2
  subst e1
  exact ⟨V1, CI1, R1, by rw [eτ']; rfl, by rw [eτ']; rfl, by rw [eτ']; rfl, by rw [eτ']; rfl⟩

/-- **The body-end facts after a time stamp and a `DrA` step** (module docstring). -/
theorem Sched.BodyOKA.ofExitA {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (En : VcpuEntryA σ m) (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (V1 : ValidMachineTimeA σ1) (CI1 : CurInvA σ1) (R1 : OffReadyA σ1) (hkh : σ1.kheap = σ.kheap)
    (hcur : σ1.curThread = σ.curThread) (hcsc : σ1.curSc = σ.curSc)
    (hact : σ1.schedulerAction = σ.schedulerAction) (K : DrA σ1 σ') (hMin : fl4MinBudget = MIN_BUDGET)
    (hsc : ∃ xsc nsc, σ'.kheap σ'.curSc = some (.schedContext xsc nsc) ∧ scActive xsc = true)
    (hsuf : getScRefillSufficient (Z := Unit) σ'.curSc σ'.consumedTime σ' = ({(true, σ')}, False)) :
    BodyOKA σ' m := by
  have hk1 : ∀ y n, σ'.kheap σ'.curSc = some (.schedContext y n) → σ.kheap σ.curSc = some (.schedContext y n) :=
    fun y n hk => by
      have := K.sc _ y n hk
      rw [K.csc, hkh, hcsc] at this
      exact this
  have hOR : OffReadyA σ' := fun y n hk => by
    have := R1 y n (by rw [hkh, hcsc]; exact hk1 y n hk)
    rw [K.cons, K.time]; exact this
  have hs : ∀ y n, σ'.kheap σ'.curSc = some (.schedContext y n) →
      fl4MinBudget ≤ refillCapacity σ'.consumedTime (refillHd y) := fun y n hk => by
    obtain ⟨xsc, nsc, hks, hax⟩ := hsc
    rw [hk] at hks
    have hy : y = xsc := (KernelObject.schedContext.inj (Option.some.inj hks)).1
    have hne := J.sinv.rpos _ y n (hk1 y n hk) (by rw [hy]; exact hax)
    rw [getScRefillSufficient_eqA hk hne _] at hsuf
    have h := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hsuf))).1
    rw [hMin]
    exact of_decide_eq_true h
  refine ⟨⟨?_, fun y n hk _ _ => ⟨hOR, OffReadyA.ok hOR hs⟩, fun _ x hx => ?_⟩, fun t ht => ?_, fun h => ?_,
    fun y n hk _ _ _ o ho => ?_⟩
  · unfold ValidMachineTimeA at V1 ⊢
    rw [K.time, K.last]; exact V1
  · rw [K.cur] at hx
    obtain ⟨x0, hx0, e⟩ := K.ct x hx
    have h0 := En.ctAct x0 (by rwa [hkh, hcur] at hx0)
    rcases e with e | e | e
    · rw [e]; exact h0
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inr (Or.inr rfl))
  · rcases K.act with e | e
    · rw [e, hact] at ht; exact absurd ht (hNoSw t)
    · rw [e] at ht; cases ht
  · rw [K.csc, hcsc] at h ⊢; exact En.curScNotIdle h
  · obtain ⟨t, ht, hts, -⟩ := CI1.tcb
    obtain ⟨z, j, hz, hzt⟩ := J.sr.inv.back _ t _ (by rwa [hkh, hcur] at ht) (by rwa [hcsc] at hts)
    rw [hk1 y n hk] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    rw [hzt] at ho
    rw [← Option.some.inj ho, K.rel, ← hcur]
    exact CI1.notRel

/-- **The record at a VM exit's end** from the exit theorems' conclusion. -/
theorem exitRelA {nA : U64} {hw' : HwRootA} {s' : S} {a' : A}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ) (hCs : Z.Cs = Cs)
    (hts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False)) (K : DrA σ1 σ')
    (J' : JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) s' a' σ' m)
    (sp : S) (ap : A) (ct stop w1 w2 w3 : U64) (σa : State Unit) (ss : RunStop)
    (hcr : vcpu.complete_run st ar sp ap ct stop w1 w2 w3 = ok (s', a'))
    (hsr : fl4CompleteRun (Z := Unit) (specPtr ct) ss w1.bv w2.bv w3.bv σa = ({((), σ')}, False)) :
    A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs s' a' σ' m := by
  obtain ⟨V1, CI1, R1, hkh, hcur, hcsc, hact⟩ := tsFactsA J I hts
  obtain ⟨-, hsc, -, hsuf⟩ := I.hScPost sp ap ct stop w1 w2 w3 s' a' hw' σ1 σa σ' ss hcr hts hsr K J'
  exact ⟨{ Z with hw := hw' }, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, hCs, J',
    Sched.BodyOKA.ofExitA J I.en I.hNoSw V1 CI1 R1 hkh hcur hcsc hact K I.hMin hsc hsuf⟩

/-- The guest entry `runExit`. -/
abbrev kRunExitE (stop w1 w2 w3 : U64) (stopSpec : RunStop) : KEventA :=
  .guest (.runExit stop w1 w2 w3) (fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩)

/-- The guest entry `runVppi`. -/
abbrev kRunVppiE (irq : U64) : KEventA :=
  .guest (.runVppi irq) (fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq.bv, 0, 0⟩)

/-- **`hbody` of `kernelEntry_recGA` for `runExit`** (module docstring). -/
theorem kBody_runExitA (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) (hCs : Z.Cs = Cs)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64) :
    kBodyA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m) (kOpA (kRunExitE stop w1 w2 w3 stopSpec)) σ r ⦄ := by
  have hE := CurEntryGA.of_cur I.en.curInv I.en.offReady J.sr.inv
  refine WP.spec_mono (JStage3A.vcpuRunExitA hPl J I.hNoSw I.hNow I.hNowAR I.hClock I.hClVm I.hClFlushState I.hClFr
    I.hnd I.hVMT I.hCS I.hNowEq hE I.hP I.hAK I.hVR I.hScPost hstop hne w1 w2 w3) ?_
  rintro ⟨s', a'⟩ ⟨hw', σ', σ1, hspec, hts, K, J', sp, ap, ct, σa, ss, hcr, hsr⟩
  have hm : ((), σ') ∈ (fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ σ).1 := by
    rw [hspec]; exact Set.mem_singleton _
  exact ⟨σ', hm, exitRelA J I hCs hts K J' sp ap ct stop w1 w2 w3 σa ss hcr hsr⟩

/-- **`hbody` of `kernelEntry_recGA` for `runVppi`** (module docstring). -/
theorem kBody_runVppiA (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) (hCs : Z.Cs = Cs)
    (hClMask : ∀ a' ms (irq : U64) (b : Bool), Clock a' ms → ar.mask_irq a' irq b ⦃ a'' => Clock a'' ms ⦄)
    (irq : U64) :
    kBodyA st ar s a (kRunVppiE irq) ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m) (kOpA (kRunVppiE irq)) σ r ⦄ := by
  have hE := CurEntryGA.of_cur I.en.curInv I.en.offReady J.sr.inv
  refine WP.spec_mono (JStage3A.vcpuRunVppiA hPl J I.hNoSw I.hNow I.hNowAR I.hClock hClMask I.hClVm I.hClFlushState
    I.hClFr I.hnd I.hVMT I.hCS I.hNowEq hE I.hP I.hAK I.hVR I.hScPost irq) ?_
  rintro ⟨s', a'⟩ ⟨hw', σ', σ1, hspec, hts, K, J', sp, ap, ct, σa, ss, hcr, hsr⟩
  have hm : ((), σ') ∈ (fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq.bv, 0, 0⟩ σ).1 := by
    rw [hspec]; exact Set.mem_singleton _
  exact ⟨σ', hm, exitRelA J I hCs hts K J' sp ap ct _ _ _ _ σa ss hcr hsr⟩

/-- **The `runExit` entry at the unified top** (module docstring): `kernelEntry_recGA` with `hbody` from
`kBody_runExitA`; `hGap` and `hNat` (the ratified [S4] `hNative`) are the top's. -/
theorem kernelEntry_runExitA {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) (hZ : Z.Cs = Cs)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) = ok (s', a') →
      ((), τ) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) σ).1 →
      ∀ m', A64RelS3at st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (hNat : ∀ s' a' τ, kBodyA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) = ok (s', a') →
      ((), τ) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) σ).1 →
      A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    kCodeA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) ⦃ out =>
      StepPostA (KExitA st ar AR hPl.ipa m)
        (kOpA (kRunExitE stop w1 w2 w3 stopSpec) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_recGA hA hPl arch hCs P s a σ (kRunExitE stop w1 w2 w3 stopSpec) (show True from trivial)
    (kBody_runExitA hPl J I hZ hstop hne w1 w2 w3)
    hGap hNat

/-- **The `runVppi` entry at the unified top** (module docstring): as `kernelEntry_runExitA`. -/
theorem kernelEntry_runVppiA {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) (hZ : Z.Cs = Cs)
    (hClMask : ∀ a' ms (irq : U64) (b : Bool), Clock a' ms → ar.mask_irq a' irq b ⦃ a'' => Clock a'' ms ⦄)
    (irq : U64)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (kRunVppiE irq) = ok (s', a') → ((), τ) ∈ (kOpA (kRunVppiE irq) σ).1 →
      ∀ m', A64RelS3at st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (hNat : ∀ s' a' τ, kBodyA st ar s a (kRunVppiE irq) = ok (s', a') → ((), τ) ∈ (kOpA (kRunVppiE irq) σ).1 →
      A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    kCodeA st ar s a (kRunVppiE irq) ⦃ out =>
      StepPostA (KExitA st ar AR hPl.ipa m) (kOpA (kRunVppiE irq) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_recGA hA hPl arch hCs P s a σ (kRunVppiE irq) (show True from trivial)
    (kBody_runVppiA hPl J I hZ hClMask irq) hGap hNat

end

end

end Fl4ProofsA64.P3

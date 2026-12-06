/-
P3 (aarch64, A64-P3 Stage 3, s4w checkpoint c): **the VM-exit guest entries `runExit` / `runVppi` wired into
`kernelEntry_recGA`**.

`JStage3A.vcpuRunExitA` / `vcpuRunVppiA` (`P3/Stage3VcpuExitA`) conclude the spec equation and the record with
`Sched.BodyOKA` (`JStage3QA`) after the exit's `check_budget`, whose plug-in `hBudget` this module discharges
(`exitBudgetPlugA`, from `JStage3A.exitBudgetA` of `P3/Stage3VcpuExitChargeA`): a sufficient head leaves the record, an
exhausted head is the charge (no send / send to a waiting receiver / send with none waiting). This is `kernelEntry_recGA`'s
`hbody` owed: `A64RelS3`.

* `VcpuEntryA σ m`: [J] the entry facts `JStage3EntryA` holds besides `SActA` (vacuous for a guest entry): `CurInvA`,
  `OffReadyA`, `ActIdleA`, a non-idle current SC is no core's idle SC, the current thread's state is one activation
  accepts, and the two guest-exit facts the previous exit establishes (produced by `KExitVmA`): `act` (`finish` leaves
  `resumeCurThread`, as `JSyscallA.act`) and `ctRun` (the current thread is runnable, and one in `TS_RUNNING_VM` has a
  live run link: `vcpu::check` leaves `runningVM` only so).
* `VcpuExitInA`: the premises of the exit theorems (state/record-level): [P] `hMin : fl4MinBudget = MIN_BUDGET`, and the
  charge's [P] `hLim` (FL4's release-time limit is l4v's: the exit's spec runs l4v's `checkBudget`), `hmb`, `hLimit`,
  `hconv` (`hX`, the buffers off the VSpace words, is `BufOffXA.ofBufOff` of the record at the state `complete_run`
  leaves).
* `tsFactsA`: the time-stamp state's facts. `exitBudgetPlugA`: the exit's `check_budget` plug-in from the entry facts.
* `kBody_runExitA` / `kBody_runVppiA`: `hbody` of `kernelEntry_recGA` for the two bodies, and
  `kernelEntry_runExitA` / `kernelEntry_runVppiA`: the entry tops, with `hGap` and `hNat` (the ratified [S4]
  `hNative`) as `kernelEntry_recGA`'s.

`hE : CurEntryGA σ` is `CurEntryGA.of_cur` of `VcpuEntryA`'s `CurInvA` / `OffReadyA` (as `Stage3KEntryBudgetRecA`).
Named premises: [J] entry facts as `JStage3EntryA`'s plus `act`, `ctRun`; [P] `minAgree`, `hLim`, `hmb`, `hLimit`,
`hconv`. New module.
-/
import Fl4ProofsA64.P3.Stage3VcpuExitA
import Fl4ProofsA64.P3.Stage3VcpuExitChargeA
import Fl4ProofsA64.P3.Stage3HPreA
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
  /-- [J] (G4, as `JSyscallA.act`; produced by `KExitVmA`) The previous exit's `finish` left the action at
  `resumeCurThread`. -/
  act : σ.schedulerAction = .resumeCurThread
  /-- [J] (produced by `KExitVmA`) The current thread is runnable, and one in `TS_RUNNING_VM` has a live run link
  (`vcpu::check` leaves `runningVM` only so). -/
  ctRun : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
    x.tcbState = .running ∨ x.tcbState = .restart ∨ (x.tcbState = .ext .runningVM ∧ x.tcbExt.tcbRunVcpu ≠ none)

/-- The scheduler action at a guest entry is not a pending switch. -/
theorem VcpuEntryA.noSwitch {σ : State Unit} {m : McState} (h : VcpuEntryA σ m) :
    ∀ u, σ.schedulerAction ≠ .switchThread u := fun u => by rw [h.act]; intro e; cases e

/-- **The premises of the VM-exit bodies** (module docstring): those of `JStage3A.vcpuRunExitA` / `vcpuRunVppiA`. -/
structure VcpuExitInA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) : Prop where
  en : VcpuEntryA σ m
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
  /-- [P] FL4's release-time limit is l4v's (the exit's spec is l4v's `checkBudget`; `fl4CheckBudget_eq_l4v`). -/
  hLim : fl4MaxReleaseTime = MAX_RELEASE_TIME
  /-- [P] the minimum budget agrees at every arch state. -/
  hmb : ∀ a', Fl4MinBudgetAgreeA ar a'
  /-- [P] the release-time limit at every arch state. -/
  hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄
  /-- [P] the tick conversion agrees with l4v's. -/
  hconv : Fl4TicksToUsLegacyAgree

/-- **The time-stamp state's facts** (`update_timestamp_refinesA` at the entry record, `σ1` by determinism). -/
theorem tsFactsA {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ)
    (hts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False)) :
    ValidMachineTimeA σ1 ∧ CurInvA σ1 ∧ OffReadyA σ1 ∧ σ1.kheap = σ.kheap ∧ σ1.curThread = σ.curThread ∧
      σ1.curSc = σ.curSc ∧ σ1.schedulerAction = σ.schedulerAction ∧
      σ1.releaseQueue = σ.releaseQueue := by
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
  exact ⟨V1, CI1, R1, by rw [eτ']; rfl, by rw [eτ']; rfl, by rw [eτ']; rfl, by rw [eτ']; rfl, by rw [eτ']; rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The exit's `check_budget` plug-in** (module docstring): the entry facts, the time stamp, `complete_run`'s spec
effect (`DlA` prefix to the state `σs` that `complete_run` starts from, with the caller's TCB kept) give the record and
`Sched.BodyOKA` after `check_budget` (`JStage3A.exitBudgetA`). -/
theorem exitBudgetPlugA {nA : U64} (hA : P0.ArchTotal ar)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ) (hZ : Z.Cs = Cs)
    (s2 : S) (a2 : A) (hw2 : HwRootA) (σ1 σs σ2 : State Unit) (ct : ObjRef) (ss : RunStop) (w1 w2 w3 : Fl4SpecA64.Word)
    (hts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False)) (hct : σ1.curThread = ct) (hDl : DlA σ1 σs)
    (hTs : ∀ x, σ1.kheap ct = some (.tcb x) → σs.kheap ct = some (.tcb x))
    (hcr : fl4CompleteRun (Z := Unit) ct ss w1 w2 w3 σs = ({((), σ2)}, False)) (hCl2 : Clock a2 σ2.machineState)
    (J2 : JStage3A st AR { Z with hw := hw2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) s2 a2 σ2 m) :
    sched.check_budget st ar s2 a2 ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ2 = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR { Z with hw := hw2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ Sched.BodyOKA τ m ⦄ := by
  obtain ⟨V1, CI1, R1, hkh, hcur, hcsc, hact1, hrel1⟩ := tsFactsA J I hts
  have hctσ : ct = σ.curThread := by rw [← hct, hcur]
  -- the caller at the entry and after the time stamp
  obtain ⟨x, hx⟩ := J.sinv.curTcb
  have hx1 : σ1.kheap ct = some (.tcb x) := by rw [hkh, hctσ]; exact hx
  obtain ⟨t0, ht0, hsc0, -⟩ := I.en.curInv.tcb
  have hsc : x.tcbSchedContext = some σ1.curSc := by
    rw [hx] at ht0; obtain rfl := KernelObject.tcb.inj (Option.some.inj ht0); rw [hcsc]; exact hsc0
  obtain ⟨ysc, ksc, hksc⟩ := J.sinv.curSc
  have hcwσ : σ.curSc = scNameA m (L.cscW s) := J.j.1.sch.curScW
  have hact : ∃ y k, σ1.kheap σ1.curSc = some (.schedContext y k) ∧ scActive y = true :=
    ⟨ysc, ksc, by rw [hkh, hcsc]; exact hksc,
      entryActiveA J.sr.toSchedSRN I.en.curInv J.sinv.mc (by rw [← hcwσ]; exact hksc)⟩
  have hnr : ct ∉ σ1.releaseQueue := by rw [← hct]; exact CI1.notRel
  have hrun := I.en.ctRun x hx
  -- the caller after `complete_run`
  have hxs : σs.kheap ct = some (.tcb x) := hTs x hx1
  have hscs : x.tcbSchedContext = some σs.curSc := by rw [hDl.csc]; exact hsc
  have hacts : ∃ y k, σs.kheap σs.curSc = some (.schedContext y k) ∧ scActive y = true := by
    obtain ⟨y, k, hk, ha⟩ := hact
    exact ⟨y, k, by rw [hDl.csc]; exact hDl.scf _ _ _ hk, ha⟩
  have hnrs : ct ∉ σs.releaseQueue := by rw [hDl.rel]; exact hnr
  obtain ⟨hactσ2, x2, hx2, hsc2, hrun2⟩ := completeRunPostA ct ss w1 w2 w3 hxs hscs hacts hnrs hrun
    (by rw [hcr]; exact Set.mem_singleton _)
  have K : DrA σ1 σ2 := (DlA.toDr hDl).trans (fl4CompleteRun_drC ct ss w1 w2 w3 σs ((hDl.cur.trans hct).symm)
    ((), σ2) (by rw [hcr]; exact Set.mem_singleton _))
  have hres : σ2.schedulerAction = .resumeCurThread := by
    rw [hactσ2, hDl.act, hact1]; exact I.en.act
  have hct2 : σ2.curThread = ct := K.cur.trans hct
  have hcsc2 : σ2.curSc = σ1.curSc := K.csc
  have hx2' : σ2.kheap σ2.curThread = some (.tcb x2) := by rw [hct2]; exact hx2
  have hsc2' : x2.tcbSchedContext = some σ2.curSc := by rw [hcsc2, ← hDl.csc]; exact hsc2
  have hnr2 : σ2.curThread ∉ σ2.releaseQueue := by rw [hct2, K.rel]; exact hnr
  -- a back-link of every SC at the exit state
  have hk1 : ∀ y n, σ2.kheap σ2.curSc = some (.schedContext y n) → σ.kheap σ.curSc = some (.schedContext y n) :=
    fun y n hk => by
      have := K.sc _ y n hk
      rw [K.csc, hkh, hcsc] at this
      exact this
  obtain ⟨y2, k2, hky2⟩ := J2.sinv.curSc
  have hactAll : ∀ y n, σ2.kheap σ2.curSc = some (.schedContext y n) → scActive y = true := by
    intro y n hk
    have h := hk1 y n hk
    obtain ⟨y', k', hk', ha'⟩ := hact
    rw [hkh, hcsc] at hk'
    rw [h] at hk'
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hk')
    exact ha'
  have CI2 : CurInvA σ2 :=
    { tcb := ⟨x2, hx2', hsc2', by rcases hrun2 with h | h <;> rw [h] <;> rfl⟩
      sc := ⟨y2, k2, hky2⟩
      active := fun _ y n hk => hactAll y n hk
      notRel := hnr2 }
  have hidle : σ2.idleThread = σ.idleThread := by
    rw [show σ2.idleThread = m.idleThreadOf m.curCore from J2.sinv.view,
      show σ.idleThread = m.idleThreadOf m.curCore from J.sinv.view]
  have hNoSw2 : ∀ u, σ2.schedulerAction ≠ .switchThread u := fun u => by rw [hres]; intro e; cases e
  have Idle2 : ActIdleA σ2 := by
    obtain ⟨-, -, -, -, -, hnrel⟩ := I.en.actIdle
    obtain ⟨xi, yi, ki, hxi, hsci, -, -⟩ := J2.sinv.idleSc
    obtain ⟨xi', hxi', hsti⟩ := J2.sinv.idleTcb
    rw [hxi] at hxi'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hxi')
    exact ⟨fun t h => absurd h (hNoSw2 t), xi, hxi, hsci, hsti, by rw [hidle, K.rel, hrel1]; exact hnrel⟩
  have e2 : σ2.curSc = σ.curSc := hcsc2.trans hcsc
  have hni2 : σ2.curSc ≠ idleScPtr → NotIdleScA m σ2.curSc := fun h => by
    rw [e2] at h ⊢; exact I.en.curScNotIdle h
  have V2 : ValidMachineTimeA σ2 := by
    have := V1
    unfold ValidMachineTimeA at this ⊢
    rw [K.time, K.last]; exact this
  have R2 : OffReadyA σ2 := fun y n hk => by
    have := R1 y n (by rw [hkh, hcsc]; exact hk1 y n hk)
    rw [K.cons, K.time]; exact this
  have hctAct : σ2.schedulerAction = .resumeCurThread → ∀ x', σ2.kheap σ2.curThread = some (.tcb x') →
      ActivateStateOKA x'.tcbState := fun _ x' hx' => by
    rw [hx2'] at hx'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
    rcases hrun2 with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hsch2 : schedulable σ2.curThread σ2 = true :=
    schedulable_of_act ⟨x2, σ2.curSc, hx2', hsc2', y2, k2, hky2, hactAll y2 k2 hky2⟩ hnr2
      ⟨x2, hx2', by rcases hrun2 with h | h <;> rw [h] <;> rfl⟩
  have En2 : ChargeEntryA st Ac s2 := ChargeEntryA.ofVmExitA J2 hres hx2' hsc2' hrun2 hnr2
  exact JStage3A.exitBudgetA (Clock := Clock) hA J2 hNoSw2 CI2 Idle2 hni2 En2 V2 R2 hctAct hsch2 hCl2
    (fun c hc => hCs c (hZ ▸ (show c ∈ Z.Cs from hc))) h1 I.hnd I.hMin I.hmb I.hLimit hmax htu I.hconv
    (BufOffXA.ofBufOff st J2.bufOff)

/-- **The record at a VM exit's end** from the exit theorems' conclusion. -/
theorem exitRelA {nA : U64} {hw' : HwRootA} {s' : S} {a' : A} (hZ : Z.Cs = Cs)
    (JQ : JStage3QA st ar AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      nA m s' a' σ') (B : Sched.BodyOKA σ' m) : A64RelS3 st AR ar nA fl4A64Platform.numNodes Cs s' a' σ' m := by
  obtain ⟨Q, Rl, co, cs, J'⟩ := JQ
  exact A64RelS3.ofJ J' B hZ

/-- The guest entry `runExit`. -/
abbrev kRunExitE (stop w1 w2 w3 : U64) (stopSpec : RunStop) : KEventA :=
  .guest (.runExit stop w1 w2 w3) (fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩)

/-- The guest entry `runVppi`. -/
abbrev kRunVppiE (irq : U64) : KEventA :=
  .guest (.runVppi irq) (fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq.bv, 0, 0⟩)

/-- **`hbody` of `kernelEntry_recGA` for `runExit`** (module docstring). -/
theorem kBody_runExitA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hCsK : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes)
    (P : FinPlatA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) (hCs : Z.Cs = Cs)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64) :
    kBodyA st ar s a (kRunExitE stop w1 w2 w3 stopSpec) ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m) (kOpA (kRunExitE stop w1 w2 w3 stopSpec)) σ r ⦄ := by
  have hE := CurEntryGA.of_cur I.en.curInv I.en.offReady J.sr.inv
  have hcap : fl4MaxConsumedTicks = maxTicksToUs := (show fl4MaxConsumedTicks = core.num.U64.MAX.bv from rfl).trans P.hmax.symm
  refine WP.spec_mono (JStage3A.vcpuRunExitA hPl J I.en.noSwitch I.hNow I.hNowAR I.hClock I.hClVm I.hClFlushState
    I.hClFr I.hnd I.hVMT I.hCS I.hNowEq hE I.hP I.hAK I.hVR (fl4CheckBudget_eq_l4v I.hLim I.hMin hcap I.hconv)
    (fun s2 a2 hw2 σ1 σs σ2 ct ss w1' w2' w3' hts hct hDl hTs hcr hCl2 J2 =>
      exitBudgetPlugA hA hCsK P.h1 P.hmax P.htu J I hCs s2 a2 hw2 σ1 σs σ2 ct ss w1' w2' w3' hts hct hDl hTs hcr hCl2 J2)
    hstop hne w1 w2 w3) ?_
  rintro ⟨s', a'⟩ ⟨hw', σ', hspec, JQ, B⟩
  have hm : ((), σ') ∈ (fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ σ).1 := by
    rw [hspec]; exact Set.mem_singleton _
  exact ⟨σ', hm, exitRelA hCs JQ B⟩

/-- **`hbody` of `kernelEntry_recGA` for `runVppi`** (module docstring). -/
theorem kBody_runVppiA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hCsK : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes)
    (P : FinPlatA ar AR)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (I : VcpuExitInA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ) (hCs : Z.Cs = Cs)
    (hClMask : ∀ a' ms (irq : U64) (b : Bool), Clock a' ms → ar.mask_irq a' irq b ⦃ a'' => Clock a'' ms ⦄)
    (irq : U64) :
    kBodyA st ar s a (kRunVppiE irq) ⦃ r => StepPostA (fun s' a' τ =>
      A64RelS3 st AR ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m) (kOpA (kRunVppiE irq)) σ r ⦄ := by
  have hE := CurEntryGA.of_cur I.en.curInv I.en.offReady J.sr.inv
  have hcap : fl4MaxConsumedTicks = maxTicksToUs := (show fl4MaxConsumedTicks = core.num.U64.MAX.bv from rfl).trans P.hmax.symm
  refine WP.spec_mono (JStage3A.vcpuRunVppiA hPl J I.en.noSwitch I.hNow I.hNowAR I.hClock hClMask I.hClVm
    I.hClFlushState I.hClFr I.hnd I.hVMT I.hCS I.hNowEq hE I.hP I.hAK I.hVR (fl4CheckBudget_eq_l4v I.hLim I.hMin hcap I.hconv)
    (fun s2 a2 hw2 σ1 σs σ2 ct ss w1' w2' w3' hts hct hDl hTs hcr hCl2 J2 =>
      exitBudgetPlugA hA hCsK P.h1 P.hmax P.htu J I hCs s2 a2 hw2 σ1 σs σ2 ct ss w1' w2' w3' hts hct hDl hTs hcr hCl2 J2)
    irq) ?_
  rintro ⟨s', a'⟩ ⟨hw', σ', hspec, JQ, B⟩
  have hm : ((), σ') ∈ (fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq.bv, 0, 0⟩ σ).1 := by
    rw [hspec]; exact Set.mem_singleton _
  exact ⟨σ', hm, exitRelA hCs JQ B⟩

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
    (kBody_runExitA hA hPl hCs P J I hZ hstop hne w1 w2 w3)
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
    (kBody_runVppiA hA hPl hCs P J I hZ hClMask irq) hGap hNat

end

end

end Fl4ProofsA64.P3

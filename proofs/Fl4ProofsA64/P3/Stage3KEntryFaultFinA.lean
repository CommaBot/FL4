/-
P3 (aarch64, A64-P3 dispatch restore step 5): **the producer of the fault entries' `finish`**.

* `FinishInA`: the premises of `JStage3A.finishEA` past the record and `BodyOKA` (integration exec 8: `hSched`,
  `hAct` and `hExit` of the old `finishA` route are discharged by `finishEA`; `hSig` by `JStage3A.fireSigA`);
  `FinPlatA`: its platform facts.
* `userException_recFinA`, `vmFault_recFinA`, `unknownSyscall_recFinA`: the three entries with `finish` discharged.
* `kernelEntry_recA`: the unified top (`kernelEntry_stage3A`) with its `hfin` discharged for every event whose body
  ends in the record with `BodyOKA`.

Named premises: those of the `*_recFA` entries without `finish`; `FinishInA` at the body's end record: [J] `hGap` (`SchedGapA`: [P] `ticks`, `timer`, `minAgree`, [S] `oneDomain`), [S4]
`hNative`; [P] `ArchSwFA`, `FinPlatA` ([S] `h1`, [P] `arK`, `toUs`, `hmax`, `htu`). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFaultA
import Fl4ProofsA64.P3.VcpuPremisesA
import Fl4ProofsA64.P3.Stage3KEntryFinishA
import Fl4ProofsA64.P3.Stage3KEntryActRecA
import Fl4ProofsA64.P3.Stage3KEntryFireSigA
import Fl4ProofsA64.P3.Stage3KEntryTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## `finish` at a fault entry's body end -/

section finish
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- [P] / [S] **The platform facts `finish` uses** (module docstring). -/
structure FinPlatA (ar : machine.Arch A) (AR : A → HwRootA → Prop) : Prop where
  h1 : fl4A64Platform.numNodes = 1
  arK : ArRootKeepA ar AR
  toUs : ∀ a', Fl4TicksToUsAgreeA ar a'
  hmax : maxTicksToUs = core.num.U64.MAX.bv
  htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄
  /-- [P] (A64 P6 guest-A) the VCPU platform constants agree with the spec's (the guest-resume `finish`'s
  `vcpu::check` reads them, as the VM-exit entries' `VcpuExitInA.hP`). -/
  vcpuPlat : Vcpu.VcpuPlatAgreeA ar
  /-- [P] (A64 P6 guest-A) VCPU / FPU / IRQ architecture operations keep the hardware root relation. -/
  vcpuKeeps : Vcpu.VcpuArchKeepsA ar AR
  /-- [P] (A64 P6 guest-A) `vspace.set_vm_root` keeps the store and the hardware root relation, over every store
  (the relation `VcpuVmRootA` names the store; `FinPlatA` does not). -/
  vcpuVmRoot : ∀ {S : Type} (st : machine.Store S) [LawfulStore st], Vcpu.VcpuVmRootA st ar AR

/-- **The premises of `finish` past the record and `BodyOKA`** (module docstring): [J] `hGap` (`SchedGapA`), [S4] `hNative`. -/
structure FinishInA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word))
    (stack : U64 → List U64) (κ : U64 → U64) (m : McState) (s : S) (a : A) (σ : State Unit)
    (tm : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView) (hPl : ArchPlat ar) : Prop where
  hGap : SchedGapA (st := st) Z m κ s a σ ar tm view
  hNative : ∀ τ1 τ2, ((), τ1) ∈ (fl4Schedule kLimitA view σ).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM

variable {st ar}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}

variable (st ar) in
/-- The [J] inputs of `finish` at every record after the body: `FinishInA` at the record's own ghost sets. -/
def FinishAtA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (κ : U64 → U64)
    (m : McState) (tm : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : State Unit) : Prop :=
  ∀ (stack : U64 → List U64) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
    (curOf curScOf : Fl4SpecA64.CoreId → ObjRef),
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
      stack κ fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
    FinishInA st ar AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack κ m s a σ tm view hPl

set_option maxHeartbeats 2000000 in
/-- **`syscall.finish` after a fault delivery**, from `FaultRelA` and `BodyOKA` (`JStage3A.finishEA`). -/
theorem FaultRelA.finishA {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR)
    (R : FaultRelA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ) (B : BodyOKA σ m)
    (F : FinishAtA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s a σ) :
    syscall.finish st ar s a ⦃ r => StepPostA (KExitA st ar AR hPl.ipa m) (fl4Finish kLimitA view) σ r ⦄ := by
  obtain ⟨stack', Q, Rl, curOf, curScOf, J⟩ := R
  have I := F stack' Q Rl curOf curScOf J
  have hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄ := fun a =>
    WP.spec_mono (I.hGap.ticks a).minBudget fun _ h => h.trans I.hGap.minAgree
  refine WP.spec_mono (JStage3A.finishEA (Z := { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf }) hA hPl arch hCs P.h1 J
    B.sw B.toBodyExitA (JStage3A.fireSigA hA hPl hCs P.h1 hmb P.hmax P.htu) I.hGap P.arK P.toUs I.hNative) ?_
  rintro r ⟨τ, hm, k⟩
  exact ⟨τ, hm, KExitA.ofSame st ar k⟩

end finish

/-! ## The entries with `finish` discharged -/

section entries
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {tm : A → Nat → DeadlineViewA}

/-- **`userException_recFA` with `finish` discharged** (module docstring). -/
theorem userException_recFinA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number code : U64) (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hcase : ∀ s' a' τ, JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m (.UserException number code)
          (.userException number.bv code.bv) s' a' τ)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.userException number.bv code.bv) σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    syscall.handle_user_exception st ar s a number code ⦃ r =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4BudgetFault (.userException number.bv code.bv) >>= fun _ => fl4Finish kLimitA view) σ r ⦄ :=
  userException_recFA hPl Env number code kLimitA view I hCharge hcase fun s' a' τ mem R B =>
    FaultRelA.finishA Env.hA hPl arch Env.hCs P R B (hFin s' a' τ mem B.sw)

/-- **`vmFault_recFA` with `finish` discharged** (module docstring). -/
theorem vmFault_recFinA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (addr esr : U64) (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hcase : ∀ s' a' τ, JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
          (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32))) (fl4VmFault addr.bv esr.bv) s' a' τ)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (fl4VmFault addr.bv esr.bv) σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    syscall.handle_vm_fault st ar s a addr esr ⦃ r =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4BudgetFault (fl4VmFault addr.bv esr.bv) >>= fun _ => fl4Finish kLimitA view) σ r ⦄ :=
  vmFault_recFA hPl Env addr esr kLimitA view I hCharge hcase fun s' a' τ mem R B =>
    FaultRelA.finishA Env.hA hPl arch Env.hCs P R B (hFin s' a' τ mem B.sw)

/-- **`unknownSyscall_recFA` with `finish` discharged** (module docstring). -/
theorem unknownSyscall_recFinA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (number : U64) (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (hTrap : ∀ s' a' τ, JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      (L.mem s' (tTflA (L.curW s')) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64)
    (hcase : ∀ s' a' τ, JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' τ m →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m (.UnknownSyscall number)
          (.unknownSyscallException number.bv) s' a' τ)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.unknownSyscallException number.bv) σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ r => r.1 = false ∧
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4BudgetFault (.unknownSyscallException number.bv) >>= fun _ => fl4Finish kLimitA view) σ r.2 ⦄ :=
  unknownSyscall_recFA hPl Env number kLimitA view I hCharge hTrap hcase fun s' a' τ mem R B =>
    FaultRelA.finishA Env.hA hPl arch Env.hCs P R B (hFin s' a' τ mem B.sw)

end entries

/-! ## The unified kernel-entry top with `finish` discharged -/

section top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {m : McState} {tm : A → Nat → DeadlineViewA}

/-- **`kernelEntry_stage3A` with `hfin` discharged** (module docstring): an event whose body ends in the record
(`FaultRelA`) with `BodyOKA` reaches the next entry's record, given `FinishAtA` at the body's end. -/
theorem kernelEntry_recA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (P : FinPlatA ar AR) {view : State Unit → Fl4TimerView}
    (s : S) (a : A) (σ : State Unit) (e : KEventA) (run : kRuns st s e)
    (hbody : kBodyA st ar s a e ⦃ r => StepPostA (fun s' a' τ =>
      FaultRelA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ ∧ BodyOKA τ m)
        (kOpA e) σ r ⦄)
    (hFin : ∀ s' a' τ, kBodyA st ar s a e = ok (s', a') → ((), τ) ∈ (kOpA e σ).1 →
      FinishAtA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    kCodeA st ar s a e ⦃ out =>
      StepPostA (KExitA st ar AR hPl.ipa m) (kOpA e >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_stage3A s a σ e run hbody fun r τ eb op RB =>
    FaultRelA.finishA hA hPl arch hCs P RB.1 RB.2 (hFin r.1 r.2 τ eb op)

end top

end

end Fl4ProofsA64.P3

/-
P3 (aarch64, A64-P3 dispatch restore step 5): **the producer of the fault entries' `finish`**.

* `FinishInA`: the five premises of `JStage3A.finishA` past the record and `SwA`, bundled (verbatim).
* `userException_recFinA`, `vmFault_recFinA`, `unknownSyscall_recFinA`: the three entries with `finish` discharged by
  `JStage3A.finishA`.

Named premises: those of the `*_recFA` entries without `finish`; [J] `FinishInA` at the body's end record
(`hSig`, `hSched`, `hAct`, `hNative`, `hExit`, none of them discharged for any entry yet); [P] `ArchSwFA`.
`finishA` reads only `SwA` of the body end's `Sched.BodyOKA`. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFaultA
import Fl4ProofsA64.P3.Stage3KEntryFinishA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## `finish` at a fault entry's body end -/

section finish
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- [J] **The premises of `JStage3A.finishA`** past the record and `SwA` (its module docstring), bundled. -/
structure FinishInA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word))
    (stack : U64 → List U64) (κ : U64 → U64) (m : McState) (s : S) (a : A) (σ : State Unit)
    (tm : A → Nat → DeadlineViewA) (view : State Unit → Fl4TimerView) (hPl : ArchPlat ar) : Prop where
  hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄
  hSched : timer.fire st ar s a ⦃ r => ∃ σ1 Q R,
        fl4TimerFires σ σ1 ∧ YieldQueueRelA (st := st) {Z with Q := Q, R := R} m κ r.1 σ1 ∧ IdleThreadsA m σ1 ⦄ →
      ScheduleInputsA (st := st) Z m κ s a σ ar tm view AR
  hAct : ∀ (r : S × A) τ Q R Tcur Ccur,
      sched.schedule st ar s a = ok r → ((), τ) ∈ (fl4Schedule kLimitA view σ).1 →
      YieldQueueRelA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 τ →
      ScheduleFinishInputsA (st := st) {Z with Q := Q, R := R, curOf := Tcur, curScOf := Ccur} m κ r.1 r.2 τ ar
  hNative : ∀ τ1 τ2, ((), τ1) ∈ (fl4Schedule kLimitA view σ).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM
  hExit : ∀ (f out : S × A) σ1 τ1 τ2 Q Rl,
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
          ∀ y, τ1.kheap τ1.curThread = some (.tcb y) → y.tcbState ≠ .idleThreadState)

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
/-- **`syscall.finish` after a fault delivery**, from `FaultRelA` and `SwA`. -/
theorem FaultRelA.finishA {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (R : FaultRelA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ) (sw : SwA σ)
    (F : FinishAtA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s a σ) :
    syscall.finish st ar s a ⦃ r => StepPostA (KExitA st ar AR hPl.ipa m) (fl4Finish kLimitA view) σ r ⦄ := by
  obtain ⟨stack', Q, Rl, curOf, curScOf, J⟩ := R
  have I := F stack' Q Rl curOf curScOf J
  exact JStage3A.finishA (Z := { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf }) hA hPl arch hCs J sw I.hSig I.hSched I.hAct I.hNative I.hExit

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
    (arch : ArchSwFA st ar)
    (hFin : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.userException number.bv code.bv) σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    syscall.handle_user_exception st ar s a number code ⦃ r =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4BudgetFault (.userException number.bv code.bv) >>= fun _ => fl4Finish kLimitA view) σ r ⦄ :=
  userException_recFA hPl Env number code kLimitA view I hCharge hcase fun s' a' τ mem R B =>
    FaultRelA.finishA Env.hA hPl arch Env.hCs R B.sw (hFin s' a' τ mem B.sw)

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
    (arch : ArchSwFA st ar)
    (hFin : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (fl4VmFault addr.bv esr.bv) σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    syscall.handle_vm_fault st ar s a addr esr ⦃ r =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4BudgetFault (fl4VmFault addr.bv esr.bv) >>= fun _ => fl4Finish kLimitA view) σ r ⦄ :=
  vmFault_recFA hPl Env addr esr kLimitA view I hCharge hcase fun s' a' τ mem R B =>
    FaultRelA.finishA Env.hA hPl arch Env.hCs R B.sw (hFin s' a' τ mem B.sw)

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
    (arch : ArchSwFA st ar)
    (hFin : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.unknownSyscallException number.bv) σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ r => r.1 = false ∧
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4BudgetFault (.unknownSyscallException number.bv) >>= fun _ => fl4Finish kLimitA view) σ r.2 ⦄ :=
  unknownSyscall_recFA hPl Env number kLimitA view I hCharge hTrap hcase fun s' a' τ mem R B =>
    FaultRelA.finishA Env.hA hPl arch Env.hCs R B.sw (hFin s' a' τ mem B.sw)

end entries

end

end Fl4ProofsA64.P3

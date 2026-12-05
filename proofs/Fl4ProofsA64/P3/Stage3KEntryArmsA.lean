/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **user fault, VM fault, unknown syscall and interrupt
entry at the record**. Each is the `P3/OuterEntryA` theorem at `Rel := JStage3QA`, with the budget prefix from
`P3/Stage3KEntryBudgetRecA`.

Named premises:
* `KEntryBudgetInA`: the record and the [J]/[P] premises of `JStage3A.budgetOkA` / `irqBudgetA`;
* [J] `hCharge` (open, `KEntryChargeA`): the exhausted-budget branch (`charge_budget … true`);
* [J] `deliver` (open): `faults.handle_fault` keeps the record (its `send_ipc` arms are Lift 2b's);
* [J] `handle` (open): `interrupt.handle_interrupt` keeps the record (IRQ service and the timer's fires loop);
* [J] `finish` (open): `syscall.finish`.
-/
import Fl4ProofsA64.P3.Stage3KEntryBudgetRecA
import Fl4ProofsA64.P3.OuterEntryA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64

noncomputable section

section
variable {S : Type} {A : Type}

/-- The record at kernel entry with the premises of the budget prefix (`P3/Stage3KEntryBudgetRecA`). -/
structure KEntryBudgetInA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64)
    (m : McState) (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) : Prop where
  J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
    (J7A st (J7R2A st ar nA)) s a σ m
  sact : SActA σ
  noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u
  hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b
  P : NowAgreeA ar Clock
  hClock : Clock a σ.machineState
  hnd : numDomains = 1
  V : ValidMachineTimeA σ
  C : CounterStepA σ
  CI : CurInvA σ
  R : OffReadyA σ
  Act : ActIdleA σ
  hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState
  hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄
  hmb : ∀ a', Fl4MinBudgetAgreeA ar a'
  entry : ChargeEntryA st Ac s

/-- [J] (open) The exhausted-budget branch of `code` (`check_budget_restart` at syscall and fault entries,
`check_budget` at the interrupt entry): the record at the post state. -/
def KEntryChargeA (st : machine.Store S) [LawfulStore st] (ar : machine.Arch A) (AR' : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit)
    (code : S → A → Result (Bool × S × A)) (spec : Fl4Spec.NonDet (State Unit) Bool) : Prop :=
  ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
    JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
    ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
    fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
    code s1 a1 ⦃ r => ∃ τ, spec σ1 = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}
  {Final : S → A → State Unit → Prop}

local notation "RecA" => JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
  fl4A64Platform.numNodes nA m

variable {Clock : A → MachineState → Prop}

local notation "InA" => KEntryBudgetInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ

local notation "ChargeA" => KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ

private theorem budgetA
    (I : KEntryBudgetInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ)
    (hCharge : KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart) :
    syscall.budget_ok st ar s a ⦃ r => ∃ τ,
      fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄ :=
  I.J.budgetOkA I.sact I.noSwitch I.hvp I.P I.hClock I.hnd I.V I.C I.CI I.R I.Act I.hNow I.hAr I.hmb I.entry hCharge

/-- **User exception entry at the record.** -/
theorem userException_recA (number code : U64) (limit : Nat) (view : State Unit → Fl4TimerView)
    (I : InA) (hCharge : ChargeA (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) → RecA s' a' τ →
      (do let t ← sched.cur_thread st s'; faults.handle_fault st ar s' a' t (.UserException number code)) ⦃ r =>
        StepPostA RecA (do let t ← Fl4Spec.NonDet.gets fun k : State Unit => k.curThread
                           handleFault t (.userException number.bv code.bv)) τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.userException number.bv code.bv) σ).1 →
      RecA s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_user_exception st ar s a number code ⦃ r =>
      StepPostA Final (fl4BudgetFault (.userException number.bv code.bv) >>= fun _ => fl4Finish limit view) σ r ⦄ :=
  userExceptionEntry_refinesA number code limit view (budgetA I hCharge) deliver finish

/-- **VM fault entry at the record.** -/
theorem vmFault_recA (addr esr : U64) (limit : Nat) (view : State Unit → Fl4TimerView)
    (I : InA) (hCharge : ChargeA (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) → RecA s' a' τ →
      (do let t ← sched.cur_thread st s'
          faults.handle_fault st ar s' a' t (.VmFault addr esr (decide (((esr.bv >>> 26) &&& 63) = 32)))) ⦃ r =>
        StepPostA RecA (do let t ← Fl4Spec.NonDet.gets fun k : State Unit => k.curThread
                           handleFault t (fl4VmFault addr.bv esr.bv)) τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (fl4VmFault addr.bv esr.bv) σ).1 →
      RecA s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_vm_fault st ar s a addr esr ⦃ r =>
      StepPostA Final (fl4BudgetFault (fl4VmFault addr.bv esr.bv) >>= fun _ => fl4Finish limit view) σ r ⦄ :=
  vmFaultEntry_refinesA addr esr limit view (budgetA I hCharge) deliver finish

/-- **Unknown syscall entry at the record.** -/
theorem unknownSyscall_recA (number : U64) (limit : Nat) (view : State Unit → Fl4TimerView)
    (I : InA) (hCharge : ChargeA (sched.check_budget_restart st ar) fl4CheckBudgetRestart)
    (deliver : ∀ s' a' τ, syscall.budget_ok st ar s a = ok (true, s', a') →
      fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False) → RecA s' a' τ →
      (do let t ← sched.cur_thread st s'; faults.handle_fault st ar s' a' t (.UnknownSyscall number)) ⦃ r =>
        StepPostA RecA (do let t ← Fl4Spec.NonDet.gets fun k : State Unit => k.curThread
                           handleFault t (.unknownSyscallException number.bv)) τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4BudgetFault (Z := Unit) (.unknownSyscallException number.bv) σ).1 →
      RecA s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.unknown_syscall_fault st ar s a number false ⦃ r => r.1 = false ∧
      StepPostA Final (fl4BudgetFault (.unknownSyscallException number.bv) >>= fun _ => fl4Finish limit view) σ r.2 ⦄ :=
  unknownSyscallFault_refinesA number limit view (budgetA I hCharge) deliver finish

/-- **Interrupt entry at the record.** -/
theorem interrupt_recA (irq : U64) (limit : Nat) (view : State Unit → Fl4TimerView) (service : SMonad Unit Unit)
    (I : InA) (hCharge : ChargeA (sched.check_budget st ar) fl4CheckBudget)
    (handle : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) =
        ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      RecA s' a' τ → interrupt.handle_interrupt st ar s' a' irq ⦃ r => StepPostA RecA service τ r ⦄)
    (finish : ∀ s' a' τ, ((), τ) ∈ (fl4AcceptedIrqBody service σ).1 →
      RecA s' a' τ → syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ r =>
      StepPostA Final (fl4AcceptedIrqBody service >>= fun _ => fl4Finish limit view) σ r ⦄ :=
  interruptEntry_refinesA irq limit view service
    (I.J.irqBudgetA I.sact I.noSwitch I.hvp I.P I.hClock I.hnd I.V I.C I.CI I.R I.Act I.hNow I.hAr I.hmb I.entry hCharge)
    handle finish

end

end

end Fl4ProofsA64.P3

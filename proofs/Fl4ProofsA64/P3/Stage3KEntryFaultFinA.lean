/-
P3 (aarch64, A64-P3 dispatch restore step 5): **the producer of the fault entries' `finish`**.

* `FinishInA`: the five premises of `JStage3A.finishA` past the record and `SwA`, bundled (verbatim).
* `fl4BudgetOk_swA`: from a state with no switch pending, the budget prefix leaves the scheduler action at
  `resumeCurThread` or `chooseNewThread`, so `SwA` holds on **both** budget answers.
* `FaultEndA.swA`: so a fault entry's body end has `SwA`, whichever disjunct of `FaultEndA` holds.
* `userException_recFinA`, `vmFault_recFinA`, `unknownSyscall_recFinA`: the three entries with `finish` discharged by
  `JStage3A.finishA`.

Named premises: those of the `*_recFA` entries without `finish`; [J] `FinishInA` at the body's end record
(`hSig`, `hSched`, `hAct`, `hNative`, `hExit`, none of them discharged for any entry yet); [P] `ArchSwFA`.
`Sched.BodyOKA` is not derived on the budget-false branch: `finishA` reads only `SwA`. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFaultA
import Fl4ProofsA64.P3.Stage3KEntryFinishA
import Fl4ProofsA64.P3.Stage3CancelBodyA
import Fl4ProofsA64.P3.Stage3SchedActResA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The scheduler action across the budget prefix -/

/-- The scheduler action is kept or left at `chooseNewThread`. -/
def ActChA (σ σ' : State Unit) : Prop :=
  σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread

instance : PreO ActChA where
  refl _ := Or.inl rfl
  trans h1 h2 := h2.elim (fun e => h1.imp (fun f => e.trans f) (fun f => e.trans f)) Or.inr

theorem actCh_of_apres {α : Type} {m : SMonad Unit α} (h : APres m) : PresR ActChA m :=
  fun σ r hr => Or.inl (h σ r hr).1

theorem threadSet_actChA (f : Tcb → Tcb) (t : ObjRef) : PresR ActChA (threadSet (Z := Unit) f t) := by
  intro σ r hr
  obtain ⟨y1, hy1, h⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨ko, -, hr2⟩ := setObject_memA h
    rw [hr2]
    exact Or.inl rfl

theorem setThreadState_actChA (t : ObjRef) (s : ThreadState) :
    PresR ActChA (setThreadState (Z := Unit) t s) := by
  unfold setThreadState setThreadStateAct
  refine PresR.bind (threadSet_actChA _ _) fun _ => ?_
  refine PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.gets _) fun _ => ?_
  refine PresR.when fun σ r hr => Or.inr ?_
  have e : r = ((), { σ with schedulerAction := .chooseNewThread }) := hr
  rw [e]

theorem fl4ChargeHead_apres (p : ObjRef) (c : Ticks) : APres (fl4ChargeHead (Z := Unit) p c) := by
  unfold fl4ChargeHead refillResetRr
  apres

theorem fl4ChargeBudget_actChA (c : Ticks) (t : Bool) : PresR ActChA (fl4ChargeBudget (Z := Unit) c t) := by
  unfold fl4ChargeBudget
  refine PresR.bind (PresR.gets _) fun p => ?_
  refine PresR.bind (actCh_of_apres (fl4ChargeHead_apres p c)) fun _ => ?_
  refine PresR.bind (PresR.modify _ fun _ => Or.inl rfl) fun _ => ?_
  refine PresR.bind (PresR.gets _) fun _ => PresR.bind (PresR.gets _) fun _ => PresR.when fun σ r hr => Or.inr ?_
  obtain ⟨⟨⟨⟩, σ1⟩, -, h⟩ := mem_bindA.1 hr
  obtain ⟨⟨⟨⟩, σ2⟩, h2, h3⟩ := mem_bindA.1 h
  have e : r = ((), { σ2 with reprogramTimer := true }) := h3
  rw [e]
  have h4 := rescheduleRequired_chooseA h2
  exact h4

theorem fl4CheckBudget_actChA : PresR ActChA (fl4CheckBudget (Z := Unit)) := by
  unfold fl4CheckBudget
  refine PresR.bind (PresR.gets _) fun p => PresR.bind (PresR.gets _) fun c => ?_
  refine PresR.bind (actCh_of_apres (APresInst.pres)) fun _ => PresR.ite' ?_ ?_
  · exact PresR.bind (PresR.gets _) fun _ => PresR.pure _
  · exact PresR.bind (PresR.gets _) fun _ => PresR.bind (fl4ChargeBudget_actChA _ _) fun _ => PresR.pure _

theorem fl4BudgetOk_actChA : PresR ActChA (fl4BudgetOk (Z := Unit)) := by
  unfold fl4BudgetOk fl4CheckBudgetRestart fl4UpdateTimestamp
  refine PresR.bind ?_ fun _ => ?_
  · exact PresR.bind (actCh_of_apres (doMachineOp_apres _)) fun _ => PresR.modify _ fun _ => Or.inl rfl
  refine PresR.bind fl4CheckBudget_actChA fun _ => PresR.bind (PresR.gets _) fun _ => ?_
  refine PresR.bind (actCh_of_apres (APresInst.pres)) fun _ => ?_
  exact PresR.bind (PresR.when (setThreadState_actChA _ _)) fun _ => PresR.pure _

/-- **`SwA` after the budget prefix**, on either answer, from a state with no switch pending. -/
theorem fl4BudgetOk_swA {σ τ : State Unit} {b : Bool} (act : σ.schedulerAction = .resumeCurThread)
    (h : fl4BudgetOk (Z := Unit) σ = ({(b, τ)}, False)) : SwA τ := by
  have K := fl4BudgetOk_actChA σ (b, τ) (by rw [h]; exact Set.mem_singleton _)
  intro t e
  rcases K with K | K
  · have K' : τ.schedulerAction = σ.schedulerAction := K
    rw [K', act] at e; cases e
  · have K' : τ.schedulerAction = .chooseNewThread := K
    rw [K'] at e; cases e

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

/-- **A fault entry's body end has `SwA`**, whichever disjunct of `FaultEndA` holds. -/
theorem FaultEndA.swA {nA : U64} {σ0 : State Unit} (act : σ0.schedulerAction = .resumeCurThread)
    (h : FaultEndA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m σ0 s a σ) : SwA σ :=
  h.2.elim (fun B => B.sw) (fl4BudgetOk_swA act)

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
  userException_recFA hPl Env number code kLimitA view I hCharge hcase fun s' a' τ mem R D => by
    have sw : SwA τ := FaultEndA.swA I.J.act ⟨R, D⟩
    exact FaultRelA.finishA Env.hA hPl arch Env.hCs R sw (hFin s' a' τ mem sw)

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
  vmFault_recFA hPl Env addr esr kLimitA view I hCharge hcase fun s' a' τ mem R D => by
    have sw : SwA τ := FaultEndA.swA I.J.act ⟨R, D⟩
    exact FaultRelA.finishA Env.hA hPl arch Env.hCs R sw (hFin s' a' τ mem sw)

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
  unknownSyscall_recFA hPl Env number kLimitA view I hCharge hTrap hcase fun s' a' τ mem R D => by
    have sw : SwA τ := FaultEndA.swA I.J.act ⟨R, D⟩
    exact FaultRelA.finishA Env.hA hPl arch Env.hCs R sw (hFin s' a' τ mem sw)

end entries

end

end Fl4ProofsA64.P3

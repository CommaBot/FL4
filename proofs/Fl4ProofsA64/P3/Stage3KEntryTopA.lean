/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 3): **the unified kernel-entry top**.

Every slow-path kernel entry of FL4's AArch64 core is a body followed by `syscall.finish`. `KEventA` lists the
entries; `kBodyA` is FL4's body, `kCodeA` FL4's exported function and `kOpA` the spec body. `kernelEntry_stage3A`:
if the body refines the spec body and leaves the record with `SwA` (`KRecA`; the **plug-in `hbody`**, one per event,
owners in `handoff/a64p3-kentry.md`), and `finish` is `P3/Stage3KEntryFinishA`'s (`hfin`), then FL4's entry returns,
the spec entry `kOpA >>= fl4Finish` has the outcome and the next entry's record holds (`KExitA`).

Out of scope: the fast paths and the local (beside-the-gate) paths, and `entry.rs`'s `set_vm_root` wrapper.
`kRuns` pins the syscall events to the branch FL4 takes on the actual entry state.

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFinishA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

/-- The guest entries (S4's), each with its spec body. -/
inductive KGuestA where
  | vcpuFault (hsr : U64)
  | vgic (eisr : U64)
  | vppi (irq : U64)
  | vcpuExit (irq : U64) (stalled : Bool)
  | runExit (stop w1 w2 w3 : U64)
  | runVppi (irq : U64)

/-- **The kernel entries** (module docstring). -/
inductive KEventA where
  /-- A system call in range of a thread that does not trap system calls. -/
  | syscall (number : I64) (rep : Bool) (call : Fl4SpecA64.Syscall)
  | userException (number code : U64)
  | vmFault (addr esr : U64)
  | interrupt (irq : U64) (service : SMonad Unit Unit)
  | guest (e : KGuestA) (op : SMonad Unit Unit)
  /-- A system call that is an unknown-syscall fault: the current thread traps system calls (the fault's number is the
  raw `X8`), or `number` is out of the API range and none of the debug / `SetTLSBase` / `VMEnter` numbers (the fault's
  number is `number`'s bit-cast). `fnum` is the fault's number (`kRuns` pins it). [S] scopes in the module docstring of
  `P3/Stage3KEntryUnknownA`. -/
  | unknownSyscall (number : I64) (fnum : U64)

variable {S A : Type} (st : machine.Store S) (ar : machine.Arch A) [L : LawfulStore st]

/-- FL4's guest-entry bodies: the exported function before `finish`. -/
def kGuestBodyA (s : S) (a : A) : KGuestA → Result (S × A)
  | .vcpuFault hsr => do
    let (b, s1, a1) ← syscall.budget_ok st ar s a
    if b then do
      let t ← sched.cur_thread st s1
      let next ← obj.Tcb.reg st t s1 layout.reg.NEXT_IP
      let s3 ← obj.Tcb.set_reg st t s1 layout.reg.FAULT_IP next
      faults.handle_fault st ar s3 a1 t (error.Fault.VcpuFault hsr)
    else ok (s1, a1)
  | .vgic eisr => do
    let (s1, a1) ← sched.update_timestamp st ar s a
    let (_, s2, a2) ← sched.check_budget st ar s1 a1
    vcpu.handle_vgic_maintenance st ar s2 a2 eisr
  | .vppi irq => do
    let (s1, a1) ← sched.update_timestamp st ar s a
    let (_, s2, a2) ← sched.check_budget st ar s1 a1
    vcpu.handle_vppi_event st ar s2 a2 irq
  | .vcpuExit irq stalled => do
    let (s1, a1) ←
      if stalled then ok (s, a)
      else do
        let (s2, a2) ← sched.update_timestamp st ar s a
        let ct ← sched.cur_thread st s2
        let (s3, a3) ← vcpu.check st ar s2 a2 ct
        let (_, s4, a4) ← sched.check_budget st ar s3 a3
        ok (s4, a4)
    if irq != syscall.NO_IRQ then interrupt.handle_interrupt st ar s1 a1 irq else ok (s1, a1)
  | .runExit stop w1 w2 w3 => do
    let (s1, a1) ← sched.update_timestamp st ar s a
    let ct ← sched.cur_thread st s1
    let (s2, a2) ← vcpu.complete_run st ar s1 a1 ct stop w1 w2 w3
    let (_, s3, a3) ← sched.check_budget st ar s2 a2
    ok (s3, a3)
  | .runVppi irq => do
    let (s1, a1) ← sched.update_timestamp st ar s a
    let ct ← sched.cur_thread st s1
    let i ← layout.tcb.RUN_VCPU
    let i1 ← lift (core.num.U64.wrapping_add ct i)
    let v ← st.read s1 i1
    let s2 ←
      if v != 0#u64 then
        if irq = layout.irq.TIMER_ID then do
          let i2 ← lift (core.num.U64.wrapping_add v vcpu.VPPI_MASKED)
          let masked ← st.read s1 i2
          let i3 ← lift (core.num.U64.wrapping_add v vcpu.VPPI_MASKED)
          let i4 ← lift (masked ||| 1#u64)
          st.write s1 i3 i4
        else ok s1
      else ok s1
    let i2 ← st.cur_cpu s2
    let i3 ← layout.irq.of irq i2
    let a2 ← ar.mask_irq a1 i3 true
    let (s3, a3) ← vcpu.complete_run st ar s2 a2 ct fl4_abi.consts.vcpu_run_stop.VPPI irq 0#u64 0#u64
    let (_, s4, a4) ← sched.check_budget st ar s3 a3
    ok (s4, a4)

/-- FL4's exported guest entries. -/
def kGuestCodeA (s : S) (a : A) : KGuestA → Result (S × A)
  | .vcpuFault hsr => syscall.handle_vcpu_fault st ar s a hsr
  | .vgic eisr => syscall.handle_vgic_maintenance_entry st ar s a eisr
  | .vppi irq => syscall.handle_vppi_event_entry st ar s a irq
  | .vcpuExit irq stalled => syscall.handle_vcpu_exit st ar s a irq stalled
  | .runExit stop w1 w2 w3 => syscall.handle_vcpu_run_exit st ar s a stop w1 w2 w3
  | .runVppi irq => syscall.handle_vcpu_run_vppi st ar s a irq

/-- **FL4's entry bodies** (module docstring). -/
def kBodyA (s : S) (a : A) : KEventA → Result (S × A)
  | .syscall number _ _ => do
    let t ← sched.cur_thread st s
    let next ← obj.Tcb.reg st t s layout.reg.NEXT_IP
    let i ← lift (core.num.U64.wrapping_sub next 4#u64)
    let s1 ← obj.Tcb.set_reg st t s layout.reg.FAULT_IP i
    let (b, s2, a1) ← syscall.budget_ok st ar s1 a
    if b then syscall.dispatch_syscall st ar s2 a1 number else ok (s2, a1)
  | .userException number code => do
    let (b, s1, a1) ← syscall.budget_ok st ar s a
    if b then do
      let t ← sched.cur_thread st s1
      faults.handle_fault st ar s1 a1 t (error.Fault.UserException number code)
    else ok (s1, a1)
  | .vmFault addr esr => do
    let (b, s1, a1) ← syscall.budget_ok st ar s a
    if b then do
      let t ← sched.cur_thread st s1
      let i ← esr >>> 26#i32
      let i1 ← lift (i &&& 63#u64)
      let f ← vspace.vm_fault addr esr (i1 = 32#u64)
      faults.handle_fault st ar s1 a1 t f
    else ok (s1, a1)
  | .interrupt irq _ => do
    let (s1, a1) ← sched.update_timestamp st ar s a
    let (_, s2, a2) ← sched.check_budget st ar s1 a1
    interrupt.handle_interrupt st ar s2 a2 irq
  | .guest e _ => kGuestBodyA st ar s a e
  | .unknownSyscall number _ => do
    let t ← sched.cur_thread st s
    let next ← obj.Tcb.reg st t s layout.reg.NEXT_IP
    let i ← lift (core.num.U64.wrapping_sub next 4#u64)
    let s1 ← obj.Tcb.set_reg st t s layout.reg.FAULT_IP i
    let i1 ← obj.Tcb.flags st t s1
    let i2 ← lift (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS)
    let n ← if i2 != 0#u64 then obj.Tcb.reg st t s1 layout.reg.X8 else ok (IScalar.hcast .U64 number)
    let (b, s2, a1) ← syscall.budget_ok st ar s1 a
    if b then do
      let t' ← sched.cur_thread st s2
      faults.handle_fault st ar s2 a1 t' (error.Fault.UnknownSyscall n)
    else ok (s2, a1)

/-- FL4's exported entry functions. -/
def kCodeA (s : S) (a : A) : KEventA → Result (S × A)
  | .syscall number _ _ => syscall.handle_syscall_general st ar s a number
  | .userException number code => syscall.handle_user_exception st ar s a number code
  | .vmFault addr esr => syscall.handle_vm_fault st ar s a addr esr
  | .interrupt irq _ => syscall.handle_interrupt_entry st ar s a irq
  | .guest e _ => kGuestCodeA st ar s a e
  | .unknownSyscall number _ => syscall.handle_syscall_general st ar s a number

/-- The entry's state selects the branch the event names: for a system call, the number is in range and the current
thread does not trap system calls. -/
def kRuns (s : S) : KEventA → Prop
  | .syscall number _ _ => ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX ∧
      ∃ t next s1 f, sched.cur_thread st s = ok t ∧ obj.Tcb.reg st t s layout.reg.NEXT_IP = ok next ∧
        obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) = ok s1 ∧
        obj.Tcb.flags st t s1 = ok f ∧ f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS = 0#u64
  | .unknownSyscall number fnum =>
      ∃ t next s1 f, sched.cur_thread st s = ok t ∧ obj.Tcb.reg st t s layout.reg.NEXT_IP = ok next ∧
        obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) = ok s1 ∧
        obj.Tcb.flags st t s1 = ok f ∧
        ((f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS ≠ 0#u64 ∧ obj.Tcb.reg st t s1 layout.reg.X8 = ok fnum) ∨
         (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS = 0#u64 ∧ sched.cur_thread st s1 = ok t ∧
          (number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX) ∧
          fnum = IScalar.hcast .U64 number ∧
          number ≠ fl4_abi.syscall.SysDebugPutChar ∧ number ≠ fl4_abi.syscall.SysDebugDumpScheduler ∧
          number ≠ fl4_abi.syscall.SysDebugHalt ∧ number ≠ fl4_abi.syscall.SysDebugSnapshot ∧
          number ≠ fl4_abi.syscall.SysDebugCapIdentify ∧ number ≠ fl4_abi.syscall.SysDebugNameThread ∧
          number ≠ fl4_abi.syscall.SysDebugGetThreadAffinity ∧ number ≠ fl4_abi.syscall.SysDebugSendIPI ∧
          number ≠ fl4_abi.syscall.SysSetTLSBase ∧ number ≠ fl4_abi.syscall.SysVMEnter))
  | _ => True

/-- **The spec entry bodies**, at the entry state's current thread. -/
def kOpA : KEventA → SMonad Unit Unit
  | .syscall _ rep call => do
    let ct ← NonDet.gets fun k : State Unit => k.curThread
    fl4SyscallFaultIP ct
    let _ ← ExceptT.run <| NonDetE.handleE (fl4HandleEvent rep (.syscallEvent call))
      (fun _ => withoutPreemption fl4PreemptionPathIrq)
    pure ()
  | .userException number code => fl4BudgetFault (.userException number.bv code.bv)
  | .vmFault addr esr => fl4BudgetFault (fl4VmFault addr.bv esr.bv)
  | .interrupt _ service => fl4AcceptedIrqBody service
  | .guest _ op => op
  | .unknownSyscall _ fnum => do
    let ct ← NonDet.gets fun k : State Unit => k.curThread
    fl4SyscallFaultIP ct
    fl4BudgetFault (.unknownSyscallException fnum.bv)

variable {st ar}

/-- Reassociate FL4's binds and compare the two programs step by step. -/
local macro "kassocA" : tactic => `(tactic| (
  try simp only [Std.bind_assoc]
  repeat' (first
    | rfl
    | (congr 1; funext x
       try (obtain ⟨_, z⟩ : _ × _ := x
            try (obtain ⟨_, _⟩ : _ × _ := z))
       try simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok])
    | (rw [Std.bind_assoc])
    | split)))

/-- The spec system-call entry is `fl4KernelEntrySyscall`. -/
theorem kOpA_syscall (limit : Nat) (view : State Unit → Fl4TimerView) (number : I64) (rep : Bool)
    (call : Fl4SpecA64.Syscall) :
    (kOpA (.syscall number rep call) >>= fun _ => fl4Finish limit view) =
      fl4KernelEntrySyscall limit view rep call := by
  unfold kOpA fl4KernelEntrySyscall fl4CallKernel fl4Finish
  have assoc : ∀ {α β γ : Type} (x : SMonad Unit α) (f : α → SMonad Unit β) (g : β → SMonad Unit γ),
      ((x >>= f) >>= g) = (x >>= fun v => f v >>= g) := fun x f g => funext (nd_bind_assocSc x f g)
  simp only [assoc, nd_pure_bindA]

/-- **FL4's entry is its body followed by `finish`.** -/
theorem kCodeA_body (s : S) (a : A) (e : KEventA) (h : kRuns st s e) :
    kCodeA st ar s a e = (do let (s1, a1) ← kBodyA st ar s a e; syscall.finish st ar s1 a1) := by
  cases e with
  | syscall number rep call =>
    obtain ⟨lo, hi, t, next, s1, f, e1, e2, e3, e4, e5⟩ := h
    simp only [kCodeA, kBodyA]
    unfold syscall.handle_syscall_general syscall.syscall
    simp only [e1, e2, e3, e4, e5, lift, bind_ok, Std.bind_assoc, bne_self_eq_false, Bool.false_eq_true, if_false,
      if_neg lo, if_neg hi]
    kassocA
    all_goals try simp only [bind_ok, uncurry_apply_pair]
    all_goals
      conv => rhs; rw [← bind_pure (syscall.finish st ar _ _)]
      congr 1; funext x
      obtain ⟨_, _⟩ := x
      simp only [uncurry_apply_pair, bind_ok]
      rfl
  | unknownSyscall number fnum =>
    obtain ⟨t, next, s1, f, e1, e2, e3, e4, hb⟩ := h
    have dbg : ∀ (hb : ¬ number = fl4_abi.syscall.SysDebugHalt) (h2 : ¬ number = fl4_abi.syscall.SysDebugSnapshot)
        (h3 : ¬ number = fl4_abi.syscall.SysDebugCapIdentify) (h4 : ¬ number = fl4_abi.syscall.SysDebugNameThread)
        (h5 : ¬ number = fl4_abi.syscall.SysDebugGetThreadAffinity) (h6 : ¬ number = fl4_abi.syscall.SysDebugSendIPI)
        (T : obj.Tcb) (s : S) (a : A), syscall.debug_syscall st ar s a T number = ok (false, s, a) := by
      intro hb h2 h3 h4 h5 h6 T s a
      unfold syscall.debug_syscall
      simp only [hb, h2, h3, h4, h5, h6, fl4_abi.config.ENABLE_SMP_SUPPORT, ↓reduceIte]
    simp only [kCodeA, kBodyA]
    unfold syscall.handle_syscall_general syscall.syscall
    rcases hb with ⟨hT, hx⟩ | ⟨hT, ct1, hr, hf, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩
    · have hT' : (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true := by simpa using hT
      simp only [e1, e2, e3, e4, hx, hT', lift, bind_ok, Std.bind_assoc, ↓reduceIte]
      unfold syscall.unknown_syscall_fault
      kassocA
      all_goals try simp only [bind_ok, uncurry_apply_pair]
      all_goals first
        | contradiction
        | (conv => rhs; rw [← bind_pure (syscall.finish st ar _ _)]
           congr 1; funext x
           obtain ⟨_, _⟩ := x
           simp only [uncurry_apply_pair, bind_ok]
           rfl)
    · have hT' : (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by simp [hT]
      have rt : syscall.handle_unknown_syscall st ar s1 a number false =
          syscall.unknown_syscall_fault st ar s1 a (IScalar.hcast .U64 number) false :=
        ordinaryUnknownRoute_eqA number false ct1 n1 n2 (dbg n3 n4 n5 n6 n7 n8 t s1 a) n9 n10
      have hu : (IScalar.hcast .U64 number) = fnum := hf.symm
      simp only [e1, e2, e3, e4, lift, bind_ok, Std.bind_assoc, hT', Bool.false_eq_true, ↓reduceIte]
      by_cases lo : number < fl4_abi.syscall.SYSCALL_MIN
      · simp only [lo, ↓reduceIte, rt, hu]
        unfold syscall.unknown_syscall_fault
        kassocA
        all_goals try simp only [bind_ok, uncurry_apply_pair]
        all_goals first
          | contradiction
          | (conv => rhs; rw [← bind_pure (syscall.finish st ar _ _)]
             congr 1; funext x
             obtain ⟨_, _⟩ := x
             simp only [uncurry_apply_pair, bind_ok]
             rfl)
      · have hi : number > fl4_abi.syscall.SYSCALL_MAX := hr.resolve_left lo
        simp only [lo, hi, ↓reduceIte, rt, hu]
        unfold syscall.unknown_syscall_fault
        kassocA
        all_goals try simp only [bind_ok, uncurry_apply_pair]
        all_goals first
          | contradiction
          | (conv => rhs; rw [← bind_pure (syscall.finish st ar _ _)]
             congr 1; funext x
             obtain ⟨_, _⟩ := x
             simp only [uncurry_apply_pair, bind_ok]
             rfl)
  | userException number code =>
    simp only [kCodeA, kBodyA]; unfold syscall.handle_user_exception; kassocA
  | vmFault addr esr =>
    simp only [kCodeA, kBodyA]; unfold syscall.handle_vm_fault; kassocA
  | interrupt irq service =>
    simp only [kCodeA, kBodyA]; unfold syscall.handle_interrupt_entry; kassocA
  | guest g op =>
    cases g <;> simp only [kCodeA, kBodyA, kGuestCodeA, kGuestBodyA]
    · unfold syscall.handle_vcpu_fault; kassocA
    · unfold syscall.handle_vgic_maintenance_entry; kassocA
    · unfold syscall.handle_vppi_event_entry; kassocA
    · unfold syscall.handle_vcpu_exit; kassocA
    · unfold syscall.handle_vcpu_run_exit; kassocA
    · unfold syscall.handle_vcpu_run_vppi; kassocA

/-- **The unified kernel-entry top** (module docstring). -/
theorem kernelEntry_stage3A {AR : A → HwRootA → Prop} {nA : U64} {m : McState}
    {view : State Unit → Fl4TimerView} (s : S) (a : A) (σ : State Unit) (e : KEventA) (run : kRuns st s e)
    {KRec : S → A → State Unit → Prop}
    (hbody : kBodyA st ar s a e ⦃ r => StepPostA KRec (kOpA e) σ r ⦄)
    (hfin : ∀ r τ, kBodyA st ar s a e = ok r → ((), τ) ∈ (kOpA e σ).1 → KRec r.1 r.2 τ →
      syscall.finish st ar r.1 r.2 ⦃ out => StepPostA (KExitA st ar AR nA m) (fl4Finish kLimitA view) τ out ⦄) :
    kCodeA st ar s a e ⦃ out =>
      StepPostA (KExitA st ar AR nA m) (kOpA e >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  rw [kCodeA_body s a e run]
  refine WP.spec_bind (reachedResultA hbody) ?_
  rintro ⟨s1, a1⟩ ⟨eb, τ, op, R⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_mono (hfin (s1, a1) τ eb op R) ?_
  rintro out ⟨ρ, fin, X⟩
  exact ⟨ρ, mem_bindA.2 ⟨((), τ), op, fin⟩, X⟩

end

end Fl4ProofsA64.P3.Sched

/-
Mechanized Non-Vacuity Witness Module (`L4vRefA64.Equiv.Witness`).

Proves joint satisfiability of `StateRel` and every state-indexed / run-guarded
side-condition predicate on concrete AArch64 kernel states (`ZH = Unit`, `ZL = Unit`),
and directly instantiates the top-level and subsystem equivalence theorems:
1. `schedule_equiv_nonvacuous` (`Schedule.schedule_equiv`)
2. `callKernel_equiv_nonvacuous_syscall` (`Syscall.patched_callKernel_equiv`, `.SyscallEvent .SysYield`)
3. `callKernel_equiv_nonvacuous_interrupt` (`Syscall.patched_callKernel_equiv`, `.Interrupt`)
4. `performPgInvUnmap_equiv_direct_nonvacuous` (`Arch.performPgInvUnmap_equiv_direct`)
5. `performPtInvUnmap_equiv_direct_nonvacuous` (`Arch.performPtInvUnmap_equiv_direct`)
6. `invokeTcb_equiv_nonvacuous` (`Tcb.patched_invokeTcb_equiv` with `some (newCap, srcSlot)`)
7. `invokeIrqControl_equiv_nonvacuous` (`Interrupt.patched_invokeIrqControl_equiv`)
8. `invokeIrqHandler_setIrqHandler_equiv_nonvacuous` (`Interrupt.patched_invokeIrqHandler_equiv` `.SetIRQHandler`)
9. `archPerformInvocation_makePool_equiv_nonvacuous` (`Arch.patched_archPerformInvocation_equiv` `.MakePool`)
10. `archPerformInvocation_pageUnmap_equiv_nonvacuous` (`Arch.patched_archPerformInvocation_equiv` `.PageUnmap`)
11. `doReplyTransfer_equiv_nonvacuous` (`Ipc.patched_doReplyTransfer_equiv`)
-/
import L4vRefA64.Equiv.Syscall

namespace L4vRefA64.Equiv.Witness

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Invocations
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open L4vRefA64.Equiv.CSpaceAcc
open L4vRefA64.Equiv.Retype
open L4vRefA64.Equiv.ArchVSpace
open L4vRefA64.Equiv.IpcCancel
open L4vRefA64.Equiv.SchedContext
open L4vRefA64.Equiv.CSpace
open L4vRefA64.Equiv.Arch
open L4vRefA64.Equiv.Schedule
open L4vRefA64.Equiv.Tcb
open L4vRefA64.Equiv.Ipc
open L4vRefA64.Equiv.Interrupt
open L4vRefA64.Equiv.Decode
open L4vRefA64.Equiv.Syscall
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## Concrete State Constructors & Generic `StateRel` Witness -/

/-- Project a 13-bit `Fl4SpecA64.Irq` back to 9 bits (left inverse of `embIrq`). -/
private theorem embIrq_setWidth9 (i : BitVec 9) : (embIrq i).setWidth 9 = i := by
  unfold embIrq
  exact BitVec.setWidth_setWidth_of_le i (by decide)

def mkMachineStateL (msH : MachineTypes.machine_state) (rL : MachineStateRest) : MachineState where
  irqMasks := fun i => msH.irq_masks (i.setWidth 9)
  irqState := msH.irq_state
  timeState := msH.time_state
  lastMachineTime := msH.last_machine_time
  underlyingMemory := msH.underlying_memory
  deviceState := msH.device_state
  vcpuState := embVcpuState msH.vcpu_state
  fpuState := embFpuState msH.fpu_state
  fpuEnabled := msH.fpu_enabled
  machineStateRest := rL

def mkStateL (sH : Structures_A.state Unit) (rL : MachineStateRest) : State Unit where
  kheap := fun p => (sH.kheap p).map embKernelObject
  cdt := sH.cdt
  isOriginalCap := sH.is_original_cap
  curThread := sH.cur_thread
  idleThread := sH.idle_thread
  consumedTime := sH.consumed_time
  curTime := sH.cur_time
  curSc := sH.cur_sc
  reprogramTimer := sH.reprogram_timer
  schedulerAction := embSchedulerAction sH.scheduler_action
  domainList := sH.domain_list
  domainIndex := sH.domain_index
  domainStartIndex := sH.domain_start_index
  curDomain := sH.cur_domain
  domainTime := sH.domain_time
  readyQueues := sH.ready_queues
  releaseQueue := sH.release_queue
  machineState := mkMachineStateL sH.machine_state rL
  interruptIrqNode := fun i => sH.interrupt_irq_node (i.setWidth 9)
  interruptStates := fun i => embIrqState (sH.interrupt_states (i.setWidth 9))
  archState := embArchState sH.arch_state
  exst := ()

theorem mkStateL_rel {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (sH : Structures_A.state Unit) (rL : MachineStateRest)
    (hr : RestRel sH.machine_state.machine_state_rest rL) :
    StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH (mkStateL sH rL) where
  kheap_eq _ := rfl
  cdt_eq := rfl
  isOriginalCap_eq := rfl
  curThread_eq := rfl
  idleThread_eq := rfl
  consumedTime_eq := rfl
  curTime_eq := rfl
  curSc_eq := rfl
  reprogramTimer_eq := rfl
  schedulerAction_eq := rfl
  domainList_eq := rfl
  domainIndex_eq := rfl
  domainStartIndex_eq := rfl
  curDomain_eq := rfl
  domainTime_eq := rfl
  readyQueues_eq := rfl
  releaseQueue_eq := rfl
  machineState_rel := {
    irqMasks_eq := fun i => by change sH.machine_state.irq_masks ((embIrq i).setWidth 9) = _; rw [embIrq_setWidth9]
    irqState_eq := rfl
    timeState_eq := rfl
    lastMachineTime_eq := rfl
    underlyingMemory_eq := rfl
    deviceState_eq := rfl
    vcpuState_eq := rfl
    fpuState_eq := rfl
    fpuEnabled_eq := rfl
    rest_rel := hr
  }
  interruptIrqNode_eq := fun i => by change sH.interrupt_irq_node ((embIrq i).setWidth 9) = _; rw [embIrq_setWidth9]
  interruptStates_eq := fun i => by change embIrqState (sH.interrupt_states ((embIrq i).setWidth 9)) = _; rw [embIrq_setWidth9]
  archState_eq := rfl
  exst_rel := rfl

/-! ## Concrete Base Objects & State -/

def zeroFpu : MachineTypes.fpu_state :=
  .FPUState (fun _ => 0#64) 0#32 0#32

def zeroArchTcb : Arch_Structs_A.arch_tcb :=
  { tcb_context := .UserContext zeroFpu (fun _ => 0#64)
    tcb_vcpu := none
    tcb_cur_fpu := false
    more := () }

def mkTcb (st : Structures_A.thread_state) (sc : Option ObjRef) : Structures_A.tcb :=
  { tcb_ctable := .NullCap
    tcb_vtable := .NullCap
    tcb_ipcframe := .NullCap
    tcb_fault_handler := .NullCap
    tcb_timeout_handler := .NullCap
    tcb_state := st
    tcb_ipc_buffer := 0#64
    tcb_fault := none
    tcb_bound_notification := none
    tcb_mcpriority := 0#8
    tcb_sched_context := sc
    tcb_yield_to := none
    tcb_priority := 0#8
    tcb_domain := 0#8
    tcb_flags := ∅
    tcb_arch := zeroArchTcb
    more := () }

def baseSc : Structures_A.sched_context :=
  { sc_period := 100#64
    sc_budget := 100#64
    sc_consumed := 0#64
    sc_tcb := some 0x1000#64
    sc_ntfn := none
    sc_refills := [{ r_time := 0#64, r_amount := 100#64, more := () }]
    sc_refill_max := 2
    sc_badge := 0#64
    sc_yield_from := none
    sc_replies := []
    sc_sporadic := false
    more := () }

def mkCNode0 (c : Structures_A.cap) : Structures_A.kernel_object :=
  .CNode 0 (fun b => if b = [] then some c else none)

def baseArchState : Arch_Structs_A.arch_state :=
  { arm_asid_table := fun _ => none
    arm_kernel_vspace := fun _ => .ArmVSpaceInvalidRegion
    arm_asid_map := fun _ => none
    arm_vmid_table := fun _ => none
    arm_next_vmid := 0#8
    arm_us_global_vspace := 0#64
    arm_current_vcpu := none
    arm_gicvcpu_numlistregs := 4
    arm_current_fpu_owner := none
    more := () }

def mkBaseMachineState (rH : MachineTypes.machine_state_rest) : MachineTypes.machine_state :=
  { irq_masks := fun _ => false
    irq_state := 0
    time_state := 0
    last_machine_time := 0#64
    underlying_memory := fun _ => 0#8
    device_state := fun _ => none
    vcpu_state := { vcpu_vgic := holUndefined, vcpu_regs := fun _ => 0#64, more := () }
    fpu_state := zeroFpu
    fpu_enabled := false
    machine_state_rest := rH
    more := () }

def mkBaseState (rH : MachineTypes.machine_state_rest)
    (kh : ObjRef → Option Structures_A.kernel_object) : Structures_A.state Unit :=
  { kheap := kh
    cdt := fun _ => none
    is_original_cap := fun _ => false
    cur_thread := 0x1000#64
    idle_thread := 0x1000#64
    consumed_time := 0#64
    cur_time := 0#64
    cur_sc := Machine_A.idle_sc_ptr
    reprogram_timer := false
    scheduler_action := .resume_cur_thread
    domain_list := [(0#8, 10#56), (0#8, 10#56)]
    domain_index := 0
    domain_start_index := 0
    cur_domain := 0#8
    domain_time := 10#64
    ready_queues := fun _ _ => []
    release_queue := []
    machine_state := mkBaseMachineState rH
    interrupt_irq_node := fun _ => 0x4000#64
    interrupt_states := fun _ => .IRQTimer
    arch_state := baseArchState
    more := { exst := (), more := () } }

/-! ## Generic Monadic Membership Helpers -/

private theorem w_holAssert_mem {σ : Type} {b : Bool} {s s1 : σ} {u : Unit}
    (h : (u, s1) ∈ (holAssert b s).1) : b = true ∧ s1 = s := by
  simp only [holAssert, Set.mem_ofPred_eq, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.2⟩

private theorem w_holGets_mem {σ α : Type} (f : σ → α) {s s1 : σ} {a : α}
    (h : (a, s1) ∈ (holGets f s).1) : a = f s ∧ s1 = s := by
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at h
  exact h

private theorem w_holGetsThe_mem {σ α : Type} {f : σ → Option α} {s s1 : σ} {a : α}
    (h : (a, s1) ∈ (holGetsThe f s).1) : f s = some a ∧ s1 = s := by
  unfold holGetsThe at h
  cases hf : f s with
  | none => simp [hf, holAssertOpt, holFail] at h
  | some v =>
    simp only [hf, holAssertOpt, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact ⟨congrArg some h.1.symm, h.2⟩

private theorem w_holReturn_mem {σ α : Type} {a b : α} {s s1 : σ}
    (h : (a, s1) ∈ (holReturn b s).1) : a = b ∧ s1 = s := by
  simp only [holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at h
  exact h

private theorem w_holModify_mem {σ : Type} {f : σ → σ} {s s1 : σ} {u : Unit}
    (h : (u, s1) ∈ (holModify f s).1) : s1 = f s := by
  simp only [holModify, Set.mem_singleton_iff, Prod.mk.injEq] at h
  exact h.2

private theorem w_doMachineOp_mem {α : Type} [Nonempty α]
    {mop : MachineTypes.machine_state → Set (α × MachineTypes.machine_state) × Bool}
    {s s1 : Structures_A.state Unit} {a : α}
    (h : (a, s1) ∈ (Structures_A.do_machine_op mop s).1) :
    ∃ ms', s1 = Structures_A.abstract_state.machine_state_update (fun _ => ms') s := by
  unfold Structures_A.do_machine_op at h
  simp only [holBind, Set.mem_ofPred_eq] at h
  rcases h with ⟨⟨ms, s0⟩, h0, ⟨⟨r, ms'⟩, s2⟩, hsel, ⟨_, s3⟩, hmod, hret⟩
  have hs0 := (w_holGets_mem _ h0).2; subst s0
  simp only [holSelectF, Set.mem_ofPred_eq] at hsel
  have hs2 : s2 = s := hsel.2; subst s2
  have hs3 : s3 = Structures_A.abstract_state.machine_state_update (fun _ => ms') s := w_holModify_mem hmod
  subst s3
  have hs1 := (w_holReturn_mem hret).2; subst s1
  exact ⟨ms', rfl⟩

private theorem w_doExtendedOp_mem
    {eop : Structures_A.state Deterministic_A.det_ext → Set (Unit × Structures_A.state Deterministic_A.det_ext) × Bool}
    {s s1 : Structures_A.state Unit} {u : Unit}
    (h : (u, s1) ∈ (Deterministic_A.do_extended_op eop s).1) :
    s1 = s := by
  unfold Deterministic_A.do_extended_op at h
  simp only [holBind, holGet, holSelectF, holCaseProd, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h
  rcases h with ⟨⟨ex, s0⟩, hs0, ⟨⟨_, es_p⟩, s2⟩, hsel, hmod⟩
  obtain ⟨_, hs0Eq⟩ := Prod.mk.inj hs0; subst s0
  have hs2 : s2 = s := hsel.2; subst s2
  have hs1 := w_holModify_mem hmod; subst s1
  rfl

private theorem w_getObject_mem {ptr : ObjRef} {ko : Structures_A.kernel_object}
    {s s1 : Structures_A.state Unit}
    (h : (ko, s1) ∈ (KHeap_A.get_object ptr s).1) :
    s1 = s ∧ s.kheap ptr = some ko := by
  unfold KHeap_A.get_object KHeap_A.read_object at h
  simp only [holFunApp] at h
  have ⟨h1, h2⟩ := w_holGetsThe_mem h
  exact ⟨h2, by simpa [holSwp] using h1⟩

private theorem w_setObject_mem {ptr : ObjRef} {obj : Structures_A.kernel_object}
    {s s1 : Structures_A.state Unit}
    (h : ((), s1) ∈ (KHeap_A.set_object ptr obj s).1) :
    s1 = Structures_A.abstract_state.kheap_update (fun _ => holFunUpd s.kheap ptr (some obj)) s := by
  unfold KHeap_A.set_object at h
  simp only [holBind, holKBind, holGet, holPut, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨_, s0⟩, h0, ⟨_, sa⟩, ha, ⟨_, sb⟩, hsb, _, hs1⟩
  have hs0 := (w_getObject_mem h0).1; subst s0
  have hsa := (w_holAssert_mem ha).2; subst sa
  obtain ⟨rfl, rfl⟩ := hsb
  exact hs1

private theorem w_threadGet_mem {α : Type} [Nonempty α] (f : Structures_A.tcb → α)
    {t : ObjRef} {v : α} {s s1 : Structures_A.state Unit}
    (h : (v, s1) ∈ (KHeap_A.thread_get f t s).1) :
    s1 = s ∧ ∃ tcb, s.kheap t = some (.TCB tcb) ∧ f tcb = v := by
  unfold KHeap_A.thread_get at h
  simp only [holBind, holFunApp, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨tcb, s0⟩, h0, hv, hs1⟩
  have ⟨hgt, hs0⟩ := w_holGetsThe_mem h0; subst s0
  subst s1
  unfold KHeap_A.get_tcb KHeap_A.read_object at hgt
  simp only [holSwp] at hgt
  cases hkh : s.kheap t with
  | none => simp [hkh, holCaseOption] at hgt
  | some ko =>
    cases ko with
    | TCB tcb' =>
      simp only [hkh, holCaseOption, Structures_A.case_kernel_object, Option.some.injEq] at hgt
      subst hgt; exact ⟨rfl, tcb', rfl, hv.symm⟩
    | _ => simp [hkh, holCaseOption, Structures_A.case_kernel_object] at hgt

private theorem w_getSchedContext_mem {scPtr : ObjRef} {sc : Structures_A.sched_context}
    {s s1 : Structures_A.state Unit}
    (h : (sc, s1) ∈ (KHeap_A.get_sched_context scPtr s).1) :
    s1 = s := by
  unfold KHeap_A.get_sched_context at h
  simp only [holBind, Set.mem_ofPred_eq] at h
  rcases h with ⟨⟨ko, s0⟩, h0, h1⟩
  have hs0 := (w_getObject_mem h0).1; subst s0
  cases ko with
  | SchedContext sc' n =>
    simp only [Structures_A.case_kernel_object] at h1
    exact (w_holReturn_mem h1).2
  | _ => simp [Structures_A.case_kernel_object, holFail] at h1

private theorem w_getCap_cnode0 {ptr : ObjRef} {cap : Structures_A.cap}
    {s s1 : Structures_A.state Unit} {c : Structures_A.cap}
    (hkh : s.kheap ptr = some (mkCNode0 cap))
    (h : (c, s1) ∈ (CSpaceAcc_A.get_cap (ptr, []) s).1) :
    c = cap ∧ s1 = s := by
  unfold CSpaceAcc_A.get_cap at h
  simp only [holCaseProd, holBind, Set.mem_ofPred_eq] at h
  rcases h with ⟨⟨obj, s0⟩, h0, ⟨caps, s0'⟩, h1, h2⟩
  have ⟨hs0, ho⟩ := w_getObject_mem h0; subst s0
  rw [hkh] at ho; injection ho with ho; subst ho
  unfold mkCNode0 at h1
  simp only [Structures_A.case_kernel_object, holBind, holKBind, Set.mem_ofPred_eq] at h1
  rcases h1 with ⟨⟨_, sa⟩, ha, hb⟩
  have hsa := (w_holAssert_mem ha).2; subst sa
  have ⟨hcaps, hs0'⟩ := w_holReturn_mem hb; subst s0'; subst caps
  dsimp only at h2
  simp only [↓reduceIte, holAssertOpt] at h2
  exact w_holReturn_mem h2

private theorem w_getCapP_cnode0 {ptr : ObjRef} {cap : Structures_A.cap}
    {s s1 : Structures_A.state Unit} {c : Structures_A.cap}
    (hkh : s.kheap ptr = some (mkCNode0 cap))
    (h : (c, s1) ∈ (get_cap_p (ptr, []) s).1) :
    c = cap ∧ s1 = s := by
  unfold get_cap_p at h
  simp only [holBind, Set.mem_ofPred_eq] at h
  rcases h with ⟨⟨obj, s0⟩, h0, ⟨caps, s0'⟩, h1, h2⟩
  have ⟨hs0, ho⟩ := w_getObject_mem h0; subst s0
  rw [hkh] at ho; injection ho with ho; subst ho
  unfold mkCNode0 at h1
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at h1
  rcases h1 with ⟨⟨_, sa⟩, ha, hb⟩
  have hsa := (w_holAssert_mem ha).2; subst sa
  have ⟨hcaps, hs0'⟩ := w_holReturn_mem hb; subst s0'; subst caps
  dsimp only at h2
  simp only [↓reduceIte, holAssertOpt] at h2
  exact w_holReturn_mem h2

/-! ## Shared Scheduler / Kernel Witness Invariant (`WitnessInv`) -/

private structure WitnessInv (s : Structures_A.state Unit) : Prop where
  cur_sc_eq : s.cur_sc = Machine_A.idle_sc_ptr
  cur_thread_eq : s.cur_thread = 0x1000#64
  idle_thread_eq : s.idle_thread = 0x1000#64
  release_queue_eq : s.release_queue = []
  ready_queues_eq : s.ready_queues = fun _ _ => []
  domain_idx_lt : s.domain_index + 1 < s.domain_list.length
  domain_start_lt : s.domain_start_index < s.domain_list.length
  sched_act_ok : s.scheduler_action = .resume_cur_thread ∨ s.scheduler_action = .choose_new_thread
  cur_vcpu_none : s.arch_state.arm_current_vcpu = none
  cur_fpu_none : s.arch_state.arm_current_fpu_owner = none
  tcb_inactive : ∃ tcb, s.kheap 0x1000#64 = some (.TCB tcb) ∧
    tcb.tcb_state = .Inactive ∧ tcb.tcb_sched_context = some Machine_A.idle_sc_ptr
  irq_timer : ∀ i, s.interrupt_states i = .IRQTimer

private theorem witnessInv_mk {s s' : Structures_A.state Unit} (h : WitnessInv s)
    (h1 : s'.cur_sc = s.cur_sc := by rfl) (h2 : s'.cur_thread = s.cur_thread := by rfl)
    (h3 : s'.idle_thread = s.idle_thread := by rfl) (h4 : s'.release_queue = s.release_queue := by rfl)
    (h5 : s'.ready_queues = s.ready_queues := by rfl) (h6 : s'.domain_index = s.domain_index := by rfl)
    (h7 : s'.domain_list = s.domain_list := by rfl) (h8 : s'.domain_start_index = s.domain_start_index := by rfl)
    (h9 : s'.scheduler_action = .resume_cur_thread ∨ s'.scheduler_action = .choose_new_thread := by exact h.sched_act_ok)
    (h10 : s'.arch_state = s.arch_state := by rfl) (h11 : s'.kheap = s.kheap := by rfl)
    (h12 : s'.interrupt_states = s.interrupt_states := by rfl) : WitnessInv s' where
  cur_sc_eq := h1.trans h.cur_sc_eq
  cur_thread_eq := h2.trans h.cur_thread_eq
  idle_thread_eq := h3.trans h.idle_thread_eq
  release_queue_eq := h4.trans h.release_queue_eq
  ready_queues_eq := h5.trans h.ready_queues_eq
  domain_idx_lt := by rw [h6, h7]; exact h.domain_idx_lt
  domain_start_lt := by rw [h8, h7]; exact h.domain_start_lt
  sched_act_ok := h9
  cur_vcpu_none := by rw [h10]; exact h.cur_vcpu_none
  cur_fpu_none := by rw [h10]; exact h.cur_fpu_none
  tcb_inactive := by rw [h11]; exact h.tcb_inactive
  irq_timer i := by rw [h12]; exact h.irq_timer i

private theorem witnessInv_not_schedulable {s : Structures_A.state Unit} (h : WitnessInv s) :
    KHeap_A.schedulable s.cur_thread s = false := by
  rcases h.tcb_inactive with ⟨tcb, htcb, hst, _⟩
  unfold KHeap_A.schedulable KHeap_A.tcbs_of_kh KHeap_A.tcb_of holOptPred holOptMap
  rw [h.cur_thread_eq]
  simp [htcb, Structures_A.case_kernel_object, hst, Structures_A.runnable, holConj]

private theorem witnessInv_not_runnable {s : Structures_A.state Unit} (h : WitnessInv s)
    {st : Structures_A.thread_state} {s1 : Structures_A.state Unit}
    (hm : (st, s1) ∈ (KHeap_A.get_thread_state s.cur_thread s).1) :
    st = .Inactive ∧ s1 = s := by
  unfold KHeap_A.get_thread_state at hm
  have ⟨hs1, tcb, htcb, hst⟩ := w_threadGet_mem _ hm
  rcases h.tcb_inactive with ⟨tcb0, htcb0, hst0, _⟩
  rw [h.cur_thread_eq] at htcb
  rw [htcb0] at htcb; injection htcb with h1; injection h1 with h2; subst h2
  exact ⟨hst.symm.trans hst0, hs1⟩

private theorem witnessInv_chargeBudgetSafe {s : Structures_A.state Unit} (h : WitnessInv s) (c : Ticks) :
    ChargeBudgetSafe c s :=
  fun hne => absurd h.cur_sc_eq hne

private theorem witnessInv_switchScSafe {s : Structures_A.state Unit}
    (hcur : s.cur_sc = Machine_A.idle_sc_ptr)
    (htcb : ∃ tcb, s.kheap s.cur_thread = some (.TCB tcb) ∧ tcb.tcb_sched_context = some Machine_A.idle_sc_ptr) :
    SwitchScSafe s := by
  intro csc s1 ct s2 scOpt s3 scp s4 sc' s5 u s6 rep s7 h1 h2 h3 h4 h5 h6 h7 _
  have ⟨hcsc, hs1⟩ := w_holGets_mem _ h1; subst csc; subst s1
  have ⟨hct, hs2⟩ := w_holGets_mem _ h2; subst ct; subst s2
  unfold KHeap_A.get_tcb_obj_ref at h3
  have ⟨hs3, tcb', htcb', hscEq⟩ := w_threadGet_mem _ h3; subst s3
  rcases htcb with ⟨tcb0, htcb0, hsc0⟩
  rw [htcb0] at htcb'; injection htcb' with h1'; injection h1' with h2'; subst h2'
  rw [hsc0] at hscEq; subst scOpt
  simp only [holAssertOpt] at h4
  have ⟨hscp, hs4⟩ := w_holReturn_mem h4; subst scp; subst s4
  have hs5 := w_getSchedContext_mem h5; subst s5
  simp only [hcur, holWhen, holNot, holEq, decide_true, Bool.not_true,
    Bool.false_eq_true, ite_false] at h6
  have hs6 := (w_holReturn_mem h6).2; subst s6
  have hs7 := (w_holGets_mem _ h7).2; subst s7
  exact fun _ hne _ => absurd hcur hne

private theorem witnessInv_awaken_eq {s s1 : Structures_A.state Unit}
    (hrq : s.release_queue = [])
    (h : ((), s1) ∈ (Schedule_A.awaken s).1) : s1 = s := by
  unfold Schedule_A.awaken holWhileLoop at h
  have hcond : holTheOpt (Schedule_A.read_release_q_non_empty_and_ready s) = false := by
    unfold Schedule_A.read_release_q_non_empty_and_ready
    simp [holOBind, holAsks, hrq, holEq, holIf_true, holOReturn, holTheOpt]
  simp only [Set.mem_ofPred_eq] at h
  cases h with
  | done _ => rfl
  | step hc _ _ => rw [hcond] at hc; cases hc

private theorem witnessInv_checkDomainTime {s s1 : Structures_A.state Unit}
    (h : WitnessInv s)
    (hm : ((), s1) ∈ (Schedule_A.check_domain_time s).1) : WitnessInv s1 := by
  unfold Schedule_A.check_domain_time at hm
  simp only [holBind, holFunApp, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨exp, s0⟩, h0, h1⟩
  have ⟨hexp, hs0⟩ := w_holGets_mem _ h0; subst exp; subst s0
  by_cases he : KHeap_A.is_cur_domain_expired s = true
  · simp only [he, holWhen, ite_true, holBind, holKBind, Set.mem_ofPred_eq] at h1
    rcases h1 with ⟨⟨_, sa⟩, hmod, hres⟩
    have hsa := w_holModify_mem hmod; subst sa
    unfold KHeap_A.reschedule_required at hres
    simp only [holBind, holKBind, Set.mem_ofPred_eq] at hres
    rcases hres with ⟨⟨act, sb⟩, hb, ⟨u, sc⟩, hc, hset⟩
    have ⟨hact, hsb⟩ := w_holGets_mem _ hb; subst act; subst sb
    have hsc : sc = Structures_A.abstract_state.reprogram_timer_update (fun _ => true) s := by
      rcases h.sched_act_ok with ha | ha
      · have hc' : (u, sc) ∈ (holReturn () (Structures_A.abstract_state.reprogram_timer_update (fun _ => true) s)).1 := by
          simpa [Structures_A.abstract_state.reprogram_timer_update, ha, Structures_A.case_scheduler_action] using hc
        exact (w_holReturn_mem hc').2
      · have hc' : (u, sc) ∈ (holReturn () (Structures_A.abstract_state.reprogram_timer_update (fun _ => true) s)).1 := by
          simpa [Structures_A.abstract_state.reprogram_timer_update, ha, Structures_A.case_scheduler_action] using hc
        exact (w_holReturn_mem hc').2
    subst sc
    unfold KHeap_A.set_scheduler_action at hset
    have hs1 := w_holModify_mem hset; subst s1
    exact witnessInv_mk h (h9 := Or.inr rfl)
  · have heF : KHeap_A.is_cur_domain_expired s = false := Bool.eq_false_iff.mpr he
    simp only [heF, holWhen, Bool.false_eq_true, ite_false] at h1
    have hs1 := (w_holReturn_mem h1).2; subst s1
    exact h

private theorem witnessInv_archPrepareNextDomain {s s1 : Structures_A.state Unit}
    (h : WitnessInv s)
    (hm : ((), s1) ∈ (Arch_A.arch_prepare_next_domain s).1) :
    s1.domain_index = s.domain_index ∧ s1.domain_list = s.domain_list ∧
    s1.domain_start_index = s.domain_start_index ∧ s1.cur_sc = s.cur_sc ∧
    s1.ready_queues = s.ready_queues ∧ s1.cur_thread = s.cur_thread ∧
    s1.idle_thread = s.idle_thread ∧ s1.kheap = s.kheap ∧
    s1.arch_state.arm_current_vcpu = none := by
  unfold Arch_A.arch_prepare_next_domain at hm
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨_, sa⟩, hva, hfb⟩
  have hsa : sa = s := by
    unfold VCPUAcc_A.vcpu_flush at hva
    simp only [holBind, holFunApp, Set.mem_ofPred_eq] at hva
    rcases hva with ⟨⟨cv, s0⟩, h0, h1⟩
    have ⟨hcv, hs0⟩ := w_holGets_mem _ h0; subst cv; subst s0
    simp only [holComp, h.cur_vcpu_none, holWhen, holNot, holEq, decide_true, Bool.not_true,
      Bool.false_eq_true, ite_false] at h1
    exact (w_holReturn_mem h1).2
  subst sa
  unfold FPU_A.switch_local_fpu_owner at hfb
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hfb
  rcases hfb with ⟨⟨fo, s0⟩, h0, ⟨_, s2⟩, h2, ⟨_, s3⟩, h3, ⟨_, s4⟩, h4, h5⟩
  have ⟨hfo, hs0⟩ := w_holGets_mem _ h0; subst fo; subst s0
  obtain ⟨ms2, hs2⟩ := w_doMachineOp_mem h2; subst s2
  simp only [holComp, h.cur_fpu_none, holMaybeM] at h3
  have hs3 := (w_holReturn_mem h3).2; subst s3
  simp only [holCaseOption] at h4
  obtain ⟨ms4, hs4⟩ := w_doMachineOp_mem h4; subst s4
  unfold FPU_A.set_arm_current_fpu_owner at h5
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at h5
  rcases h5 with ⟨⟨fo2, sa⟩, ha, ⟨_, sb⟩, hb, ⟨_, sc⟩, hc, hd⟩
  have ⟨hfo2, hsa⟩ := w_holGets_mem _ ha; subst fo2; subst sa
  simp only [holComp, Structures_A.abstract_state.machine_state_update, h.cur_fpu_none, holMaybeM] at hb
  have hsb := (w_holReturn_mem hb).2; subst sb
  have hsc := w_holModify_mem hc; subst sc
  simp only [holMaybeM] at hd
  have hs1 := (w_holReturn_mem hd).2; subst s1
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.cur_vcpu_none⟩

private theorem witnessInv_scheduleSafe {s : Structures_A.state Unit} (h : WitnessInv s) :
    ScheduleSafe s := by
  refine ⟨(fun t ht => by rw [h.release_queue_eq] at ht; cases ht), ?_⟩
  intro s1 hm1 s2 hm2
  have hs1 := witnessInv_awaken_eq h.release_queue_eq hm1; subst s1
  have h2 := witnessInv_checkDomainTime h hm2
  have hnotSched := witnessInv_not_schedulable h2
  refine ⟨?_, ?_, ?_⟩
  · intro _ s' hm' _ s'' hm''
    simp only [hnotSched, holWhen, Bool.false_eq_true, ite_false] at hm'
    have hs' := (w_holReturn_mem hm').2; subst s'
    have ⟨hdi, hdl, hds, _, _, _, _, _, _⟩ := witnessInv_archPrepareNextDomain h2 hm''
    exact ⟨by rw [hdi, hdl]; exact h2.domain_idx_lt, by rw [hds, hdl]; exact h2.domain_start_lt⟩
  · intro cand hsw
    rcases h2.sched_act_ok with h1 | h1 <;> rw [h1] at hsw <;> cases hsw
  · intro s3 hbranch
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, hm3⟩ | ⟨cand, hsw, _⟩
    · exact witnessInv_switchScSafe h2.cur_sc_eq
        (by rw [h2.cur_thread_eq]; rcases h2.tcb_inactive with ⟨tcb, ht, _, hsc⟩; exact ⟨tcb, ht, hsc⟩)
    · simp only [holBind, holKBind, hnotSched, holWhen, Bool.false_eq_true, ite_false,
        Set.mem_ofPred_eq] at hm3
      rcases hm3 with ⟨⟨_, s'⟩, hs', hscnt⟩
      have hs'eq := (w_holReturn_mem hs').2; subst s'
      unfold Schedule_A.schedule_choose_new_thread at hscnt
      simp only [holBind, holKBind, holFunApp, Set.mem_ofPred_eq] at hscnt
      rcases hscnt with ⟨⟨dt, sa⟩, ha, ⟨_, sb⟩, hb, ⟨_, sc⟩, hc, hd⟩
      have ⟨hdtEq, hsa⟩ := w_holGets_mem _ ha; subst dt; subst sa
      have hsb : sb.cur_sc = Machine_A.idle_sc_ptr ∧ sb.ready_queues = (fun _ _ => []) ∧
          sb.idle_thread = 0x1000#64 ∧ sb.kheap = s2.kheap ∧ sb.arch_state.arm_current_vcpu = none := by
        by_cases hdt : holEq s2.domain_time (HolZero.zeroVal (α := BitVec 64)) = true
        · simp only [holWhen, hdt, ite_true, holBind, holKBind, Set.mem_ofPred_eq] at hb
          rcases hb with ⟨⟨_, sx⟩, hx, hy⟩
          have ⟨_, _, _, hcsc, hrq, _, hit, hkh, hv⟩ := witnessInv_archPrepareNextDomain h2 hx
          unfold Schedule_A.next_domain at hy
          simp only [holBind, holKBind, Set.mem_ofPred_eq] at hy
          rcases hy with ⟨⟨_, sy⟩, hmod, hwrap⟩
          have hsy := w_holModify_mem hmod; subst sy
          simp only [holFunApp] at hwrap
          have hsbEq := w_doExtendedOp_mem hwrap
          subst sb
          exact ⟨hcsc.trans h2.cur_sc_eq, hrq.trans h2.ready_queues_eq, hit.trans h2.idle_thread_eq, hkh, hv⟩
        · have hdtF : holEq s2.domain_time (HolZero.zeroVal (α := BitVec 64)) = false := Bool.eq_false_iff.mpr hdt
          simp only [holWhen, hdtF, Bool.false_eq_true, ite_false] at hb
          have hsbEq := (w_holReturn_mem hb).2; subst sb
          exact ⟨h2.cur_sc_eq, h2.ready_queues_eq, h2.idle_thread_eq, rfl, h2.cur_vcpu_none⟩
      rcases hsb with ⟨hsb_sc, hsb_rq, hsb_it, hsb_kh, hsb_vcpu⟩
      unfold Schedule_A.choose_thread at hc
      simp only [holBind, Set.mem_ofPred_eq] at hc
      rcases hc with ⟨⟨d, s0⟩, h0, ⟨q, s1'⟩, h1, h2'⟩
      have ⟨hdEq, hs0⟩ := w_holGets_mem _ h0; subst d; subst s0
      have ⟨hqEq, hs1'⟩ := w_holGets_mem _ h1; subst q; subst s1'
      have hall : holAll (fun prio => holEq (sb.ready_queues sb.cur_domain prio) []) = true := by
        simp [hsb_rq, holAll, holEq]
      simp only [hall, holIf_true] at h2'
      unfold Schedule_A.switch_to_idle_thread at h2'
      simp only [holBind, holKBind, Set.mem_ofPred_eq] at h2'
      rcases h2' with ⟨⟨it, st0⟩, hit0, ⟨_, st1⟩, harch, hmod⟩
      have ⟨hitEq, hst0⟩ := w_holGets_mem _ hit0; subst it; subst st0
      have hst1 : st1.cur_sc = Machine_A.idle_sc_ptr ∧ st1.kheap = s2.kheap := by
        unfold Arch_A.arch_switch_to_idle_thread at harch
        simp only [holBind, holKBind, Set.mem_ofPred_eq] at harch
        rcases harch with ⟨⟨_, sv⟩, hv, hgv⟩
        have hsv : sv = sb := by
          unfold VCPUAcc_A.vcpu_switch at hv
          simp only [holCaseOption, holBind, Set.mem_ofPred_eq] at hv
          rcases hv with ⟨⟨cv, sv0⟩, hcv, hcv1⟩
          have ⟨hcvEq, hsv0⟩ := w_holGets_mem _ hcv; subst cv; subst sv0
          simp only [holComp, hsb_vcpu] at hcv1
          exact (w_holReturn_mem hcv1).2
        subst sv
        unfold ArchVSpace_A.set_global_user_vspace at hgv
        simp only [holBind, holFunApp, Set.mem_ofPred_eq] at hgv
        rcases hgv with ⟨⟨_, sv0⟩, hsv0, hmop⟩
        have hsv0' := (w_holGets_mem _ hsv0).2; subst sv0
        obtain ⟨_, hst1eq⟩ := w_doMachineOp_mem hmop; subst st1
        exact ⟨hsb_sc, hsb_kh⟩
      have hsc_eq := w_holModify_mem hmod; subst sc
      unfold KHeap_A.set_scheduler_action at hd
      have hs3_eq := w_holModify_mem hd; subst s3
      exact witnessInv_switchScSafe hst1.1 (by
        simp only [Structures_A.abstract_state.scheduler_action_update,
          Structures_A.abstract_state.cur_thread_update, hst1.2, hsb_it]
        rcases h2.tcb_inactive with ⟨tcb, ht, _, hsc⟩
        exact ⟨tcb, ht, hsc⟩)
    · rcases h2.sched_act_ok with h1 | h1 <;> rw [h1] at hsw <;> cases hsw

private theorem witnessInv_updateTimeStamp {s s1 : Structures_A.state Unit}
    (h : WitnessInv s)
    (hm : ((), s1) ∈ (KHeap_A.update_time_stamp s).1) : WitnessInv s1 := by
  unfold KHeap_A.update_time_stamp at hm
  simp only [holBind, holKBind, holFunApp, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨pt, s0⟩, h0, ⟨ct, sa⟩, ha, ⟨cons, sb⟩, hb, ⟨_, sc⟩, hc, ⟨_, sd⟩, hd, ⟨dt, se⟩, he, hf⟩
  have ⟨hpt, hs0⟩ := w_holGets_mem _ h0; subst pt; subst s0
  obtain ⟨_, hsa⟩ := w_doMachineOp_mem ha; subst sa
  have ⟨hcons, hsb⟩ := w_holReturn_mem hb; subst cons; subst sb
  have hsc := w_holModify_mem hc; subst sc
  have hsd := w_holModify_mem hd; subst sd
  have ⟨hdt, hse⟩ := w_holGets_mem _ he; subst dt; subst se
  by_cases hnd : holLt (HolOne.oneVal (α := Nat)) Kernel_Config.numDomains = true
  · simp only [holWhen, hnd, ite_true] at hf
    by_cases hle : holLe s.domain_time (HolAdd.addVal (HolSub.subVal ct s.cur_time) Structures_A.MIN_BUDGET) = true
    · simp only [Structures_A.abstract_state.consumed_time_update,
        Structures_A.abstract_state.cur_time_update,
        Structures_A.abstract_state.machine_state_update, hle, holIf_true] at hf
      have hs1 := w_holModify_mem hf; subst s1
      exact witnessInv_mk h
    · have hleF : holLe s.domain_time (HolAdd.addVal (HolSub.subVal ct s.cur_time) Structures_A.MIN_BUDGET) = false :=
        Bool.eq_false_iff.mpr hle
      simp only [Structures_A.abstract_state.consumed_time_update,
        Structures_A.abstract_state.cur_time_update,
        Structures_A.abstract_state.machine_state_update, hleF, holIf_false] at hf
      have hs1 := w_holModify_mem hf; subst s1
      exact witnessInv_mk h
  · have hndF : holLt (HolOne.oneVal (α := Nat)) Kernel_Config.numDomains = false := Bool.eq_false_iff.mpr hnd
    simp only [holWhen, hndF, Bool.false_eq_true, ite_false] at hf
    have hs1 := (w_holReturn_mem hf).2; subst s1
    exact witnessInv_mk h

private theorem witnessInv_chargeBudgetP {c : Ticks} {ct : Bool} {s s1 : Structures_A.state Unit}
    (h : WitnessInv s)
    (hm : ((), s1) ∈ (charge_budget_p c ct s).1) : WitnessInv s1 := by
  unfold charge_budget_p at hm
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨csc, s0⟩, h0, ⟨_, sa⟩, ha, ⟨_, sb⟩, hb, ⟨cur, sc⟩, hc, ⟨sched, sd⟩, hd, he⟩
  have ⟨hcsc, hs0⟩ := w_holGets_mem _ h0; subst csc; subst s0
  simp only [h.cur_sc_eq, holWhen, holNot, holEq, decide_true, Bool.not_true,
    Bool.false_eq_true, ite_false] at ha
  have hsa := (w_holReturn_mem ha).2; subst sa
  have hsb := w_holModify_mem hb; subst sb
  have hsbInv : WitnessInv (Structures_A.abstract_state.consumed_time_update (holK 0) s) :=
    witnessInv_mk h
  have ⟨hcur, hsc⟩ := w_holGets_mem _ hc; subst cur; subst sc
  have ⟨hsched, hsd⟩ := w_holGets_mem _ hd; subst sched; subst sd
  have hns : KHeap_A.schedulable (Structures_A.abstract_state.consumed_time_update (holK 0) s).cur_thread
      (Structures_A.abstract_state.consumed_time_update (holK 0) s) = false :=
    witnessInv_not_schedulable hsbInv
  simp only [hns, holWhen, Bool.false_eq_true, ite_false] at he
  have hs1 := (w_holReturn_mem he).2; subst s1
  exact hsbInv

private theorem witnessInv_checkBudgetP {b : Bool} {s s1 : Structures_A.state Unit}
    (h : WitnessInv s)
    (ha : (b, s1) ∈ (check_budget_p s).1) : WitnessInv s1 := by
  unfold check_budget_p at ha
  simp only [holBind, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨⟨_, s0⟩, h0, ⟨_, s2⟩, h2, ⟨suf, s3⟩, h3, h4⟩
  have hs0 := (w_holGets_mem _ h0).2; subst s0
  have hs2 := (w_holGets_mem _ h2).2; subst s2
  have hs3 : s3 = s := by
    unfold KHeap_A.get_sc_refill_sufficient at h3
    exact (w_holGetsThe_mem h3).2
  subst s3
  cases suf with
  | true =>
    simp only [ite_true, holBind, Set.mem_ofPred_eq] at h4
    rcases h4 with ⟨⟨_, s4⟩, h4a, h4b⟩
    have hs4 := (w_holGets_mem _ h4a).2; subst s4
    have hsa := (w_holReturn_mem h4b).2; subst s1; exact h
  | false =>
    simp only [Bool.false_eq_true, ite_false, holBind, holKBind, Set.mem_ofPred_eq] at h4
    rcases h4 with ⟨⟨_, s4⟩, h4a, ⟨_, s5⟩, h4b, h4c⟩
    have hs4 := (w_holGets_mem _ h4a).2; subst s4
    have hs5 := witnessInv_chargeBudgetP h h4b
    have hsa := (w_holReturn_mem h4c).2; subst s1; exact hs5

private theorem witnessInv_checkBudgetRestartP {b : Bool} {s s1 : Structures_A.state Unit}
    (h : WitnessInv s)
    (hm : (b, s1) ∈ (check_budget_restart_p s).1) : WitnessInv s1 := by
  unfold check_budget_restart_p at hm
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨res, sa⟩, ha, ⟨cur, sb⟩, hb, ⟨st, sc⟩, hc, ⟨_, sd⟩, hd, he⟩
  have haInv := witnessInv_checkBudgetP h ha
  have ⟨hcur, hsb⟩ := w_holGets_mem _ hb; subst cur; subst sb
  have ⟨hst, hsc⟩ := witnessInv_not_runnable haInv hc; subst st; subst sc
  simp only [Structures_A.runnable, holConj, Bool.and_false, holWhen, Bool.false_eq_true, ite_false] at hd
  have hsd := (w_holReturn_mem hd).2; subst sd
  have hs1 := (w_holReturn_mem he).2; subst s1
  exact haInv

private theorem witnessInv_handleYieldP {s s1 : Structures_A.state Unit}
    (h : WitnessInv s)
    (hm : ((), s1) ∈ (handle_yield_p s).1) : WitnessInv s1 := by
  unfold handle_yield_p at hm
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨csc, s0⟩, h0, ⟨sc, s2⟩, h2, ⟨cons, s3⟩, h3, ⟨head, s4⟩, h4, ⟨_, s5⟩, h5, h6⟩
  have ⟨hcsc, hs0⟩ := w_holGets_mem _ h0; subst csc; subst s0
  have hs2 := w_getSchedContext_mem h2; subst s2
  have hs3 := (w_holGets_mem _ h3).2; subst s3
  have hs4 : s4 = s := by
    unfold KHeap_A.get_refill_head at h4
    exact (w_holGetsThe_mem h4).2
  subst s4
  have h5Inv := witnessInv_chargeBudgetP h h5
  unfold KHeap_A.update_sched_context at h6
  simp only [holBind, Set.mem_ofPred_eq] at h6
  rcases h6 with ⟨⟨ko, s6⟩, h6a, h6b⟩
  have hs6 := (w_getObject_mem h6a).1; subst s6
  cases ko with
  | SchedContext sc' n =>
    simp only [Structures_A.case_kernel_object] at h6b
    have hs1 := w_setObject_mem h6b; subst s1
    have hne : (0x1000#64 : ObjRef) ≠ Machine_A.idle_sc_ptr := by
      unfold Machine_A.idle_sc_ptr Machine_A.pptr_base Platform.pptrBase; decide
    exact { h5Inv with
      tcb_inactive := by
        rcases h5Inv.tcb_inactive with ⟨tcb, htcb, hst, hsc⟩
        exact ⟨tcb, by simp [Structures_A.abstract_state.kheap_update, holFunUpd, h.cur_sc_eq, hne, htcb], hst, hsc⟩ }
  | _ => simp [Structures_A.case_kernel_object, holFail] at h6b

private theorem witnessInv_maybeHandleInterruptP {inK : Bool} {s s1 : Structures_A.state Unit}
    (h : WitnessInv s)
    (hm : ((), s1) ∈ (maybe_handle_interrupt_p inK s).1) : WitnessInv s1 := by
  unfold maybe_handle_interrupt_p at hm
  simp only [holBind, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨irqOpt, sa⟩, ha, hb⟩
  obtain ⟨ms, hsa⟩ := w_doMachineOp_mem ha; subst sa
  have haInv : WitnessInv (Structures_A.abstract_state.machine_state_update (fun _ => ms) s) :=
    witnessInv_mk h
  cases irqOpt with
  | none =>
    unfold ArchInterrupt_A.handle_spurious_irq at hb
    have hs1 := (w_holReturn_mem hb).2; subst s1; exact haInv
  | some irq =>
    unfold handle_interrupt_p at hb
    dsimp only at hb
    by_cases hgt : holLt (Platform.maxIRQ : BitVec 9) irq = true
    · simp only [hgt, ite_true] at hb
      obtain ⟨ms', hs1⟩ := w_doMachineOp_mem hb; subst s1
      exact witnessInv_mk haInv
    · rw [ite_eq_right hgt] at hb
      simp only [holBind, holKBind, Set.mem_ofPred_eq] at hb
      rcases hb with ⟨⟨st, sb⟩, hst, ⟨_, sc⟩, hbody, hack⟩
      have ⟨hstEq, hsb⟩ : st = .IRQTimer ∧
          sb = Structures_A.abstract_state.machine_state_update (fun _ => ms) s := by
        unfold KHeap_A.get_irq_state at hst
        obtain ⟨h1, h2⟩ := w_holGets_mem _ hst
        exact ⟨h1.trans (h.irq_timer irq), h2⟩
      subst st; subst sb
      simp only [holBind, holKBind, Set.mem_ofPred_eq] at hbody
      rcases hbody with ⟨⟨_, sd⟩, hd, hmod⟩
      obtain ⟨msd, hsd⟩ := w_doMachineOp_mem hd; subst sd
      have hsc := w_holModify_mem hmod; subst sc
      obtain ⟨mse, hs1⟩ := w_doMachineOp_mem hack; subst s1
      exact witnessInv_mk haInv

/-! ## Concrete Base State Satisfying `WitnessInv` -/

def kernelWitnessKheap : ObjRef → Option Structures_A.kernel_object
  | p =>
    if p = 0x1000#64 then some (.TCB (mkTcb .Inactive (some Machine_A.idle_sc_ptr)))
    else if p = Machine_A.idle_sc_ptr then some (.SchedContext baseSc 10)
    else none

def kernelWitnessState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  mkBaseState rH kernelWitnessKheap

private theorem kernelWitnessState_inv (rH : MachineTypes.machine_state_rest) :
    WitnessInv (kernelWitnessState rH) where
  cur_sc_eq := rfl
  cur_thread_eq := rfl
  idle_thread_eq := rfl
  release_queue_eq := rfl
  ready_queues_eq := rfl
  domain_idx_lt := by change 0 + 1 < 2; decide
  domain_start_lt := by change 0 < 2; decide
  sched_act_ok := Or.inl rfl
  cur_vcpu_none := rfl
  cur_fpu_none := rfl
  tcb_inactive := ⟨mkTcb .Inactive (some Machine_A.idle_sc_ptr),
    by simp [kernelWitnessState, mkBaseState, kernelWitnessKheap], rfl, rfl⟩
  irq_timer _ := rfl

/-! ## 1. `schedule_equiv_nonvacuous` -/

theorem schedule_equiv_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      ScheduleSafe sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) Eq
        (Schedule_A.schedule sH) (Fl4SpecA64.schedule sL) := by
  let sH := kernelWitnessState rH
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hsafe := witnessInv_scheduleSafe (kernelWitnessState_inv rH)
  exact ⟨sH, sL, hs, hsafe, schedule_equiv hc hop hs hsafe⟩

/-! ## 2 & 3. `callKernel_equiv_nonvacuous_syscall` & `callKernel_equiv_nonvacuous_interrupt` -/

theorem callKernel_equiv_nonvacuous_syscall
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      CallKernelSafe (.SyscallEvent .SysYield) sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) Eq
        (call_kernel_p (.SyscallEvent .SysYield) sH)
        (Fl4SpecA64.callKernel (embEvent (.SyscallEvent .SysYield)) sL) := by
  let sH := kernelWitnessState rH
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hinv := kernelWitnessState_inv rH
  have hnoInl : ∀ s1, (Sum.inl (), s1) ∉ (handle_event_p (.SyscallEvent .SysYield) sH).1 := by
    intro s1 hm
    unfold handle_event_p at hm
    simp only [holBindE, holLiftE, holLiftM, holBind, holKBind, holReturn,
      Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm
    rcases hm with ⟨⟨r1, sa⟩, ⟨⟨_, sa0⟩, _, h1⟩, hm2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    dsimp only at hm2
    rcases hm2 with ⟨⟨r2, sb⟩, ⟨⟨b, sb0⟩, _, h2⟩, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    dsimp only at h3
    cases b with
    | false =>
      simp only [holWhenE, Bool.false_eq_true, ite_false, holReturnOk, holReturn,
        Set.mem_singleton_iff, Prod.mk.injEq] at h3
      cases h3.1
    | true =>
      simp only [holWhenE, ite_true, Exceptions_A.without_preemption, holLiftE, holLiftM,
        holBind, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h3
      rcases h3 with ⟨⟨_, _⟩, _, h4⟩
      cases (Prod.mk.inj h4).1
  have hsafe : CallKernelSafe (.SyscallEvent .SysYield) sH := by
    refine ⟨⟨?_, ?_⟩, fun s1 hm => absurd hm (hnoInl s1), ?_⟩
    · intro s1 hm1
      exact witnessInv_chargeBudgetSafe (witnessInv_updateTimeStamp hinv hm1) _
    · intro s1 hm1 s2 hm2
      have h1 := witnessInv_updateTimeStamp hinv hm1
      have h2 := witnessInv_checkBudgetRestartP h1 hm2
      intro head s3 hm3
      have hs3 : s3 = s2 := by
        unfold KHeap_A.get_refill_head at hm3
        exact (w_holGetsThe_mem hm3).2
      subst s3
      exact witnessInv_chargeBudgetSafe h2 _
    · intro r s2 hm2
      simp only [holHandleE] at hm2
      rcases hm2 with ⟨⟨res, s1⟩, h1, h2⟩
      cases res with
      | inl e => cases e; exact absurd h1 (hnoInl s1)
      | inr v =>
        have hs2 := (w_holReturn_mem h2).2; subst s2
        unfold handle_event_p at h1
        simp only [holBindE, holLiftE, holLiftM, holBind, holKBind, holReturn,
          Set.mem_ofPred_eq, Set.mem_singleton_iff] at h1
        rcases h1 with ⟨⟨r1, sa⟩, ⟨⟨_, sa0⟩, hu, h1'⟩, h1b⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
        dsimp only at h1b
        rcases h1b with ⟨⟨r2, sb⟩, ⟨⟨b, sb0⟩, hcb, h2'⟩, h3⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
        dsimp only at h3
        have haInv := witnessInv_updateTimeStamp hinv hu
        have hbInv := witnessInv_checkBudgetRestartP haInv hcb
        cases b with
        | false =>
          simp only [holWhenE, Bool.false_eq_true, ite_false, holReturnOk, holReturn,
            Set.mem_singleton_iff, Prod.mk.injEq] at h3
          rw [h3.2]
          exact witnessInv_scheduleSafe hbInv
        | true =>
          simp only [holWhenE, ite_true, Exceptions_A.without_preemption, holLiftE, holLiftM,
            holBind, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h3
          rcases h3 with ⟨⟨_, sc⟩, hy, h4⟩
          rw [(Prod.mk.inj h4).2]
          exact witnessInv_scheduleSafe (witnessInv_handleYieldP hbInv hy)
  exact ⟨sH, sL, hs, hsafe, patched_callKernel_equiv hc hop (.SyscallEvent .SysYield) hs hsafe⟩

theorem callKernel_equiv_nonvacuous_interrupt
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      CallKernelSafe .Interrupt sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) Eq
        (call_kernel_p .Interrupt sH)
        (Fl4SpecA64.callKernel (embEvent .Interrupt) sL) := by
  let sH := kernelWitnessState rH
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hinv := kernelWitnessState_inv rH
  have hnoInl : ∀ s1, (Sum.inl (), s1) ∉ (handle_event_p .Interrupt sH).1 := by
    intro s1 hm
    unfold handle_event_p Exceptions_A.without_preemption at hm
    simp only [holLiftE, holLiftM, holBind, holReturn,
      Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm
    rcases hm with ⟨⟨_, _⟩, _, h1⟩
    cases (Prod.mk.inj h1).1
  have hsafe : CallKernelSafe .Interrupt sH := by
    refine ⟨⟨fun s1 hm1 => witnessInv_chargeBudgetSafe (witnessInv_updateTimeStamp hinv hm1) _, trivial⟩,
      fun s1 hm => absurd hm (hnoInl s1), ?_⟩
    intro r s2 hm2
    simp only [holHandleE] at hm2
    rcases hm2 with ⟨⟨res, s1⟩, h1, h2⟩
    cases res with
    | inl e => cases e; exact absurd h1 (hnoInl s1)
    | inr v =>
      have hs2 := (w_holReturn_mem h2).2; subst s2
      unfold handle_event_p Exceptions_A.without_preemption at h1
      simp only [holLiftE, holLiftM, holBind, holKBind, holReturn,
        Set.mem_ofPred_eq, Set.mem_singleton_iff] at h1
      rcases h1 with ⟨⟨_, sc⟩, ⟨⟨_, sa⟩, hu, ⟨_, sb⟩, hcb, hm⟩, h3⟩
      rw [(Prod.mk.inj h3).2]
      have haInv := witnessInv_updateTimeStamp hinv hu
      have hbInv := witnessInv_checkBudgetP haInv hcb
      exact witnessInv_scheduleSafe (witnessInv_maybeHandleInterruptP hbInv hm)
  exact ⟨sH, sL, hs, hsafe, patched_callKernel_equiv hc hop .Interrupt hs hsafe⟩

/-! ## 4 & 5. `performPgInvUnmap_equiv_direct_nonvacuous` & `performPtInvUnmap_equiv_direct_nonvacuous` -/

def unmapFrameCap : Arch_Structs_A.arch_cap :=
  .FrameCap 0x2000#64 VMRights_A.vm_read_write .ARMSmallPage false none

def unmapPtCap : Arch_Structs_A.arch_cap :=
  .PageTableCap 0x4000#64 .NormalPT_T none

theorem performPgInvUnmap_equiv_direct_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      NonExtTcbSlot (0x3000#64, []).2 ∧
      PgUnmapSlotSafeDirect unmapFrameCap (0x3000#64, []) sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) Eq
        (Arch_A.perform_pg_inv_unmap unmapFrameCap (0x3000#64, []) sH)
        (Fl4SpecA64.performPgInvUnmap (embArchCap unmapFrameCap) (0x3000#64, []) sL) := by
  let sH := mkBaseState rH (fun p => if p = 0x3000#64 then some (mkCNode0 (.ArchObjectCap unmapFrameCap)) else none)
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hct : NonExtTcbSlot (0x3000#64, []).2 := ⟨by decide, by decide⟩
  have hsafe : PgUnmapSlotSafeDirect unmapFrameCap (0x3000#64, []) sH := by
    intro c s2 hm
    have ⟨hc, _⟩ := w_getCap_cnode0 (cap := .ArchObjectCap unmapFrameCap) (by simp [sH, mkBaseState]) hm
    subst c
    exact ⟨by simp [Structures_A.cap.is_ArchObjectCap, holEx, holEq],
      Or.inl (by simp [Structures_A.cap.the_arch_cap, Structures_A.case_cap, unmapFrameCap,
        Arch_Structs_A.arch_cap.is_FrameCap, holEx, holEq])⟩
  exact ⟨sH, sL, hs, hct, hsafe, performPgInvUnmap_equiv_direct hop unmapFrameCap (0x3000#64, []) hct hs hsafe⟩

theorem performPtInvUnmap_equiv_direct_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      NonExtTcbSlot (0x3000#64, []).2 ∧
      PtUnmapSlotSafeDirect unmapPtCap (0x3000#64, []) sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) Eq
        (Arch_A.perform_pt_inv_unmap unmapPtCap (0x3000#64, []) sH)
        (Fl4SpecA64.performPtInvUnmap (embArchCap unmapPtCap) (0x3000#64, []) sL) := by
  let sH := mkBaseState rH (fun p => if p = 0x3000#64 then some (mkCNode0 (.ArchObjectCap unmapPtCap)) else none)
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hct : NonExtTcbSlot (0x3000#64, []).2 := ⟨by decide, by decide⟩
  have hsafe : PtUnmapSlotSafeDirect unmapPtCap (0x3000#64, []) sH := by
    intro c s2 hm
    have ⟨hc, _⟩ := w_getCap_cnode0 (cap := .ArchObjectCap unmapPtCap) (by simp [sH, mkBaseState]) hm
    subst c
    exact ⟨by simp [Structures_A.cap.is_ArchObjectCap, holEx, holEq],
      Or.inr (by simp [Structures_A.cap.the_arch_cap, Structures_A.case_cap, unmapPtCap,
        Arch_Structs_A.arch_cap.is_PageTableCap, holEx, holEq])⟩
  exact ⟨sH, sL, hs, hct, hsafe, performPtInvUnmap_equiv_direct hop unmapPtCap (0x3000#64, []) hct hs hsafe⟩

/-! ## 6. `invokeTcb_equiv_nonvacuous` (with `some (newCap, srcSlot)`) -/

def tcbWitnessInv : Invocations_A.tcb_invocation :=
  .ThreadControlSched 0x1000#64 (0x3000#64, [])
    (some (.CNodeCap 0x6000#64 0 [], (0x3000#64, []))) none none none

private theorem recDel_nullSlot_finalise_eq {slot : CslotPtr} {s : Structures_A.state Unit}
    (hnull : get_cap_p slot s = ({(.NullCap, s)}, false))
    (r : CSpace_A.rec_del_call × Structures_A.state Unit →
      Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state Unit) × Bool) :
    rec_del_step_p r (.FinaliseSlotCall slot true) s = ({(Sum.inr (true, .NullCap), s)}, false) := by
  unfold rec_del_step_p Exceptions_A.without_preemption
  simp only [holBindE, holLiftE, holLiftM, holBind, holReturnOk, hnull]
  apply Prod.ext
  · ext ⟨x, s'⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, sa⟩, ⟨⟨c, sc⟩, ⟨rfl, rfl⟩, hret⟩, h⟩
      obtain ⟨rfl, rfl⟩ := w_holReturn_mem hret
      simp only [holEq, decide_true, holIf_true] at h
      exact w_holReturn_mem h
    · rintro ⟨hx, hs'⟩
      subst x; subst s'
      exact ⟨(Sum.inr .NullCap, s), ⟨(.NullCap, s), rfl, by simp [holReturn]⟩,
        by simp [holEq, holIf_true, holReturn]⟩
  · simp [holEq, holIf_true, holReturn]

private theorem recDel_nullSlot_dom {slot : CslotPtr} {s : Structures_A.state Unit}
    (hnull : get_cap_p slot s = ({(.NullCap, s)}, false)) :
    RecDelDom (.CTEDeleteCall slot true) s := by
  let yFin : Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state Unit) × Bool :=
    ({(Sum.inr (true, .NullCap), s)}, false)
  let r0 : CSpace_A.rec_del_call × Structures_A.state Unit →
      Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state Unit) × Bool :=
    fun _ => yFin
  have hcapEq : ∀ cap st, (Sum.inr cap, st) ∈ (Exceptions_A.without_preemption (get_cap_p slot) s).1 →
      cap = .NullCap := by
    intro cap st hm
    simp only [Exceptions_A.without_preemption, holLiftE, holLiftM, holBind, hnull,
      Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm
    rcases hm with ⟨⟨c, sc⟩, hcs, hret⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcs
    have h1 := (w_holReturn_mem hret).1
    injection h1
  have hfin : RecDelPGraph (.FinaliseSlotCall slot true, s) yFin := by
    have hstep : RecDelPGraph (.FinaliseSlotCall slot true, s)
        (rec_del_step_p r0 (.FinaliseSlotCall slot true) s) := by
      refine RecDelPGraph.finaliseSlot
        (fun cap st _ _ _ _ _ hm hne => absurd (hcapEq cap st hm) hne)
        (fun cap st _ _ _ _ _ _ _ hm hne => absurd (hcapEq cap st hm) hne)
        (fun cap st _ _ _ _ _ _ _ _ _ _ _ hm hne => absurd (hcapEq cap st hm) hne)
    rwa [recDel_nullSlot_finalise_eq hnull r0] at hstep
  have hfinUniq : ∀ y, RecDelPGraph (.FinaliseSlotCall slot true, s) y → y = yFin := by
    intro y hy
    cases hy with
    | finaliseSlot => exact recDel_nullSlot_finalise_eq hnull _
  have hbindE_congr : ∀ {f g : Structures_A.state Unit →
      Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state Unit) × Bool}
      {k : (Bool × Structures_A.cap) → Structures_A.state Unit →
        Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state Unit) × Bool},
      f s = g s → holBindE f k s = holBindE g k s := by
    intro f g k hfg
    unfold holBindE holBind
    simp only [hfg]
  refine ⟨rec_del_step_p r0 (.CTEDeleteCall slot true) s, RecDelPGraph.cteDelete hfin, ?_⟩
  intro y hy
  cases hy with
  | cteDelete hsub =>
    rename_i r
    dsimp only [rec_del_step_p]
    exact hbindE_congr
      (f := fun s => r (.FinaliseSlotCall slot true, s))
      (g := fun s => r0 (.FinaliseSlotCall slot true, s))
      (hfinUniq _ hsub)

theorem invokeTcb_equiv_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      InvokeTcbSafe tcbWitnessInv sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) (SumExceptRel Eq Eq)
        (invoke_tcb_p tcbWitnessInv sH)
        (Fl4SpecA64.invokeTcb (embTcbInv tcbWitnessInv) sL) := by
  let sH := mkBaseState rH (fun p =>
    if p = 0x1000#64 then some (.TCB (mkTcb .Inactive (some Machine_A.idle_sc_ptr)))
    else if p = 0x3000#64 then some (mkCNode0 (.CNodeCap 0x6000#64 0 []))
    else none)
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hgetNull : get_cap_p (0x1000#64, Structures_A.tcb_cnode_index 3) sH = ({(.NullCap, sH)}, false) := by
    have htcb : sH.kheap 0x1000#64 = some (.TCB (mkTcb .Inactive (some Machine_A.idle_sc_ptr))) := by
      simp [sH, mkBaseState]
    have hslot : Patched.tcb_cnode_map (mkTcb .Inactive (some Machine_A.idle_sc_ptr))
        (Structures_A.tcb_cnode_index 3) = some .NullCap := by
      have h36 : Structures_A.tcb_cnode_index 3 ≠ Structures_A.tcb_cnode_index 6 := by
        rw [← tcbCnodeIndex_eq 3, ← tcbCnodeIndex_eq 6]; decide
      have h35 : Structures_A.tcb_cnode_index 3 ≠ Structures_A.tcb_cnode_index 5 := by
        rw [← tcbCnodeIndex_eq 3, ← tcbCnodeIndex_eq 5]; decide
      have h34 : Structures_A.tcb_cnode_index 3 ≠ Structures_A.tcb_cnode_index 4 := by
        rw [← tcbCnodeIndex_eq 3, ← tcbCnodeIndex_eq 4]; decide
      unfold Patched.tcb_cnode_map Structures_A.tcb_cnode_map
      simp [HolNumeral.ofNatVal, holFunUpd, Function.update, mkTcb, h36, h35, h34]
    have hgetObj : KHeap_A.get_object 0x1000#64 sH =
        ({(.TCB (mkTcb .Inactive (some Machine_A.idle_sc_ptr)), sH)}, false) := by
      unfold KHeap_A.get_object KHeap_A.read_object
      simp [holFunApp, holGetsThe, holSwp, htcb, holAssertOpt, holReturn]
    unfold get_cap_p
    simp only [holBind, hgetObj]
    apply Prod.ext
    · ext ⟨c, s'⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨obj, s0⟩, h0, ⟨caps, s1⟩, h1, h2⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
        obtain ⟨rfl, rfl⟩ := w_holReturn_mem h1
        simp only [hslot, holAssertOpt] at h2
        exact w_holReturn_mem h2
      · rintro ⟨hc', hs'⟩
        subst c; subst s'
        exact ⟨(.TCB (mkTcb .Inactive (some Machine_A.idle_sc_ptr)), sH), rfl,
          (Patched.tcb_cnode_map (mkTcb .Inactive (some Machine_A.idle_sc_ptr)), sH),
          by simp [holReturn], by simp [hslot, holAssertOpt, holReturn]⟩
    · simp [holReturn, hslot, holAssertOpt]
  have hsafe : InvokeTcbSafe tcbWitnessInv sH := by
    refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, recDel_nullSlot_dom hgetNull, ?_⟩
    intro s1 _ srcCap _ _
    simp [DeriveSrcValid]
  exact ⟨sH, sL, hs, hsafe, patched_invokeTcb_equiv hop hc tcbWitnessInv hs hsafe⟩

/-! ## 7. `invokeIrqControl_equiv_nonvacuous` -/

def irqCtrlWitnessInv : Invocations_A.irq_control_invocation :=
  .IRQControl 0#9 (0x3000#64, []) (0x4000#64, [])

theorem invokeIrqControl_equiv_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      InvokeIrqControlSafe irqCtrlWitnessInv sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) (SumExceptRel Eq Eq)
        (invoke_irq_control_p irqCtrlWitnessInv sH)
        (Fl4SpecA64.invokeIrqControl (embIrqControlInv irqCtrlWitnessInv) sL) := by
  let sH := mkBaseState rH (fun p =>
    if p = 0x3000#64 then some (mkCNode0 .NullCap)
    else if p = 0x4000#64 then some (mkCNode0 .IRQControlCap)
    else none)
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hsafe : InvokeIrqControlSafe irqCtrlWitnessInv sH :=
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun _ _ _ _ _ => by simp [DeriveSrcValid]⟩
  exact ⟨sH, sL, hs, hsafe, patched_invokeIrqControl_equiv hop irqCtrlWitnessInv hs hsafe⟩

/-! ## 8. `invokeIrqHandler_setIrqHandler_equiv_nonvacuous` -/

def irqHandlerWitnessInv : Invocations_A.irq_handler_invocation :=
  .SetIRQHandler 0#9 (.NotificationCap 0x5000#64 0#64 ∅) (0x3000#64, [])

theorem invokeIrqHandler_setIrqHandler_equiv_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (hc : ConfigRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      InvokeIrqHandlerSafe irqHandlerWitnessInv sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) Eq
        (invoke_irq_handler_p irqHandlerWitnessInv sH)
        (Fl4SpecA64.invokeIrqHandler (embIrqHandlerInv irqHandlerWitnessInv) sL) := by
  let sH := mkBaseState rH (fun p =>
    if p = 0x3000#64 then some (mkCNode0 (.NotificationCap 0x5000#64 0#64 ∅))
    else if p = 0x4000#64 then some (mkCNode0 .NullCap)
    else none)
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hsafe : InvokeIrqHandlerSafe irqHandlerWitnessInv sH := by
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    intro s2 hm2 srcCap s3 hm3
    have hs2 : s2 = sH := by
      unfold cap_delete_one_p at hm2
      simp only [holBind, Set.mem_ofPred_eq] at hm2
      rcases hm2 with ⟨⟨c, s1⟩, h1, h2⟩
      have hkh4 : sH.kheap 0x4000#64 = some (mkCNode0 .NullCap) := by simp [sH, mkBaseState]
      have ⟨hcEq, hs1Eq⟩ := w_getCapP_cnode0 hkh4 h1
      subst c; subst s1
      simp only [holUnless, holEq, decide_true, ite_true] at h2
      exact (w_holReturn_mem h2).2
    subst s2
    have hkh3 : sH.kheap 0x3000#64 = some (mkCNode0 (.NotificationCap 0x5000#64 0#64 ∅)) := by
      simp [sH, mkBaseState]
    have ⟨hcapEq, _⟩ := w_getCapP_cnode0 hkh3 hm3
    subst srcCap
    simp [DeriveSrcValid]
  exact ⟨sH, sL, hs, hsafe, patched_invokeIrqHandler_equiv hop hc irqHandlerWitnessInv hs hsafe⟩

/-! ## 9 & 10. `archPerformInvocation_makePool_equiv_nonvacuous` & `archPerformInvocation_pageUnmap_equiv_nonvacuous` -/

def makePoolWitnessInv : ArchInvocation_A.arch_invocation :=
  .InvokeASIDControl (.MakePool 0x6000#64 (0x3000#64, []) (0x4000#64, []) 0#16)

def pageUnmapWitnessInv : ArchInvocation_A.arch_invocation :=
  .InvokePage (.PageUnmap unmapFrameCap (0x3000#64, []))

theorem archPerformInvocation_makePool_equiv_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      ArchPerformSafe makePoolWitnessInv sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) (SumExceptRel Eq Eq)
        (arch_perform_invocation_p makePoolWitnessInv sH)
        (Fl4SpecA64.archPerformInvocation (embArchInv makePoolWitnessInv) sL) := by
  let sH := mkBaseState rH (fun p =>
    if p = 0x3000#64 then some (mkCNode0 .NullCap)
    else if p = 0x4000#64 then some (mkCNode0 (.UntypedCap false 0x6000#64 12 0))
    else none)
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hsafe : ArchPerformSafe makePoolWitnessInv sH :=
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, fun _ _ _ _ _ _ => by simp [DeriveSrcValid]⟩
  exact ⟨sH, sL, hs, hsafe, patched_archPerformInvocation_equiv hc hop makePoolWitnessInv hs hsafe⟩

theorem archPerformInvocation_pageUnmap_equiv_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      ArchPerformSafe pageUnmapWitnessInv sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) (SumExceptRel Eq Eq)
        (arch_perform_invocation_p pageUnmapWitnessInv sH)
        (Fl4SpecA64.archPerformInvocation (embArchInv pageUnmapWitnessInv) sL) := by
  let sH := mkBaseState rH (fun p => if p = 0x3000#64 then some (mkCNode0 (.ArchObjectCap unmapFrameCap)) else none)
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hsafe : ArchPerformSafe pageUnmapWitnessInv sH := by
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    intro c s2 hm
    have ⟨hcEq, _⟩ := w_getCapP_cnode0 (cap := .ArchObjectCap unmapFrameCap) (by simp [sH, mkBaseState]) hm
    subst c
    exact ⟨by simp [Structures_A.cap.is_ArchObjectCap, holEx, holEq],
      Or.inl (by simp [Structures_A.cap.the_arch_cap, Structures_A.case_cap, unmapFrameCap,
        Arch_Structs_A.arch_cap.is_FrameCap, holEx, holEq])⟩
  exact ⟨sH, sL, hs, hsafe, patched_archPerformInvocation_equiv hc hop pageUnmapWitnessInv hs hsafe⟩

/-! ## 11. `doReplyTransfer_equiv_nonvacuous` -/

private def replyRecvNoSc (recv : ObjRef) (s : Structures_A.state Unit) : Prop :=
  ∃ tcb, s.kheap recv = some (.TCB tcb) ∧ tcb.tcb_sched_context = none

private theorem asUser_preserves_recvNoSc {t recv : ObjRef} {α : Type} [Nonempty α]
    {f : MachineOps.user_context → Set (α × MachineOps.user_context) × Bool}
    {s s1 : Structures_A.state Unit} {a : α}
    (h : replyRecvNoSc recv s)
    (hm : (a, s1) ∈ (KHeap_A.as_user t f s).1) : replyRecvNoSc recv s1 := by
  unfold KHeap_A.as_user at hm
  simp only [holBind, holFunApp, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨tcb0, s0⟩, hgt, ⟨uc, sa⟩, huc, ⟨⟨a', uc'⟩, sb⟩, hsel, hrest⟩
  have ⟨hgtEq, hs0⟩ := w_holGetsThe_mem hgt; subst s0
  have hsa := (w_holReturn_mem huc).2; subst sa
  simp only [holSelectF, Set.mem_ofPred_eq] at hsel
  have hsb : sb = s := hsel.2; subst sb
  simp only [holCaseProd, holBind, holKBind, Set.mem_ofPred_eq] at hrest
  rcases hrest with ⟨⟨ntcb, sc⟩, hnt, ⟨_, sd⟩, hso, hret⟩
  have ⟨hntEq, hsc⟩ := w_holReturn_mem hnt; subst ntcb; subst sc
  have hsd := w_setObject_mem hso; subst sd
  have hs1 := (w_holReturn_mem hret).2; subst s1
  rcases h with ⟨tcb, htcb, hsc⟩
  by_cases htr : recv = t
  · subst htr
    unfold KHeap_A.get_tcb KHeap_A.read_object at hgtEq
    simp only [holSwp, htcb, holCaseOption, Structures_A.case_kernel_object, Option.some.injEq] at hgtEq
    subst hgtEq
    exact ⟨Structures_A.tcb.tcb_arch_update (fun _ => Arch_Structs_A.arch_tcb_context_set uc' tcb.tcb_arch) tcb,
      by simp [Structures_A.abstract_state.kheap_update, holFunUpd], hsc⟩
  · exact ⟨tcb, by simp [Structures_A.abstract_state.kheap_update, holFunUpd, htr, htcb], hsc⟩

private theorem mapM_preserves_inv {σ α β : Type} [Nonempty α] [Nonempty β]
    (P : σ → Prop) (f : α → HolNonDet σ β)
    (hf : ∀ x s a s1, P s → (a, s1) ∈ (f x s).1 → P s1)
    (xs : List α) : ∀ {s s1 : σ} {ys : List β}, P s → (ys, s1) ∈ (holMapM f xs s).1 → P s1 := by
  induction xs with
  | nil =>
    intro s s1 ys hp hm
    simp only [holMapM, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ hp
  | cons x xs ih =>
    intro s s1 ys hp hm
    simp only [holMapM, holBind, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨⟨a, sa⟩, ha, ⟨as, sb⟩, hb, _, hs1⟩
    subst s1
    exact ih (hf x s a sa hp ha) hb

private theorem w_getReply_mem {ptr : ObjRef} {r : Structures_A.reply} {s s1 : Structures_A.state Unit}
    (hm : (r, s1) ∈ (KHeap_A.get_simple_ko Structures_A.kernel_object.Reply ptr s).1) :
    s1 = s ∧ s.kheap ptr = some (.Reply r) := by
  unfold KHeap_A.get_simple_ko at hm
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨ko, s0⟩, h0, ⟨_, sa⟩, ha, h1⟩
  have ⟨hs0, hkh⟩ := w_getObject_mem h0; subst s0
  have hsa := (w_holAssert_mem ha).2; subst sa
  dsimp only at h1
  cases hko : ko with
  | Reply r' =>
    have hpinv : Lib.partial_inv Structures_A.kernel_object.Reply (.Reply r') = some r' := by
      unfold Lib.partial_inv
      have hex' : ∃! y, holEq (Structures_A.kernel_object.Reply y) (.Reply r') = true :=
        ⟨r', by simp [holEq], fun y hy => by simp only [holEq, decide_eq_true_eq] at hy; injection hy⟩
      have hex : holEx1 (fun y => holEq (Structures_A.kernel_object.Reply y) (.Reply r')) = true := by
        simp [holEx1, holEq]
      have hthe : holThe (fun y => holEq (Structures_A.kernel_object.Reply y) (.Reply r')) = r' := by
        unfold holThe; rw [dite_eq_left hex']
        exact ((Classical.choose_spec hex').2 r' (by simp [holEq])).symm
      simp [hex, hthe, holIf_true]
    rw [hko, hpinv] at h1
    simp only [holCaseOption] at h1
    have ⟨hr, hs1⟩ := w_holReturn_mem h1
    exact ⟨hs1, by rw [hkh, hko, hr]⟩
  | _ =>
    have hpinv : Lib.partial_inv Structures_A.kernel_object.Reply ko = none := by
      unfold Lib.partial_inv
      have hex : holEx1 (fun y => holEq (Structures_A.kernel_object.Reply y) ko) = false := by
        simp only [holEx1, decide_eq_false_iff_not]
        rintro ⟨y, hy, _⟩; subst hko; simp [holEq] at hy
      simp [hex, holIf_false]
    rw [hpinv] at h1
    simp [holCaseOption, holFail] at h1

private theorem w_setThreadState_kheap {t : ObjRef} {st : Structures_A.thread_state}
    {s s1 : Structures_A.state Unit}
    (hm : ((), s1) ∈ (KHeap_A.set_thread_state t st s).1) :
    (∀ q, q ≠ t → s1.kheap q = s.kheap q) ∧
    (∀ tcb, s.kheap t = some (.TCB tcb) →
      s1.kheap t = some (.TCB (Structures_A.tcb.tcb_state_update (fun _ => st) tcb))) := by
  unfold KHeap_A.set_thread_state at hm
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨_, sb⟩, hts, hact⟩
  unfold KHeap_A.thread_set at hts
  simp only [holBind, holFunApp, Set.mem_ofPred_eq] at hts
  rcases hts with ⟨⟨tcb0, s0⟩, h0, hso⟩
  have ⟨hgtEq, hs0⟩ := w_holGetsThe_mem h0; subst s0
  have hsb := w_setObject_mem hso; subst sb
  have hs1k : s1.kheap = (Structures_A.abstract_state.kheap_update
      (fun _ => holFunUpd s.kheap t (some (.TCB (Structures_A.tcb.tcb_state_update (fun _ => st) tcb0)))) s).kheap := by
    unfold KHeap_A.set_thread_state_act at hact
    simp only [holBind, holFunApp, Set.mem_ofPred_eq] at hact
    rcases hact with ⟨⟨cur, sa⟩, ha, ⟨act, sb'⟩, hb, ⟨sched, sc⟩, hc, hd⟩
    have hsa := (w_holGets_mem _ ha).2; subst sa
    have hsb' := (w_holGets_mem _ hb).2; subst sb'
    have hsc := (w_holGets_mem _ hc).2; subst sc
    by_cases hw : holConj (holEq t cur) (holConj (holEq act .resume_cur_thread) (holNot sched)) = true
    · simp only [holWhen, hw, ite_true] at hd
      unfold KHeap_A.set_scheduler_action at hd
      have hs1 := w_holModify_mem hd; subst s1; rfl
    · have hwF : holConj (holEq t cur) (holConj (holEq act .resume_cur_thread) (holNot sched)) = false :=
        Bool.eq_false_iff.mpr hw
      simp only [holWhen, hwF, Bool.false_eq_true, ite_false] at hd
      have hs1 := (w_holReturn_mem hd).2; subst s1; rfl
  refine ⟨fun q hq => by rw [hs1k]; simp [Structures_A.abstract_state.kheap_update, holFunUpd, hq], ?_⟩
  intro tcb htcb
  unfold KHeap_A.get_tcb KHeap_A.read_object at hgtEq
  simp only [holSwp, htcb, holCaseOption, Structures_A.case_kernel_object, Option.some.injEq] at hgtEq
  subst hgtEq
  rw [hs1k]
  simp [Structures_A.abstract_state.kheap_update, holFunUpd]

private theorem w_replyRemove_kheap {caller rptr : ObjRef} {s s1 : Structures_A.state Unit}
    (hne : caller ≠ rptr)
    (hnoSc : ∀ p sc n, s.kheap p = some (.SchedContext sc n) → rptr ∉ sc.sc_replies)
    (hm : ((), s1) ∈ (IpcCancel_A.reply_remove caller rptr s).1) :
    (∀ q, q ≠ rptr → q ≠ caller → s1.kheap q = s.kheap q) ∧
    (∀ tcb, s.kheap caller = some (.TCB tcb) →
      s1.kheap caller = some (.TCB (Structures_A.tcb.tcb_state_update (fun _ => .Inactive) tcb))) := by
  have hscNone : IpcCancel_A.sc_with_reply rptr s = none := by
    unfold IpcCancel_A.sc_with_reply Lib.partial_inv
    have hno : holEx1 (fun sc_ptr => holEq
        (holEx fun sc => holEx fun n => holConj (holEq (s.kheap sc_ptr) (some (.SchedContext sc n)))
          (holMember rptr (holListSet sc.sc_replies))) true) = false := by
      simp only [holEx1, decide_eq_false_iff_not]
      rintro ⟨p, hp, _⟩
      simp only [holEq_eq_true, holEx_eq_true, holConj_eq_true, holMember_eq_true, holListSet] at hp
      rcases hp with ⟨sc, n, hkh, hmem⟩
      exact hnoSc p sc n hkh hmem
    rw [hno, holIf_false]
  unfold IpcCancel_A.reply_remove at hm
  simp only [holBind, holKBind, holFunApp, Set.mem_ofPred_eq] at hm
  rcases hm with ⟨⟨_, sa⟩, ha, ⟨_, sb⟩, hb, ⟨ro, sc⟩, hc, ⟨_, sd⟩, hd, hunlink⟩
  have hsa := (w_getReply_mem ha).1; subst sa
  have hsb := (w_holAssert_mem hb).2; subst sb
  have ⟨hro, hsc⟩ := w_holGets_mem _ hc; subst ro; subst sc
  rw [hscNone] at hd
  simp only [holCaseOption] at hd
  have hsd := (w_holReturn_mem hd).2; subst sd
  unfold IpcCancel_A.reply_unlink_tcb KHeap_A.update_sk_obj_ref KHeap_A.set_simple_ko at hunlink
  simp only [holBind, holKBind, Set.mem_ofPred_eq] at hunlink
  rcases hunlink with ⟨⟨_, se⟩, he, ⟨_, se1⟩, he1, ⟨_, sf⟩, hf, ⟨_, sg⟩, hg, ⟨_, sh⟩, hh, hst⟩
  have hse := (w_getReply_mem he).1; subst se
  have hse1 := (w_holAssert_mem he1).2; subst se1
  unfold KHeap_A.get_thread_state at hf
  have hsf := (w_threadGet_mem _ hf).1; subst sf
  have hsg := (w_holAssert_mem hg).2; subst sg
  rcases hh with ⟨⟨_, su1⟩, hu1, ⟨_, su2⟩, hu2, ⟨_, su3⟩, hu3, ⟨_, su4⟩, hu4, hso⟩
  have hsu1 := (w_getReply_mem hu1).1; subst su1
  have hsu2 := (w_getObject_mem hu2).1; subst su2
  have hsu3 := (w_holAssert_mem hu3).2; subst su3
  have hsu4 := (w_holAssert_mem hu4).2; subst su4
  have hsh := w_setObject_mem hso; subst sh
  obtain ⟨hst_other, hst_caller⟩ := w_setThreadState_kheap hst
  refine ⟨fun q hqr hqc => ?_, fun tcb htcb => ?_⟩
  · rw [hst_other q hqc]
    simp [Structures_A.abstract_state.kheap_update, holFunUpd, hqr]
  · exact hst_caller tcb (by simp [Structures_A.abstract_state.kheap_update, holFunUpd, hne, htcb])

private theorem w_lookupIpcBuffer_null {isR : Bool} {t : ObjRef} {st st1 : Structures_A.state Unit}
    {rbuf : Option ObjRef}
    (htcb : ∃ tcb, st.kheap t = some (.TCB tcb) ∧ tcb.tcb_ipcframe = .NullCap)
    (hlu : (rbuf, st1) ∈ (Patched.lookup_ipc_buffer isR t st).1) :
    rbuf = none ∧ st1 = st := by
  rcases htcb with ⟨tcb, hkh, hfr⟩
  unfold Patched.lookup_ipc_buffer at hlu
  simp only [holBind, holReturn, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hlu
  rcases hlu with ⟨⟨_, sx⟩, hx, ⟨sl, sy⟩, hsy, ⟨cap, sz⟩, hcz, hret⟩
  have hsx := (w_threadGet_mem _ hx).1; subst sx
  obtain ⟨hsl, hsyEq⟩ := Prod.mk.inj hsy; subst sl; subst sy
  have hcap : cap = .NullCap ∧ sz = st := by
    unfold CSpaceAcc_A.get_cap at hcz
    simp only [holCaseProd, holBind, Set.mem_ofPred_eq] at hcz
    rcases hcz with ⟨⟨ko, s0⟩, h0, ⟨caps, s0'⟩, h1', h2'⟩
    have ⟨hs0, hko⟩ := w_getObject_mem h0; subst s0
    rw [hkh] at hko; injection hko with hko; subst hko
    simp only [Structures_A.case_kernel_object] at h1'
    have ⟨hcaps, hs0'⟩ := w_holReturn_mem h1'; subst s0'; subst caps
    have hslot2 : Structures_A.tcb_cnode_map tcb (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 2)) = some .NullCap := by
      have h24 : Structures_A.tcb_cnode_index 2 ≠ Structures_A.tcb_cnode_index 4 := by
        rw [← tcbCnodeIndex_eq 2, ← tcbCnodeIndex_eq 4]; decide
      have h23 : Structures_A.tcb_cnode_index 2 ≠ Structures_A.tcb_cnode_index 3 := by
        rw [← tcbCnodeIndex_eq 2, ← tcbCnodeIndex_eq 3]; decide
      unfold Structures_A.tcb_cnode_map
      simp [HolNumeral.ofNatVal, holFunUpd, Function.update, hfr, h24, h23]
    simp only [hslot2, holAssertOpt] at h2'
    exact w_holReturn_mem h2'
  rcases hcap with ⟨hcapEq, hszEq⟩; subst cap; subst sz
  simp only [Structures_A.case_cap] at hret
  exact w_holReturn_mem hret

theorem doReplyTransfer_equiv_nonvacuous
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    ∃ (sH : Structures_A.state Unit) (sL : State Unit),
      StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel) sH sL ∧
      DoReplyTransferSafe 0x1000#64 0x5000#64 false sH ∧
      MRelStep (StateRel RestRel (StateExtRel.exstRel (ZH := Unit) (ZL := Unit) RestRel)) Eq
        (do_reply_transfer_p 0x1000#64 0x5000#64 false sH)
        (Fl4SpecA64.doReplyTransfer 0x1000#64 0x5000#64 false sL) := by
  let sH := mkBaseState rH (fun p =>
    if p = 0x1000#64 then some (.TCB (mkTcb .Running none))
    else if p = 0x2000#64 then some (.TCB (mkTcb (.BlockedOnReply 0x5000#64) none))
    else if p = 0x5000#64 then some (.Reply { reply_tcb := some 0x2000#64, reply_sc := none, more := () })
    else none)
  let sL := mkStateL sH rL
  have hs := mkStateL_rel (RestRel := RestRel) sH rL hr
  have hsafe : DoReplyTransferSafe 0x1000#64 0x5000#64 false sH := by
    intro receiver s1 h1 s2 h2 s4 h4 scOpt s5 h5 s6 h6 fault s7 h7
    have ⟨hrec, hs1⟩ : receiver = 0x2000#64 ∧ s1 = sH := by
      unfold holLiftM at h1
      simp only [holBind, Set.mem_ofPred_eq] at h1
      rcases h1 with ⟨⟨r, sa⟩, ha, hb⟩
      have ⟨hsa, hkh⟩ := w_getReply_mem ha; subst sa
      have ⟨hrt, hs1'⟩ := w_holReturn_mem hb
      have hkh5 : sH.kheap 0x5000#64 = some (.Reply { reply_tcb := some 0x2000#64, reply_sc := none, more := () }) := by
        simp [sH, mkBaseState]
      rw [hkh5] at hkh; injection hkh with h'; injection h' with h''; subst h''
      injection hrt with hr'
      exact ⟨hr', hs1'⟩
    subst receiver; subst s1
    have hs2 := (w_threadGet_mem _ h2).1; subst s2
    have hnoScReply : ∀ p sc n, sH.kheap p = some (.SchedContext sc n) → 0x5000#64 ∉ sc.sc_replies := by
      intro p sc n hkh
      simp only [sH, mkBaseState] at hkh
      split at hkh <;> try cases hkh
      split at hkh <;> try cases hkh
      split at hkh <;> cases hkh
    obtain ⟨hk4_other, hk4_caller⟩ := w_replyRemove_kheap (by decide) hnoScReply h4
    have hkh2_4 : s4.kheap 0x2000#64 = some (.TCB
        (Structures_A.tcb.tcb_state_update (fun _ => .Inactive) (mkTcb (.BlockedOnReply 0x5000#64) none))) :=
      hk4_caller (mkTcb (.BlockedOnReply 0x5000#64) none) (by simp [sH, mkBaseState])
    have hkh1_4 : s4.kheap 0x1000#64 = some (.TCB (mkTcb .Running none)) := by
      rw [hk4_other 0x1000#64 (by decide) (by decide)]; simp [sH, mkBaseState]
    unfold KHeap_A.get_tcb_obj_ref at h5
    have ⟨hs5, t5, ht5, hsc5⟩ := w_threadGet_mem _ h5; subst s5
    rw [hkh2_4] at ht5; injection ht5 with h5'; injection h5' with h5''; subst h5''
    have hscOpt : scOpt = none := hsc5.symm; subst scOpt
    unfold Sporadic_A.if_cond_refill_unblock_check at h6
    simp only [holCaseOption] at h6
    have hs6 := (w_holReturn_mem h6).2; subst s6
    have ⟨hs7, t7, ht7, hf7⟩ := w_threadGet_mem _ h7; subst s7
    rw [hkh2_4] at ht7; injection ht7 with h7'; injection h7' with h7''; subst h7''
    have hfNone : fault = none := hf7.symm; subst fault
    refine ⟨(fun _ h => by cases h), ?_⟩
    intro s8 h8 scPtr s9 h9
    rcases h8 with ⟨⟨_, s7a⟩, hipc, hst⟩
    have h7a : replyRecvNoSc 0x2000#64 s7a := by
      unfold do_ipc_transfer_p at hipc
      simp only [holBind, Set.mem_ofPred_eq] at hipc
      rcases hipc with ⟨⟨rb, sa⟩, hrb, ⟨flt, sb⟩, hflt, hbody⟩
      have ⟨hrbNone, hsa⟩ := w_lookupIpcBuffer_null ⟨_, hkh2_4, rfl⟩ hrb; subst rb; subst sa
      have ⟨hsb, ts, hts, hflts⟩ := w_threadGet_mem _ hflt; subst sb
      rw [hkh1_4] at hts; injection hts with h'; injection h' with h''; subst h''
      have hfltNone : flt = none := hflts.symm; subst flt
      rcases hbody with ⟨⟨sbuf, sc⟩, hsb', hnorm⟩
      have ⟨hsbNone, hsc⟩ := w_lookupIpcBuffer_null ⟨_, hkh1_4, rfl⟩ hsb'; subst sbuf; subst sc
      unfold do_normal_transfer_p at hnorm
      simp only [holBind, holKBind, Bool.false_eq_true, ite_false, Set.mem_ofPred_eq] at hnorm
      rcases hnorm with ⟨⟨mi, sd⟩, hd, ⟨caps, se⟩, he, ⟨mrs, sf⟩, hf, ⟨mi', sg⟩, hg, ⟨_, sh⟩, hh, hi⟩
      have hsd : replyRecvNoSc 0x2000#64 sd := by
        unfold Ipc_A.get_message_info at hd
        simp only [holBind, holFunApp, Set.mem_ofPred_eq] at hd
        rcases hd with ⟨⟨_, s0⟩, h0, h1'⟩
        have hs0 := asUser_preserves_recvNoSc ⟨_, hkh2_4, rfl⟩ h0
        exact (w_holReturn_mem h1').2 ▸ hs0
      have ⟨hcaps, hse⟩ := w_holReturn_mem he; subst caps; subst se
      have hsf : replyRecvNoSc 0x2000#64 sf := by
        unfold Tcb_A.copy_mrs at hf
        simp only [holBind, holKBind, holFunApp, holCaseProd, holCaseOption, Set.mem_ofPred_eq] at hf
        rcases hf with ⟨⟨_, s0⟩, h0, ⟨_, s1'⟩, h1', ⟨_, s2'⟩, h2', h3'⟩
        have hs0 := (w_holReturn_mem h0).2; subst s0
        have hs1' : replyRecvNoSc 0x2000#64 s1' :=
          mapM_preserves_inv (replyRecvNoSc 0x2000#64) _
            (fun r st _ st1 hst' hstep => by
              simp only [holBind, Set.mem_ofPred_eq] at hstep
              rcases hstep with ⟨⟨_, sm⟩, hm1, hm2⟩
              exact asUser_preserves_recvNoSc (asUser_preserves_recvNoSc hst' hm1) hm2)
            _ hsd h1'
        have hs2' := (w_holReturn_mem h2').2; subst s2'
        exact (w_holReturn_mem h3').2 ▸ hs1'
      have hsg : replyRecvNoSc 0x2000#64 sg := by
        unfold transfer_caps_p at hg
        simp only [holBind, Set.mem_ofPred_eq] at hg
        rcases hg with ⟨⟨_, s0⟩, h0, ⟨_, s1'⟩, h1', h2'⟩
        have hs0 : s0 = sf := by
          unfold get_receive_slots_p at h0
          exact (w_holReturn_mem h0).2
        subst s0
        have hs1' := (w_holReturn_mem h1').2; subst s1'
        exact (w_holReturn_mem h2').2 ▸ hsf
      have hsh : replyRecvNoSc 0x2000#64 sh := by
        unfold TcbAcc_A.set_message_info at hh
        exact asUser_preserves_recvNoSc hsg hh
      exact asUser_preserves_recvNoSc hsh hi
    have h8NoSc : replyRecvNoSc 0x2000#64 s8 := by
      obtain ⟨_, hst_recv⟩ := w_setThreadState_kheap hst
      rcases h7a with ⟨tcb7, htcb7, hsc7⟩
      exact ⟨Structures_A.tcb.tcb_state_update (fun _ => .Running) tcb7, hst_recv tcb7 htcb7, hsc7⟩
    unfold KHeap_A.get_tcb_obj_ref at h9
    have ⟨_, t9, ht9, hsc9⟩ := w_threadGet_mem _ h9
    rcases h8NoSc with ⟨t8, ht8, hsc8⟩
    rw [ht8] at ht9; injection ht9 with h'; injection h' with h''; subst h''
    rw [hsc8] at hsc9; cases hsc9
  exact ⟨sH, sL, hs, hsafe, patched_doReplyTransfer_equiv hop 0x1000#64 0x5000#64 false hs hsafe⟩

end
end L4vRefA64.Equiv.Witness

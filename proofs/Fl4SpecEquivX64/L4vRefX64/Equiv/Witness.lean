import L4vRefX64.Equiv.Schedule
import L4vRefX64.Equiv.Interrupt
import L4vRefX64.Equiv.Tcb
import L4vRefX64.Equiv.Syscall

namespace L4vRefX64.Equiv.Witness

open L4vRefX64.Spec
open L4vRefX64.Rel
open L4vRefX64.Prim
open Fl4Spec
open Classical

noncomputable section

/-- A concrete inhabitant of the frozen Lean config carrier for the generated PC99 inputs. -/
def pc99Config : Fl4Spec.KernelConfig where
  numDomains := 16
  numDomains_not_zero := by decide
  numDomains_fits_domainBits := by decide
  resetChunkBits := 8
  retypeFanOutLimit := 256

/-- The generated fields and the frozen Lean carrier's invariants are jointly satisfiable. -/
theorem pc99Config_exists : ∃ cfg : Fl4Spec.KernelConfig, KernelConfigMatches cfg :=
  ⟨pc99Config, { numDomains_eq := rfl, resetChunkBits_eq := rfl, retypeFanOutLimit_eq := rfl }⟩

private def zeroArchTcb : Arch_Structs_A.arch_tcb where
  tcb_context := .UserContext (fun _ => 0) (fun _ => 0)
  tcb_cur_fpu := false
  more := ()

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

def referenceMachine (rest : MachineTypes.machine_state_rest) : MachineTypes.machine_state where
  irq_masks := fun _ => true
  irq_state := 0
  time_state := 0
  last_machine_time := 0
  underlying_memory := fun _ => 0
  device_state := fun _ => none
  fpu_enabled := false
  machine_state_rest := rest
  more := ()

def leanMachine (msH : MachineTypes.machine_state) (rest : MachineStateRest) : MachineState where
  irqMasks := msH.irq_masks
  irqState := msH.irq_state
  timeState := msH.time_state
  lastMachineTime := msH.last_machine_time
  underlyingMemory := msH.underlying_memory
  deviceState := msH.device_state
  fpuEnabled := msH.fpu_enabled
  machineStateRest := rest

theorem leanMachine_related
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (msH : MachineTypes.machine_state) (rL : MachineStateRest)
    (h : RestRel msH.machine_state_rest rL) : MachineStateRel RestRel msH (leanMachine msH rL) where
  irqMasks_eq := rfl
  irqState_eq := rfl
  timeState_eq := rfl
  lastMachineTime_eq := rfl
  underlyingMemory_eq := rfl
  deviceState_eq := rfl
  fpuEnabled_eq := rfl
  rest_rel := h

private def nativeArch : Arch_Structs_A.arch_state where
  x64_asid_table := fun _ => none
  x64_global_pml4 := 0
  x64_kernel_vspace := fun _ => .X64VSpaceInvalidRegion
  x64_global_pts := []
  x64_global_pdpts := []
  x64_global_pds := []
  x64_current_cr3 := .mk 0 0
  x64_allocated_io_ports := fun _ => false
  x64_num_ioapics := 0
  x64_ioapic_nirqs := fun _ => 0
  x64_irq_state := fun _ => .IRQFree
  x64_current_fpu_owner := none
  more := ()

private def nativeHeap (liveSc : Structures_A.sched_context) (p : ObjRef) : Option Structures_A.kernel_object :=
  if p = 0x1000 then some (.TCB (mkTcb .Running (some 0x2000)))
  else if p = 0x2000 then some (.SchedContext liveSc 7)
  else if p = 0x3000 then some (.TCB (mkTcb .IdleThreadState (some Machine_A.idle_sc_ptr)))
  else if p = Machine_A.idle_sc_ptr then
    some (.SchedContext { baseSc with sc_tcb := some 0x3000 } 7)
  else none

def referenceState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit where
  kheap := nativeHeap baseSc
  cdt := fun _ => none
  is_original_cap := fun _ => false
  cur_thread := 0x1000
  idle_thread := 0x3000
  consumed_time := 0
  cur_time := 0
  cur_sc := 0x2000
  reprogram_timer := false
  scheduler_action := .resume_cur_thread
  domain_list := [(0, 100)]
  domain_index := 0
  domain_start_index := 0
  cur_domain := 0
  domain_time := 100
  ready_queues := fun _ _ => []
  release_queue := []
  machine_state := referenceMachine rH
  interrupt_irq_node := fun _ => 0
  interrupt_states := fun _ => .IRQInactive
  arch_state := nativeArch
  more := { exst := (), more := () }

private def nativePlatform : X64Platform where
  hugePages := true
  tdxActive := false
  tdxDmaRam := fun _ _ => false

def leanState (sH : Structures_A.state Unit) (rL : MachineStateRest) : State Unit where
  kheap := fun p => (sH.kheap p).map embKernelObject
  cdt := sH.cdt
  isOriginalCap := sH.is_original_cap
  curThread := sH.cur_thread
  idleThread := sH.idle_thread
  idleSc := Machine_A.idle_sc_ptr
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
  machineState := leanMachine sH.machine_state rL
  interruptIrqNode := sH.interrupt_irq_node
  interruptStates := embIrqState ∘ sH.interrupt_states
  archState := embArchState nativePlatform sH.arch_state
  exst := ()

private theorem nativeTcb (st : Structures_A.thread_state) (sc : Option ObjRef) :
    BaseTcb (embTcb (mkTcb st sc)) := by
  constructor
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · rfl
  · cases st <;> simp [embTcb, mkTcb, embThreadState]

private theorem nativeHeap_base (sc : Structures_A.sched_context) :
    BaseCarriersFor (fun p => (nativeHeap sc p).map embKernelObject)
      (embCr3 nativeArch.x64_current_cr3) := by
  constructor
  · intro p ao h
    simp only [nativeHeap] at h
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
  · intro p size cs _ _ h _
    simp only [nativeHeap] at h
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
  · intro p t h
    simp only [nativeHeap] at h
    split at h
    · simp [embKernelObject] at h
      rw [← h]
      exact nativeTcb _ _
    split at h <;> try { simp [embKernelObject] at h }
    split at h
    · simp [embKernelObject] at h
      rw [← h]
      exact nativeTcb _ _
    split at h <;> simp [embKernelObject] at h
  · intro p entries index root h _
    simp only [nativeHeap] at h
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
  · change (0 : Nat) < 2 ^ 12
    decide

theorem referenceState_base (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) :
    BaseCarriers (leanState (referenceState rH) rL) :=
  nativeHeap_base baseSc

theorem leanState_related
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (sH : Structures_A.state Unit) (rL : MachineStateRest)
    (hr : RestRel sH.machine_state.machine_state_rest rL) :
    StateRel RestRel Eq sH (leanState sH rL) where
  kheap_eq _ := rfl
  cdt_eq := rfl
  isOriginalCap_eq := rfl
  curThread_eq := rfl
  idleThread_eq := rfl
  idleSc_eq := rfl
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
  machineState_rel := leanMachine_related _ _ hr
  interruptIrqNode_eq := rfl
  interruptStates_eq _ := rfl
  archState_eq := rfl
  exst_rel := Subsingleton.elim _ _

theorem referenceState_related
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    StateRel RestRel Eq (referenceState rH) (leanState (referenceState rH) rL) :=
  leanState_related (referenceState rH) rL hr

/-- The witness heap has a running TCB bound to the active budget-bearing context. -/
theorem liveThread (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) :
    let sL := leanState (referenceState rH) rL
    ∃ tcb sc, sL.kheap sL.curThread = some (.tcb tcb) ∧
      tcb.tcbState = .running ∧ tcb.tcbSchedContext = some sL.curSc ∧
      sL.kheap sL.curSc = some (.schedContext sc 7) ∧
      sc.scRefillMax = 2 ∧ sc.scRefills = [⟨0, 100⟩] := by
  refine ⟨embTcb (mkTcb .Running (some 0x2000)), embSchedContext baseSc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [leanState, referenceState, nativeHeap, embKernelObject]
  · rfl
  · rfl
  · simp [leanState, referenceState, nativeHeap, embKernelObject]
  · rfl
  · rfl

private theorem maskedIrqLeanRun (ms : MachineState) (mask : ∀ irq, ms.irqMasks irq = true) :
    Fl4Spec.getActiveIRQ false ms = ({(none, { ms with irqState := ms.irqState + 1 })}, False) := by
  rcases ms with ⟨irqMasks, irqState, timeState, lastTime, memory, device, fpu, rest⟩
  change ∀ irq, irqMasks irq = true at mask
  apply Prod.ext
  · ext result
    simp [Fl4Spec.getActiveIRQ, NonDet.bind, NonDet.gets, NonDet.modify, NonDet.pure, mask,
      bind, pure]
  · simp [Fl4Spec.getActiveIRQ, NonDet.bind, NonDet.gets, NonDet.modify, NonDet.pure, mask,
      bind, pure]

/-- A masked interrupt query succeeds on both sides and advances the IRQ oracle position. -/
theorem maskedIrqWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel)
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    let h := referenceMachine rH
    let l := leanMachine h rL
    ∃ h' l', (none, h') ∈ (MachineOps.getActiveIRQ false h).1 ∧
      (none, l') ∈ (Fl4Spec.getActiveIRQ false l).1 ∧
      (MachineOps.getActiveIRQ false h).2 = false ∧
      ¬ (Fl4Spec.getActiveIRQ false l).2 ∧ MachineStateRel RestRel h' l' ∧
      h'.irq_state = 1 ∧ l'.irqState = 1 := by
  let h := referenceMachine rH
  let l := leanMachine h rL
  let l' := { l with irqState := l.irqState + 1 }
  have run := maskedIrqLeanRun l (fun _ => rfl)
  have related := Machine.getActiveIRQ_equiv hop false h l (leanMachine_related h rL hr)
  have lmem : (none, l') ∈ (Fl4Spec.getActiveIRQ false l).1 := by rw [run]; rfl
  obtain ⟨irq, h', hmem, heq, hpost⟩ := related.2.2 none l' lmem
  subst irq
  have lfail : ¬ (Fl4Spec.getActiveIRQ false l).2 := by rw [run]; exact not_false
  have hfail : (MachineOps.getActiveIRQ false h).2 = false :=
    Bool.eq_false_iff.mpr (fun htrue => lfail (related.1.mp htrue))
  exact ⟨h', l', hmem, lmem, hfail, lfail, hpost, hpost.irqState_eq.symm, rfl⟩

private def clockCeiling : Word := -(Fl4Spec.getCurrentTimeBuffer + 1)

private theorem minBudget_lt_maxTime : Fl4Spec.MIN_BUDGET < Fl4Spec.maxTime := by
  rw [BitVec.lt_def, BitVec.toNat_allOnes]
  unfold Fl4Spec.MIN_BUDGET Fl4Spec.kernelWCETTicks Fl4Spec.usToTicks
  simp only [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.reducePow]
  have hprod : (Fl4Spec.kernelWCETUs.toNat * Fl4Spec.ticksPerTimerUnit.toNat) % 2 ^ 64 /
      Fl4Spec.timerUnit.toNat ≤ Fl4Spec.kernelWCETUs.toNat * Fl4Spec.ticksPerTimerUnit.toNat :=
    (Nat.div_le_self _ _).trans (Nat.mod_le _ _)
  have hbound := Fl4Spec.MIN_BUDGET_bound
  simp only [Fl4Spec.unat, BitVec.toNat_allOnes] at hbound
  exact (Nat.mod_le _ _).trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hprod) (by
    simpa [Nat.mul_assoc] using hbound))

private theorem clockAtCeilingRun (ms : MachineState) (h : ms.lastMachineTime = clockCeiling) :
    Fl4Spec.getCurrentTime ms =
      ({(clockCeiling, { ms with timeState := ms.timeState + 1 })}, False) := by
  have hmin : min clockCeiling.toNat
      (clockCeiling.toNat + Fl4Spec.timeOracle (ms.timeState + 1)) = clockCeiling.toNat :=
    Nat.min_eq_left (Nat.le_add_right _ _)
  apply Prod.ext
  · ext result
    simp only [Fl4Spec.getCurrentTime, NonDet.bind, NonDet.gets, NonDet.modify,
      NonDet.pure, Bind.bind, Pure.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      exists_eq_left, Function.comp_apply, Fl4Spec.unat, h]
    rw [show (-(getCurrentTimeBuffer + 1) : Word64) = clockCeiling from rfl, hmin,
      BitVec.ofNat_toNat, ← h]
    have hwidth : ms.lastMachineTime.setWidth 64 = ms.lastMachineTime := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hwidth]
  · simp [Fl4Spec.getCurrentTime, NonDet.bind, NonDet.gets, NonDet.modify,
      NonDet.pure, Bind.bind, Pure.pure]

private theorem timeStampAtCeilingRun {s : State Unit}
    (hclock : s.machineState.lastMachineTime = clockCeiling)
    (htime : s.curTime = clockCeiling)
    (hbudget : Fl4Spec.MIN_BUDGET < s.domainTime) :
    Fl4Spec.updateTimeStamp s =
      ({((), { s with machineState :=
        { s.machineState with timeState := s.machineState.timeState + 1 } })}, False) := by
  let nextMachine := { s.machineState with timeState := s.machineState.timeState + 1 }
  have hmachine : Fl4Spec.doMachineOp Fl4Spec.getCurrentTime s =
      ({(clockCeiling, { s with machineState := nextMachine })}, False) := by
    apply Prod.ext
    · ext result
      simp [Fl4Spec.doMachineOp, NonDet.bind, NonDet.gets, NonDet.selectF,
        NonDet.modify, NonDet.pure, Bind.bind, Pure.pure, clockAtCeilingRun _ hclock, nextMachine]
    · simp [Fl4Spec.doMachineOp, NonDet.bind, NonDet.gets, NonDet.selectF,
        NonDet.modify, NonDet.pure, Bind.bind, Pure.pure, clockAtCeilingRun _ hclock]
  have hnot : ¬ s.domainTime ≤ Fl4Spec.MIN_BUDGET := by
    rw [BitVec.le_def]
    rw [BitVec.lt_def] at hbudget
    omega
  simp [Fl4Spec.updateTimeStamp, NonDet.bind, NonDet.gets, NonDet.modify,
    NonDet.pure, NonDet.when, Bind.bind, Pure.pure, hmachine, htime, hnot]
  split <;> rfl


private theorem clockAtCeilingRunH
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (ms : MachineTypes.machine_state)
    (h : ms.last_machine_time = clockCeiling) :
    MachineOps.getCurrentTime ms =
      ({(clockCeiling, { ms with time_state := ms.time_state + 1 })}, false) := by
  have hcap : HolNeg.negVal (HolAdd.addVal
      (HolMul.mulVal (HolNumeral.ofNatVal (α := Word) 5) Time.MAX_PERIOD)
      (HolOne.oneVal (α := Word))) = clockCeiling := by
    rw [← Machine.MAX_PERIOD_eq hop]
    rfl
  have hle : clockCeiling.toNat ≤ clockCeiling.toNat + MachineTypes.time_oracle (ms.time_state + 1) :=
    Nat.le_add_right _ _
  have hcurrent : holMin (holUnsigned (HolNeg.negVal (HolAdd.addVal
      (HolMul.mulVal (HolNumeral.ofNatVal (α := Word) 5) Time.MAX_PERIOD)
      (HolOne.oneVal (α := Word)))))
      (HolAdd.addVal (holUnsigned clockCeiling)
        (MachineTypes.time_oracle (HolAdd.addVal ms.time_state (HolOne.oneVal (α := Nat))))) =
      clockCeiling.toNat := by
    rw [hcap]
    simp [holMin, HolOrd.leVal, holUnsigned, HolAdd.addVal, HolOne.oneVal, hle]
  have hword : holOfNat clockCeiling.toNat = clockCeiling := by
    apply BitVec.eq_of_toNat_eq
    simp [holOfNat, HolNumeral.ofNatVal]
  apply Prod.ext
  · ext result
    simp only [MachineOps.getCurrentTime, holBind, holModify, holGets, holReturn, holFunApp,
      holKBind, holComp, MachineTypes.machine_state.time_state_update,
      MachineTypes.machine_state.last_machine_time_update, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_left, h, hcurrent, hword]
    rw [← h]
    rfl
  · simp [MachineOps.getCurrentTime, holBind, holModify, holGets, holReturn,
      holFunApp, holKBind]

private theorem maskedIrqRunH (ms : MachineTypes.machine_state)
    (mask : ∀ irq, ms.irq_masks irq = true) :
    MachineOps.getActiveIRQ false ms = ({(none, { ms with irq_state := ms.irq_state + 1 })}, false) := by
  apply Prod.ext
  · ext result
    simp [MachineOps.getActiveIRQ, holBind, holGets, holModify, holReturn,
      holFunApp, holKBind, holComp, holDisj, mask, holIf,
      MachineTypes.machine_state.irq_state_update, HolAdd.addVal, HolOne.oneVal]
  · simp [MachineOps.getActiveIRQ, holBind, holGets, holModify, holReturn,
      holFunApp, holKBind, holComp, holDisj, mask, holIf]


private theorem machineOperationRunH {α : Type} [Nonempty α]
    (m : HolNonDet MachineTypes.machine_state α) (s : Structures_A.state Unit)
    (a : α) (ms : MachineTypes.machine_state)
    (h : m s.machine_state = ({(a, ms)}, false)) :
    Structures_A.do_machine_op m s = ({(a, { s with machine_state := ms })}, false) := by
  apply Prod.ext
  · ext result
    simp [Structures_A.do_machine_op, holBind, holGets, holSelectF, holModify,
      holReturn, holKBind, holCaseProd, Structures_A.abstract_state.machine_state_update, h]
  · simp [Structures_A.do_machine_op, holBind, holGets, holSelectF, holModify,
      holReturn, holKBind, holCaseProd, h]

private theorem timeStampAtCeilingRunH
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) {s : Structures_A.state Unit}
    (hclock : s.machine_state.last_machine_time = clockCeiling)
    (htime : s.cur_time = clockCeiling)
    (hbudget : Fl4Spec.MIN_BUDGET < s.domain_time) :
    KHeap_A.update_time_stamp s =
      ({((), { s with machine_state :=
        { s.machine_state with time_state := s.machine_state.time_state + 1 } })}, false) := by
  have hrun := machineOperationRunH _ s _ _ (clockAtCeilingRunH hop s.machine_state hclock)
  have hbudgetH := KHeap.minBudget_eq hop
  have hnot : ¬ s.domain_time ≤ Structures_A.MIN_BUDGET := by
    rw [← hbudgetH, BitVec.le_def]
    rw [BitVec.lt_def] at hbudget
    omega
  simp [KHeap_A.update_time_stamp, holBind, holGets, holModify, holReturn,
    holKBind, holWhen, holFunApp, holIf, holLe_eq_true, HolOrd.leVal, HolSub.subVal, HolAdd.addVal,
    Structures_A.abstract_state.cur_time_update,
    Structures_A.abstract_state.consumed_time_update, hrun, htime, hnot]
  split <;> rfl


private def entrySc : Structures_A.sched_context :=
  { baseSc with sc_refills := [{ r_time := 0, r_amount := Fl4Spec.maxTime, more := () }] }

def interruptEntryState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  { referenceState rH with
    kheap := nativeHeap entrySc
    cur_time := clockCeiling
    domain_time := Fl4Spec.maxTime
    machine_state := { referenceMachine rH with last_machine_time := clockCeiling } }


theorem interruptEntry_base (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) :
    BaseCarriers (leanState (interruptEntryState rH) rL) :=
  nativeHeap_base entrySc

private theorem minBudget_one_tick_slack
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) : (1 : Word) + Fl4Spec.MIN_BUDGET < Fl4Spec.maxTime := by
  let k := Fl4Spec.kernelWCETUs.toNat
  let ticks := Fl4Spec.ticksPerTimerUnit.toNat
  let period := Fl4Spec.MAX_PERIOD_US.toNat
  have ht : 0 < ticks := by
    apply Nat.pos_of_ne_zero
    intro h
    exact Fl4Spec.ticks_per_timer_unit_non_zero (BitVec.eq_of_toNat_eq h)
  have hp : 0 < period := by
    change 0 < Fl4Spec.MAX_PERIOD_US.toNat
    rw [hop.maxPeriodUs_eq]
    decide
  have hraw : 2 * k * ticks < 2 ^ 64 - 1 := by
    simpa only [Fl4Spec.unat, BitVec.toNat_allOnes, k, ticks] using Fl4Spec.MIN_BUDGET_bound
  have hkw : 2 * k < 2 ^ 64 := by
    have hb := Nat.mul_le_mul_left (2 * k) ht
    omega
  have hkp : 2 * k ≤ period := by
    have h := BitVec.le_def.mp Fl4Spec.MIN_BUDGET_le_MAX_PERIOD
    rw [BitVec.toNat_mul] at h
    change (2 * k) % 2 ^ 64 ≤ period at h
    simpa only [Nat.mod_eq_of_lt hkw] using h
  have hbudget : Fl4Spec.MIN_BUDGET.toNat ≤ 2 * k * ticks := by
    unfold Fl4Spec.MIN_BUDGET Fl4Spec.kernelWCETTicks Fl4Spec.usToTicks
    change (2 * ((Fl4Spec.kernelWCETUs * Fl4Spec.ticksPerTimerUnit) / Fl4Spec.timerUnit).toNat) % 2 ^ 64 ≤ _
    have hdiv : ((k * ticks) % 2 ^ 64) / Fl4Spec.timerUnit.toNat ≤ k * ticks :=
      (Nat.div_le_self _ _).trans (Nat.mod_le _ _)
    simp only [BitVec.toNat_udiv, BitVec.toNat_mul]
    exact (Nat.mod_le _ _).trans (by simpa only [Nat.mul_assoc, k, ticks] using Nat.mul_le_mul_left 2 hdiv)
  have hcap : 5 * (period * ticks) < 2 ^ 64 - 1 := by
    simpa only [Fl4Spec.unat, BitVec.toNat_allOnes, period, ticks, Nat.mul_assoc]
      using Fl4Spec.getCurrentTime_buffer_bound
  have hle := hbudget.trans (Nat.mul_le_mul_right ticks hkp)
  have hpos : 0 < period * ticks := Nat.mul_pos hp ht
  rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_allOnes]
  change (1 + Fl4Spec.MIN_BUDGET.toNat) % 2 ^ 64 < 2 ^ 64 - 1
  exact (Nat.mod_le _ _).trans_lt (by omega)

private def oneTickEntry (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  { interruptEntryState rH with cur_time := clockCeiling - 1 }

private def oneTickStamped (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := interruptEntryState rH
  { s with
    consumed_time := 1
    domain_time := Fl4Spec.maxTime - 1
    machine_state := { s.machine_state with time_state := 1 } }

private theorem oneTickStamp_run
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest) :
    KHeap_A.update_time_stamp (oneTickEntry rH) = ({((), oneTickStamped rH)}, false) := by
  let s := oneTickEntry rH
  have hrun := machineOperationRunH _ s _ _ (clockAtCeilingRunH hop s.machine_state rfl)
  have hdiff : clockCeiling - (clockCeiling - 1#64) = 1#64 := by bv_omega
  have hnot : ¬ Fl4Spec.maxTime ≤ (1 : Word) + Structures_A.MIN_BUDGET := by
    rw [← KHeap.minBudget_eq hop]
    rw [BitVec.le_def]
    have h := BitVec.lt_def.mp (minBudget_one_tick_slack hop)
    omega
  have hdomains : holLt (HolOne.oneVal (α := Nat)) Kernel_Config.numDomains = true := by
    apply (holLt_eq_true _ _).mpr
    change 1 < 16
    omega
  change KHeap_A.update_time_stamp s = _
  unfold KHeap_A.update_time_stamp
  rw [hol_bind_singleton_at _ (show holGets _ s = _ from rfl)]
  simp only [holFunApp]
  rw [hol_bind_singleton_at _ hrun]
  simp [holBind, holGets, holModify, holReturn,
    holKBind, holWhen, holIf, holLe_eq_true, HolOrd.leVal, HolSub.subVal, HolAdd.addVal,
    Structures_A.abstract_state.cur_time_update, Structures_A.abstract_state.consumed_time_update,
    hdomains, s, oneTickEntry, oneTickStamped, interruptEntryState, referenceState]
  have hne : 1#64 + Structures_A.MIN_BUDGET ≠ 18446744073709551615#64 := by
    intro h
    apply hnot
    change 18446744073709551615#64 ≤ 1#64 + Structures_A.MIN_BUDGET
    rw [h]
    exact BitVec.le_def.mpr (Nat.le_refl _)
  rw [hdiff, ite_eq_right hne]
  rfl

/-- Timestamp collection consumes one tick from the domain and charges it to
the interrupted thread in both related states. -/
theorem liveOneTickWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let sH := oneTickEntry rH
    let sL := leanState sH rL
    ∃ outL, ((), outL) ∈ (Fl4Spec.updateTimeStamp sL).1 ∧ ¬ (Fl4Spec.updateTimeStamp sL).2 ∧
      StateRel RestRel Eq (oneTickStamped rH) outL ∧ outL.consumedTime = 1 ∧
      outL.domainTime = Fl4Spec.maxTime - 1 := by
  dsimp only
  let sH := oneTickEntry rH
  have hrel := KHeap.updateTimeStamp_equiv hc hop sH (leanState sH rL) (leanState_related sH rL hr)
  have hrun := oneTickStamp_run hop rH
  have hm : ((), oneTickStamped rH) ∈ (KHeap_A.update_time_stamp sH).1 := by rw [hrun]; rfl
  obtain ⟨_, outL, hmem, _, hpost⟩ := hrel.2.1 () (oneTickStamped rH) hm
  refine ⟨outL, hmem, ?_, hpost, hpost.consumedTime_eq, hpost.domainTime_eq⟩
  intro hf
  have hh := hrel.1.mpr hf
  rw [hrun] at hh
  cases hh

private def afterTimeStamp (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := interruptEntryState rH
  { s with machine_state := { s.machine_state with time_state := 1 } }

private def afterInterrupt (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := afterTimeStamp rH
  { s with machine_state := { s.machine_state with irq_state := 1 } }

private theorem interruptEntry_refillL (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) :
    let sL := leanState (afterTimeStamp rH) rL
    Fl4Spec.readScRefillSufficient sL.curSc sL.consumedTime sL = some true := by
  simp [leanState, afterTimeStamp, interruptEntryState, referenceState, nativeHeap, entrySc, embKernelObject,
    embSchedContext, embRefill, Fl4Spec.readScRefillSufficient, Fl4Spec.readRefillHead,
    Fl4Spec.readSchedContext, Fl4Spec.readObject, Fl4Spec.refillHd, Fl4Spec.refillSufficient,
    Fl4Spec.refillCapacity, Fl4Spec.the, Fl4Spec.Lookup.oassert, Fl4Spec.Lookup.oreturn,
    bind, ReaderT.bind, show Fl4Spec.MIN_BUDGET ≤ Fl4Spec.maxTime from by
      rw [BitVec.le_def]
      exact Nat.le_of_lt (BitVec.lt_def.mp minBudget_lt_maxTime)]

private theorem interruptEntry_refillH
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest)
    (hr : RestRel rH rL) :
    let sH := afterTimeStamp rH
    KHeap_A.read_sc_refill_sufficient sH.cur_sc sH.consumed_time sH = some true := by
  let sH := afterTimeStamp rH
  let sL := leanState sH rL
  have hs : StateRel RestRel Eq sH sL := leanState_related sH rL hr
  have hm := KHeap.readScRefillSufficient_equiv hop sH.cur_sc sH.consumed_time sH sL hs
  change OptRel Eq (KHeap_A.read_sc_refill_sufficient sH.cur_sc sH.consumed_time sH)
    (Fl4Spec.readScRefillSufficient sL.curSc sL.consumedTime sL) at hm
  rw [interruptEntry_refillL rH rL] at hm
  cases h : KHeap_A.read_sc_refill_sufficient sH.cur_sc sH.consumed_time sH with
  | none => simp [h, OptRel] at hm
  | some result =>
    have htrue : result = true := by simpa only [h, OptRel] using hm
    exact h.trans (congrArg some htrue)


private theorem whileLoop_initiallyFalse {σ α : Type}
    (C : α → σ → Prop) (B : α → NonDet σ α) (a : α) (s : σ) (h : ¬ C a s) :
    NonDet.whileLoop C B a s = ({(a, s)}, False) := by
  apply Prod.ext
  · ext ⟨value, st⟩
    constructor
    · intro hr
      cases hr with
      | done _ => rfl
      | step hc _ _ => exact (h hc).elim
    · intro hm
      have heq : (value, st) = (a, s) := hm
      cases heq
      exact NonDet.WhileResults.done h
  · apply propext
    constructor
    · rintro (⟨value, st, hr, hc, _⟩ | ⟨trace, hinit, hseq⟩)
      · have reach : ∀ {value st}, NonDet.WhileReach C B a s value st → (value, st) = (a, s) := by
          intro value st hreach
          induction hreach with
          | start => rfl
          | step _ htest _ ih =>
            have eq := Prod.mk.inj ih
            rw [eq.1, eq.2] at htest
            exact (h htest).elim
        have eq := Prod.mk.inj (reach hr)
        rw [eq.1, eq.2] at hc
        exact h hc
      · have hc := (hseq 0).1
        rw [hinit] at hc
        exact h hc
    · intro hn; exact hn.elim

private theorem emptyReleaseQueue_awaken {s : State Unit} (h : s.releaseQueue = []) :
    Fl4Spec.awaken s = ({((), s)}, False) := by
  unfold Fl4Spec.awaken
  refine whileLoop_initiallyFalse _ _ _ _ ?_
  simp [Fl4Spec.readReleaseQNonEmptyAndReady, Lookup.asks, Lookup.oreturn, bind, ReaderT.bind,
    Fl4Spec.the, h]

private theorem holWhile_initiallyFalse {σ α : Type}
    (C : α → σ → Bool) (B : α → HolNonDet σ α) (a : α) (s : σ) (h : C a s = false) :
    holWhileLoop C B a s = ({(a, s)}, false) := by
  apply Prod.ext
  · ext result
    change HolWhileResults C B a s result ↔ result = (a, s)
    constructor
    · intro hr
      cases hr with
      | done _ => rfl
      | step htest _ _ => simp [h] at htest
    · intro he
      subst result
      exact .done h
  · change decide _ = false
    apply decide_eq_false
    rintro (⟨value, st, hr, hc, _⟩ | ⟨trace, hinit, hseq⟩)
    · have reach : ∀ {value st}, HolWhileReach C B a s value st → (value, st) = (a, s) := by
        intro value st hreach
        induction hreach with
        | start => rfl
        | step _ htest _ ih =>
          have eq := Prod.mk.inj ih
          rw [eq.1, eq.2, h] at htest
          cases htest
      have eq := Prod.mk.inj (reach hr)
      rw [eq.1, eq.2, h] at hc
      cases hc
    · have htest := (hseq 0).1
      rw [hinit, h] at htest
      cases htest

private theorem emptyReleaseQueue_awakenH
    {s : Structures_A.state Unit} (h : s.release_queue = []) :
    Schedule_A.awaken s = ({((), s)}, false) := by
  unfold Schedule_A.awaken
  refine holWhile_initiallyFalse _ _ _ _ ?_
  simp [Schedule_A.read_release_q_non_empty_and_ready, holAsks, holOBind, holIf,
    holEq_eq_true, holOReturn, holTheOpt, h]

private theorem scheduleSafe_resume
    {s : Structures_A.state Unit} (hqueue : s.release_queue = [])
    (hdom : KHeap_A.is_cur_domain_expired s = false)
    (hact : s.scheduler_action = .resume_cur_thread) (hrep : s.reprogram_timer = false)
    (htcb : KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context s.cur_thread s =
      ({(some s.cur_sc, s)}, false))
    (hsc : ∃ sc, KHeap_A.get_sched_context s.cur_sc s = ({(sc, s)}, false)) :
    Schedule.ScheduleSafe s := by
  obtain ⟨sc, hsc⟩ := hsc
  have hcheck : Schedule_A.check_domain_time s = ({((), s)}, false) := by
    simp [Schedule_A.check_domain_time, holBind, holGets, holFunApp, holWhen, holReturn, hdom]
  refine ⟨by simp [Schedule.AwakenSafe, hqueue], ?_⟩
  intro s1 hs1 s2 hs2
  rw [emptyReleaseQueue_awakenH hqueue] at hs1
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at hs1
  subst s1
  rw [hcheck] at hs2
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at hs2
  subst s2
  refine ⟨by simp [hact], by simp [hact], ?_⟩
  intro s3 hs3
  have hs : s3 = s := by simpa [hact] using hs3
  subst s3
  unfold Schedule.SwitchScSafe
  intro csc s1 ct s2 scOpt s3 scp s4 sc' s5 u s6 rep s7 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hrep'
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm1
  obtain ⟨hcsc, hs1⟩ := hm1
  subst csc s1
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
  obtain ⟨hct, hs2⟩ := hm2
  subst ct s2
  rw [htcb] at hm3
  obtain ⟨ho,hs3⟩ := (Prod.mk.inj (Set.mem_singleton_iff.mp hm3))
  subst scOpt s3
  simp only [holAssertOpt, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm4
  obtain ⟨hp,hs4⟩ := hm4
  subst scp s4
  rw [hsc] at hm5
  obtain ⟨hrsc,hs5⟩ := (Prod.mk.inj (Set.mem_singleton_iff.mp hm5))
  subst sc' s5
  simp only [holEq, decide_true, holNot, Bool.not_true, holWhen, Bool.false_eq_true,
    ↓reduceIte, holReturn, Set.mem_singleton_iff, Prod.mk.injEq] at hm6
  obtain ⟨_, hs6⟩ := hm6
  subst s6
  simp only [holGets, Set.mem_singleton_iff, Prod.mk.injEq] at hm7
  obtain ⟨hr, _⟩ := hm7
  rw [hr, hrep] at hrep'
  cases hrep'


private theorem liveIrqEventRun
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Syscall_A.handle_event .Interrupt (interruptEntryState rH) =
      ({(.inr (), afterInterrupt rH)}, false) := by
  let s0 := interruptEntryState rH
  let s1 := afterTimeStamp rH
  have htime : KHeap_A.update_time_stamp s0 = ({((), s1)}, false) :=
    timeStampAtCeilingRunH hop rfl rfl minBudget_lt_maxTime
  have hrel : StateRel RestRel Eq s1 (leanState s1 rL) := leanState_related s1 rL hr
  have hb := (Ipc.checkBudget_run_sufficient hc hop hrel (interruptEntry_refillH hop rH rL hr)).1
  have hirq := machineOperationRunH (MachineOps.getActiveIRQ false) s1 _ _
    (maskedIrqRunH s1.machine_state fun _ => rfl)
  have hhandle : Interrupt_A.maybe_handle_interrupt false s1 = ({((), afterInterrupt rH)}, false) := by
    unfold Interrupt_A.maybe_handle_interrupt holFunApp
    rw [hol_bind_singleton_at _ hirq]
    rfl
  change holLiftE (holBind KHeap_A.update_time_stamp
    (holKBind (holBind Ipc_A.check_budget (holKBind (Interrupt_A.maybe_handle_interrupt false))))) s0 = _
  have hrun : holBind KHeap_A.update_time_stamp
      (holKBind (holBind Ipc_A.check_budget (holKBind (Interrupt_A.maybe_handle_interrupt false)))) s0 =
      ({((), afterInterrupt rH)}, false) := by
    rw [hol_bind_singleton_at _ htime]
    change holBind Ipc_A.check_budget (holKBind (Interrupt_A.maybe_handle_interrupt false)) s1 = _
    rw [hol_bind_singleton_at _ hb]
    exact hhandle
  unfold holLiftE holLiftM
  rw [hol_bind_singleton_at _ hrun]
  rfl

private theorem liveTcbRead {α : Type} [Nonempty α] (rH : MachineTypes.machine_state_rest)
    (read : Structures_A.tcb → α) :
    KHeap_A.thread_get read (afterInterrupt rH).cur_thread (afterInterrupt rH) =
      ({(read (mkTcb .Running (some 0x2000)), afterInterrupt rH)}, false) := by
  let s := afterInterrupt rH
  have hread : holGetsThe (KHeap_A.get_tcb s.cur_thread) s =
      ({(mkTcb .Running (some 0x2000), s)}, false) := rfl
  unfold KHeap_A.thread_get holFunApp
  exact hol_bind_singleton_at _ hread

private theorem liveScRead (rH : MachineTypes.machine_state_rest) :
    KHeap_A.get_sched_context (afterInterrupt rH).cur_sc (afterInterrupt rH) =
      ({(entrySc, afterInterrupt rH)}, false) := by
  let s := afterInterrupt rH
  have hobj : KHeap_A.get_object s.cur_sc s = ({(.SchedContext entrySc 7, s)}, false) := rfl
  unfold KHeap_A.get_sched_context
  rw [hol_bind_singleton_at _ hobj]
  rfl

private theorem liveDomainNotExpired (rH : MachineTypes.machine_state_rest) :
    KHeap_A.is_cur_domain_expired (afterInterrupt rH) = false := by
  have hn : (Fl4Spec.maxTime : Word) ≠ 0 := by decide
  apply Bool.eq_false_iff.mpr
  intro h
  unfold KHeap_A.is_cur_domain_expired at h
  exact hn ((holEq_eq_true _ _).mp ((holConj_eq_true _ _).mp h).2)

private theorem liveScheduleSafe (rH : MachineTypes.machine_state_rest) :
    Schedule.ScheduleSafe (afterInterrupt rH) := by
  apply scheduleSafe_resume rfl (liveDomainNotExpired rH) rfl rfl
  · exact liveTcbRead rH Structures_A.tcb_ext.tcb_sched_context
  · exact ⟨entrySc, liveScRead rH⟩

private theorem scheduleResumeRun (s : Structures_A.state Unit)
    (hrelease : s.release_queue = []) (hdom : KHeap_A.is_cur_domain_expired s = false)
    (hact : s.scheduler_action = .resume_cur_thread) (hrep : s.reprogram_timer = false)
    (htc : KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context s.cur_thread s =
      ({(some s.cur_sc, s)}, false))
    (hsc : KHeap_A.get_sched_context s.cur_sc s = ({(entrySc, s)}, false)) :
    Schedule_A.schedule s = ({((), s)}, false) := by
  have hcheck : Schedule_A.check_domain_time s = ({((), s)}, false) := by
    simp [Schedule_A.check_domain_time, holBind, holGets, holFunApp, holWhen, holReturn, hdom]
  have hsched : Schedule_A.switch_sched_context s = ({((), s)}, false) := by
    unfold Schedule_A.switch_sched_context
    rw [hol_bind_singleton_at _ (show holGets _ s = _ from rfl),
      hol_bind_singleton_at _ (show holGets _ s = _ from rfl), hol_bind_singleton_at _ htc,
      hol_bind_singleton_at _ (show holAssertOpt (some s.cur_sc) s = _ from rfl),
      hol_bind_singleton_at _ hsc]
    simp [holBind, holKBind, holFunApp, holWhen, holEq_eq_true, holNot_eq_true, holReturn,
      holGets, holModify, hrep, Structures_A.abstract_state.cur_sc_update]
    cases s
    simp_all
  have htimer : Schedule_A.sc_and_timer s = ({((), s)}, false) := by
    unfold Schedule_A.sc_and_timer
    rw [hol_bind_singleton_at _ hsched]
    simp [holKBind, holBind, holGets, holFunApp, holWhen, holReturn, hrep]
  change Schedule_A.schedule s = ({((), s)}, false)
  unfold Schedule_A.schedule
  rw [hol_bind_singleton_at _ (emptyReleaseQueue_awakenH hrelease)]
  simp only [holKBind]
  rw [hol_bind_singleton_at _ hcheck]
  simp only [holKBind]
  rw [hol_bind_singleton_at _ (show holGets _ s = _ from rfl),
    hol_bind_singleton_at _ (show holGets _ s = _ from rfl),
    hol_bind_singleton_at _ (show holGets _ s = _ from rfl)]
  simp only [hact, Structures_A.case_scheduler_action]
  rw [hol_bind_singleton_at _ (show holReturn () s = _ from rfl)]
  exact htimer

private theorem liveScheduleRun (rH : MachineTypes.machine_state_rest) :
    Schedule_A.schedule (afterInterrupt rH) = ({((), afterInterrupt rH)}, false) :=
  scheduleResumeRun _ rfl (liveDomainNotExpired rH) rfl rfl
    (liveTcbRead rH Structures_A.tcb_ext.tcb_sched_context) (liveScRead rH)

private theorem liveActivationRun (rH : MachineTypes.machine_state_rest) :
    Tcb.activate_thread_p (afterInterrupt rH) = ({((), afterInterrupt rH)}, false) := by
  let s := afterInterrupt rH
  have hyield : KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_yield_to s.cur_thread s =
      ({(none, s)}, false) := liveTcbRead rH Structures_A.tcb_ext.tcb_yield_to
  have hstate : KHeap_A.get_thread_state s.cur_thread s =
      ({(.Running, s)}, false) := liveTcbRead rH Structures_A.tcb_ext.tcb_state
  change Tcb.activate_thread_p s = ({((), s)}, false)
  simp [Tcb.activate_thread_p, holBind, holGets, holKBind, holReturn, holWhen, holNot_eq_true,
    holEq_eq_true, hyield, hstate]


/-- This interrupt run witnesses the sufficient-refill and scheduling premises
with live TCB and SC objects and concrete externally observable oracle advances. -/
theorem liveInterruptRelated
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let sH := interruptEntryState rH
    let sL := leanState sH rL
    MRelStep (StateRel RestRel Eq) Eq (Syscall.call_kernel_interrupt_p sH)
      (Fl4Spec.callKernel .interrupt sL) := by
  dsimp only
  apply Syscall.patched_callKernel_interrupt_equiv_sufficient hc hop (leanState_related _ rL hr)
  · intro st hstep
    have hrun : KHeap_A.update_time_stamp (interruptEntryState rH) =
        ({((), afterTimeStamp rH)}, false) :=
      timeStampAtCeilingRunH hop rfl rfl minBudget_lt_maxTime
    rw [hrun] at hstep
    have hs := (Prod.mk.inj (Set.mem_singleton_iff.mp hstep)).2
    subst st
    exact interruptEntry_refillH hop rH rL hr
  · intro st hstep
    rw [liveIrqEventRun hc hop rH rL hr] at hstep
    have hs := (Prod.mk.inj (Set.mem_singleton_iff.mp hstep)).2
    subst st
    exact liveScheduleSafe rH


theorem liveInterruptWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let sH := interruptEntryState rH
    let sL := leanState sH rL
    let outH := afterInterrupt rH
    ∃ outL, ((), outH) ∈ (Syscall.call_kernel_interrupt_p sH).1 ∧
      ((), outL) ∈ (Fl4Spec.callKernel .interrupt sL).1 ∧
      (Syscall.call_kernel_interrupt_p sH).2 = false ∧
      ¬ (Fl4Spec.callKernel .interrupt sL).2 ∧
      StateRel RestRel Eq outH outL ∧
      outH.machine_state.irq_state = 1 ∧ outL.machineState.irqState = 1 ∧
      outH.machine_state.time_state = 1 ∧ outL.machineState.timeState = 1 := by
  dsimp only
  let s0 := interruptEntryState rH
  let outH := afterInterrupt rH
  have hfull : Syscall.call_kernel_interrupt_p s0 = ({((), outH)}, false) := by
    have hevent := liveIrqEventRun hc hop rH rL hr
    change Syscall_A.handle_event .Interrupt s0 = ({(.inr (), outH)}, false) at hevent
    have hhandled :
        holHandleE (Syscall_A.handle_event .Interrupt)
          (fun _ => Exceptions_A.without_preemption Syscall_A.preemption_path) s0 =
          ({(.inr (), outH)}, false) := by
      unfold holHandleE holHandleE'
      rw [hol_bind_singleton_at _ hevent]
      rfl
    unfold Syscall.call_kernel_interrupt_p
    rw [hol_bind_singleton_at _ hhandled]
    change holBind Schedule_A.schedule (holKBind Tcb.activate_thread_p) outH = _
    rw [hol_bind_singleton_at _ (liveScheduleRun rH)]
    exact liveActivationRun rH
  have hrel := liveInterruptRelated hc hop rH rL hr
  have hm : ((), outH) ∈ (Syscall.call_kernel_interrupt_p s0).1 := by rw [hfull]; rfl
  obtain ⟨_, outL, hlean, _, hpost⟩ := hrel.2.1 () outH hm
  refine ⟨outL, hm, hlean, by rw [hfull], ?_, hpost, rfl, hpost.machineState_rel.irqState_eq,
    rfl, hpost.machineState_rel.timeState_eq⟩
  intro hf
  have hh := hrel.1.mpr hf
  rw [hfull] at hh
  cases hh


private def waitRights : Set CapRights_A.rights := {CapRights_A.AllowRecv}

private def waitCap : Structures_A.cap := .NotificationCap 0x5000 0 waitRights

private def waitCnode (slot : List Bool) : Option Structures_A.cap :=
  if slot = [false] then some waitCap
  else if slot = [true] then some .NullCap
  else none

private def waitTcb : Structures_A.tcb :=
  { mkTcb .Running (some 0x2000) with tcb_ctable := .CNodeCap 0x4000 1 (List.replicate 63 false) }

private def waitNtfn : Structures_A.notification :=
  { ntfn_obj := .ActiveNtfn 0x62
    ntfn_bound_tcb := none
    ntfn_sc := none
    more := () }

private def waitHeap (p : ObjRef) : Option Structures_A.kernel_object :=
  if p = 0x1000 then some (.TCB waitTcb)
  else if p = 0x4000 then some (.CNode 1 waitCnode)
  else if p = 0x5000 then some (.Notification waitNtfn)
  else nativeHeap entrySc p

def nbWaitEntryState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  { interruptEntryState rH with kheap := waitHeap }

theorem nbWaitEntry_base (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) :
    BaseCarriers (leanState (nbWaitEntryState rH) rL) := by
  have hbase := nativeHeap_base entrySc
  change BaseCarriersFor (fun ptr => (waitHeap ptr).map embKernelObject)
    (embCr3 nativeArch.x64_current_cr3)
  constructor
  · intro ptr obj h
    simp only [waitHeap] at h
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
    exact hbase.noVirtHeap ptr obj h
  · intro ptr size caps slot cap h hcap
    simp only [waitHeap] at h
    split at h <;> try { simp [embKernelObject] at h }
    split at h
    · simp [embKernelObject] at h
      obtain ⟨_, rfl⟩ := h
      simp only [embCnodeContents, waitCnode] at hcap
      split at hcap
      · simp at hcap
        rw [← hcap]
        trivial
      split at hcap
      · simp at hcap
        rw [← hcap]
        trivial
      · simp at hcap
    split at h <;> try { simp [embKernelObject] at h }
    exact hbase.cnodeCaps ptr size caps slot cap h hcap
  · intro ptr t h
    simp only [waitHeap] at h
    split at h
    · simp [embKernelObject] at h
      rw [← h]
      exact ⟨trivial, trivial, trivial, trivial, trivial, rfl, by decide⟩
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
    exact hbase.tcbs ptr t h
  · intro ptr entries index root h hroot
    simp only [waitHeap] at h
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
    split at h <;> try { simp [embKernelObject] at h }
    exact hbase.untaggedAsidEntries ptr entries index root h hroot
  · exact hbase.commonPcid

private def nbWaitTimedState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  { afterTimeStamp rH with kheap := waitHeap }

private theorem waitCnode_wellFormed : Structures_A.well_formed_cnode_n 1 waitCnode = true := by
  apply (holEq_eq_true _ _).mpr
  ext xs
  simp only [holDom, holCollect, Set.mem_ofPred_eq, holEq_eq_true, holSize_list]
  cases xs with
  | nil => simp [waitCnode]
  | cons x xs =>
    cases x <;> cases xs <;> simp [waitCnode]

private theorem getWaitCap_run (rH : MachineTypes.machine_state_rest) :
    CSpace.get_cap_p (0x4000, [false]) (nbWaitTimedState rH) =
      ({(waitCap, nbWaitTimedState rH)}, false) := by
  let s := nbWaitTimedState rH
  have ho : KHeap_A.get_object 0x4000 s = ({(.CNode 1 waitCnode, s)}, false) := rfl
  change CSpace.get_cap_p (0x4000, [false]) s = ({(waitCap, s)}, false)
  unfold CSpace.get_cap_p
  rw [hol_bind_singleton_at _ ho]
  simp [holBind, holAssert, holKBind, holReturn, holAssertOpt, waitCnode_wellFormed, waitCnode]


private theorem setObjectRunH (s : Structures_A.state Unit) (ptr : ObjRef)
    (old new : Structures_A.kernel_object)
    (hheap : s.kheap ptr = some old) (hkind : Structures_A.a_type old = Structures_A.a_type new) :
    KHeap_A.set_object ptr new s =
      ({((), { s with kheap := holFunUpd s.kheap ptr (some new) })}, false) := by
  have hget : KHeap_A.get_object ptr s = ({(old, s)}, false) := by
    unfold KHeap_A.get_object holFunApp KHeap_A.read_object holGetsThe holSwp
    rw [hheap]
    rfl
  unfold KHeap_A.set_object
  rw [hol_bind_singleton_at _ hget]
  simp [holBind, holAssert, holEq_eq_true, hkind, holKBind, holGet, holPut,
    Structures_A.abstract_state.kheap_update]

private theorem getEmptyWaitSlot_run (rH : MachineTypes.machine_state_rest) :
    CSpace.get_cap_p (0x4000, [true]) (nbWaitTimedState rH) =
      ({(.NullCap, nbWaitTimedState rH)}, false) := by
  let s := nbWaitTimedState rH
  have ho : KHeap_A.get_object 0x4000 s = ({(.CNode 1 waitCnode, s)}, false) := rfl
  change CSpace.get_cap_p (0x4000, [true]) s = _
  unfold CSpace.get_cap_p
  rw [hol_bind_singleton_at _ ho]
  simp [holBind, holAssert, holKBind, holReturn, holAssertOpt, waitCnode_wellFormed, waitCnode, s]

private theorem singletonSlot_nonExt (b : Bool) : CSpaceAcc.NonExtTcbSlot [b] := by
  intro h
  have hl := congrArg List.length h
  change 1 = 3 at hl
  omega

private theorem insertWaitCap_safe (rH : MachineTypes.machine_state_rest) :
    CSpace.CapInsertSafe waitCap (0x4000, [false]) (0x4000, [true]) (nbWaitTimedState rH) := by
  intro src st hsrc
  rw [getWaitCap_run rH] at hsrc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hsrc)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, _, _, h⟩
    cases h
  · intro _
    exact Or.inr ⟨0x5000, 0, waitRights, rfl⟩
  · intro old st hold _
    rw [getEmptyWaitSlot_run rH] at hold
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hold)
    exact ⟨Or.inl (singletonSlot_nonExt false), fun _ _ _ => Or.inl (Or.inl (singletonSlot_nonExt true))⟩

private def populatedWaitCnode : List Bool → Option Structures_A.cap :=
  holFunUpd waitCnode [true] (some waitCap)

private theorem setWaitCap_run (rH : MachineTypes.machine_state_rest) :
    let s := nbWaitTimedState rH
    CSpace.set_cap_p waitCap (0x4000, [true]) s =
      ({((), { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 populatedWaitCnode)) })}, false) := by
  let s := nbWaitTimedState rH
  dsimp only
  have ho : KHeap_A.get_object 0x4000 s = ({(.CNode 1 waitCnode, s)}, false) := rfl
  have hslot := singletonSlot_nonExt true
  have hmember : holMember [true] (holDom waitCnode) = true := by
    simp [holMember_eq_true, holDom, waitCnode]
  unfold CSpace.set_cap_p
  simp only [hslot, ↓reduceIte, CSpaceAcc_A.set_cap, holCaseProd_eq]
  change holBind (KHeap_A.get_object 0x4000) _ s = _
  rw [hol_bind_singleton_at _ ho]
  simp only [Structures_A.case_kernel_object, hmember, waitCnode_wellFormed,
    holConj, Bool.true_and, holIf_true, holFunApp]
  rw [KHeap.holBind_return_left]
  refine setObjectRunH s 0x4000 (.CNode 1 waitCnode) (.CNode 1 populatedWaitCnode) rfl ?_
  have hdom : holDom populatedWaitCnode = holDom waitCnode := by
    ext slot
    by_cases h : slot = [true] <;>
      simp [populatedWaitCnode, holFunUpd, holDom, waitCnode, h]
  have hwf : Structures_A.well_formed_cnode_n 1 populatedWaitCnode = true := by
    have h := waitCnode_wellFormed
    unfold Structures_A.well_formed_cnode_n at h ⊢
    simpa only [hdom] using h
  simp [Structures_A.a_type, Structures_A.case_kernel_object, waitCnode_wellFormed, hwf, holIf_true]

theorem liveSetCapWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := nbWaitTimedState rH
    ∃ outH outL,
      ((), outH) ∈ (CSpace.set_cap_p waitCap (0x4000, [true]) s).1 ∧
      ((), outL) ∈ (Fl4Spec.setCap (embCap waitCap) (0x4000, [true]) (leanState s rL)).1 ∧
      ¬ (Fl4Spec.setCap (embCap waitCap) (0x4000, [true]) (leanState s rL)).2 ∧
      StateRel RestRel Eq outH outL ∧
      outL.kheap 0x4000 = some (.cnode 1 (embCnodeContents populatedWaitCnode)) := by
  dsimp only
  let s := nbWaitTimedState rH
  let outH := { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 populatedWaitCnode)) }
  have hsafe : CSpace.SetCapSafe waitCap (0x4000, [true]) s := Or.inl (Or.inl (singletonSlot_nonExt true))
  have hrel := CSpace.patched_setCap_equiv_at waitCap (0x4000, [true])
    (leanState_related s rL hr) hsafe
  have hm : ((), outH) ∈ (CSpace.set_cap_p waitCap (0x4000, [true]) s).1 := by
    rw [setWaitCap_run rH]; rfl
  obtain ⟨_, outL, hlean, _, hpost⟩ := hrel.2.1 () outH hm
  refine ⟨outH, outL, hm, hlean, ?_, hpost, ?_⟩
  · intro hf
    have hh := hrel.1.mpr hf
    rw [setWaitCap_run rH] at hh
    cases hh
  · rw [hpost.kheap_eq]
    simp [outH, holFunUpd, embKernelObject]

private theorem insertWaitCap_run (rH : MachineTypes.machine_state_rest) :
    let s := nbWaitTimedState rH
    let target := { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 populatedWaitCnode)) }
    CSpace.cap_insert_p waitCap (0x4000, [false]) (0x4000, [true]) s = ({((), target)}, false) := by
  let s := nbWaitTimedState rH
  dsimp only
  unfold CSpace.cap_insert_p
  rw [hol_bind_singleton_at _ (getWaitCap_run rH)]
  have hrev : CSpace_A.is_cap_revocable waitCap waitCap = false := by
    simp [CSpace_A.is_cap_revocable, waitCap, Structures_A.case_cap, Structures_A.cap_ep_badge,
      holNot, holEq]
  rw [hrev, KHeap.holBind_return_left, hol_bind_singleton_at _ (getEmptyWaitSlot_run rH)]
  have hassert : holAssert (holEq Structures_A.cap.NullCap .NullCap) s = ({((), s)}, false) := by
    simp [holAssert, holEq]
  rw [hol_bind_singleton_at _ hassert]
  simp only [holKBind]
  have hsrc : CSpace.set_untyped_cap_as_full_p waitCap waitCap (0x4000, [false]) s = ({((), s)}, false) := rfl
  rw [hol_bind_singleton_at _ hsrc]
  simp only [holKBind]
  rw [hol_bind_singleton_at _ (setWaitCap_run rH)]
  let target := { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 populatedWaitCnode)) }
  have hcdt : holFunUpd target.cdt (0x4000, [true]) none = target.cdt := by
    change holFunUpd (fun _ : CslotPtr => (none : Option CslotPtr)) (0x4000, [true]) none = fun _ => none
    funext slot
    simp [holFunUpd]
  have horig : holFunUpd target.is_original_cap (0x4000, [true]) false = target.is_original_cap := by
    change holFunUpd (fun _ : CslotPtr => false) (0x4000, [true]) false = fun _ => false
    funext slot
    simp [holFunUpd]
  have hext : ∀ m, Deterministic_A.do_extended_op m target = ({((), target)}, false) := by
    intro m
    have hwrap : Deterministic_A.state_ext_class.wrap_ext_op m target = holReturn () target := rfl
    simp [Deterministic_A.do_extended_op, hwrap, holBind, holGet, holSelectF, holMkEf,
      holReturn, holCaseProd, holModify, Structures_A.state.exst_update]
  have horigRun : CSpaceAcc_A.set_original (0x4000, [true]) false target = ({((), target)}, false) := by
    unfold CSpaceAcc_A.set_original
    rw [hol_bind_singleton_at _ (show holGets (fun st : Structures_A.state Unit => st.is_original_cap) target = _ from rfl)]
    change holModify (fun st => Structures_A.abstract_state.is_original_cap_update
      (fun _ => holFunUpd target.is_original_cap (0x4000, [true]) false) st) target = _
    rw [horig]
    rfl
  change holBind (holGets fun st : Structures_A.state Unit => st.is_original_cap) _ target = ({((), target)}, false)
  rw [hol_bind_singleton_at _ (show holGets (fun st : Structures_A.state Unit => st.is_original_cap) target = _ from rfl)]
  rw [KHeap.holBind_return_left]
  have hpar : CSpace.should_be_parent_of_p waitCap (target.is_original_cap (0x4000, [false])) waitCap false = false := rfl
  rw [hpar]
  rw [hol_bind_singleton_at _ (show holGets (fun st : Structures_A.state Unit => st.cdt (0x4000, [false])) target = _ from rfl)]
  rw [hol_bind_singleton_at _ (show holGets (fun st : Structures_A.state Unit => st.cdt (0x4000, [true])) target = _ from rfl)]
  have hstep : ∀ cdt : Cdt, holIf false (some ((0x4000, [false]) : CslotPtr)) (cdt (0x4000, [false])) =
      cdt (0x4000, [false]) := fun _ => rfl
  simp only [hstep]
  have hupdate : CSpaceAcc_A.update_cdt
      (fun cdt => holFunUpd cdt (0x4000, [true]) (cdt (0x4000, [false]))) target =
      ({((), target)}, false) := by
    unfold CSpaceAcc_A.update_cdt
    rw [hol_bind_singleton_at _ (show holGets (fun st : Structures_A.state Unit => st.cdt) target = _ from rfl)]
    have hsrcCdt : target.cdt (0x4000, [false]) = none := rfl
    change CSpaceAcc_A.set_cdt (holFunUpd target.cdt (0x4000, [true]) (target.cdt (0x4000, [false]))) target = _
    rw [hsrcCdt, hcdt]
    simp [CSpaceAcc_A.set_cdt, holBind, holGet, holPut, Structures_A.abstract_state.cdt_update]
  rw [hol_bind_singleton_at _ hupdate]
  simp only [holKBind]
  rw [hol_bind_singleton_at _ (hext _)]
  exact horigRun

theorem liveCapInsertWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := nbWaitTimedState rH
    ∃ outH outL,
      ((), outH) ∈ (CSpace.cap_insert_p waitCap (0x4000, [false]) (0x4000, [true]) s).1 ∧
      ((), outL) ∈ (Fl4Spec.capInsert (embCap waitCap) (0x4000, [false]) (0x4000, [true]) (leanState s rL)).1 ∧
      ¬ (Fl4Spec.capInsert (embCap waitCap) (0x4000, [false]) (0x4000, [true]) (leanState s rL)).2 ∧
      StateRel RestRel Eq outH outL ∧
      outL.kheap 0x4000 = some (.cnode 1 (embCnodeContents populatedWaitCnode)) := by
  dsimp only
  let s := nbWaitTimedState rH
  let outH := { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 populatedWaitCnode)) }
  have hrel := CSpace.patched_capInsert_equiv waitCap (0x4000, [false]) (0x4000, [true])
    (leanState_related s rL hr) (insertWaitCap_safe rH)
  have hm : ((), outH) ∈ (CSpace.cap_insert_p waitCap (0x4000, [false]) (0x4000, [true]) s).1 := by
    rw [insertWaitCap_run rH]; rfl
  obtain ⟨_, outL, hlean, _, hpost⟩ := hrel.2.1 () outH hm
  refine ⟨outH, outL, hm, hlean, ?_, hpost, ?_⟩
  · intro hf
    have hh := hrel.1.mpr hf
    rw [insertWaitCap_run rH] at hh
    cases hh
  · rw [hpost.kheap_eq]
    simp [outH, holFunUpd, embKernelObject]

private theorem heapUpdate_current (s : Structures_A.state Unit) (ptr : ObjRef) :
    holFunUpd s.kheap ptr (s.kheap ptr) = s.kheap := by
  funext x
  by_cases h : x = ptr
  · subst x
    simp [holFunUpd]
  · simp [holFunUpd, h]

private theorem waitCapRegister_run (rH : MachineTypes.machine_state_rest) :
    KHeap_A.as_user (nbWaitTimedState rH).cur_thread
      (MachineOps.getRegister Machine_A.cap_register) (nbWaitTimedState rH) =
      ({((0 : Word), nbWaitTimedState rH)}, false) := by
  let s := nbWaitTimedState rH
  have hread : holGetsThe (KHeap_A.get_tcb s.cur_thread) s = ({(waitTcb, s)}, false) := rfl
  have hsame : KHeap_A.set_object s.cur_thread (.TCB waitTcb) s = ({((), s)}, false) := by
    rw [setObjectRunH s s.cur_thread (.TCB waitTcb) (.TCB waitTcb) rfl rfl]
    have hh : s.kheap s.cur_thread = some (.TCB waitTcb) := rfl
    rw [← hh, heapUpdate_current]
  change KHeap_A.as_user s.cur_thread _ s = ({(0, s)}, false)
  unfold KHeap_A.as_user holFunApp
  rw [hol_bind_singleton_at _ hread]
  have hreg : MachineOps.getRegister Machine_A.cap_register
      (Arch_Structs_A.arch_tcb_context_get waitTcb.tcb_arch) =
      ({(0, Arch_Structs_A.arch_tcb_context_get waitTcb.tcb_arch)}, false) := rfl
  have harch : Structures_A.tcb.tcb_arch_update
      (fun _ => Arch_Structs_A.arch_tcb_context_set
        (Arch_Structs_A.arch_tcb_context_get waitTcb.tcb_arch) waitTcb.tcb_arch) waitTcb = waitTcb := rfl
  simp [holBind, holReturn, holSelectF, holCaseProd, hreg, harch, hsame, holKBind]


private def waitCptr : CapRef := Machine_A.data_to_cptr 0

private theorem waitSlot_run (rH : MachineTypes.machine_state_rest) :
    CSpace.lookup_slot_for_thread_p (nbWaitTimedState rH).cur_thread waitCptr (nbWaitTimedState rH) =
      ({(.inr ((0x4000, [false]), []), nbWaitTimedState rH)}, false) := by
  let s := nbWaitTimedState rH
  have hread : holGetsThe (KHeap_A.get_tcb s.cur_thread) s = ({(waitTcb, s)}, false) := rfl
  have hlift : holLiftE (ε := ExceptionTypes_A.lookup_failure)
      (holGetsThe (KHeap_A.get_tcb s.cur_thread)) s = ({(.inr waitTcb, s)}, false) := by
    unfold holLiftE holLiftM
    rw [hol_bind_singleton_at _ hread]
    rfl
  change CSpace.lookup_slot_for_thread_p s.cur_thread waitCptr s = _
  unfold CSpace.lookup_slot_for_thread_p holBindE
  rw [hol_bind_singleton_at _ hlift]
  change CSpace.resolve_address_bits_p (waitTcb.tcb_ctable, waitCptr) s = _
  unfold CSpace.resolve_address_bits_p
  rw [CSpace.holResolveAddrBits.eq_1]
  have hguard : holLe (List.replicate 63 false) waitCptr = true := by
    apply (holLe_eq_true _ _).mpr
    change List.IsPrefix _ _
    exact ⟨[false], by decide⟩
  have hlen : waitCptr.length = 64 := rfl
  have hoff : (waitCptr.drop 63).take 1 = [false] := rfl
  have hrest : waitCptr.drop 64 = [] := rfl
  have hnot : holNot (holLe (List.replicate 63 false) waitCptr) = false := by rw [hguard]; rfl
  have hdepth : holLt (64 : Nat) 64 = false := by
    apply Bool.eq_false_iff.mpr
    simp [holLt_eq_true, HolOrd.ltVal]
  have hnonzero : (64 : Nat) ≠ 0 := by decide
  simp only [waitTcb, hnot, hdepth, hlen, holWhenE, Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte, List.length_replicate, Nat.reduceAdd, hnonzero, hoff, hrest]
  simp [holBindE, holBind, holReturnOk, holReturn, holKBind, s]

private theorem lookupWaitCap_run (rH : MachineTypes.machine_state_rest) :
    CSpace.lookup_cap_p (nbWaitTimedState rH).cur_thread waitCptr (nbWaitTimedState rH) =
      ({(.inr waitCap, nbWaitTimedState rH)}, false) := by
  unfold CSpace.lookup_cap_p holBindE
  rw [hol_bind_singleton_at _ (waitSlot_run rH)]
  change holLiftE (CSpace.get_cap_p (0x4000, [false])) (nbWaitTimedState rH) = _
  unfold holLiftE holLiftM
  rw [hol_bind_singleton_at _ (getWaitCap_run rH)]
  rfl


private theorem notificationPartialInv_eq (n : Structures_A.notification) :
    Lib.partial_inv Structures_A.kernel_object.Notification (.Notification n) = some n := by
  have hu : ∃! x, holEq (Structures_A.kernel_object.Notification x) (.Notification n) = true := by
    refine ⟨n, (holEq_eq_true _ _).mpr rfl, ?_⟩
    intro x hx
    exact Structures_A.kernel_object.Notification.inj ((holEq_eq_true _ _).mp hx)
  unfold Lib.partial_inv holThe
  simp only [(holEx1_eq_true _).mpr hu, holIf_true, hu, ↓reduceDIte]
  exact congrArg some
    ((Classical.choose_spec hu).2 _ ((holEq_eq_true _ _).mpr rfl)).symm

private theorem simpleNotificationRunH (s : Structures_A.state Unit)
    (ptr : ObjRef) (n : Structures_A.notification) (h : s.kheap ptr = some (.Notification n)) :
    KHeap_A.get_simple_ko Structures_A.kernel_object.Notification ptr s = ({(n, s)}, false) := by
  have hobj : KHeap_A.get_object ptr s = ({(.Notification n, s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [h]
    rfl
  unfold KHeap_A.get_simple_ko
  rw [hol_bind_singleton_at _ hobj]
  simp [holAssert, Structures_A.a_type, Structures_A.case_kernel_object, holMember_eq_true,
    holInsert_eq, holBind, holKBind, holCaseOption, notificationPartialInv_eq, holReturn]

private theorem waitNotificationBinding_run (rH : MachineTypes.machine_state_rest) :
    KHeap_A.get_sk_obj_ref Structures_A.kernel_object.Notification
      Structures_A.notification_ext.ntfn_bound_tcb 0x5000 (nbWaitTimedState rH) =
      ({(none, nbWaitTimedState rH)}, false) := by
  unfold KHeap_A.get_sk_obj_ref
  rw [hol_bind_singleton_at _ (simpleNotificationRunH _ _ waitNtfn rfl)]
  rfl


private theorem waitReceiveCptr_run (rH : MachineTypes.machine_state_rest) :
    Syscall.receive_cptr (nbWaitTimedState rH).cur_thread (nbWaitTimedState rH) =
      ({(waitCptr, nbWaitTimedState rH)}, false) := by
  unfold Syscall.receive_cptr holLiftM
  exact hol_bind_singleton_at _ (waitCapRegister_run rH)

private theorem waitReceiveLookup_run (rH : MachineTypes.machine_state_rest) :
    Syscall.receive_lookup (nbWaitTimedState rH).cur_thread waitCptr (nbWaitTimedState rH) =
      ({(.inr waitCap, nbWaitTimedState rH)}, false) := by
  unfold Syscall.receive_lookup Exceptions_A.cap_fault_on_failure holHandleE'
  rw [hol_bind_singleton_at _ (lookupWaitCap_run rH)]
  rfl

private theorem waitNotificationSafe (rH : MachineTypes.machine_state_rest) :
    Syscall.NotificationReceiveSafe (nbWaitTimedState rH) := by
  intro cptr st hreg
  rw [waitReceiveCptr_run rH] at hreg
  obtain ⟨hcptr, hst⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hreg)
  subst cptr st
  rw [waitReceiveLookup_run rH]
  constructor
  · intro fault out h
    simp at h
  · intro cap out h
    obtain ⟨hc, hout⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    cases hc
    subst out
    refine ⟨0x5000, 0, waitRights, rfl, by simp [waitRights], ?_⟩
    intro bound next hrun
    rw [waitNotificationBinding_run rH] at hrun
    exact Or.inr (Prod.mk.inj (Set.mem_singleton_iff.mp hrun)).1


private theorem tcbReadRunH {α : Type} [Nonempty α] (s : Structures_A.state Unit)
    (ptr : ObjRef) (tcb : Structures_A.tcb) (proj : Structures_A.tcb → α)
    (htcb : s.kheap ptr = some (.TCB tcb)) :
    KHeap_A.thread_get proj ptr s = ({(proj tcb, s)}, false) := by
  have hget : KHeap_A.get_tcb ptr s = some tcb := by
    simp [KHeap_A.get_tcb, KHeap_A.read_object, holSwp, holCaseOption, Structures_A.case_kernel_object, htcb]
  have hread : holGetsThe (KHeap_A.get_tcb ptr) s = ({(tcb, s)}, false) := by
    simp [holGetsThe, hget, holAssertOpt, holReturn]
  unfold KHeap_A.thread_get holFunApp
  exact hol_bind_singleton_at _ hread

private theorem setNotificationRunH (s : Structures_A.state Unit) (ptr : ObjRef)
    (before after : Structures_A.notification) (hn : s.kheap ptr = some (.Notification before)) :
    KHeap_A.set_simple_ko Structures_A.kernel_object.Notification ptr after s =
      ({((), { s with kheap := holFunUpd s.kheap ptr (some (.Notification after)) })}, false) := by
  have hobj : KHeap_A.get_object ptr s = ({(.Notification before, s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hn]
    rfl
  have hset := setObjectRunH s ptr (.Notification before) (.Notification after) hn rfl
  unfold KHeap_A.set_simple_ko
  rw [hol_bind_singleton_at _ hobj]
  simp [holAssert, Structures_A.a_type, Structures_A.case_kernel_object, holMember_eq_true,
    holInsert_eq, holBind, holKBind, holNot_eq_true, holEq_eq_true, notificationPartialInv_eq, hset]

private def waitBadge : Word := 0x62

private def badgeTcb : Structures_A.tcb :=
  let ctx : MachineOps.user_context :=
    .UserContext (fun _ => 0) (holFunUpd (fun _ => 0) Machine_A.badge_register waitBadge)
  { waitTcb with tcb_arch := { waitTcb.tcb_arch with tcb_context := ctx } }

private def nbWaitBadgeState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := nbWaitTimedState rH
  { s with kheap := holFunUpd s.kheap s.cur_thread (some (.TCB badgeTcb)) }

private def idleWaitNtfn : Structures_A.notification :=
  { waitNtfn with ntfn_obj := .IdleNtfn }

private def nbWaitResultState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := nbWaitBadgeState rH
  { s with kheap := holFunUpd s.kheap 0x5000 (some (.Notification idleWaitNtfn)) }

private theorem waitSetBadge_run (rH : MachineTypes.machine_state_rest) :
    KHeap_A.as_user (nbWaitTimedState rH).cur_thread (MachineOps.setRegister Machine_A.badge_register waitBadge)
      (nbWaitTimedState rH) = ({((), nbWaitBadgeState rH)}, false) := by
  let s := nbWaitTimedState rH
  have hread : holGetsThe (KHeap_A.get_tcb s.cur_thread) s = ({(waitTcb, s)}, false) := rfl
  have hset := setObjectRunH s s.cur_thread (.TCB waitTcb) (.TCB badgeTcb) rfl rfl
  change KHeap_A.as_user s.cur_thread _ s =
    ({((), { s with kheap := holFunUpd s.kheap s.cur_thread (some (.TCB badgeTcb)) })}, false)
  unfold KHeap_A.as_user holFunApp
  rw [hol_bind_singleton_at _ hread]
  have hreg : MachineOps.setRegister Machine_A.badge_register waitBadge
      (Arch_Structs_A.arch_tcb_context_get waitTcb.tcb_arch) =
      ({((), badgeTcb.tcb_arch.tcb_context)}, false) := rfl
  have harch : Structures_A.tcb.tcb_arch_update
      (fun _ => Arch_Structs_A.arch_tcb_context_set
        badgeTcb.tcb_arch.tcb_context waitTcb.tcb_arch) waitTcb = badgeTcb := rfl
  simp [holBind, holReturn, holSelectF, holCaseProd, hreg, harch, hset, holKBind]

private theorem waitSetNotification_run (rH : MachineTypes.machine_state_rest) :
    KHeap_A.set_simple_ko Structures_A.kernel_object.Notification 0x5000 idleWaitNtfn
      (nbWaitBadgeState rH) = ({((), nbWaitResultState rH)}, false) := by
  apply setNotificationRunH _ _ waitNtfn
  change holFunUpd waitHeap 0x1000 (some (.TCB badgeTcb)) 0x5000 = _
  simp [holFunUpd, Function.update, waitHeap]


private theorem nbWaitTimeStamp_run
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest) :
    KHeap_A.update_time_stamp (nbWaitEntryState rH) = ({((), nbWaitTimedState rH)}, false) :=
  timeStampAtCeilingRunH hop rfl rfl minBudget_lt_maxTime

private theorem waitBudgetRead
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest)
    (hr : RestRel rH rL) :
    let s := nbWaitTimedState rH
    KHeap_A.read_sc_refill_sufficient s.cur_sc s.consumed_time s = some true := by
  let s := nbWaitTimedState rH
  let t := afterTimeStamp rH
  have hs : KHeap_A.read_object s.cur_sc s = some (.SchedContext entrySc 7) := rfl
  have ht : KHeap_A.read_object t.cur_sc t = some (.SchedContext entrySc 7) := rfl
  have h := interruptEntry_refillH hop rH rL hr
  change KHeap_A.read_sc_refill_sufficient t.cur_sc t.consumed_time t = some true at h
  change KHeap_A.read_sc_refill_sufficient s.cur_sc t.consumed_time s = some true
  simp only [KHeap_A.read_sc_refill_sufficient, KHeap_A.read_refill_head, KHeap_A.read_sched_context,
    holOBind, hs, ht, Structures_A.case_kernel_object, holOReturn, holOAssert] at h ⊢
  have hnonempty : holNot (holEq entrySc.sc_refills []) = true := by
    simp [holNot_eq_true, holEq_eq_true, entrySc]
  simp only [hnonempty, ↓reduceIte, holOReturn] at h ⊢
  exact h

private theorem waitBudgetRestart_run
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Ipc_A.check_budget_restart (nbWaitTimedState rH) = ({(true, nbWaitTimedState rH)}, false) := by
  let s := nbWaitTimedState rH
  have hs : StateRel RestRel Eq s (leanState s rL) := leanState_related s rL hr
  have hb := (Ipc.checkBudget_run_sufficient hc hop hs (waitBudgetRead hop rH rL hr)).1
  have hdomain : KHeap_A.is_cur_domain_expired s = false := liveDomainNotExpired rH
  rw [hdomain] at hb
  have hthread : KHeap_A.get_thread_state s.cur_thread s = ({(.Running, s)}, false) :=
    tcbReadRunH s s.cur_thread waitTcb Structures_A.tcb_ext.tcb_state rfl
  change Ipc_A.check_budget_restart s = ({(true, s)}, false)
  unfold Ipc_A.check_budget_restart
  rw [hol_bind_singleton_at _ hb]
  simp [holBind, holGets, holFunApp, holWhen, holReturn, holNot, holConj, holKBind, hthread]

private theorem nbWaitSafe
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Syscall.NbWaitSafe (nbWaitEntryState rH) := by
  intro st htime
  rw [nbWaitTimeStamp_run hop rH] at htime
  have he := (Prod.mk.inj (Set.mem_singleton_iff.mp htime)).2
  subst st
  refine ⟨waitBudgetRead hop rH rL hr, ?_⟩
  intro next hnext
  rw [waitBudgetRestart_run hc hop rH rL hr] at hnext
  have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hnext)).2
  subst next
  exact waitNotificationSafe rH

private theorem waitScRead_run (rH : MachineTypes.machine_state_rest) :
    let s := nbWaitResultState rH
    KHeap_A.get_sched_context s.cur_sc s = ({(entrySc, s)}, false) := by
  let s := nbWaitResultState rH
  have hobj : KHeap_A.get_object s.cur_sc s = ({(.SchedContext entrySc 7, s)}, false) := by
    change holAssertOpt (holFunUpd (holFunUpd waitHeap 0x1000 (some (.TCB badgeTcb)))
      0x5000 (some (.Notification idleWaitNtfn)) 0x2000) s = _
    simp [holFunUpd, Function.update, waitHeap, nativeHeap, holAssertOpt, holReturn]
  change KHeap_A.get_sched_context s.cur_sc s = _
  unfold KHeap_A.get_sched_context
  rw [hol_bind_singleton_at _ hobj]
  rfl

private theorem waitThreadRef_run (rH : MachineTypes.machine_state_rest) :
    let s := nbWaitResultState rH
    KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context s.cur_thread s =
      ({(some s.cur_sc, s)}, false) := by
  let s := nbWaitResultState rH
  apply tcbReadRunH s s.cur_thread badgeTcb Structures_A.tcb_ext.tcb_sched_context
  change holFunUpd (holFunUpd waitHeap 0x1000 (some (.TCB badgeTcb)))
    0x5000 (some (.Notification idleWaitNtfn)) 0x1000 = _
  simp [holFunUpd, Function.update]

private theorem waitFinishReceive_run (rH : MachineTypes.machine_state_rest) :
    let s := nbWaitResultState rH
    holBind (SchedContext_A.maybe_donate_sc s.cur_thread 0x5000) (holKBind
      (holBind (KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context s.cur_thread)
        Sporadic_A.if_sporadic_cur_sc_test_refill_unblock_check)) s = ({((), s)}, false) := by
  let s := nbWaitResultState rH
  have htc : KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context s.cur_thread s =
      ({(some s.cur_sc, s)}, false) := waitThreadRef_run rH
  have hdone : SchedContext_A.maybe_donate_sc s.cur_thread 0x5000 s = ({((), s)}, false) := by
    unfold SchedContext_A.maybe_donate_sc
    rw [hol_bind_singleton_at _ htc]
    simp [holFunApp, holWhen, holEq_eq_true, holReturn]
  have hcheck : Sporadic_A.if_sporadic_cur_sc_test_refill_unblock_check (some s.cur_sc) s =
      ({((), s)}, false) := by
    unfold Sporadic_A.if_sporadic_cur_sc_test_refill_unblock_check Sporadic_A.if_cond_refill_unblock_check
    simp only [holMaybeM]
    have hsc : KHeap_A.get_sched_context s.cur_sc s = ({(entrySc, s)}, false) := waitScRead_run rH
    rw [hol_bind_singleton_at _ hsc]
    simp [holBind, holGets, holReturn, holCaseOption, holCaseBool, holFunApp, holWhen,
      holConj_eq_true, holNot_eq_true, holEq_eq_true, holImp_eq_true, entrySc, baseSc]
  change holBind _ _ s = _
  rw [hol_bind_singleton_at _ hdone]
  simp only [holKBind]
  rw [hol_bind_singleton_at _ htc]
  exact hcheck


private theorem holLiftE_singleton_at {σ ε α : Type}
    {m : HolNonDet σ α} {s t : σ} {a : α} (hm : m s = ({(a, t)}, false)) :
    holLiftE (ε := ε) m s = ({(.inr a, t)}, false) := by
  unfold holLiftE holLiftM
  rw [hol_bind_singleton_at _ hm]
  rfl

private theorem receiveWaitSignal_run (rH : MachineTypes.machine_state_rest) :
    Ipc_A.receive_signal (nbWaitTimedState rH).cur_thread waitCap false (nbWaitTimedState rH) =
      ({((), nbWaitResultState rH)}, false) := by
  let s := nbWaitTimedState rH
  let t := nbWaitBadgeState rH
  let u := nbWaitResultState rH
  have hget : KHeap_A.get_simple_ko Structures_A.kernel_object.Notification 0x5000 s =
      ({(waitNtfn, s)}, false) := simpleNotificationRunH s 0x5000 waitNtfn rfl
  have hset : KHeap_A.set_simple_ko Structures_A.kernel_object.Notification 0x5000 idleWaitNtfn t =
      ({((), u)}, false) := waitSetNotification_run rH
  have hbadge : KHeap_A.as_user s.cur_thread (MachineOps.setRegister Machine_A.badge_register waitBadge) s =
      ({((), t)}, false) := waitSetBadge_run rH
  change Ipc_A.receive_signal s.cur_thread waitCap false s = ({((), u)}, false)
  simp only [Ipc_A.receive_signal, waitCap, Structures_A.case_cap]
  rw [hol_bind_singleton_at _ (show holReturn (0x5000 : Word) s = _ from rfl),
    hol_bind_singleton_at _ hget]
  simp only [waitNtfn, Structures_A.case_ntfn, holFunApp]
  simp only [waitBadge] at hbadge
  rw [hol_bind_singleton_at _ hbadge]
  simp only [holKBind]
  have hset' : KHeap_A.set_simple_ko Structures_A.kernel_object.Notification 0x5000
      (Structures_A.notification.ntfn_obj_update (holK .IdleNtfn) waitNtfn) t =
      ({((), u)}, false) := hset
  simp only [waitNtfn] at hset'
  rw [hol_bind_singleton_at _ hset']
  exact waitFinishReceive_run rH

private theorem handleWaitReceive_run (rH : MachineTypes.machine_state_rest) :
    Syscall.handle_recv_p false false (nbWaitTimedState rH) = ({((), nbWaitResultState rH)}, false) := by
  let s := nbWaitTimedState rH
  let u := nbWaitResultState rH
  have hlookup : Syscall.receive_lookup s.cur_thread waitCptr s = ({(.inr waitCap, s)}, false) :=
    waitReceiveLookup_run rH
  have hbound : KHeap_A.get_sk_obj_ref Structures_A.kernel_object.Notification
      Structures_A.notification_ext.ntfn_bound_tcb 0x5000 s = ({(none, s)}, false) :=
    waitNotificationBinding_run rH
  have hinner : holBindE (Syscall.receive_lookup s.cur_thread waitCptr)
      (Syscall.receive_from_cap false false s.cur_thread waitCptr) s = ({(.inr (), u)}, false) := by
    unfold holBindE
    rw [hol_bind_singleton_at _ hlookup]
    have hright : holMember CapRights_A.AllowRecv waitRights = true :=
      (holMember_eq_true _ _).mpr (by simp [waitRights])
    simp only [waitCap, Syscall.receive_from_cap, hright, ↓reduceIte, holBindE]
    rw [hol_bind_singleton_at _ (holLiftE_singleton_at hbound)]
    simp only [or_true, ↓reduceIte]
    exact holLiftE_singleton_at (receiveWaitSignal_run rH)
  have hcptr : Syscall.receive_cptr s.cur_thread s = ({(waitCptr, s)}, false) :=
    waitReceiveCptr_run rH
  change Syscall.handle_recv_p false false s = ({((), u)}, false)
  unfold Syscall.handle_recv_p
  rw [hol_bind_singleton_at _ (show holGets _ s = _ from rfl), hol_bind_singleton_at _ hcptr]
  unfold holCatch
  rw [hol_bind_singleton_at _ hinner]
  rfl

private theorem waitEvent_run
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Syscall.handle_nbwait_p (nbWaitEntryState rH) = ({(.inr (), nbWaitResultState rH)}, false) := by
  unfold Syscall.handle_nbwait_p holBindE
  rw [hol_bind_singleton_at _ (holLiftE_singleton_at (nbWaitTimeStamp_run hop rH))]
  dsimp only
  rw [hol_bind_singleton_at _ (holLiftE_singleton_at (waitBudgetRestart_run hc hop rH rL hr))]
  simp only [holWhenE, ↓reduceIte]
  exact holLiftE_singleton_at (handleWaitReceive_run rH)


private theorem waitResult_tcb (rH : MachineTypes.machine_state_rest) :
    (nbWaitResultState rH).kheap 0x1000 = some (.TCB badgeTcb) := by
  change holFunUpd (holFunUpd waitHeap 0x1000 (some (.TCB badgeTcb)))
    0x5000 (some (.Notification idleWaitNtfn)) 0x1000 = _
  simp [holFunUpd, Function.update]

private theorem waitResult_ntfn (rH : MachineTypes.machine_state_rest) :
    (nbWaitResultState rH).kheap 0x5000 = some (.Notification idleWaitNtfn) := by
  simp [nbWaitResultState, holFunUpd, Function.update]

private theorem waitScheduleSafe (rH : MachineTypes.machine_state_rest) :
    Schedule.ScheduleSafe (nbWaitResultState rH) :=
  scheduleSafe_resume rfl (liveDomainNotExpired rH) rfl rfl (waitThreadRef_run rH) ⟨entrySc, waitScRead_run rH⟩

private theorem waitScheduleRun (rH : MachineTypes.machine_state_rest) :
    Schedule_A.schedule (nbWaitResultState rH) = ({((), nbWaitResultState rH)}, false) :=
  scheduleResumeRun _ rfl (liveDomainNotExpired rH) rfl rfl (waitThreadRef_run rH) (waitScRead_run rH)

private theorem waitActivationRun (rH : MachineTypes.machine_state_rest) :
    Tcb.activate_thread_p (nbWaitResultState rH) = ({((), nbWaitResultState rH)}, false) := by
  let s := nbWaitResultState rH
  have htc : s.kheap s.cur_thread = some (.TCB badgeTcb) := waitResult_tcb rH
  have hyield : KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_yield_to s.cur_thread s =
      ({(none, s)}, false) := tcbReadRunH s s.cur_thread badgeTcb Structures_A.tcb_ext.tcb_yield_to htc
  have hstate : KHeap_A.get_thread_state s.cur_thread s =
      ({(.Running, s)}, false) := tcbReadRunH s s.cur_thread badgeTcb Structures_A.tcb_ext.tcb_state htc
  change Tcb.activate_thread_p s = ({((), s)}, false)
  simp [Tcb.activate_thread_p, holBind, holGets, holKBind, holReturn, holWhen, holNot_eq_true,
    holEq_eq_true, hyield, hstate]

private theorem waitRefillRun
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := nbWaitTimedState rH
    KHeap_A.get_sc_refill_sufficient s.cur_sc s.consumed_time s = ({(true, s)}, false) := by
  dsimp only
  simp [KHeap_A.get_sc_refill_sufficient, holGetsThe, waitBudgetRead hop rH rL hr, holAssertOpt, holReturn]

private theorem waitPatchedBudgetRestartRun
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Ipc.check_budget_restart_p (nbWaitTimedState rH) = ({(true, nbWaitTimedState rH)}, false) := by
  let s := nbWaitTimedState rH
  have hbudget : Ipc.check_budget_p s = ({(true, s)}, false) := by
    unfold Ipc.check_budget_p
    rw [hol_bind_singleton_at _ (show holGets _ s = _ from rfl),
      hol_bind_singleton_at _ (show holGets _ s = _ from rfl),
      hol_bind_singleton_at _ (waitRefillRun hop rH rL hr)]
    simp [holIf_true, holGets, holBind, holReturn, holNot, s]
    exact liveDomainNotExpired rH
  have hthread : KHeap_A.get_thread_state s.cur_thread s = ({(.Running, s)}, false) :=
    tcbReadRunH s s.cur_thread waitTcb Structures_A.tcb_ext.tcb_state rfl
  unfold Ipc.check_budget_restart_p
  rw [hol_bind_singleton_at _ hbudget]
  simp [holBind, holGets, holWhen, holReturn, holNot, holConj, holKBind, hthread, s]

private theorem waitGeneralReceiveSafe (rH : MachineTypes.machine_state_rest) :
    Syscall.HandleRecvSafe false false (nbWaitTimedState rH) := by
  intro cptr t hreg
  rw [waitReceiveCptr_run rH] at hreg
  obtain ⟨hcptr, ht⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hreg)
  subst cptr t
  intro _ _ _ _ hlookup
  rw [waitReceiveLookup_run rH] at hlookup
  cases (Prod.mk.inj (Set.mem_singleton_iff.mp hlookup)).1

private theorem waitGeneralEventRun
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Syscall.handle_syscall_p nativePlatform.hugePages .SysNBWait (nbWaitEntryState rH) =
      ({(.inr (), nbWaitResultState rH)}, false) := by
  unfold Syscall.handle_syscall_p holBindE holKBind
  rw [hol_bind_singleton_at _ (holLiftE_singleton_at (nbWaitTimeStamp_run hop rH))]
  dsimp only
  rw [hol_bind_singleton_at _ (holLiftE_singleton_at (waitPatchedBudgetRestartRun hop rH rL hr))]
  simp only [holWhenE, ↓reduceIte, Syscall.syscall_dispatch_p, Exceptions_A.without_preemption]
  exact holLiftE_singleton_at (handleWaitReceive_run rH)

private theorem waitGeneralKernelSafe
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Syscall.CallKernelSafe nativePlatform.hugePages (.SyscallEvent .SysNBWait) (nbWaitEntryState rH)
      (leanState (nbWaitEntryState rH) rL) := by
  refine
    { carriers := (leanState_related _ _ hr).baseCarriers_iff.mp (nbWaitEntry_base rH rL)
      eventSafe := ?_
      preemption := ?_
      schedule := ?_ }
  · constructor
    · intro t h
      rw [nbWaitTimeStamp_run hop rH] at h
      have ht := (Prod.mk.inj (Set.mem_singleton_iff.mp h)).2
      subst t
      intro u hb
      rw [waitRefillRun hop rH rL hr] at hb
      cases (Prod.mk.inj (Set.mem_singleton_iff.mp hb)).1
    · intro tH _ htime _ uH _ hbudget _
      rw [nbWaitTimeStamp_run hop rH] at htime
      have ht := (Prod.mk.inj (Set.mem_singleton_iff.mp htime)).2
      subst tH
      rw [waitPatchedBudgetRestartRun hop rH rL hr] at hbudget
      have hu := (Prod.mk.inj (Set.mem_singleton_iff.mp hbudget)).2
      subst uH
      exact waitGeneralReceiveSafe rH
  · intro t h
    change (Sum.inl (), t) ∈ (Syscall.handle_syscall_p nativePlatform.hugePages .SysNBWait
      (nbWaitEntryState rH)).1 at h
    rw [waitGeneralEventRun hop rH rL hr] at h
    cases (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1
  · intro result t h
    change (result, t) ∈ (holHandleE (Syscall.handle_syscall_p nativePlatform.hugePages .SysNBWait)
      (fun _ => Exceptions_A.without_preemption Syscall.preemption_path_p) (nbWaitEntryState rH)).1 at h
    unfold holHandleE holHandleE' at h
    rw [hol_bind_singleton_at _ (waitGeneralEventRun hop rH rL hr)] at h
    have ht := (Prod.mk.inj (Set.mem_singleton_iff.mp h)).2
    subst t
    exact waitScheduleSafe rH

/-- Nonblocking wait consumes an active notification and returns its badge on
both sides. The same successful execution discharges all reached entry guards. -/
theorem liveNbWaitWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let sH := nbWaitEntryState rH
    let sL := leanState sH rL
    let outH := nbWaitResultState rH
    ∃ outL, ((), outH) ∈ (Syscall.call_kernel_p nativePlatform.hugePages (.SyscallEvent .SysNBWait) sH).1 ∧
      ((), outL) ∈ (Fl4Spec.callKernel (.syscallEvent .sysNBWait) sL).1 ∧
      (Syscall.call_kernel_p nativePlatform.hugePages (.SyscallEvent .SysNBWait) sH).2 = false ∧
      ¬ (Fl4Spec.callKernel (.syscallEvent .sysNBWait) sL).2 ∧
      StateRel RestRel Eq outH outL ∧
      (∃ tcb, outL.kheap 0x1000 = some (.tcb tcb) ∧
        tcb.tcbArch.tcbContext.userRegs Fl4Spec.badge_register = (0x62 : Word)) ∧
      (∃ ntfn, outL.kheap 0x5000 = some (.notification ntfn) ∧ ntfn.ntfnObj = .idleNtfn) := by
  dsimp only
  let s := nbWaitEntryState rH
  let u := nbWaitResultState rH
  have he := waitGeneralEventRun hop rH rL hr
  have hruns : Syscall.call_kernel_p nativePlatform.hugePages (.SyscallEvent .SysNBWait) s =
      ({((), u)}, false) := by
    have hhandled : holHandleE (Syscall.handle_syscall_p nativePlatform.hugePages .SysNBWait)
        (fun _ => Exceptions_A.without_preemption Syscall.preemption_path_p) s =
        ({(.inr (), u)}, false) := by
      unfold holHandleE holHandleE'
      rw [hol_bind_singleton_at _ he]
      rfl
    change holBind
      (holHandleE (Syscall.handle_syscall_p nativePlatform.hugePages .SysNBWait)
        (fun _ => Exceptions_A.without_preemption Syscall.preemption_path_p))
      (holKBind (holBind Schedule_A.schedule (holKBind Tcb.activate_thread_p))) s = _
    rw [hol_bind_singleton_at _ hhandled]
    change holBind Schedule_A.schedule (holKBind Tcb.activate_thread_p) u = _
    rw [hol_bind_singleton_at _ (waitScheduleRun rH)]
    exact waitActivationRun rH
  have hrel := Syscall.patched_callKernel_equiv hc hop nativePlatform.hugePages (.SyscallEvent .SysNBWait)
    (leanState_related s rL hr) (waitGeneralKernelSafe hop rH rL hr)
  have hm : ((), u) ∈ (Syscall.call_kernel_p nativePlatform.hugePages (.SyscallEvent .SysNBWait) s).1 := by rw [hruns]; rfl
  obtain ⟨_, outL, hout, _, hpost⟩ := hrel.2.1 () u hm
  refine ⟨outL, hm, hout, by rw [hruns], ?_, hpost, ?_, ?_⟩
  · intro hf
    have hbad := hrel.1.mpr hf
    rw [hruns] at hbad
    cases hbad
  · refine ⟨embTcb badgeTcb, ?_, ?_⟩
    · rw [hpost.kheap_eq, waitResult_tcb]
      rfl
    · rw [Machine.badge_register_eq]
      change embUserRegs (holFunUpd (fun _ => 0) Machine_A.badge_register waitBadge)
        (embRegister Machine_A.badge_register) = _
      rw [embUserRegs_embRegister]
      simp [holFunUpd, Function.update, waitBadge]
  · refine ⟨embNotification idleWaitNtfn, ?_, rfl⟩
    rw [hpost.kheap_eq, waitResult_ntfn]
    rfl


private def oneTickInterruptState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := oneTickStamped rH
  { s with machine_state := { s.machine_state with irq_state := 1 } }

private theorem oneTickRefillRead
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := oneTickStamped rH
    KHeap_A.read_sc_refill_sufficient s.cur_sc s.consumed_time s = some true := by
  let sH := oneTickStamped rH
  let sL := leanState sH rL
  have hcap : Fl4Spec.MIN_BUDGET ≤ Fl4Spec.maxTime - 1 := by
    have h := minBudget_one_tick_slack hop
    have hn := minBudget_lt_maxTime
    unfold Fl4Spec.maxTime at h hn ⊢
    bv_omega
  have hread : Fl4Spec.readScRefillSufficient sL.curSc sL.consumedTime sL = some true := by
    simp [sH, sL, leanState, oneTickStamped, interruptEntryState, referenceState, nativeHeap, entrySc,
      embKernelObject, embSchedContext, embRefill, Fl4Spec.readScRefillSufficient,
      Fl4Spec.readRefillHead, Fl4Spec.readSchedContext, Fl4Spec.readObject, Fl4Spec.refillHd,
      Fl4Spec.refillSufficient, Fl4Spec.refillCapacity, Fl4Spec.the, Fl4Spec.Lookup.oassert,
      Fl4Spec.Lookup.oreturn, bind, ReaderT.bind]
    exact hcap
  have ht := KHeap.readScRefillSufficient_equiv hop sH.cur_sc sH.consumed_time sH sL
    (leanState_related sH rL hr)
  change OptRel Eq (KHeap_A.read_sc_refill_sufficient sH.cur_sc sH.consumed_time sH)
    (Fl4Spec.readScRefillSufficient sL.curSc sL.consumedTime sL) at ht
  rw [hread] at ht
  cases h : KHeap_A.read_sc_refill_sufficient sH.cur_sc sH.consumed_time sH with
  | none => simp [h, OptRel] at ht
  | some result =>
    have htrue : result = true := by simpa only [h, OptRel] using ht
    exact h.trans (congrArg some htrue)

private theorem oneTickBudgetRead
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := oneTickStamped rH
    KHeap_A.get_sc_refill_sufficient s.cur_sc s.consumed_time s = ({(true, s)}, false) := by
  intro s
  have hread := oneTickRefillRead hop rH rL hr
  change KHeap_A.read_sc_refill_sufficient s.cur_sc s.consumed_time s = _ at hread
  simp [KHeap_A.get_sc_refill_sufficient, holGetsThe, hread, holAssertOpt, holReturn]

private theorem oneTickInterruptEvent_run
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Syscall.handle_interrupt_p (oneTickEntry rH) = ({(.inr (), oneTickInterruptState rH)}, false) := by
  let s := oneTickStamped rH
  have hb : Ipc.check_budget_p s = ({(!KHeap_A.is_cur_domain_expired s, s)}, false) := by
    unfold Ipc.check_budget_p
    rw [hol_bind_singleton_at _ (show holGets _ s = _ from rfl),
      hol_bind_singleton_at _ (show holGets _ s = _ from rfl),
      hol_bind_singleton_at _ (oneTickBudgetRead hop rH rL hr)]
    simp [holIf_true, holGets, holBind, holReturn, holNot, s]
  have hirq := machineOperationRunH (MachineOps.getActiveIRQ false) s _ _
    (maskedIrqRunH s.machine_state fun _ => rfl)
  have hhandle : Interrupt_A.maybe_handle_interrupt false s =
      ({((), oneTickInterruptState rH)}, false) := by
    unfold Interrupt_A.maybe_handle_interrupt holFunApp
    rw [hol_bind_singleton_at _ hirq]
    rfl
  have hrun : holBind KHeap_A.update_time_stamp
      (holKBind (holBind Ipc.check_budget_p (holKBind (Interrupt_A.maybe_handle_interrupt false))))
      (oneTickEntry rH) = ({((), oneTickInterruptState rH)}, false) := by
    rw [hol_bind_singleton_at _ (oneTickStamp_run hop rH)]
    change holBind Ipc.check_budget_p (holKBind (Interrupt_A.maybe_handle_interrupt false)) s = _
    rw [hol_bind_singleton_at _ hb]
    exact hhandle
  unfold Syscall.handle_interrupt_p Exceptions_A.without_preemption
  exact holLiftE_singleton_at hrun

private theorem oneTickHandled_run
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    holHandleE Syscall.handle_interrupt_p
      (fun _ => Exceptions_A.without_preemption Syscall.preemption_path_p)
      (oneTickEntry rH) = ({(.inr (), oneTickInterruptState rH)}, false) := by
  unfold holHandleE holHandleE'
  rw [hol_bind_singleton_at _ (oneTickInterruptEvent_run hop rH rL hr)]
  rfl

private theorem oneTickDomainNotExpired (rH : MachineTypes.machine_state_rest) :
    KHeap_A.is_cur_domain_expired (oneTickInterruptState rH) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold KHeap_A.is_cur_domain_expired at h
  have hn : (Fl4Spec.maxTime - 1 : Word) ≠ 0 := by decide
  exact hn ((holEq_eq_true _ _).mp ((holConj_eq_true _ _).mp h).2)

private theorem oneTickScRun (rH : MachineTypes.machine_state_rest) :
    let s := oneTickInterruptState rH
    KHeap_A.get_sched_context s.cur_sc s = ({(entrySc, s)}, false) := by
  intro s
  have hget : KHeap_A.get_object s.cur_sc s = ({(.SchedContext entrySc 7, s)}, false) := rfl
  unfold KHeap_A.get_sched_context
  rw [hol_bind_singleton_at _ hget]
  rfl

private theorem oneTickTcbRun {α : Type} [Nonempty α] (rH : MachineTypes.machine_state_rest)
    (proj : Structures_A.tcb → α) :
    let s := oneTickInterruptState rH
    KHeap_A.thread_get proj s.cur_thread s =
      ({(proj (mkTcb .Running (some 0x2000)), s)}, false) :=
  tcbReadRunH _ _ _ proj rfl

private theorem oneTickNonSyscallKernelSafe
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    Syscall.NonSyscallKernelSafe .Interrupt (oneTickEntry rH) := by
  refine ⟨?_, ?_, ?_⟩
  · intro next hm
    rw [oneTickStamp_run hop rH] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    intro shorter hs
    rw [oneTickBudgetRead hop rH rL hr] at hs
    cases (Prod.mk.inj (Set.mem_singleton_iff.mp hs)).1
  · intro next hm
    change (Sum.inl (), next) ∈ (Syscall.handle_interrupt_p (oneTickEntry rH)).1 at hm
    rw [oneTickInterruptEvent_run hop rH rL hr] at hm
    cases (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).1
  · intro result next hm
    change (result, next) ∈ (holHandleE Syscall.handle_interrupt_p
      (fun _ => Exceptions_A.without_preemption Syscall.preemption_path_p) (oneTickEntry rH)).1 at hm
    rw [oneTickHandled_run hop rH rL hr] at hm
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    exact scheduleSafe_resume rfl (oneTickDomainNotExpired rH) rfl rfl
      (oneTickTcbRun rH Structures_A.tcb_ext.tcb_sched_context) ⟨entrySc, oneTickScRun rH⟩

/-- A masked interrupt runs through the kernel entry with a positive elapsed tick,
both oracle positions advancing and corresponding successful post-states. -/
theorem liveOneTickInterruptWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let sH := oneTickEntry rH
    let sL := leanState sH rL
    let outH := oneTickInterruptState rH
    ∃ outL, ((), outH) ∈ (Syscall.call_kernel_p nativePlatform.hugePages .Interrupt sH).1 ∧
      ((), outL) ∈ (Fl4Spec.callKernel .interrupt sL).1 ∧
      (Syscall.call_kernel_p nativePlatform.hugePages .Interrupt sH).2 = false ∧
      ¬ (Fl4Spec.callKernel .interrupt sL).2 ∧ StateRel RestRel Eq outH outL ∧
      outL.machineState.irqState = 1 ∧ outL.machineState.timeState = 1 ∧
      outL.consumedTime = 1 ∧ outL.domainTime = Fl4Spec.maxTime - 1 := by
  dsimp only
  let s := oneTickEntry rH
  let out := oneTickInterruptState rH
  have hsched := scheduleResumeRun out rfl (oneTickDomainNotExpired rH) rfl rfl
    (oneTickTcbRun rH Structures_A.tcb_ext.tcb_sched_context) (oneTickScRun rH)
  have hactivation : Tcb.activate_thread_p out = ({((), out)}, false) := by
    have hyield : KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_yield_to out.cur_thread out =
        ({(none, out)}, false) := oneTickTcbRun rH Structures_A.tcb_ext.tcb_yield_to
    have hstate : KHeap_A.get_thread_state out.cur_thread out =
        ({(.Running, out)}, false) := oneTickTcbRun rH Structures_A.tcb_ext.tcb_state
    simp [Tcb.activate_thread_p, holBind, holGets, holKBind, holReturn, holWhen, holNot_eq_true,
      holEq_eq_true, hyield, hstate]
  have hrun : Syscall.call_kernel_p nativePlatform.hugePages .Interrupt s = ({((), out)}, false) := by
    change holBind (holHandleE Syscall.handle_interrupt_p
      (fun _ => Exceptions_A.without_preemption Syscall.preemption_path_p))
      (holKBind (holBind Schedule_A.schedule (holKBind Tcb.activate_thread_p))) s = _
    rw [hol_bind_singleton_at _ (oneTickHandled_run hop rH rL hr)]
    change holBind Schedule_A.schedule (holKBind Tcb.activate_thread_p) out = _
    rw [hol_bind_singleton_at _ hsched]
    exact hactivation
  have hbase : BaseCarriers (leanState s rL) := interruptEntry_base rH rL
  have hsafe := oneTickNonSyscallKernelSafe hop rH rL hr
  have hi : Syscall.CallKernelSafe nativePlatform.hugePages .Interrupt s (leanState s rL) :=
    { carriers := (leanState_related s rL hr).baseCarriers_iff.mp hbase
      eventSafe := hsafe.1
      preemption := hsafe.2.1
      schedule := hsafe.2.2 }
  have hrel := Syscall.patched_callKernel_equiv hc hop nativePlatform.hugePages .Interrupt
    (leanState_related s rL hr) hi
  have hm : ((), out) ∈ (Syscall.call_kernel_p nativePlatform.hugePages .Interrupt s).1 := by rw [hrun]; rfl
  obtain ⟨_, outL, hmem, _, hpost⟩ := hrel.2.1 () out hm
  refine ⟨outL, hm, hmem, by rw [hrun], ?_, hpost, hpost.machineState_rel.irqState_eq,
    hpost.machineState_rel.timeState_eq, hpost.consumedTime_eq, hpost.domainTime_eq⟩
  intro hf
  have hbad := hrel.1.mpr hf
  rw [hrun] at hbad
  cases hbad


private def witnessCnode (first second : Structures_A.cap) (slot : List Bool) : Option Structures_A.cap :=
  if slot = [false] then some first
  else if slot = [true] then some second
  else none

private theorem witnessCnode_wellFormed (first second : Structures_A.cap) :
    Structures_A.well_formed_cnode_n 1 (witnessCnode first second) = true := by
  apply (holEq_eq_true _ _).mpr
  ext xs
  simp only [holDom, holCollect, Set.mem_ofPred_eq, holEq_eq_true, holSize_list]
  cases xs with
  | nil => simp [witnessCnode]
  | cons b tail => cases b <;> cases tail <;> simp [witnessCnode]

private theorem getCnodeSlotRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (first second : Structures_A.cap) (flag : Bool)
    (hheap : s.kheap ptr = some (.CNode 1 (witnessCnode first second))) :
    CSpace.get_cap_p (ptr, [flag]) s = ({(if flag then second else first, s)}, false) := by
  have hobj : KHeap_A.get_object ptr s = ({(.CNode 1 (witnessCnode first second), s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hheap]
    rfl
  unfold CSpace.get_cap_p
  cases flag <;> rw [hol_bind_singleton_at _ hobj] <;>
    simp [holBind, holAssert, holKBind, holReturn, holAssertOpt, witnessCnode_wellFormed, witnessCnode]

private theorem setCnodeSlotRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (first second cap : Structures_A.cap) (flag : Bool)
    (hheap : s.kheap ptr = some (.CNode 1 (witnessCnode first second))) :
    let caps := holFunUpd (witnessCnode first second) [flag] (some cap)
    let out := { s with kheap := holFunUpd s.kheap ptr (some (.CNode 1 caps)) }
    CSpace.set_cap_p cap (ptr, [flag]) s = ({((), out)}, false) := by
  dsimp only
  have hobj : KHeap_A.get_object ptr s = ({(.CNode 1 (witnessCnode first second), s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hheap]
    rfl
  let updated := holFunUpd (witnessCnode first second) [flag] (some cap)
  have hmember : holMember [flag] (holDom (witnessCnode first second)) = true := by
    cases flag <;> simp [holMember_eq_true, holDom, witnessCnode]
  unfold CSpace.set_cap_p
  simp only [singletonSlot_nonExt flag, ↓reduceIte, CSpaceAcc_A.set_cap, holCaseProd_eq]
  change holBind (KHeap_A.get_object ptr) _ s = _
  rw [hol_bind_singleton_at _ hobj]
  simp only [Structures_A.case_kernel_object, hmember, witnessCnode_wellFormed,
    holConj, Bool.true_and, holIf_true, holFunApp]
  rw [KHeap.holBind_return_left]
  refine setObjectRunH s ptr (.CNode 1 (witnessCnode first second)) (.CNode 1 updated) hheap ?_
  have hdom : holDom updated = holDom (witnessCnode first second) := by
    ext slot
    by_cases heq : slot = [flag]
    · subst slot
      cases flag <;> simp [updated, holDom, witnessCnode]
    · simp [updated, holDom, heq]
  have hwf : Structures_A.well_formed_cnode_n 1 updated = true := by
    have h := witnessCnode_wellFormed first second
    unfold Structures_A.well_formed_cnode_n at h ⊢
    simpa only [hdom] using h
  simp [Structures_A.a_type, Structures_A.case_kernel_object, witnessCnode_wellFormed, hwf, holIf_true]

private theorem relatedSuccessfulRun {αH αL σH σL : Type}
    {SR : σH → σL → Prop} {Ra : αH → αL → Prop} {retH : αH} {outH : σH}
    {runH : Set (αH × σH) × Bool} {runL : Set (αL × σL) × Prop}
    (hm : MRelStep SR Ra runH runL) (hr : runH = ({(retH, outH)}, false)) :
    ∃ retL outL, (retL, outL) ∈ runL.1 ∧ Ra retH retL ∧ SR outH outL ∧ ¬runL.2 := by
  obtain ⟨retL, outL, hmem, heq, hpost⟩ := hm.2.1 retH outH (by rw [hr]; rfl)
  exact ⟨retL, outL, hmem, heq, hpost, fun h => by simpa only [hr, Bool.false_eq_true] using hm.1.mpr h⟩

private def capWitnessState (rH : MachineTypes.machine_state_rest)
    (first second : Structures_A.cap) : Structures_A.state Unit :=
  { referenceState rH with
    kheap := fun ptr => if ptr = 0x4000 then some (.CNode 1 (witnessCnode first second)) else none }

private theorem capWitnessBase (rH : MachineTypes.machine_state_rest) (rL : MachineStateRest)
    (first second : Structures_A.cap) (hfirst : BaseCap (embCap first)) (hsecond : BaseCap (embCap second)) :
    BaseCarriers (leanState (capWitnessState rH first second) rL) := by
  change BaseCarriersFor (fun ptr => ((capWitnessState rH first second).kheap ptr).map embKernelObject)
    (embCr3 nativeArch.x64_current_cr3)
  constructor
  · intro ptr a h
    by_cases hptr : ptr = 0x4000 <;> simp [capWitnessState, hptr, embKernelObject] at h
  · intro ptr size caps slot cap h hcap
    by_cases hptr : ptr = 0x4000
    · simp [capWitnessState, hptr, embKernelObject] at h
      obtain ⟨_, rfl⟩ := h
      simp only [embCnodeContents, witnessCnode] at hcap
      split at hcap
      · simpa [← Option.some.inj hcap] using hfirst
      split at hcap
      · simpa [← Option.some.inj hcap] using hsecond
      · simp at hcap
    · change (if ptr = (0x4000 : ObjRef) then some (Structures_A.kernel_object.CNode 1
        (witnessCnode first second)) else none).map embKernelObject = _ at h
      rw [ite_eq_right hptr] at h
      cases h
  · intro ptr t h
    by_cases hptr : ptr = 0x4000 <;> simp [capWitnessState, hptr, embKernelObject] at h
  · intro ptr entries index root h _
    by_cases hptr : ptr = 0x4000 <;> simp [capWitnessState, hptr, embKernelObject] at h
  · exact (nativeHeap_base baseSc).commonPcid

private abbrev capWitnessSlot : CslotPtr := (0x4000, [false])

private def witnessFrame : Arch_Structs_A.arch_cap :=
  .PageCap false 0x6000 VMRights_A.vm_read_write .VMVSpaceMap .X64SmallPage (some (1, 0))

private def clearedWitnessFrame : Structures_A.cap :=
  .ArchObjectCap (.PageCap false 0x6000 VMRights_A.vm_read_write .VMNoMap .X64SmallPage none)

private theorem witnessFrame_base : BaseCap (embCap (.ArchObjectCap witnessFrame)) := by
  constructor
  · intro he
    cases he
  change ∀ asid addr, some ((1 : Asid), (0 : VSpaceRef)) = some (asid, addr) → BaseAsid asid
  intro asid addr h
  have ha := (Prod.mk.inj (Option.some.inj h)).1
  subst asid
  unfold BaseAsid
  decide

private theorem witnessPageUnmapPrefixRun (rH : MachineTypes.machine_state_rest) :
    let s := capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap
    ArchVSpace_A.unmap_page .X64SmallPage 1 0 0x6000 s = ({((), s)}, false) := by
  let s := capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap
  have hfind : ArchVSpace_A.find_vspace_for_asid 1 s =
      ({(.inl .InvalidRoot, s)}, false) := by
    unfold ArchVSpace_A.find_vspace_for_asid
    have ha : holLt (HolZero.zeroVal (α := Word)) (1 : Word) = true :=
      (holLt_eq_true _ _).mpr (by change (0 : Word) < 1; decide)
    have hassert : holAssertE (ε := ExceptionTypes_A.lookup_failure)
        (holLt (HolZero.zeroVal (α := Word)) (1 : Word)) s = ({(.inr (), s)}, false) := by
      rw [ha]
      apply holLiftE_singleton_at
      simp [holAssert]
    dsimp only [holBindE]
    erw [hol_bind_singleton_at _ hassert]
    simp [holBind, holLiftE, holLiftM, holGets, holReturn,
      holCaseOption, holThrowError, holReturnOk, holFunApp, holKBind, holComp,
      capWitnessState, nativeArch, referenceState, s]
  change ArchVSpace_A.unmap_page .X64SmallPage 1 0 0x6000 s = _
  unfold ArchVSpace_A.unmap_page holCatch
  have hbound (f : ObjRef → HolNonDet (Structures_A.state Unit)
      (Sum ExceptionTypes_A.lookup_failure Unit)) :
      holBindE (ArchVSpace_A.find_vspace_for_asid 1) f s = ({(.inl .InvalidRoot, s)}, false) := by
    unfold holBindE
    rw [hol_bind_singleton_at _ hfind]
    rfl
  rw [hol_bind_singleton_at _ (hbound _)]
  rfl

private theorem witnessPageUnmapSafe (rH : MachineTypes.machine_state_rest) :
    ArchInvoke.PageUnmapSafe witnessFrame capWitnessSlot
      (capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap) := by
  constructor
  · intro a v h
    injection h with he
    have ha := (Prod.mk.inj he).1
    subst a
    unfold BaseAsid
    decide
  · intro t ht
    change ((), t) ∈ (ArchVSpace_A.unmap_page .X64SmallPage 1 0 0x6000 _).1 at ht
    rw [witnessPageUnmapPrefixRun rH] at ht
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp ht)).2
    subst t
    intro cap target hcap
    rw [getCnodeSlotRun _ 0x4000 (.ArchObjectCap witnessFrame) .NullCap false rfl] at hcap
    have hc := (Prod.mk.inj (Set.mem_singleton_iff.mp hcap)).1
    subst cap
    exact ⟨rfl, Or.inl (Or.inl (singletonSlot_nonExt false))⟩

private def clearedFrameState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap
  let caps := holFunUpd (witnessCnode (.ArchObjectCap witnessFrame) .NullCap) [false] (some clearedWitnessFrame)
  { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 caps)) }

private theorem witnessPageUnmapRun (rH : MachineTypes.machine_state_rest) :
    let s := capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap
    let out := clearedFrameState rH
    ArchInvoke.perform_page_invocation_unmap_p witnessFrame capWitnessSlot s = ({((), out)}, false) := by
  dsimp only
  unfold ArchInvoke.perform_page_invocation_unmap_p
  change holBind (ArchVSpace_A.unmap_page (tv_z := Unit) .X64SmallPage 1 0 0x6000) _
    (capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap) = _
  rw [hol_bind_singleton_at _ (witnessPageUnmapPrefixRun rH)]
  change holBind (CSpace.get_cap_p capWitnessSlot) _ _ = _
  rw [hol_bind_singleton_at _ (getCnodeSlotRun _ 0x4000 (.ArchObjectCap witnessFrame) .NullCap false rfl)]
  exact setCnodeSlotRun _ 0x4000 (.ArchObjectCap witnessFrame) .NullCap clearedWitnessFrame false rfl

/-- Successful frame unmapping clears a stale native mapping cap. -/
theorem livePageUnmapWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap
    let runH := ArchInvoke.perform_page_invocation_unmap_p witnessFrame capWitnessSlot s
    let runL := Fl4Spec.performPageInvocationUnmap (embArchCap witnessFrame) capWitnessSlot (leanState s rL)
    ∃ outH outL, runH = ({((), outH)}, false) ∧ ((), outL) ∈ runL.1 ∧ ¬runL.2 ∧
      StateRel RestRel Eq outH outL ∧
      outL.kheap 0x4000 = some (.cnode 1 (embCnodeContents
        (holFunUpd (witnessCnode (.ArchObjectCap witnessFrame) .NullCap) [false] (some clearedWitnessFrame)))) := by
  dsimp only
  have hrun := witnessPageUnmapRun rH
  have hrel := ArchInvoke.patched_performPageInvocationUnmap_equiv hop witnessFrame capWitnessSlot
    (leanState_related _ _ hr) (capWitnessBase rH rL _ .NullCap witnessFrame_base trivial) (witnessPageUnmapSafe rH)
  obtain ⟨_, out, hm, rfl, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  refine ⟨_, out, hrun, hm, hf, hpost, ?_⟩
  rw [hpost.kheap_eq]
  simp [clearedFrameState, holFunUpd, embKernelObject]

/-- The native architecture dispatcher reaches and clears the same frame cap. -/
theorem liveArchPageUnmapWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap
    let op := ArchInvocation_A.arch_invocation.InvokePage (.PageUnmap witnessFrame capWitnessSlot)
    let runH := ArchInvoke.arch_perform_invocation_p op s
    let runL := (Fl4Spec.archPerformInvocation (embArchInv op)).run (leanState s rL)
    ∃ outH outL, runH = ({(.inr [], outH)}, false) ∧ (Except.ok [], outL) ∈ runL.1 ∧
      ¬runL.2 ∧ StateRel RestRel Eq outH outL := by
  dsimp only
  let op := ArchInvocation_A.arch_invocation.InvokePage (.PageUnmap witnessFrame capWitnessSlot)
  have hrel := ArchInvoke.patched_archPerformInvocation_equiv hop op (leanState_related _ _ hr)
    (capWitnessBase rH rL _ .NullCap witnessFrame_base trivial) (witnessPageUnmapSafe rH)
  have hrun : ArchInvoke.arch_perform_invocation_p op
      (capWitnessState rH (.ArchObjectCap witnessFrame) .NullCap) =
      ({(.inr [], clearedFrameState rH)}, false) := by
    change holLiftE (holBind (ArchInvoke.perform_page_invocation_unmap_p witnessFrame capWitnessSlot)
      (fun _ => holReturn [])) _ = _
    apply holLiftE_singleton_at
    rw [hol_bind_singleton_at _ (witnessPageUnmapRun rH)]
    rfl
  obtain ⟨ret, out, hm, hret, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  cases ret with
  | error bad => cases hret
  | ok val =>
    have hv : val = [] := hret.symm
    subst val
    exact ⟨_, out, hrun, hm, hf, hpost⟩


/-- A direct scheduler run on the state reached by the nonblocking notification wait. -/
theorem liveScheduleWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := nbWaitResultState rH
    ∃ out, ((), out) ∈ (Fl4Spec.schedule (leanState s rL)).1 ∧
      ¬ (Fl4Spec.schedule (leanState s rL)).2 ∧ StateRel RestRel Eq s out := by
  dsimp only
  have hstep := Schedule.schedule_equiv hc hop (leanState_related _ _ hr) (waitScheduleSafe rH)
  obtain ⟨_, out, hm, rfl, hpost, hf⟩ := relatedSuccessfulRun hstep (waitScheduleRun rH)
  exact ⟨out, hm, hf, hpost⟩

private def witnessPageTableCap : Structures_A.cap :=
  .ArchObjectCap (.PageTableCap 0x6000 none)

/-- The direct page table unmap reads and writes its populated native cap slot. -/
theorem livePageTableUnmapWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := capWitnessState rH witnessPageTableCap .NullCap
    let runH := ArchInvoke.perform_page_table_unmap_p witnessPageTableCap capWitnessSlot s
    let runL := Fl4Spec.performPageTableInvocation (embPageTableInv (.PageTableUnmap witnessPageTableCap capWitnessSlot)) (leanState s rL)
    ∃ outH outL, runH = ({((), outH)}, false) ∧ ((), outL) ∈ runL.1 ∧ ¬runL.2 ∧
      StateRel RestRel Eq outH outL := by
  dsimp only
  let s := capWitnessState rH witnessPageTableCap .NullCap
  let caps := holFunUpd (witnessCnode witnessPageTableCap .NullCap) [false] (some witnessPageTableCap)
  let out := { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 caps)) }
  have hread := getCnodeSlotRun s 0x4000 witnessPageTableCap .NullCap false rfl
  have hsafe : ArchInvoke.PageTableUnmapSafe witnessPageTableCap capWitnessSlot s := by
    constructor
    · intro _ _ h
      cases h
    · intro t hm
      have ht : t = s := (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).2
      subst t
      intro cap target hcap
      rw [hread] at hcap
      have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hcap)).1
      subst cap
      exact ⟨trivial, Or.inl (Or.inl (singletonSlot_nonExt false))⟩
  have hbase : BaseCap (embCap witnessPageTableCap) := by
    intro _ _ h
    cases h
  have hrel := ArchInvoke.patched_performPageTableUnmap_equiv hop witnessPageTableCap capWitnessSlot
    (leanState_related s rL hr) (capWitnessBase rH rL witnessPageTableCap .NullCap hbase trivial) hsafe
  have hrun : ArchInvoke.perform_page_table_unmap_p witnessPageTableCap capWitnessSlot s = ({((), out)}, false) := by
    unfold ArchInvoke.perform_page_table_unmap_p
    change holBind (holReturn ()) _ s = _
    rw [KHeap.holBind_return_left]
    change holBind (CSpace.get_cap_p capWitnessSlot) _ s = _
    rw [hol_bind_singleton_at _ hread]
    exact setCnodeSlotRun s 0x4000 witnessPageTableCap .NullCap witnessPageTableCap false rfl
  obtain ⟨_, outL, hm, rfl, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  exact ⟨out, outL, hrun, hm, hf, hpost⟩

private def witnessPageDirectoryCap : Structures_A.cap :=
  .ArchObjectCap (.PageDirectoryCap 0x6000 none)

/-- The direct page directory unmap reads and writes its populated native cap slot. -/
theorem livePageDirectoryUnmapWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := capWitnessState rH witnessPageDirectoryCap .NullCap
    let runH := ArchInvoke.perform_page_directory_unmap_p witnessPageDirectoryCap capWitnessSlot s
    let runL := Fl4Spec.performPageDirectoryInvocation (embPageDirectoryInv (.PageDirectoryUnmap witnessPageDirectoryCap capWitnessSlot)) (leanState s rL)
    ∃ outH outL, runH = ({((), outH)}, false) ∧ ((), outL) ∈ runL.1 ∧ ¬runL.2 ∧
      StateRel RestRel Eq outH outL := by
  dsimp only
  let s := capWitnessState rH witnessPageDirectoryCap .NullCap
  let caps := holFunUpd (witnessCnode witnessPageDirectoryCap .NullCap) [false] (some witnessPageDirectoryCap)
  let out := { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 caps)) }
  have hread := getCnodeSlotRun s 0x4000 witnessPageDirectoryCap .NullCap false rfl
  have hsafe : ArchInvoke.PageDirectoryUnmapSafe witnessPageDirectoryCap capWitnessSlot s := by
    constructor
    · intro _ _ h
      cases h
    · intro t hm
      have ht : t = s := (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).2
      subst t
      intro cap target hcap
      rw [hread] at hcap
      have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hcap)).1
      subst cap
      exact ⟨trivial, Or.inl (Or.inl (singletonSlot_nonExt false))⟩
  have hbase : BaseCap (embCap witnessPageDirectoryCap) := by
    intro _ _ h
    cases h
  have hrel := ArchInvoke.patched_performPageDirectoryUnmap_equiv hop witnessPageDirectoryCap capWitnessSlot
    (leanState_related s rL hr) (capWitnessBase rH rL witnessPageDirectoryCap .NullCap hbase trivial) hsafe
  have hrun : ArchInvoke.perform_page_directory_unmap_p witnessPageDirectoryCap capWitnessSlot s = ({((), out)}, false) := by
    unfold ArchInvoke.perform_page_directory_unmap_p
    change holBind (holReturn ()) _ s = _
    rw [KHeap.holBind_return_left]
    change holBind (CSpace.get_cap_p capWitnessSlot) _ s = _
    rw [hol_bind_singleton_at _ hread]
    exact setCnodeSlotRun s 0x4000 witnessPageDirectoryCap .NullCap witnessPageDirectoryCap false rfl
  obtain ⟨_, outL, hm, rfl, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  exact ⟨out, outL, hrun, hm, hf, hpost⟩

private theorem doExtendedOpUnitRun
    (m : HolNonDet (Structures_A.state Deterministic_A.det_ext) Unit)
    (s : Structures_A.state Unit) :
    Deterministic_A.do_extended_op m s = ({((), s)}, false) := by
  have hwrap : Deterministic_A.state_ext_class.wrap_ext_op m s = holReturn () s := rfl
  simp [Deterministic_A.do_extended_op, hwrap, holBind, holGet, holSelectF, holMkEf,
    holReturn, holCaseProd, holModify, Structures_A.state.exst_update]

private def afterCapInsert (cap srcCap : Structures_A.cap) (src dest : CslotPtr)
    (s : Structures_A.state Unit) : Structures_A.state Unit :=
  let orig := CSpace_A.is_cap_revocable cap srcCap
  let parent := CSpace.should_be_parent_of_p srcCap (s.is_original_cap src) cap orig
  { s with
    cdt := holFunUpd s.cdt dest (holIf parent (some src) (s.cdt src))
    is_original_cap := holFunUpd s.is_original_cap dest orig }

private theorem capInsertRun (cap srcCap : Structures_A.cap) (src dest : CslotPtr)
    (s written : Structures_A.state Unit)
    (hsrc : CSpace.get_cap_p src s = ({(srcCap, s)}, false))
    (hdest : CSpace.get_cap_p dest s = ({(.NullCap, s)}, false))
    (hnon : Structures_A.is_untyped_cap cap = false)
    (hwrite : CSpace.set_cap_p cap dest s = ({((), written)}, false)) :
    CSpace.cap_insert_p cap src dest s = ({((), afterCapInsert cap srcCap src dest written)}, false) := by
  unfold CSpace.cap_insert_p
  rw [hol_bind_singleton_at _ hsrc, KHeap.holBind_return_left, hol_bind_singleton_at _ hdest]
  have hassert : holAssert (holEq Structures_A.cap.NullCap .NullCap) s = ({((), s)}, false) := by
    simp [holAssert, holEq]
  rw [hol_bind_singleton_at _ hassert]
  simp only [holKBind]
  have hfull : CSpace.set_untyped_cap_as_full_p srcCap cap src s = ({((), s)}, false) := by
    simp [CSpace.set_untyped_cap_as_full_p, hnon, holConj, holIf_false, holReturn]
  rw [hol_bind_singleton_at _ hfull]
  simp only [holKBind]
  rw [hol_bind_singleton_at _ hwrite]
  simp only [holKBind]
  rw [hol_bind_singleton_at _ (show holGets _ written = _ from rfl), KHeap.holBind_return_left,
    hol_bind_singleton_at _ (show holGets _ written = _ from rfl),
    hol_bind_singleton_at _ (show holGets _ written = _ from rfl)]
  let orig := CSpace_A.is_cap_revocable cap srcCap
  let parent := CSpace.should_be_parent_of_p srcCap (written.is_original_cap src) cap orig
  let cdt := holFunUpd written.cdt dest (holIf parent (some src) (written.cdt src))
  let t := { written with cdt := cdt }
  have hcdt : CSpaceAcc_A.update_cdt
      (fun cdt => holFunUpd cdt dest (holIf parent (some src) (cdt src))) written = ({((), t)}, false) := by
    unfold CSpaceAcc_A.update_cdt
    rw [hol_bind_singleton_at _ (show holGets _ written = _ from rfl)]
    simp [CSpaceAcc_A.set_cdt, holBind, holGet, holPut, Structures_A.abstract_state.cdt_update, t, cdt]
  change holBind (CSpaceAcc_A.update_cdt _) _ written = _
  rw [hol_bind_singleton_at _ hcdt]
  simp only [holKBind]
  rw [hol_bind_singleton_at _ (doExtendedOpUnitRun _ t)]
  change CSpaceAcc_A.set_original dest orig t = _
  unfold CSpaceAcc_A.set_original
  rw [hol_bind_singleton_at _ (show holGets _ t = _ from rfl)]
  rfl

private theorem capInsertSafeAtKnownSource (cap srcCap : Structures_A.cap)
    (src dest : CslotPtr) (s : Structures_A.state Unit)
    (hread : CSpace.get_cap_p src s = ({(srcCap, s)}, false))
    (hvalid : CSpace.DeriveSrcValid cap srcCap)
    (hsrc : CSpaceAcc.NonExtTcbSlot src.2) (hdest : CSpaceAcc.NonExtTcbSlot dest.2) :
    CSpace.CapInsertSafe cap src dest s := by
  intro actual t h
  rw [hread] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
  exact ⟨hvalid, fun _ _ _ _ => ⟨Or.inl hsrc, fun _ _ _ => Or.inl (Or.inl hdest)⟩⟩

/-- The interrupt-control performer changes the IRQ state and installs its handler cap. -/
theorem liveInvokeIrqControlWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := capWitnessState rH .IRQControlCap .NullCap
    let op := Invocations_A.irq_control_invocation.IRQControl 0 (0x4000, [true]) capWitnessSlot
    let runH := Interrupt.invoke_irq_control_p op s
    let runL := (Fl4Spec.invokeIrqControl (embIrqControlInv op)).run (leanState s rL)
    ∃ outH outL, runH = ({(.inr (), outH)}, false) ∧ (Except.ok (), outL) ∈ runL.1 ∧
      ¬runL.2 ∧ StateRel RestRel Eq outH outL ∧ outL.interruptStates 0 = .irqSignal := by
  dsimp only
  let s := capWitnessState rH .IRQControlCap .NullCap
  let hstate := { s with interrupt_states := holFunUpd s.interrupt_states 0 .IRQSignal }
  let t := { hstate with machine_state := { s.machine_state with
    irq_masks := holFunUpd s.machine_state.irq_masks 0 false } }
  let cap := Structures_A.cap.IRQHandlerCap 0
  let src : CslotPtr := capWitnessSlot
  let dest : CslotPtr := (0x4000, [true])
  let op := Invocations_A.irq_control_invocation.IRQControl 0 dest src
  let caps := holFunUpd (witnessCnode .IRQControlCap .NullCap) [true] (some cap)
  let written := { t with kheap := holFunUpd t.kheap 0x4000 (some (.CNode 1 caps)) }
  have hirq : KHeap_A.set_irq_state .IRQSignal 0 s = ({((), t)}, false) := by
    unfold KHeap_A.set_irq_state
    rw [hol_bind_singleton_at _ (show holModify _ s = ({((), hstate)}, false) from rfl)]
    have hm : MachineOps.maskInterrupt false 0 hstate.machine_state = ({((), t.machine_state)}, false) := rfl
    have he : holEq Structures_A.irq_state.IRQSignal Structures_A.irq_state.IRQInactive = false := by
      simp [holEq]
    simp only [holKBind, holFunApp, he]
    exact machineOperationRunH _ hstate () t.machine_state hm
  have hread := getCnodeSlotRun t 0x4000 .IRQControlCap .NullCap false rfl
  have hvalid : CSpace.DeriveSrcValid cap .IRQControlCap := by
    change CSpace.DeriveSrcValid (.IRQHandlerCap 0) .IRQControlCap
    constructor <;> rintro ⟨_, _, _, he⟩ <;> cases he
  have hsafe : Interrupt.InvokeIrqControlSafe op s := by
    intro u hu
    rw [hirq] at hu
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hu)).2
    subst u
    exact capInsertSafeAtKnownSource cap .IRQControlCap src dest t hread hvalid
      (singletonSlot_nonExt false) (singletonSlot_nonExt true)
  have hrel := Interrupt.patched_invokeIrqControl_equiv hop op (leanState_related s rL hr) hsafe
  have hrun : Interrupt.invoke_irq_control_p op s =
      ({(.inr (), afterCapInsert cap .IRQControlCap src dest written)}, false) := by
    apply holLiftE_singleton_at
    change holBind (KHeap_A.set_irq_state .IRQSignal 0) _ s = _
    rw [hol_bind_singleton_at _ hirq]
    exact capInsertRun cap .IRQControlCap src dest t written hread
      (getCnodeSlotRun t 0x4000 .IRQControlCap .NullCap true rfl) rfl
      (setCnodeSlotRun t 0x4000 .IRQControlCap .NullCap cap true rfl)
  obtain ⟨ret, out, hm, hret, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  cases ret with
  | error bad => cases hret
  | ok _ =>
    refine ⟨_, out, hrun, hm, hf, hpost, ?_⟩
    rw [hpost.interruptStates_eq]
    simp [afterCapInsert, written, t, hstate, holFunUpd, embIrqState]


private def zeroCnode (cap : Structures_A.cap) (slot : List Bool) : Option Structures_A.cap :=
  if slot = [] then some cap else none

private theorem zeroCnode_wellFormed (cap : Structures_A.cap) :
    Structures_A.well_formed_cnode_n 0 (zeroCnode cap) = true := by
  apply (holEq_eq_true _ _).mpr
  ext slot
  cases slot <;> simp [holDom, holCollect, holEq_eq_true, holSize_list, zeroCnode]

private theorem getZeroSlotRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (cap : Structures_A.cap) (hheap : s.kheap ptr = some (.CNode 0 (zeroCnode cap))) :
    CSpace.get_cap_p (ptr, []) s = ({(cap, s)}, false) := by
  have hobj : KHeap_A.get_object ptr s = ({(.CNode 0 (zeroCnode cap), s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hheap]
    rfl
  unfold CSpace.get_cap_p
  rw [hol_bind_singleton_at _ hobj]
  simp [holBind, holAssert, holKBind, holReturn, holAssertOpt, zeroCnode_wellFormed, zeroCnode]

private theorem setZeroSlotRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (old cap : Structures_A.cap) (hheap : s.kheap ptr = some (.CNode 0 (zeroCnode old))) :
    CSpace.set_cap_p cap (ptr, []) s =
      ({((), { s with kheap := holFunUpd s.kheap ptr (some (.CNode 0 (zeroCnode cap))) })}, false) := by
  have hobj : KHeap_A.get_object ptr s = ({(.CNode 0 (zeroCnode old), s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hheap]
    rfl
  have hslot : CSpaceAcc.NonExtTcbSlot [] := by unfold CSpaceAcc.NonExtTcbSlot; decide
  have hmem : holMember ([] : List Bool) (holDom (zeroCnode old)) = true := by
    simp [holMember_eq_true, holDom, zeroCnode]
  unfold CSpace.set_cap_p
  simp only [hslot, ↓reduceIte, CSpaceAcc_A.set_cap, holCaseProd_eq]
  change holBind (KHeap_A.get_object ptr) _ s = _
  rw [hol_bind_singleton_at _ hobj]
  simp only [Structures_A.case_kernel_object, hmem, zeroCnode_wellFormed,
    holConj, Bool.true_and, holIf_true, holFunApp]
  rw [KHeap.holBind_return_left]
  have hc : holFunUpd (zeroCnode old) [] (some cap) = zeroCnode cap := by
    funext slot
    by_cases hs : slot = [] <;> simp [holFunUpd, zeroCnode, hs]
  rw [hc]
  exact setObjectRunH s ptr (.CNode 0 (zeroCnode old)) (.CNode 0 (zeroCnode cap)) hheap (by
    simp [Structures_A.a_type, Structures_A.case_kernel_object, zeroCnode_wellFormed, holIf_true])

private def irqHandlerWitnessState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := capWitnessState rH waitCap .NullCap
  { s with
    kheap := holFunUpd s.kheap 0x7000 (some (.CNode 0 (zeroCnode .NullCap)))
    interrupt_irq_node := fun _ => 0x7000 }

/-- Setting an IRQ handler inserts the notification into the reached IRQ slot. -/
theorem liveInvokeIrqHandlerWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := irqHandlerWitnessState rH
    let op := Invocations_A.irq_handler_invocation.SetIRQHandler 0 waitCap capWitnessSlot
    let runH := Interrupt.invoke_irq_handler_p op s
    let runL := Fl4Spec.invokeIrqHandler (embIrqHandlerInv op) (leanState s rL)
    ∃ outH outL, runH = ({((), outH)}, false) ∧ ((), outL) ∈ runL.1 ∧
      ¬runL.2 ∧ StateRel RestRel Eq outH outL ∧
      outL.kheap 0x7000 = some (.cnode 0 (embCnodeContents (zeroCnode waitCap))) := by
  dsimp only
  let s := irqHandlerWitnessState rH
  let dest : CslotPtr := (0x7000, [])
  let op := Invocations_A.irq_handler_invocation.SetIRQHandler 0 waitCap capWitnessSlot
  let written := { s with kheap := holFunUpd s.kheap 0x7000 (some (.CNode 0 (zeroCnode waitCap))) }
  have hdest := getZeroSlotRun s 0x7000 .NullCap (by simp [s, irqHandlerWitnessState, holFunUpd])
  have hsrc := getCnodeSlotRun s 0x4000 waitCap .NullCap false
    (by simp [s, irqHandlerWitnessState, holFunUpd, Function.update, capWitnessState])
  have hirq : KHeap_A.get_irq_slot 0 s = ({(dest, s)}, false) := rfl
  have hdelete : CSpace.cap_delete_one_p dest s = ({((), s)}, false) := by
    unfold CSpace.cap_delete_one_p
    rw [hol_bind_singleton_at _ hdest]
    simp [holUnless, holEq, holReturn]
  have hvalid : CSpace.DeriveSrcValid waitCap waitCap := by
    constructor
    · rintro ⟨_, _, _, h⟩
      change Structures_A.cap.NotificationCap _ _ _ = _ at h
      cases h
    · intro _
      exact Or.inr ⟨0x5000, 0, waitRights, rfl⟩
  have hsafe : Interrupt.InvokeIrqHandlerSafe op s := by
    intro slot t hslot
    rw [hirq] at hslot
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hslot)
    intro u hu
    rw [hdelete] at hu
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hu)).2
    subst u
    exact capInsertSafeAtKnownSource waitCap waitCap capWitnessSlot dest s hsrc hvalid
      (singletonSlot_nonExt false) (by change CSpaceAcc.NonExtTcbSlot []; unfold CSpaceAcc.NonExtTcbSlot; decide)
  have hrel := Interrupt.patched_invokeIrqHandler_equiv hop op (leanState_related s rL hr) hsafe
  have hrun : Interrupt.invoke_irq_handler_p op s =
      ({((), afterCapInsert waitCap waitCap capWitnessSlot dest written)}, false) := by
    simp only [op, Interrupt.invoke_irq_handler_p]
    rw [hol_bind_singleton_at _ hirq, hol_bind_singleton_at _ hdelete]
    exact capInsertRun waitCap waitCap capWitnessSlot dest s written hsrc hdest rfl
      (setZeroSlotRun s 0x7000 .NullCap waitCap (by simp [s, irqHandlerWitnessState, holFunUpd]))
  obtain ⟨_, out, hm, rfl, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  refine ⟨_, out, hrun, hm, hf, hpost, ?_⟩
  rw [hpost.kheap_eq]
  simp [afterCapInsert, written, holFunUpd, embKernelObject]


private abbrev faultHandlerIndex : List Bool := Structures_A.tcb_cnode_index 3

private theorem faultHandlerSlot_nonExt : CSpaceAcc.NonExtTcbSlot faultHandlerIndex := by
  change Structures_A.tcb_cnode_index 3 ≠ Fl4Spec.tcbCnodeIndex 5
  rw [← Structures.tcbCnodeIndex_eq 3]
  decide

private theorem getTcbFaultHandlerRun (s : Structures_A.state Unit) (ptr : ObjRef) (tcb : Structures_A.tcb)
    (hheap : s.kheap ptr = some (.TCB tcb)) :
    CSpace.get_cap_p (ptr, faultHandlerIndex) s = ({(tcb.tcb_fault_handler, s)}, false) := by
  have hobj : KHeap_A.get_object ptr s = ({(.TCB tcb, s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hheap]
    rfl
  have h34 : Structures_A.tcb_cnode_index 3 ≠ Structures_A.tcb_cnode_index 4 := by
    rw [← Structures.tcbCnodeIndex_eq 3, ← Structures.tcbCnodeIndex_eq 4]
    decide
  have h35 : Structures_A.tcb_cnode_index 3 ≠ Fl4Spec.tcbCnodeIndex 5 := faultHandlerSlot_nonExt
  have hslot : Patched.tcb_cnode_map tcb faultHandlerIndex = some tcb.tcb_fault_handler := by
    simp [Patched.tcb_cnode_map, faultHandlerIndex, Structures_A.tcb_cnode_map,
      HolNumeral.ofNatVal, holFunUpd, h34, h35]
  unfold CSpace.get_cap_p
  rw [hol_bind_singleton_at _ hobj]
  simp [holBind, holReturn, holAssertOpt, hslot]

private theorem setTcbFaultHandlerRun (s : Structures_A.state Unit) (ptr : ObjRef) (tcb : Structures_A.tcb)
    (cap : Structures_A.cap) (hheap : s.kheap ptr = some (.TCB tcb)) :
    let obj := Structures_A.kernel_object.TCB { tcb with tcb_fault_handler := cap }
    let t := { s with kheap := holFunUpd s.kheap ptr (some obj) }
    CSpace.set_cap_p cap (ptr, faultHandlerIndex) s = ({((), t)}, false) := by
  dsimp only
  have hobj : KHeap_A.get_object ptr s = ({(.TCB tcb, s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hheap]
    rfl
  have hi (n : Nat) (hn : n < 3) : Structures_A.tcb_cnode_index 3 ≠ Structures_A.tcb_cnode_index n := by
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl | rfl <;>
      rw [← Structures.tcbCnodeIndex_eq] <;> decide
  unfold CSpace.set_cap_p
  simp only [faultHandlerSlot_nonExt, ↓reduceIte, CSpaceAcc_A.set_cap, holCaseProd_eq]
  change holBind (KHeap_A.get_object ptr) _ s = _
  rw [hol_bind_singleton_at _ hobj]
  have hf n (hn : n < 3) : holEq (Structures_A.tcb_cnode_index 3) (Structures_A.tcb_cnode_index n) = false :=
    Bool.eq_false_iff.mpr (mt (holEq_eq_true _ _).mp (hi n hn))
  have h3 : holEq (Structures_A.tcb_cnode_index 3) (Structures_A.tcb_cnode_index 3) = true :=
    (holEq_eq_true _ _).mpr rfl
  simp only [Structures_A.case_kernel_object, faultHandlerIndex, HolZero.zeroVal, HolOne.oneVal,
    HolNumeral.ofNatVal, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), h3,
    holIf_false, holIf_true, holFunApp]
  rw [KHeap.holBind_return_left]
  exact setObjectRunH s ptr (.TCB tcb) (.TCB { tcb with tcb_fault_handler := cap }) hheap rfl

private theorem deleteNullSlotRun (slot : CslotPtr) (s : Structures_A.state Unit)
    (hcap : CSpace.get_cap_p slot s = ({(.NullCap, s)}, false)) :
    CSpace.RecDelDom (.CTEDeleteCall slot true) s ∧ CSpace.cap_delete_p slot s = ({(.inr (), s)}, false) := by
  let final : Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state Unit) × Bool :=
    ({(.inr (true, .NullCap), s)}, false)
  let deleted : Set (Sum Unit (Bool × Structures_A.cap) × Structures_A.state Unit) × Bool :=
    ({(.inr holUndefined, s)}, false)
  have hlookup : Exceptions_A.without_preemption (CSpace.get_cap_p slot) s = ({(.inr .NullCap, s)}, false) :=
    holLiftE_singleton_at hcap
  have hfin r : CSpace.rec_del_step_p r (.FinaliseSlotCall slot true) s = final := by
    simp only [CSpace.rec_del_step_p, holBindE]
    rw [hol_bind_singleton_at _ hlookup]
    simp [holEq, holIf_true, holReturnOk, holReturn, final]
  have hbad : ∀ cap t, (Sum.inr cap, t) ∈ (Exceptions_A.without_preemption (CSpace.get_cap_p slot) s).1 →
      cap ≠ .NullCap → False := by
    intro cap t hm hne
    rw [hlookup] at hm
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).1
    exact hne (Sum.inr.inj he)
  have hempty : CSpace.empty_slot_p slot .NullCap s = ({((), s)}, false) := by
    unfold CSpace.empty_slot_p
    rw [hol_bind_singleton_at _ hcap]
    simp [holEq, holIf_true, holReturn]
  have hdel r (hr : r (.FinaliseSlotCall slot true, s) = final) :
      CSpace.rec_del_step_p r (.CTEDeleteCall slot true) s = deleted := by
    simp only [CSpace.rec_del_step_p, holBindE]
    have hr' : (fun t => r (.FinaliseSlotCall slot true, t)) s = ({(.inr (true, .NullCap), s)}, false) := hr
    rw [hol_bind_singleton_at _ hr']
    dsimp only
    have hw : Exceptions_A.without_preemption
        (holWhen (holDisj true true) (CSpace.empty_slot_p slot .NullCap)) s = ({(.inr (), s)}, false) := by
      apply holLiftE_singleton_at
      exact hempty
    rw [hol_bind_singleton_at _ hw]
    rfl
  let r := fun _ : CSpace_A.rec_del_call × Structures_A.state Unit => final
  have hgfin : CSpace.RecDelPGraph (.FinaliseSlotCall slot true, s) (r (.FinaliseSlotCall slot true, s)) := by
    change CSpace.RecDelPGraph (.FinaliseSlotCall slot true, s) final
    rw [← hfin r]
    exact CSpace.RecDelPGraph.finaliseSlot
      (fun cap t _ _ hm hn _ => False.elim (hbad cap t hm hn))
      (fun cap t _ _ _ _ _ hm hn _ _ _ => False.elim (hbad cap t hm hn))
      (fun cap t _ _ _ _ _ _ _ hm hn _ _ _ _ _ => False.elim (hbad cap t hm hn))
      (fun cap t _ _ _ _ _ _ _ _ _ _ _ hm hn _ _ _ _ _ _ _ => False.elim (hbad cap t hm hn))
  have hgdel : CSpace.RecDelPGraph (.CTEDeleteCall slot true, s) deleted := by
    rw [← hdel r rfl]
    exact CSpace.RecDelPGraph.cteDelete hgfin
  have hfinal_unique : ∀ y, CSpace.RecDelPGraph (.FinaliseSlotCall slot true, s) y → y = final := by
    intro y hy
    cases hy with
    | finaliseSlot => exact hfin _
  have hunique : ∀ y, CSpace.RecDelPGraph (.CTEDeleteCall slot true, s) y → y = deleted := by
    intro y hy
    cases hy with
    | cteDelete hsub =>
      rename_i rr
      exact hdel rr (hfinal_unique _ hsub)
  refine ⟨⟨deleted, hgdel, hunique⟩, ?_⟩
  have hrecdel : CSpace.rec_del_p (.CTEDeleteCall slot true) s = deleted := by
    unfold CSpace.rec_del_p
    exact CSpace.holTheDefault_eq_of_iff (fun y => by
      simp only [decide_eq_true_eq]
      exact ⟨hunique y, fun h => h.symm ▸ hgdel⟩)
  unfold CSpace.cap_delete_p holBindE
  rw [hol_bind_singleton_at _ hrecdel]
  rfl

private def tcbInstallWitnessState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := capWitnessState rH waitCap (.ThreadCap 0x1000)
  { s with kheap := holFunUpd s.kheap 0x1000 (some (.TCB (mkTcb .Running none))) }

/-- A non-null fault-handler capability passes both identity checks and is installed in the TCB. -/
theorem liveInvokeTcbInstallWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hc : ConfigRel) (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := tcbInstallWitnessState rH
    let op := Invocations_A.tcb_invocation.ThreadControlSched 0x1000 (0x4000, [true])
      (some (waitCap, capWitnessSlot)) none none none
    let runH := Tcb.invoke_tcb_p op s
    let runL := (Fl4Spec.invokeTcb (embTcbInv op)).run (leanState s rL)
    ∃ outH outL, runH = ({(.inr [], outH)}, false) ∧ (Except.ok [], outL) ∈ runL.1 ∧
      ¬runL.2 ∧ StateRel RestRel Eq outH outL ∧
      ∃ tcb, outL.kheap 0x1000 = some (.tcb tcb) ∧ tcb.tcbFaultHandler = embCap waitCap := by
  dsimp only
  let s := tcbInstallWitnessState rH
  let tcb := mkTcb .Running none
  let src : CslotPtr := capWitnessSlot
  let invoked : CslotPtr := (0x4000, [true])
  let dest : CslotPtr := (0x1000, faultHandlerIndex)
  let op := Invocations_A.tcb_invocation.ThreadControlSched 0x1000 invoked (some (waitCap, src)) none none none
  let installedTcb := { tcb with tcb_fault_handler := waitCap }
  let written := { s with kheap := holFunUpd s.kheap 0x1000 (some (.TCB installedTcb)) }
  have htcb : s.kheap 0x1000 = some (.TCB tcb) := by
    simp [s, tcbInstallWitnessState, holFunUpd, tcb]
  have hcnode : s.kheap 0x4000 = some (.CNode 1 (witnessCnode waitCap (.ThreadCap 0x1000))) := by
    simp [s, tcbInstallWitnessState, holFunUpd, Function.update, capWitnessState]
  have hsrc : CSpace.get_cap_p src s = ({(waitCap, s)}, false) :=
    getCnodeSlotRun s 0x4000 waitCap (.ThreadCap 0x1000) false hcnode
  have hinvoked : CSpace.get_cap_p invoked s = ({(.ThreadCap 0x1000, s)}, false) :=
    getCnodeSlotRun s 0x4000 waitCap (.ThreadCap 0x1000) true hcnode
  have hnull := getTcbFaultHandlerRun s 0x1000 tcb htcb
  obtain ⟨hdom, hdelete⟩ := deleteNullSlotRun dest s hnull
  have hvalid : CSpace.DeriveSrcValid waitCap waitCap := by
    constructor
    · rintro ⟨_, _, _, he⟩
      change Structures_A.cap.NotificationCap _ _ _ = _ at he
      cases he
    · intro _
      exact Or.inr ⟨0x5000, 0, waitRights, rfl⟩
  have hins := capInsertSafeAtKnownSource waitCap waitCap src dest s hsrc hvalid
    (singletonSlot_nonExt false) faultHandlerSlot_nonExt
  have hsafe : Tcb.InvokeTcbSafe op s := by
    refine ⟨hdom, ?_⟩
    intro _ t hm
    rw [hdelete] at hm
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).2
    subst t
    intro c u hrun _ _ v hrun2 _
    rw [hsrc] at hrun
    have hu := (Prod.mk.inj (Set.mem_singleton_iff.mp hrun)).2
    subst u
    rw [hinvoked] at hrun2
    have hv := (Prod.mk.inj (Set.mem_singleton_iff.mp hrun2)).2
    subst v
    exact hins
  have hrel := Tcb.patched_invokeTcb_equiv hop hc op (leanState_related s rL hr) hsafe
  have hinstall : Tcb.install_tcb_cap_p 0x1000 invoked 3 (some (waitCap, src)) s =
      ({(.inr (), afterCapInsert waitCap waitCap src dest written)}, false) := by
    simp only [Tcb.install_tcb_cap_p, holBindE]
    rw [hol_bind_singleton_at _ hdelete]
    have hn : holEq waitCap .NullCap = false := by simp [holEq, waitCap]
    simp only [holKBind, holUnlessE, hn]
    apply holLiftE_singleton_at
    unfold Tcb.check_cap_at_p
    rw [hol_bind_singleton_at _ hsrc]
    have hnSame : CSpace_A.same_object_as waitCap waitCap = true := by
      simp [CSpace_A.same_object_as, CSpace_A.same_region_as, Structures_A.case_cap, waitCap, holEq,
        Structures_A.is_ntfn_cap, Structures_A.obj_ref_of]
    have htSame : CSpace_A.same_object_as (.ThreadCap 0x1000) (.ThreadCap 0x1000) = true := by
      simp [CSpace_A.same_object_as, CSpace_A.same_region_as, Structures_A.case_cap, holEq,
        Structures_A.is_thread_cap, Structures_A.obj_ref_of]
    simp only [holWhen, hnSame, ↓reduceIte]
    rw [hol_bind_singleton_at _ hinvoked]
    simp only [htSame, ↓reduceIte]
    exact capInsertRun waitCap waitCap src dest s written hsrc hnull rfl
      (setTcbFaultHandlerRun s 0x1000 tcb waitCap htcb)
  have hrun : Tcb.invoke_tcb_p op s = ({(.inr [], afterCapInsert waitCap waitCap src dest written)}, false) := by
    simp only [op, Tcb.invoke_tcb_p, holBindE]
    rw [hol_bind_singleton_at _ hinstall]
    simp [holKBind, holLiftE, holLiftM, holMaybeM, holBind, holReturn, holReturnOk]
  obtain ⟨ret, out, hm, hret, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  cases ret with
  | error bad => cases hret
  | ok val =>
    have hv : val = [] := hret.symm
    subst val
    refine ⟨_, out, hrun, hm, hf, hpost, embTcb installedTcb, ?_, rfl⟩
    rw [hpost.kheap_eq]
    simp [afterCapInsert, written, holFunUpd, embKernelObject]


private theorem storeZeroRun (m : MachineTypes.machine_state) (p : Word)
    (hm : m.underlying_memory = fun _ => 0) (hp : p &&& 7 = 0) :
    MachineOps.storeWord p 0 m = ({((), m)}, false) := by
  have halign : holEq (holWordAnd p (holWordMask (w := 64) (HolNumeral.ofNatVal 3))) HolZero.zeroVal = true :=
    (holEq_eq_true _ _).mpr hp
  have ha : holAssert (holEq (holWordAnd p (holWordMask (w := 64) (HolNumeral.ofNatVal 3)))
      HolZero.zeroVal) m = ({((), m)}, false) := by
    simp [holAssert, halign]
  unfold MachineOps.storeWord
  rw [hol_bind_singleton_at _ ha]
  have hfold : holListFold (fun i old => holFunUpd old (p + holOfInt (w := 64) i)
      (holNth (holWordRsplit (m := 8) (0 : Word)) (7 - holIntToNat i))) (holListUpto 0 7) m.underlying_memory =
      m.underlying_memory := by
    rw [hm]
    simp only [holListUpto, holListFold]
    change (([0, 1, 2, 3, 4, 5, 6, 7] : List Int).foldl
        (fun old i => holFunUpd old (p + holOfInt (w := 64) i)
          (holNth (holWordRsplit (m := 8) (0 : Word)) (7 - holIntToNat i))) (fun _ => 0)) = _
    simp only [List.foldl_cons, List.foldl_nil]
    have h0 : holNth (holWordRsplit (m := 8) (0 : Word)) 0 = 0 := rfl
    have h1 : holNth (holWordRsplit (m := 8) (0 : Word)) 1 = 0 := rfl
    have h2 : holNth (holWordRsplit (m := 8) (0 : Word)) 2 = 0 := rfl
    have h3 : holNth (holWordRsplit (m := 8) (0 : Word)) 3 = 0 := rfl
    have h4 : holNth (holWordRsplit (m := 8) (0 : Word)) 4 = 0 := rfl
    have h5 : holNth (holWordRsplit (m := 8) (0 : Word)) 5 = 0 := rfl
    have h6 : holNth (holWordRsplit (m := 8) (0 : Word)) 6 = 0 := rfl
    have h7 : holNth (holWordRsplit (m := 8) (0 : Word)) 7 = 0 := rfl
    simp only [holFunUpd, holIntToNat, Int.toNat, Nat.reduceSub,
      h0, h1, h2, h3, h4, h5, h6, h7]
    funext q
    simp [Function.update]
  let mem := holListFold (fun i old =>
    holFunUpd old (p + holOfInt (w := 64) i)
      (holNth (holWordRsplit (m := 8) (0 : Word)) (7 - holIntToNat i)))
    (holListUpto 0 7) m.underlying_memory
  let out := { m with underlying_memory := mem }
  change ({((), out)}, false) = _
  change mem = m.underlying_memory at hfold
  unfold out
  rw [hfold]

private theorem zeroPageRun (rH : MachineTypes.machine_state_rest) :
    let m := referenceMachine rH
    MachineOps.freeMemory 0x6000 MachineTypes.pageBits m = ({((), m)}, false) := by
  dsimp only
  let m := referenceMachine rH
  change holMapMx (fun p => MachineOps.storeWord p 0) (holUptoEnumStep 0x6000 0x6008 0x6fff) m = _
  rw [Machine.holUptoEnumStep_eq]
  have hslots : Fl4Spec.uptoEnumStep (0x6000 : Word) 0x6008 0x6fff =
      (List.range 512).map (fun i => 0x6000 + BitVec.ofNat 64 i * 8) := by
    have hlt : ¬ (0x6fff : Word) < 0x6000 := by decide
    unfold Fl4Spec.uptoEnumStep Fl4Spec.uptoEnum
    rw [ite_eq_right hlt]
    change ((List.range' 0 512).map (BitVec.ofNat 64)).map (fun x => 0x6000 + x * 8) = _
    rw [← List.range_eq_range', List.map_map]
    rfl
  rw [hslots]
  have loop (ps : List Word) (hp : ∀ p ∈ ps, p &&& 7 = 0) :
      holMapMx (fun p => MachineOps.storeWord p 0) ps m = ({((), m)}, false) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [holMapMx]
      rw [hol_bind_singleton_at _ (storeZeroRun m p rfl (hp p List.mem_cons_self))]
      exact ih (fun v hv => hp v (List.mem_cons_of_mem p hv))
  apply loop
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  have hval : (0x6000 + BitVec.ofNat 64 i * 8 : Word).toNat = 0x6000 + i * 8 := by
    simp [BitVec.toNat_add, BitVec.toNat_mul]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hval]
  change (0x6000 + i * 8) &&& (2 ^ 3 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private def poolWitnessParent : Structures_A.cap := .UntypedCap false 0x6000 12 0
private def poolWitnessCap : Structures_A.cap := .ArchObjectCap (.ASIDPoolCap 0x6000 0)
private def poolWitnessOp : ArchInvocation_A.arch_invocation :=
  .InvokeASIDControl (.MakePool 0x6000 (0x4000, [true]) capWitnessSlot 0)

private theorem deletePoolAreaRun (rH : MachineTypes.machine_state_rest) :
    let s := capWitnessState rH poolWitnessParent .NullCap
    Retype_A.delete_objects 0x6000 MachineTypes.pageBits s = ({((), s)}, false) := by
  dsimp only
  let s := capWitnessState rH poolWitnessParent .NullCap
  unfold Retype_A.delete_objects
  rw [hol_bind_singleton_at _ (machineOperationRunH _ s () s.machine_state (zeroPageRun rH))]
  change ({((), Retype_A.detype (holAtLeastAtMost (0x6000 : Word) 0x6fff) s)}, false) = _
  have hk : (fun p => holIf (holMember p (holAtLeastAtMost (0x6000 : Word) 0x6fff)) none (s.kheap p)) = s.kheap := by
    funext p
    by_cases hp : p = 0x4000
    · subst p
      have hnot : holMember (0x4000 : Word) (holAtLeastAtMost (0x6000 : Word) 0x6fff) = false := by
        apply Bool.eq_false_iff.mpr
        intro hb
        have hmem := (holMember_eq_true _ _).mp hb
        exact (by decide : ¬ (0x6000 : Word) ≤ 0x4000) hmem.1
      rw [hnot, holIf_false]
    · have hnone : s.kheap p = none := by
        change (if p = (0x4000 : Word) then some (Structures_A.kernel_object.CNode 1 (witnessCnode poolWitnessParent .NullCap)) else none) = none
        rw [ite_eq_right hp]
      rw [hnone]
      exact ite_self _
  unfold Retype_A.detype Structures_A.abstract_state.kheap_update
  rw [hk]

/-- Native MakePool clears the backing page, creates a pool, and installs the ASID cap and table entry. -/
theorem liveMakeAsidPoolWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := capWitnessState rH poolWitnessParent .NullCap
    let runH := ArchInvoke.arch_perform_invocation_p poolWitnessOp s
    let runL := (Fl4Spec.archPerformInvocation (embArchInv poolWitnessOp)).run (leanState s rL)
    ∃ outH outL, runH = ({(.inr [], outH)}, false) ∧ (Except.ok [], outL) ∈ runL.1 ∧
      ¬runL.2 ∧ StateRel RestRel Eq outH outL ∧ outL.archState.x64AsidTable 0 = some 0x6000 := by
  dsimp only
  let s := capWitnessState rH poolWitnessParent .NullCap
  let src : CslotPtr := capWitnessSlot
  let dest : CslotPtr := (0x4000, [true])
  let maxParent := CSpace_A.max_free_index_update poolWitnessParent
  let srcMap := holFunUpd (witnessCnode poolWitnessParent .NullCap) [false] (some maxParent)
  let t := { s with kheap := holFunUpd s.kheap 0x4000 (some (.CNode 1 srcMap)) }
  let pool := Patched.default_object (.ArchObject .ASIDPoolObj) false 0 t.cur_domain
  let u := { t with kheap := holFunUpd t.kheap 0x6000 (some pool) }
  let destMap := holFunUpd srcMap [true] (some poolWitnessCap)
  let written := { u with kheap := holFunUpd u.kheap 0x4000 (some (.CNode 1 destMap)) }
  let ins := afterCapInsert poolWitnessCap maxParent src dest written
  let out := { ins with arch_state := { ins.arch_state with
    x64_asid_table := Function.update ins.arch_state.x64_asid_table (ArchVSpaceAcc_A.asid_high_bits_of 0) (some 0x6000) } }
  have hdel := deletePoolAreaRun rH
  have hsrc : CSpace.get_cap_p src s = ({(poolWitnessParent, s)}, false) :=
    getCnodeSlotRun s 0x4000 poolWitnessParent .NullCap false rfl
  have hparent : CSpace.set_cap_p maxParent src s = ({((), t)}, false) :=
    setCnodeSlotRun s 0x4000 poolWitnessParent .NullCap maxParent false rfl
  have hcreate : Retype.retype_region_p 0x6000 1 0 (.ArchObject .ASIDPoolObj) false t = ({([0x6000], u)}, false) := by
    unfold Retype.retype_region_p
    rw [KHeap.holBind_return_left, KHeap.holBind_return_left]
    change holBind (holWhen (holNot (holEq (.ArchObject .ASIDPoolObj : Structures_A.apiobject_type) .Untyped)) _) _
      t = ({([0x6000], u)}, false)
    have hn : holNot (holEq (.ArchObject .ASIDPoolObj : Structures_A.apiobject_type) .Untyped) = true := by
      simp [holNot, holEq]
    simp only [holWhen, hn, ↓reduceIte, KHeap.holBind_assoc]
    rw [hol_bind_singleton_at _ (show holGets _ t = _ from rfl),
      hol_bind_singleton_at _ (show holGets _ t = _ from rfl), KHeap.holBind_return_left]
    rw [hol_bind_singleton_at _ (show holModify _ t = ({((), u)}, false) from rfl)]
    rfl
  have hmap : srcMap = witnessCnode maxParent .NullCap := by
    funext slot
    by_cases h : slot = [false] <;> simp [srcMap, witnessCnode, h]
  have hheap : u.kheap 0x4000 = some (.CNode 1 (witnessCnode maxParent .NullCap)) := by
    simp [u, t, holFunUpd, Function.update, hmap]
  have hmax : CSpace.get_cap_p src u = ({(maxParent, u)}, false) :=
    getCnodeSlotRun u 0x4000 maxParent .NullCap false hheap
  have hvalid : CSpace.DeriveSrcValid poolWitnessCap maxParent := by
    unfold poolWitnessCap
    constructor <;> rintro ⟨_, _, _, he⟩ <;> cases he
  have hsafe : ArchInvoke.ArchPerformSafe poolWitnessOp s := by
    constructor
    · change BaseAsid 0
      unfold BaseAsid
      decide
    · intro a ha cap b hb
      rw [hdel] at ha
      have he := (Prod.mk.inj (Set.mem_singleton_iff.mp ha)).2
      subst a
      rw [hsrc] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hb)
      refine ⟨Or.inl (Or.inl (singletonSlot_nonExt false)), ?_⟩
      intro v hv objs w hw
      rw [hparent] at hv
      have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hv)).2
      subst v
      rw [hcreate] at hw
      have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hw)).2
      subst w
      exact capInsertSafeAtKnownSource poolWitnessCap maxParent src dest u hmax hvalid
        (singletonSlot_nonExt false) (singletonSlot_nonExt true)
  have hrel := ArchInvoke.patched_archPerformInvocation_equiv hop poolWitnessOp (leanState_related s rL hr)
    (capWitnessBase rH rL poolWitnessParent .NullCap trivial trivial) hsafe
  have hrun : ArchInvoke.arch_perform_invocation_p poolWitnessOp s = ({(.inr [], out)}, false) := by
    apply holLiftE_singleton_at
    change holBind (ArchInvoke.perform_asid_control_invocation_p (.MakePool 0x6000 dest src 0)) _ s = _
    have hperform : ArchInvoke.perform_asid_control_invocation_p (.MakePool 0x6000 dest src 0) s = ({((), out)}, false) := by
      simp only [ArchInvoke.perform_asid_control_invocation_p]
      rw [hol_bind_singleton_at _ hdel, hol_bind_singleton_at _ hsrc,
        hol_bind_singleton_at _ hparent, hol_bind_singleton_at _ hcreate]
      have hwritten : CSpace.set_cap_p poolWitnessCap dest u = ({((), written)}, false) := by
        simpa only [written, destMap, hmap] using setCnodeSlotRun u 0x4000 maxParent .NullCap poolWitnessCap true hheap
      have hins := capInsertRun poolWitnessCap maxParent src dest u written hmax
        (getCnodeSlotRun u 0x4000 maxParent .NullCap true hheap) rfl hwritten
      rw [hol_bind_singleton_at _ (show CSpace.cap_insert_p (.ArchObjectCap (.ASIDPoolCap 0x6000 0))
        src dest u = _ from hins)]
      have ha : holAssert (holEq (ArchVSpaceAcc_A.asid_low_bits_of 0) 0) ins = ({((), ins)}, false) := by
        have he : holEq (ArchVSpaceAcc_A.asid_low_bits_of 0) 0 = true :=
          (holEq_eq_true _ _).mpr rfl
        simp only [holAssert, he, true_and, Bool.not_true]
        rfl
      rw [hol_bind_singleton_at _ ha]
      change holBind (holGets _) _ ins = _
      rw [hol_bind_singleton_at _ (show holGets _ ins = _ from rfl), KHeap.holBind_return_left]
      rfl
    rw [hol_bind_singleton_at _ hperform]
    rfl
  obtain ⟨ret, outL, hm, hret, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  cases ret with
  | error bad => cases hret
  | ok val =>
    have he : val = [] := hret.symm
    subst val
    refine ⟨out, outL, hrun, hm, hf, hpost, ?_⟩
    rw [hpost.archState_eq]
    change Patched.widen_asid_table out.arch_state.x64_asid_table 0 = _
    rfl


private theorem replyPartialInv_eq (reply : Structures_A.reply) :
    Lib.partial_inv Structures_A.kernel_object.Reply (.Reply reply) = some reply := by
  have hu : ∃! r, holEq (Structures_A.kernel_object.Reply r) (.Reply reply) = true := by
    refine ⟨reply, (holEq_eq_true _ _).mpr rfl, ?_⟩
    intro r hr
    exact Structures_A.kernel_object.Reply.inj ((holEq_eq_true _ _).mp hr)
  unfold Lib.partial_inv holThe
  simp only [(holEx1_eq_true _).mpr hu, holIf_true, hu, ↓reduceDIte]
  exact congrArg some ((Classical.choose_spec hu).2 _ ((holEq_eq_true _ _).mpr rfl)).symm

private theorem simpleReplyRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (reply : Structures_A.reply) (hheap : s.kheap ptr = some (.Reply reply)) :
    KHeap_A.get_simple_ko Structures_A.kernel_object.Reply ptr s = ({(reply, s)}, false) := by
  have hobj : KHeap_A.get_object ptr s = ({(.Reply reply, s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hheap]
    rfl
  unfold KHeap_A.get_simple_ko
  rw [hol_bind_singleton_at _ hobj]
  simp [holAssert, Structures_A.a_type, Structures_A.case_kernel_object, holMember_eq_true,
    holInsert_eq, holBind, holKBind, holCaseOption, replyPartialInv_eq, holReturn]

private theorem setReplyRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (before after : Structures_A.reply) (hheap : s.kheap ptr = some (.Reply before)) :
    KHeap_A.set_simple_ko Structures_A.kernel_object.Reply ptr after s =
      ({((), { s with kheap := holFunUpd s.kheap ptr (some (.Reply after)) })}, false) := by
  have hobj : KHeap_A.get_object ptr s = ({(.Reply before, s)}, false) := by
    change holAssertOpt (s.kheap ptr) s = _
    rw [hheap]
    rfl
  have hs := setObjectRunH s ptr (.Reply before) (.Reply after) hheap rfl
  unfold KHeap_A.set_simple_ko
  rw [hol_bind_singleton_at _ hobj]
  simp [holAssert, Structures_A.a_type, Structures_A.case_kernel_object, holMember_eq_true,
    holInsert_eq, holBind, holKBind, holNot_eq_true, holEq_eq_true, replyPartialInv_eq, hs]

private theorem getTcbRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (tcb : Structures_A.tcb) (hheap : s.kheap ptr = some (.TCB tcb)) :
    holGetsThe (KHeap_A.get_tcb ptr) s = ({(tcb, s)}, false) := by
  simp [holGetsThe, KHeap_A.get_tcb, KHeap_A.read_object, holSwp, holCaseOption,
    Structures_A.case_kernel_object, hheap, holAssertOpt, holReturn]

private theorem threadSetRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (tcb : Structures_A.tcb) (f : Structures_A.tcb → Structures_A.tcb)
    (hheap : s.kheap ptr = some (.TCB tcb)) :
    KHeap_A.thread_set f ptr s =
      ({((), { s with kheap := holFunUpd s.kheap ptr (some (.TCB (f tcb))) })}, false) := by
  unfold KHeap_A.thread_set holFunApp
  rw [hol_bind_singleton_at _ (getTcbRun s ptr tcb hheap)]
  exact setObjectRunH s ptr (.TCB tcb) (.TCB (f tcb)) hheap rfl

private theorem setOtherThreadStateRun (s : Structures_A.state Unit) (ptr : ObjRef)
    (tcb : Structures_A.tcb) (state : Structures_A.thread_state)
    (hheap : s.kheap ptr = some (.TCB tcb)) (hneq : ptr ≠ s.cur_thread) :
    let out := { tcb with tcb_state := state }
    KHeap_A.set_thread_state ptr state s =
      ({((), { s with kheap := holFunUpd s.kheap ptr (some (.TCB out)) })}, false) := by
  dsimp only
  let out := { tcb with tcb_state := state }
  let t := { s with kheap := holFunUpd s.kheap ptr (some (.TCB out)) }
  unfold KHeap_A.set_thread_state
  rw [hol_bind_singleton_at _ (threadSetRun s ptr tcb
    (Structures_A.tcb.tcb_state_update (fun _ => state)) hheap)]
  change KHeap_A.set_thread_state_act ptr t = _
  have hf : holEq ptr t.cur_thread = false := Bool.eq_false_iff.mpr (mt (holEq_eq_true _ _).mp hneq)
  unfold KHeap_A.set_thread_state_act
  rw [hol_bind_singleton_at _ (show holGets _ t = _ from rfl),
    hol_bind_singleton_at _ (show holGets _ t = _ from rfl),
    hol_bind_singleton_at _ (show holGets _ t = _ from rfl)]
  simp [holWhen, holConj, holFunApp, hf, holReturn, t, out]

private def replyWitnessFault : ExceptionTypes_A.fault := .CapFault 0 false (.MissingCapability 0)
private def replyWitnessSender : Structures_A.tcb := mkTcb .Running none
private def replyWitnessReceiver : Structures_A.tcb :=
  { mkTcb (.BlockedOnReply 0x5000) none with tcb_fault := some replyWitnessFault }
private def linkedWitnessReply : Structures_A.reply := { reply_tcb := some 0x2000, reply_sc := none, more := () }
private def unlinkedWitnessReply : Structures_A.reply := { linkedWitnessReply with reply_tcb := none }

private def replyWitnessState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  { referenceState rH with kheap := fun p =>
    if p = 0x1000 then some (.TCB replyWitnessSender)
    else if p = 0x2000 then some (.TCB replyWitnessReceiver)
    else if p = 0x5000 then some (.Reply linkedWitnessReply)
    else none }

private def replyUnlinkedState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := replyWitnessState rH
  { s with kheap := holFunUpd s.kheap 0x5000 (some (.Reply unlinkedWitnessReply)) }

private def replyInactiveTcb : Structures_A.tcb := { replyWitnessReceiver with tcb_state := .Inactive }
private def replyInactiveState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := replyUnlinkedState rH
  { s with kheap := holFunUpd s.kheap 0x2000 (some (.TCB replyInactiveTcb)) }

private theorem replyReadRun (rH : MachineTypes.machine_state_rest) :
    holLiftM Structures_A.reply_ext.reply_tcb (KHeap_A.get_simple_ko Structures_A.kernel_object.Reply 0x5000)
      (replyWitnessState rH) = ({(some 0x2000, replyWitnessState rH)}, false) := by
  unfold holLiftM
  rw [hol_bind_singleton_at _ (simpleReplyRun _ 0x5000 linkedWitnessReply rfl)]
  rfl

private theorem replyRemoveRun (rH : MachineTypes.machine_state_rest) :
    IpcCancel_A.reply_remove 0x2000 0x5000 (replyWitnessState rH) =
      ({((), replyInactiveState rH)}, false) := by
  let s := replyWitnessState rH
  let t := replyUnlinkedState rH
  let h := simpleReplyRun s 0x5000 linkedWitnessReply rfl
  have hcaller : KHeap_A.get_thread_state 0x2000 s = ({(.BlockedOnReply 0x5000, s)}, false) :=
    tcbReadRunH s 0x2000 replyWitnessReceiver Structures_A.tcb_ext.tcb_state rfl
  have hsc : IpcCancel_A.sc_with_reply 0x5000 s = none := by
    have hnone : ∀ p sc n, s.kheap p ≠ some (.SchedContext sc n) := by
      intro p sc n he
      change (if p = (0x1000 : ObjRef) then some (Structures_A.kernel_object.TCB replyWitnessSender)
        else if p = 0x2000 then some (Structures_A.kernel_object.TCB replyWitnessReceiver)
        else if p = 0x5000 then some (Structures_A.kernel_object.Reply linkedWitnessReply) else none) = _ at he
      split at he <;> try cases he
      split at he <;> try cases he
      split at he <;> cases he
    unfold IpcCancel_A.sc_with_reply Lib.partial_inv
    simp [holEx1_eq_true, holEx_eq_true, holConj_eq_true, holEq_eq_true, hnone, holIf]
  have hlink : IpcCancel_A.reply_unlink_tcb 0x2000 0x5000 s = ({((), replyInactiveState rH)}, false) := by
    unfold IpcCancel_A.reply_unlink_tcb
    rw [hol_bind_singleton_at _ h]
    have ha : holAssert (holEq linkedWitnessReply.reply_tcb (some 0x2000)) s = ({((), s)}, false) := by
      simp [holAssert, holEq, linkedWitnessReply]
    rw [hol_bind_singleton_at _ ha]
    simp only [holKBind]
    rw [hol_bind_singleton_at _ hcaller]
    have he : holEq (Structures_A.thread_state.BlockedOnReply (0x5000 : Word)) (.BlockedOnReply 0x5000) = true :=
      (holEq_eq_true _ _).mpr rfl
    simp only [he, holDisj, Bool.true_or]
    rw [hol_bind_singleton_at _ (show holAssert true s = ({((), s)}, false) from by simp [holAssert])]
    have hupdate : KHeap_A.update_sk_obj_ref Structures_A.kernel_object.Reply Structures_A.reply.reply_tcb_update
        0x5000 none s = ({((), t)}, false) := by
      unfold KHeap_A.update_sk_obj_ref
      rw [hol_bind_singleton_at _ h]
      exact setReplyRun s 0x5000 linkedWitnessReply unlinkedWitnessReply rfl
    simp only [holKBind]
    rw [hol_bind_singleton_at _ hupdate]
    apply setOtherThreadStateRun t 0x2000 replyWitnessReceiver .Inactive
    · simp [t, replyUnlinkedState, holFunUpd, Function.update, replyWitnessState]
    · change (0x2000 : Word) ≠ 0x1000
      decide
  have ha : holAssert (holEq linkedWitnessReply.reply_tcb (some 0x2000)) s = ({((), s)}, false) := by
    simp [holAssert, holEq, linkedWitnessReply]
  unfold IpcCancel_A.reply_remove
  rw [hol_bind_singleton_at _ h, hol_bind_singleton_at _ ha]
  simp only [holKBind, holFunApp]
  rw [hol_bind_singleton_at _ (show holGets (IpcCancel_A.sc_with_reply 0x5000) s =
    ({(none, s)}, false) by rw [← hsc]; rfl)]
  rw [holCaseOption, KHeap.holBind_return_left]
  exact hlink

private def replyClearedTcb : Structures_A.tcb := { replyInactiveTcb with tcb_fault := none }
private def replyClearedState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := replyInactiveState rH
  { s with kheap := holFunUpd s.kheap 0x2000 (some (.TCB replyClearedTcb)) }
private def replyResumedTcb : Structures_A.tcb := { replyClearedTcb with tcb_state := .Restart }
private def replyResumedState (rH : MachineTypes.machine_state_rest) : Structures_A.state Unit :=
  let s := replyClearedState rH
  { s with kheap := holFunUpd s.kheap 0x2000 (some (.TCB replyResumedTcb)) }

private theorem replyMessageInfoRun (rH : MachineTypes.machine_state_rest) :
    let s := replyInactiveState rH
    Ipc_A.get_message_info 0x1000 s = ({(Structures_A.data_to_message_info 0, s)}, false) := by
  dsimp only
  let s := replyInactiveState rH
  have hheap : s.kheap 0x1000 = some (.TCB replyWitnessSender) := by
    simp [s, replyInactiveState, replyUnlinkedState, replyWitnessState, holFunUpd, Function.update]
  have hset : KHeap_A.set_object 0x1000 (.TCB replyWitnessSender) s = ({((), s)}, false) := by
    rw [setObjectRunH s 0x1000 (.TCB replyWitnessSender) (.TCB replyWitnessSender) hheap rfl]
    rw [← hheap, heapUpdate_current]
  have hreg : KHeap_A.as_user 0x1000 (MachineOps.getRegister Machine_A.msg_info_register) s =
      ({((0 : Word), s)}, false) := by
    unfold KHeap_A.as_user holFunApp
    rw [hol_bind_singleton_at _ (getTcbRun s 0x1000 replyWitnessSender hheap)]
    have hread : MachineOps.getRegister Machine_A.msg_info_register
        (Arch_Structs_A.arch_tcb_context_get replyWitnessSender.tcb_arch) =
        ({(0, replyWitnessSender.tcb_arch.tcb_context)}, false) := rfl
    have hsetArch : Structures_A.tcb.tcb_arch_update
        (fun _ => Arch_Structs_A.arch_tcb_context_set replyWitnessSender.tcb_arch.tcb_context
          replyWitnessSender.tcb_arch) replyWitnessSender = replyWitnessSender := rfl
    have hset' : KHeap_A.set_object 4096#64 (.TCB replyWitnessSender) s = ({((), s)}, false) := hset
    simp [holBind, holReturn, holSelectF, holCaseProd, hread, hsetArch, hset', holKBind]
  unfold Ipc_A.get_message_info holFunApp
  rw [hol_bind_singleton_at _ hreg]
  rfl

private theorem replyFaultBodyRun (rH : MachineTypes.machine_state_rest) :
    let s := replyInactiveState rH
    holBind (Ipc_A.get_message_info 0x1000) (fun mi =>
      holBind (Patched.lookupIpcBuffer false 0x1000) fun buf =>
        holBind (Tcb_A.get_mrs 0x1000 buf mi) fun mrs =>
          holBind (Ipc_A.handle_fault_reply replyWitnessFault 0x2000 mi.mi_label mrs) fun restart =>
            holBind (KHeap_A.thread_set (Structures_A.tcb.tcb_fault_update fun _ => none) 0x2000)
              (holKBind (KHeap_A.set_thread_state 0x2000 (if restart then .Restart else .Inactive))))
      s = ({((), replyResumedState rH)}, false) := by
  dsimp only
  let s := replyInactiveState rH
  have hsend : s.kheap 0x1000 = some (.TCB replyWitnessSender) := by
    simp [s, replyInactiveState, replyUnlinkedState, replyWitnessState, holFunUpd, Function.update]
  have hrecv : s.kheap 0x2000 = some (.TCB replyInactiveTcb) := by
    simp [s, replyInactiveState, holFunUpd]
  have hbuf : Patched.lookupIpcBuffer false 0x1000 s = ({(none, s)}, false) := by
    unfold Patched.lookupIpcBuffer Patched.lookupIpcBufferAt
    rw [hol_bind_singleton_at _ (tcbReadRunH s 0x1000 replyWitnessSender Structures_A.tcb_ext.tcb_ipc_buffer hsend),
      KHeap.holBind_return_left]
    have hslot : CSpaceAcc_A.get_cap (0x1000, Structures_A.tcb_cnode_index 2) s = ({(.NullCap, s)}, false) := by
      have hobj : KHeap_A.get_object 0x1000 s = ({(.TCB replyWitnessSender, s)}, false) := by
        change holAssertOpt (s.kheap 0x1000) s = _
        rw [hsend]
        rfl
      unfold CSpaceAcc_A.get_cap
      simp only [holCaseProd_eq]
      rw [hol_bind_singleton_at _ hobj]
      have hmap : Structures_A.tcb_cnode_map replyWitnessSender (Fl4Spec.tcbCnodeIndex 2) = some .NullCap := by
        have h23 : Fl4Spec.tcbCnodeIndex 2 ≠ Structures_A.tcb_cnode_index 3 := by
          rw [← Structures.tcbCnodeIndex_eq 3]; decide
        have h24 : Fl4Spec.tcbCnodeIndex 2 ≠ Structures_A.tcb_cnode_index 4 := by
          rw [← Structures.tcbCnodeIndex_eq 4]; decide
        simp [Structures_A.tcb_cnode_map, holFunUpd, HolNumeral.ofNatVal, h23, h24,
          ← Structures.tcbCnodeIndex_eq 2, replyWitnessSender, mkTcb]
      have hmap' : Structures_A.tcb_cnode_map replyWitnessSender (Structures_A.tcb_cnode_index 2) = some .NullCap :=
        Structures.tcbCnodeIndex_eq 2 ▸ hmap
      simp [Structures_A.case_kernel_object, holBind, holReturn, holAssertOpt, hmap']
    rw [hol_bind_singleton_at _ hslot]
    rfl
  have hmrs : Tcb_A.get_mrs 0x1000 none (Structures_A.data_to_message_info 0) s = ({([], s)}, false) := by
    unfold Tcb_A.get_mrs
    rw [hol_bind_singleton_at _ (tcbReadRunH s 0x1000 replyWitnessSender _ hsend)]
    simp only [holCaseOption, KHeap.holBind_return_left]
    have hlen : (Structures_A.data_to_message_info 0).mi_length = 0 := by
      change holIf (holLt (120 : Word) 0) 120 0 = 0
      have hfalse : holLt (120 : Word) 0 = false :=
        Bool.eq_false_iff.mpr (mt (holLt_eq_true _ _).mp (by
          change ¬ ((120 : Word) < 0)
          decide))
      rw [hfalse, holIf_false]
    rw [hlen]
    rfl
  rw [hol_bind_singleton_at _ (replyMessageInfoRun rH), hol_bind_singleton_at _ hbuf,
    hol_bind_singleton_at _ hmrs]
  have hf : Ipc_A.handle_fault_reply replyWitnessFault 0x2000
      (Structures_A.data_to_message_info 0).mi_label [] s = ({(true, s)}, false) := rfl
  rw [hol_bind_singleton_at _ hf, hol_bind_singleton_at _ (threadSetRun s 0x2000 replyInactiveTcb _ hrecv)]
  apply setOtherThreadStateRun (replyClearedState rH) 0x2000 replyClearedTcb .Restart
  · simp [replyClearedState, holFunUpd]
  · change (0x2000 : Word) ≠ 0x1000
    decide

/-- A linked capability-fault reply removes the reply object link, clears the fault, and restarts the caller. -/
theorem liveLinkedFaultReplyWitness
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (hop : OpaqueRel RestRel) (rH : MachineTypes.machine_state_rest)
    (rL : MachineStateRest) (hr : RestRel rH rL) :
    let s := replyWitnessState rH
    let runH := Ipc.do_reply_transfer_p 0x1000 0x5000 false s
    let runL := Fl4Spec.doReplyTransfer 0x1000 0x5000 false (leanState s rL)
    ∃ outH outL, runH = ({((), outH)}, false) ∧ ((), outL) ∈ runL.1 ∧ ¬runL.2 ∧
      StateRel RestRel Eq outH outL ∧
      outL.kheap 0x5000 = some (.reply (embReply unlinkedWitnessReply)) ∧
      outL.kheap 0x2000 = some (.tcb (embTcb replyResumedTcb)) := by
  dsimp only
  let s := replyWitnessState rH
  let t := replyInactiveState rH
  let out := replyResumedState rH
  have hrecv : t.kheap 0x2000 = some (.TCB replyInactiveTcb) := by simp [t, replyInactiveState, holFunUpd]
  have hcaller : KHeap_A.get_thread_state 0x2000 s = ({(.BlockedOnReply 0x5000, s)}, false) :=
    tcbReadRunH s 0x2000 replyWitnessReceiver Structures_A.tcb_ext.tcb_state rfl
  have hsc : KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context 0x2000 t = ({(none, t)}, false) :=
    tcbReadRunH t 0x2000 replyInactiveTcb Structures_A.tcb_ext.tcb_sched_context hrecv
  have hfault : KHeap_A.thread_get Structures_A.tcb_ext.tcb_fault 0x2000 t = ({(some replyWitnessFault, t)}, false) :=
    tcbReadRunH t 0x2000 replyInactiveTcb Structures_A.tcb_ext.tcb_fault hrecv
  have hrefill : Sporadic_A.if_cond_refill_unblock_check none (some false) (some false) t = ({((), t)}, false) := rfl
  have hfinal : out.kheap 0x2000 = some (.TCB replyResumedTcb) := by simp [out, replyResumedState, holFunUpd]
  have hscOut : KHeap_A.get_tcb_obj_ref Structures_A.tcb_ext.tcb_sched_context 0x2000 out = ({(none, out)}, false) :=
    tcbReadRunH out 0x2000 replyResumedTcb Structures_A.tcb_ext.tcb_sched_context hfinal
  have hstateOut : KHeap_A.get_thread_state 0x2000 out = ({(.Restart, out)}, false) :=
    tcbReadRunH out 0x2000 replyResumedTcb Structures_A.tcb_ext.tcb_state hfinal
  have hsafe : Ipc.DoReplyTransferSafe 0x1000 0x5000 false s := by
    intro receiver s1 hm s2 h2 s4 h4 scOpt s5 h5 s6 h6 fault s7 h7
    rw [replyReadRun rH] at hm
    have he := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    have hrec := Option.some.inj he.1
    have hs1 := he.2
    subst receiver s1
    rw [hcaller] at h2
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp h2)).2
    subst s2
    rw [replyRemoveRun rH] at h4
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp h4)).2
    subst s4
    rw [hsc] at h5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h5)
    rw [hrefill] at h6
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp h6)).2
    subst s6
    rw [hfault] at h7
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h7)
    refine ⟨(fun he => by cases he), ?_⟩
    intro st hm sc after hscAfter
    dsimp only at hm
    rw [replyFaultBodyRun rH] at hm
    have he := (Prod.mk.inj (Set.mem_singleton_iff.mp hm)).2
    subst st
    rw [hscOut] at hscAfter
    cases (Prod.mk.inj (Set.mem_singleton_iff.mp hscAfter)).1
  have hrel := Ipc.patched_doReplyTransfer_equiv hop 0x1000 0x5000 false (leanState_related s rL hr) hsafe
  have hrun : Ipc.do_reply_transfer_p 0x1000 0x5000 false s = ({((), out)}, false) := by
    unfold Ipc.do_reply_transfer_p
    rw [hol_bind_singleton_at _ (replyReadRun rH)]
    simp only [holMaybeM]
    rw [hol_bind_singleton_at _ hcaller]
    dsimp only
    have ha : holAssert (holEq (0x5000 : Word) 0x5000) s = ({((), s)}, false) := by simp [holAssert, holEq]
    rw [hol_bind_singleton_at _ ha]
    simp only [holKBind]
    rw [hol_bind_singleton_at _ (replyRemoveRun rH)]
    simp only [holKBind]
    rw [hol_bind_singleton_at _ hsc, hol_bind_singleton_at _ hrefill]
    simp only [holKBind]
    rw [hol_bind_singleton_at _ hfault]
    dsimp only
    rw [hol_bind_singleton_at _ (replyFaultBodyRun rH)]
    simp only [holKBind]
    rw [hol_bind_singleton_at _ hscOut, hol_bind_singleton_at _ hstateOut]
    simp [holWhen, holConj, holNot, holEq, holReturn]
  obtain ⟨_, outL, hm, rfl, hpost, hf⟩ := relatedSuccessfulRun hrel hrun
  refine ⟨out, outL, hrun, hm, hf, hpost, ?_, ?_⟩
  · rw [hpost.kheap_eq]
    simp [out, replyResumedState, replyClearedState, replyInactiveState, replyUnlinkedState,
      holFunUpd, Function.update, embKernelObject]
  · rw [hpost.kheap_eq, hfinal]
    rfl


end

end L4vRefX64.Equiv.Witness

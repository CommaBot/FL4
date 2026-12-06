import Fl4Spec.Ext.VirtGuest
import L4vRefX64.Rel.Embed
import L4vRefX64.Rel.Monad
import L4vRefX64.Rel.Config
import L4vRefX64.Spec.Time

namespace L4vRefX64.Rel

open Fl4Spec
open L4vRefX64.Spec
open L4vRefX64.Prim

noncomputable section

/-- ASIDs carried by the X64 reference fit in its 12-bit address-space namespace. -/
def BaseAsid (asid : Asid) : Prop := asid.toNat < 2 ^ 12

private def BaseMapping (mapping : Option (Asid × VSpaceRef)) : Prop :=
  ∀ asid vaddr, mapping = some (asid, vaddr) → BaseAsid asid

def BaseCap : Cap → Prop
  | .archObjectCap (.vcpuCap _) => False
  | .archObjectCap (.eptCap _ _ _) => False
  | .archObjectCap .tdxControlCap => False
  | .archObjectCap (.ioPortCap _ _ owner) => owner = none
  | .archObjectCap (.pageCap _ _ _ mapType _ mapping) =>
      mapType ≠ .vmEptMap ∧ BaseMapping mapping
  | .archObjectCap (.pageTableCap _ mapping)
  | .archObjectCap (.pageDirectoryCap _ mapping)
  | .archObjectCap (.pdPointerTableCap _ mapping) => BaseMapping mapping
  | .archObjectCap (.pml4Cap _ mapping) =>
      ∀ asid, mapping = some asid → BaseAsid asid
  | .archObjectCap (.asidPoolCap _ base) => BaseAsid base
  | _ => True

structure BaseTcb (t : Tcb) : Prop where
  ctable : BaseCap t.tcbCtable
  vtable : BaseCap t.tcbVtable
  ipcframe : BaseCap t.tcbIpcframe
  faultHandler : BaseCap t.tcbFaultHandler
  timeoutHandler : BaseCap t.tcbTimeoutHandler
  eptSlot : t.tcbEpt = .nullCap
  nativeThread : t.tcbState ≠ .runningVM

/-- Conditions on the two state components that contain base-carrier values. -/
structure BaseCarriersFor (heap : KHeap) (cr3 : Cr3) : Prop where
  noVirtHeap : ∀ ptr obj, heap ptr = some (.archObj obj) →
    (∀ vcpu, obj ≠ .vcpu vcpu) ∧ (∀ level entries, obj ≠ .ept level entries)
  cnodeCaps : ∀ ptr size caps slot cap, heap ptr = some (.cnode size caps) →
    caps slot = some cap → BaseCap cap
  tcbs : ∀ ptr t, heap ptr = some (.tcb t) → BaseTcb t
  untaggedAsidEntries : ∀ ptr entries index root,
    heap ptr = some (.archObj (.asidPool entries)) → entries index = some root →
    root &&& 1 = 0
  commonPcid : BaseAsid (cr3Pcid cr3)

abbrev BaseCarriers {Z : Type} (s : State Z) : Prop :=
  BaseCarriersFor s.kheap s.archState.x64CurrentCr3

theorem BaseCarriers.noVirtObjects {Z : Type} {s : State Z}
    (h : BaseCarriers s) : NoVirtObjects s :=
  h.noVirtHeap

/-- Machine-state relation with an explicit correspondence for the opaque rest. -/
structure MachineStateRel
    (RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop)
    (sH : MachineTypes.machine_state) (sL : MachineState) : Prop where
  irqMasks_eq : sL.irqMasks = sH.irq_masks
  irqState_eq : sL.irqState = sH.irq_state
  timeState_eq : sL.timeState = sH.time_state
  lastMachineTime_eq : sL.lastMachineTime = sH.last_machine_time
  underlyingMemory_eq : sL.underlyingMemory = sH.underlying_memory
  deviceState_eq : sL.deviceState = sH.device_state
  fpuEnabled_eq : sL.fpuEnabled = sH.fpu_enabled
  rest_rel : RestRel sH.machine_state_rest sL.machineStateRest

/-- The reference describes a single core. The selected FL4 core supplies its idle SC. -/
structure StateRel
    (RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop)
    {ZH ZL : Type} (ExstRel : ZH → ZL → Prop)
    (sH : Structures_A.state ZH) (sL : State ZL) : Prop where
  kheap_eq : ∀ p, sL.kheap p = (sH.kheap p).map embKernelObject
  cdt_eq : sL.cdt = sH.cdt
  isOriginalCap_eq : sL.isOriginalCap = sH.is_original_cap
  curThread_eq : sL.curThread = sH.cur_thread
  idleThread_eq : sL.idleThread = sH.idle_thread
  idleSc_eq : sL.idleSc = Machine_A.idle_sc_ptr
  consumedTime_eq : sL.consumedTime = sH.consumed_time
  curTime_eq : sL.curTime = sH.cur_time
  curSc_eq : sL.curSc = sH.cur_sc
  reprogramTimer_eq : sL.reprogramTimer = sH.reprogram_timer
  schedulerAction_eq : sL.schedulerAction = embSchedulerAction sH.scheduler_action
  domainList_eq : sL.domainList = sH.domain_list
  domainIndex_eq : sL.domainIndex = sH.domain_index
  domainStartIndex_eq : sL.domainStartIndex = sH.domain_start_index
  curDomain_eq : sL.curDomain = sH.cur_domain
  domainTime_eq : sL.domainTime = sH.domain_time
  readyQueues_eq : sL.readyQueues = sH.ready_queues
  releaseQueue_eq : sL.releaseQueue = sH.release_queue
  machineState_rel : MachineStateRel RestRel sH.machine_state sL.machineState
  interruptIrqNode_eq : sL.interruptIrqNode = sH.interrupt_irq_node
  interruptStates_eq : ∀ i, sL.interruptStates i = embIrqState (sH.interrupt_states i)
  archState_eq : sL.archState = embArchState sL.archState.x64Plat sH.arch_state
  exst_rel : ExstRel sH.more.exst sL.exst

def ReferenceBaseCarriers {ZH : Type} (s : Structures_A.state ZH) : Prop :=
  BaseCarriersFor (fun ptr => (s.kheap ptr).map embKernelObject) (embCr3 s.arch_state.x64_current_cr3)

theorem StateRel.baseCarriers_iff
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {ZH ZL : Type} {ExstRel : ZH → ZL → Prop}
    {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : StateRel RestRel ExstRel sH sL) : BaseCarriers sL ↔ ReferenceBaseCarriers sH := by
  unfold BaseCarriers ReferenceBaseCarriers
  have hheap := funext hs.kheap_eq
  have hcr3 := congrArg ArchState.x64CurrentCr3 hs.archState_eq
  rw [hheap, hcr3]
  rfl

abbrev EventRel := FunRel embEvent

/-- [P] Correspondence of the opaque symbols reachable from the checked kernel entry. -/
structure OpaqueRel
    (RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop) : Prop where
  irqOracle_eq : Fl4Spec.irqOracle = MachineTypes.irq_oracle
  timeOracle_eq : Fl4Spec.timeOracle = MachineTypes.time_oracle
  kernelWCETUs_eq : Fl4Spec.kernelWCETUs = Time.kernelWCET_us
  maxPeriodUs_eq : Fl4Spec.MAX_PERIOD_US = Time.MAX_PERIOD_US
  maxTicksToUs_eq : Fl4Spec.maxTicksToUs = Time.max_ticks_to_us
  ticksPerTimerUnit_eq : Fl4Spec.ticksPerTimerUnit = Time.ticks_per_timer_unit
  timerUnit_eq : Fl4Spec.timerUnit = Time.timer_unit
  fpuNullState_eq : Fl4Spec.FPUNullState = MachineOps.FPUNullState
  readFpuState_eq : ∀ rH rL, RestRel rH rL →
    Fl4Spec.readFpuStateVal rL = MachineOps.readFpuState_val rH
  faultAddress_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4Spec.getFaultAddressVal msL = MachineOps.getFaultAddress_val msH
  in8Val_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4Spec.in8Val msL = MachineOps.in8_val msH
  in16Val_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4Spec.in16Val msL = MachineOps.in16_val msH
  in32Val_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4Spec.in32Val msL = MachineOps.in32_val msH
  disableFpu_rel : MRel RestRel Eq MachineOps.disableFpu_impl Fl4Spec.disableFpuImpl
  enableFpu_rel : MRel RestRel Eq MachineOps.enableFpu_impl Fl4Spec.enableFpuImpl
  writeFpuState_rel : ∀ fpu, MRel RestRel Eq (MachineOps.writeFpuState_impl fpu)
    (Fl4Spec.writeFpuStateImpl fpu)
  invalidateAsid_rel : ∀ base asid, MRel RestRel Eq (MachineOps.invalidateASID_impl base asid)
    (Fl4Spec.invalidateASIDImpl base asid)
  invalidateLocalCacheAsid_rel : ∀ base asid,
    MRel RestRel Eq (MachineOps.invalidateLocalPageStructureCacheASID_impl base asid)
      (Fl4Spec.invalidateLocalPageStructureCacheASIDImpl base asid)
  invalidateSingleAsid_rel : ∀ addr asid,
    MRel RestRel Eq (MachineOps.invalidateTranslationSingleASID_impl addr asid)
      (Fl4Spec.invalidateTranslationSingleASIDImpl addr asid)
  ioapicMapPin_rel : ∀ apic pin level polarity vector,
    MRel RestRel Eq (MachineOps.ioapicMapPinToVector_impl apic pin level polarity vector)
      (Fl4Spec.ioapicMapPinToVectorImpl apic pin level polarity vector)
  in8_rel : ∀ port, MRel RestRel Eq (MachineOps.in8_impl port) (Fl4Spec.in8Impl port)
  in16_rel : ∀ port, MRel RestRel Eq (MachineOps.in16_impl port) (Fl4Spec.in16Impl port)
  in32_rel : ∀ port, MRel RestRel Eq (MachineOps.in32_impl port) (Fl4Spec.in32Impl port)
  out8_rel : ∀ port value, MRel RestRel Eq (MachineOps.out8_impl port value)
    (Fl4Spec.out8Impl port value)
  out16_rel : ∀ port value, MRel RestRel Eq (MachineOps.out16_impl port value)
    (Fl4Spec.out16Impl port value)
  out32_rel : ∀ port value, MRel RestRel Eq (MachineOps.out32_impl port value)
    (Fl4Spec.out32Impl port value)
  setDeadline_rel : ∀ d, MRel RestRel Eq (MachineOps.setDeadline_impl d) (Fl4Spec.setDeadlineImpl d)

end

end L4vRefX64.Rel

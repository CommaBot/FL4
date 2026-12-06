/-
State, configuration, and opaque-primitive relations between unmodified
`L4vRefA64.Spec.*` (mechanically emitted from `l4v` `ASpec` TX2/MCS) and
`Fl4SpecA64.*`.

Contents:
1. `ConfigRel`: TX2/MCS instantiation of `Fl4SpecA64.kernelConfig`.
2. `MachineStateRel RestRel` & `StateRel RestRel ExstRel` (`NoExt` +
   IRQ `9→13` / SGI `3→32` injection).
3. `CurThreadIsTcb`: invariant precondition for the `end_timeslice` delta
   (Delta 5).
4. `OpaqueRel RestRel`: 1-to-1 identification of all 64 uninterpreted
   `MachineTypes`/`Time`/`MachineOps` constants.
5. `StateExtRel`: instantiates `ExstRel` for both `Unit` and `DetExt`.
6. Transfer lemmas for `machineRestLift`, `ignoreFailure`, `machineOpLift`,
   `doMachineOp`, and `transState`.
-/
import L4vRefA64.Rel.Monad
import L4vRefA64.Rel.Embed

namespace L4vRefA64.Rel

open L4vRefA64.Prim
open L4vRefA64.Spec
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## 1. TX2 / MCS Configuration Relation -/

structure ConfigRel : Prop where
  numDomains_eq : Fl4SpecA64.numDomains = Kernel_Config.numDomains
  resetChunkBits_eq : Fl4SpecA64.resetChunkBits = Kernel_Config.resetChunkBits
  retypeFanOutLimit_eq : Fl4SpecA64.retypeFanOutLimit = Kernel_Config.retypeFanOutLimit
  maxIRQ_eq : Fl4SpecA64.kernelConfig.maxIRQ = Kernel_Config.maxIRQ
  physBase_eq : Fl4SpecA64.physBase = Kernel_Config.physBase
  configArmGicV3_eq : Fl4SpecA64.config_ARM_GIC_V3 = Kernel_Config.config_ARM_GIC_V3
  configDisableWfiWfeTraps_eq :
    Fl4SpecA64.config_DISABLE_WFI_WFE_TRAPS = Kernel_Config.config_DISABLE_WFI_WFE_TRAPS
  l1CacheLineSizeBits_eq :
    Fl4SpecA64.CONFIG_L1_CACHE_LINE_SIZE_BITS = Kernel_Config.CONFIG_L1_CACHE_LINE_SIZE_BITS

/-! ## 2. Machine State & Kernel State Relations -/

structure MachineStateRel
    (RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop)
    (msH : MachineTypes.machine_state) (msL : MachineState) : Prop where
  irqMasks_eq : ∀ i : BitVec 9, msL.irqMasks (embIrq i) = msH.irq_masks i
  irqState_eq : msL.irqState = msH.irq_state
  timeState_eq : msL.timeState = msH.time_state
  lastMachineTime_eq : msL.lastMachineTime = msH.last_machine_time
  underlyingMemory_eq : msL.underlyingMemory = msH.underlying_memory
  deviceState_eq : msL.deviceState = msH.device_state
  vcpuState_eq : msL.vcpuState = embVcpuState msH.vcpu_state
  fpuState_eq : msL.fpuState = embFpuState msH.fpu_state
  fpuEnabled_eq : msL.fpuEnabled = msH.fpu_enabled
  rest_rel : RestRel msH.machine_state_rest msL.machineStateRest

structure StateRel
    (RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop)
    {ZH ZL : Type} (ExstRel : ZH → ZL → Prop)
    (sH : Structures_A.state ZH) (sL : State ZL) : Prop where
  kheap_eq : ∀ p, sL.kheap p = (sH.kheap p).map embKernelObject
  cdt_eq : sL.cdt = sH.cdt
  isOriginalCap_eq : sL.isOriginalCap = sH.is_original_cap
  curThread_eq : sL.curThread = sH.cur_thread
  idleThread_eq : sL.idleThread = sH.idle_thread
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
  interruptIrqNode_eq : ∀ i : BitVec 9, sL.interruptIrqNode (embIrq i) = sH.interrupt_irq_node i
  interruptStates_eq : ∀ i : BitVec 9, sL.interruptStates (embIrq i) = embIrqState (sH.interrupt_states i)
  archState_eq : sL.archState = embArchState sH.arch_state
  exst_rel : ExstRel sH.more.exst sL.exst

/-- Precondition for the `end_timeslice` delta (Delta 5): `curThread` points to a TCB. -/
def CurThreadIsTcb {Z : Type} (sL : State Z) : Prop :=
  ∃ tcb, sL.kheap sL.curThread = some (.tcb tcb)

/-! ## 3. `StateExt` Relation Class (Unit and DetExt) -/

class StateExtRel
    (RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop)
    (ZH ZL : Type) [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL] where
  exstRel : ZH → ZL → Prop
  extInit_rel : exstRel Deterministic_A.state_ext_class.ext_init StateExt.extInit
  selectSwitch_eq : ∀ zH zL, exstRel zH zL →
    Deterministic_A.state_ext_class.select_switch zH = StateExt.selectSwitch zL
  unwrapExt_rel : ∀ sH sL, StateRel RestRel exstRel sH sL →
    StateExt.selectSwitch sL.exst = true →
    StateRel RestRel (FunRel embDetExt)
      (Deterministic_A.state_ext_class.unwrap_ext sH) (StateExt.unwrapExt sL)
  wrapExt_rel : ∀ fH fL,
    (∀ dH dL, dL = embDetExt dH → fL dL = embDetExt (fH dH)) →
    ∀ zH zL, exstRel zH zL →
    exstRel (Deterministic_A.state_ext_class.wrap_ext fH zH) (StateExt.wrapExt fL zL)
  wrapExtBool_rel : ∀ mH mL,
    MRel (StateRel RestRel (FunRel embDetExt)) Eq mH mL →
    MRel (StateRel RestRel exstRel) Eq
      (Deterministic_A.state_ext_class.wrap_ext_bool mH) (StateExt.wrapExtBool mL)
  wrapExtOp_rel : ∀ mH mL,
    MRel (StateRel RestRel (FunRel embDetExt)) Eq mH mL →
    MRel (StateRel RestRel exstRel) Eq
      (Deterministic_A.state_ext_class.wrap_ext_op mH) (StateExt.wrapExtOp mL)

instance {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop} :
    StateExtRel RestRel Unit Unit where
  exstRel := Eq
  extInit_rel := rfl
  selectSwitch_eq _ _ _ := rfl
  unwrapExt_rel _ _ _ h := by simp [StateExt.selectSwitch] at h
  wrapExt_rel _ _ _ _ _ _ := rfl
  wrapExtBool_rel _ _ _ := by
    change MRel _ Eq (holSelect Set.univ) (NonDet.select Set.univ)
    exact mrel_select (setRel_eq Set.univ)
  wrapExtOp_rel _ _ _ := mrel_return rfl

instance {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop} :
    StateExtRel RestRel Deterministic_A.det_ext DetExt where
  exstRel := FunRel embDetExt
  extInit_rel := by rfl
  selectSwitch_eq _ _ _ := rfl
  unwrapExt_rel _ _ h _ := h
  wrapExt_rel _ _ hf _ _ hz := hf _ _ hz
  wrapExtBool_rel _ _ hm := hm
  wrapExtOp_rel _ _ hm := hm

/-! ## 4. Opaque Primitive Identification (`OpaqueRel`) -/

structure OpaqueRel
    (RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop) : Prop where
  -- Time constants
  ticksPerTimerUnit_eq : Fl4SpecA64.ticksPerTimerUnit = Time.ticks_per_timer_unit
  timerUnit_eq : Fl4SpecA64.timerUnit = Time.timer_unit
  kernelWCETUs_eq : Fl4SpecA64.kernelWCETUs = Time.kernelWCET_us
  maxTimerUs_eq : Fl4SpecA64.maxTimerUs = Time.maxTimer_us
  maxTicksToUs_eq : Fl4SpecA64.maxTicksToUs = Time.max_ticks_to_us
  maxUsToTicks_eq : Fl4SpecA64.maxUsToTicks = Time.max_us_to_ticks
  -- Oracles
  irqOracle_eq : ∀ n, Fl4SpecA64.irqOracle n = embIrq (MachineTypes.irq_oracle n)
  timeOracle_eq : ∀ n, Fl4SpecA64.timeOracle n = MachineTypes.time_oracle n
  -- MachineOps constants & values
  memoryRegions_eq : Fl4SpecA64.memoryRegions = MachineOps.memory_regions
  deadlineIRQ_eq : Fl4SpecA64.deadlineIRQ = embIrq MachineOps.deadlineIRQ
  checkExportArchTimerVal_eq : Fl4SpecA64.checkExportArchTimerVal = MachineOps.check_export_arch_timer_val
  enableFpuEL01Val_eq : ∀ w, Fl4SpecA64.enableFpuEL01Val w = MachineOps.enableFpuEL01_val w
  setSCTLRVal_eq : ∀ w, Fl4SpecA64.setSCTLRVal w = MachineOps.setSCTLR_val w
  writeTCRVal_eq : ∀ w, Fl4SpecA64.writeTCRVal w = MachineOps.writeTCR_val w
  -- MachineState-reading vals
  configureTimerVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.configureTimerVal msL = embIrq (MachineOps.configureTimer_val msH)
  FARVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.FARVal msL = MachineOps.FAR_val msH
  DFSRVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.DFSRVal msL = MachineOps.DFSR_val msH
  IFSRVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.IFSRVal msL = MachineOps.IFSR_val msH
  HSRVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.HSRVal msL = MachineOps.HSR_val msH
  ESRVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.ESRVal msL = MachineOps.ESR_val msH
  SCTLRVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.SCTLRVal msL = MachineOps.SCTLR_val msH
  addressTranslateS1Val_eq : ∀ w msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.addressTranslateS1Val w msL = MachineOps.addressTranslateS1_val w msH
  gicVcpuCtrlVtrVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.gicVcpuCtrlVtrVal msL = MachineOps.gic_vcpu_ctrl_vtr_val msH
  gicVcpuCtrlMisrVal_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.gicVcpuCtrlMisrVal msL = MachineOps.gic_vcpu_ctrl_misr_val msH
  gicVcpuCtrlEisr0Val_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.gicVcpuCtrlEisr0Val msL = MachineOps.gic_vcpu_ctrl_eisr0_val msH
  gicVcpuCtrlEisr1Val_eq : ∀ msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.gicVcpuCtrlEisr1Val msL = MachineOps.gic_vcpu_ctrl_eisr1_val msH
  doSMC_mopVal_eq : ∀ args msH msL, MachineStateRel RestRel msH msL →
    Fl4SpecA64.doSMC_mopVal args msL = MachineOps.doSMC_mop_val args msH
  -- MachineRestMonad impls
  configureTimerImpl_rel : MRel RestRel Eq MachineOps.configureTimer_impl Fl4SpecA64.configureTimerImpl
  setDeadlineImpl_rel : ∀ d, MRel RestRel Eq (MachineOps.setDeadline_impl d) (Fl4SpecA64.setDeadlineImpl d)
  initTimerImpl_rel : MRel RestRel Eq MachineOps.initTimer_impl Fl4SpecA64.initTimerImpl
  resetTimerImpl_rel : MRel RestRel Eq MachineOps.resetTimer_impl Fl4SpecA64.resetTimerImpl
  setIRQTriggerImpl_rel : ∀ i b, MRel RestRel Eq (MachineOps.setIRQTrigger_impl i b) (Fl4SpecA64.setIRQTriggerImpl (embIrq i) b)
  sendSGIImpl_rel : ∀ a b, MRel RestRel Eq (MachineOps.sendSGI_impl a b) (Fl4SpecA64.sendSGIImpl a b)
  enableFpuEL01Impl_rel : MRel RestRel Eq MachineOps.enableFpuEL01_impl Fl4SpecA64.enableFpuEL01Impl
  writeFpuStateImpl_rel : ∀ f, MRel RestRel Eq (MachineOps.writeFpuState_impl f) (Fl4SpecA64.writeFpuStateImpl (embFpuState f))
  enableFpuImpl_rel : MRel RestRel Eq MachineOps.enableFpu_impl Fl4SpecA64.enableFpuImpl
  disableFpuImpl_rel : MRel RestRel Eq MachineOps.disableFpu_impl Fl4SpecA64.disableFpuImpl
  setHCRImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.setHCR_impl w) (Fl4SpecA64.setHCRImpl w)
  setSCTLRImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.setSCTLR_impl w) (Fl4SpecA64.setSCTLRImpl w)
  writeTCRImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.writeTCR_impl w) (Fl4SpecA64.writeTCRImpl w)
  addressTranslateS1Impl_rel : ∀ w, MRel RestRel Eq (MachineOps.addressTranslateS1_impl w) (Fl4SpecA64.addressTranslateS1Impl w)
  setGicVcpuCtrlHcrImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.set_gic_vcpu_ctrl_hcr_impl w) (Fl4SpecA64.setGicVcpuCtrlHcrImpl w)
  setGicVcpuCtrlVmcrImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.set_gic_vcpu_ctrl_vmcr_impl w) (Fl4SpecA64.setGicVcpuCtrlVmcrImpl w)
  setGicVcpuCtrlAprImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.set_gic_vcpu_ctrl_apr_impl w) (Fl4SpecA64.setGicVcpuCtrlAprImpl w)
  setGicVcpuCtrlVtrImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.set_gic_vcpu_ctrl_vtr_impl w) (Fl4SpecA64.setGicVcpuCtrlVtrImpl w)
  getGicVcpuCtrlLrImpl_rel : ∀ n, MRel RestRel Eq (MachineOps.get_gic_vcpu_ctrl_lr_impl n) (Fl4SpecA64.getGicVcpuCtrlLrImpl n)
  setGicVcpuCtrlLrImpl_rel : ∀ n w, MRel RestRel Eq (MachineOps.set_gic_vcpu_ctrl_lr_impl n w) (Fl4SpecA64.setGicVcpuCtrlLrImpl n w)
  checkExportArchTimerImpl_rel : MRel RestRel Eq MachineOps.check_export_arch_timer_impl Fl4SpecA64.checkExportArchTimerImpl
  writeVCPUHardwareRegImpl_rel : ∀ r v, MRel RestRel Eq (MachineOps.writeVCPUHardwareReg_impl r v) (Fl4SpecA64.writeVCPUHardwareRegImpl (embVCPUReg r) v)
  initL2CacheImpl_rel : MRel RestRel Eq MachineOps.initL2Cache_impl Fl4SpecA64.initL2CacheImpl
  isbImpl_rel : MRel RestRel Eq MachineOps.isb_impl Fl4SpecA64.isbImpl
  dsbImpl_rel : MRel RestRel Eq MachineOps.dsb_impl Fl4SpecA64.dsbImpl
  invalidateTranslationASIDImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.invalidateTranslationASID_impl w) (Fl4SpecA64.invalidateTranslationASIDImpl w)
  invalidateTranslationSingleImpl_rel : ∀ w, MRel RestRel Eq (MachineOps.invalidateTranslationSingle_impl w) (Fl4SpecA64.invalidateTranslationSingleImpl w)
  cleanByVA_PoUImpl_rel : ∀ a b, MRel RestRel Eq (MachineOps.cleanByVA_PoU_impl a b) (Fl4SpecA64.cleanByVA_PoUImpl a b)
  cleanInvalidateCacheRange_RAMImpl_rel : ∀ a b c, MRel RestRel Eq (MachineOps.cleanInvalidateCacheRange_RAM_impl a b c) (Fl4SpecA64.cleanInvalidateCacheRange_RAMImpl a b c)
  cleanCacheRange_RAMImpl_rel : ∀ a b c, MRel RestRel Eq (MachineOps.cleanCacheRange_RAM_impl a b c) (Fl4SpecA64.cleanCacheRange_RAMImpl a b c)
  cleanCacheRange_PoUImpl_rel : ∀ a b c, MRel RestRel Eq (MachineOps.cleanCacheRange_PoU_impl a b c) (Fl4SpecA64.cleanCacheRange_PoUImpl a b c)
  invalidateCacheRange_RAMImpl_rel : ∀ a b c, MRel RestRel Eq (MachineOps.invalidateCacheRange_RAM_impl a b c) (Fl4SpecA64.invalidateCacheRange_RAMImpl a b c)
  invalidateCacheRange_IImpl_rel : ∀ a b c, MRel RestRel Eq (MachineOps.invalidateCacheRange_I_impl a b c) (Fl4SpecA64.invalidateCacheRange_IImpl a b c)
  invalidate_I_PoUImpl_rel : MRel RestRel Eq MachineOps.invalidate_I_PoU_impl Fl4SpecA64.invalidate_I_PoUImpl
  branchFlushRangeImpl_rel : ∀ a b c, MRel RestRel Eq (MachineOps.branchFlushRange_impl a b c) (Fl4SpecA64.branchFlushRangeImpl a b c)
  setVSpaceRootImpl_rel : ∀ a b, MRel RestRel Eq (MachineOps.setVSpaceRoot_impl a b) (Fl4SpecA64.setVSpaceRootImpl a b)
  doSMC_mopImpl_rel : ∀ args, MRel RestRel Eq (MachineOps.doSMC_mop_impl args) (Fl4SpecA64.doSMC_mopImpl args)

/-! ## 5. Core Lifting Transfer Lemmas (`ignoreFailure`, `machineRestLift`, `machineOpLift`, `doMachineOp`) -/

theorem mrel_ignoreFailure {σH σL : Type} [Nonempty σH] {Rs : σH → σL → Prop}
    {mH : HolNonDet σH Unit} {mL : NonDet σL Unit}
    (hm : MRel Rs Eq mH mL) :
    MRel Rs Eq (MachineMonad.ignore_failure mH) (Fl4SpecA64.ignoreFailure mL) := by
  intro sH sL hs
  obtain ⟨_, h1, h2⟩ := hm sH sL hs
  have hempty : (mH sH).1 = ∅ ↔ (mL sL).1 = ∅ := by
    constructor
    · intro hH; ext ⟨aL, sL'⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro hmL; obtain ⟨aH, sH', hmH, _, _⟩ := h2 aL sL' hmL; rw [hH] at hmH; exact hmH
    · intro hL; ext ⟨aH, sH'⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro hmH; obtain ⟨aL, sL', hmL, _, _⟩ := h1 aH sH' hmH; rw [hL] at hmL; exact hmL
  by_cases hH : (mH sH).1 = ∅
  · have hL : (mL sL).1 = ∅ := hempty.mp hH
    have heqH : MachineMonad.ignore_failure mH sH = ({((), sH)}, false) := by
      unfold MachineMonad.ignore_failure
      simp [hH, holIf_eq, holEq_eq_true, HolCompleteLattice.holBot, holInsert_eq]
    have heqL : Fl4SpecA64.ignoreFailure mL sL = ({((), sL)}, False) := by
      unfold Fl4SpecA64.ignoreFailure; simp [hL]
    rw [heqH, heqL]
    refine ⟨by simp, ?_, ?_⟩
    · intro aH sH' hm; simp at hm; exact ⟨(), sL, by simp, rfl, hm ▸ hs⟩
    · intro aL sL' hm; simp at hm; exact ⟨(), sH, by simp, rfl, hm ▸ hs⟩
  · have hL : (mL sL).1 ≠ ∅ := fun h => hH (hempty.mpr h)
    have heqH : MachineMonad.ignore_failure mH sH = ((mH sH).1, false) := by
      unfold MachineMonad.ignore_failure
      simp [hH, holIf_eq, holEq_eq_true, HolCompleteLattice.holBot]
    have heqL : Fl4SpecA64.ignoreFailure mL sL = ((mL sL).1, False) := by
      unfold Fl4SpecA64.ignoreFailure; simp [hL]
    rw [heqH, heqL]
    exact ⟨by simp, h1, h2⟩

theorem mrel_machineRestLift
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {fH : HolNonDet MachineTypes.machine_state_rest αH}
    {fL : MachineRestMonad αL}
    (hf : MRel RestRel Ra fH fL) :
    MRel (MachineStateRel RestRel) Ra
      (MachineMonad.machine_rest_lift fH) (Fl4SpecA64.machineRestLift fL) := by
  unfold MachineMonad.machine_rest_lift Fl4SpecA64.machineRestLift
  refine mrel_bind (mrel_gets fun msH msL hms => hms.rest_rel) ?_
  intro mrH mrL hmr
  obtain ⟨hfail, h1, h2⟩ := hf mrH mrL hmr
  refine mrel_bind (mrel_selectF (Ra := ProdRel Ra RestRel) hfail ⟨?_, ?_⟩) ?_
  · rintro ⟨aH, mrH'⟩ hmH
    obtain ⟨aL, mrL', hmL, ha, hr'⟩ := h1 aH mrH' hmH
    exact ⟨(aL, mrL'), hmL, ha, hr'⟩
  · rintro ⟨aL, mrL'⟩ hmL
    obtain ⟨aH, mrH', hmH, ha, hr'⟩ := h2 aL mrL' hmL
    exact ⟨(aH, mrH'), hmH, ha, hr'⟩
  · rintro ⟨aH, mrH'⟩ ⟨aL, mrL'⟩ ⟨ha, hmr'⟩
    simp only [holCaseProd_eq]
    refine mrel_kbind (mrel_modify fun msH msL hms => ?_) (mrel_return ha)
    exact { hms with rest_rel := hmr' }

theorem mrel_machineOpLift
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {fH : HolNonDet MachineTypes.machine_state_rest Unit}
    {fL : MachineRestMonad Unit}
    (hf : MRel RestRel Eq fH fL) :
    MRel (MachineStateRel RestRel) Eq
      (MachineMonad.machine_op_lift fH) (Fl4SpecA64.machineOpLift fL) := by
  unfold MachineMonad.machine_op_lift Fl4SpecA64.machineOpLift
  exact mrel_machineRestLift (mrel_ignoreFailure hf)

theorem mrel_doMachineOp
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {ZH ZL αH αL : Type} [Nonempty ZH] [Nonempty αH]
    {ExstRel : ZH → ZL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet MachineTypes.machine_state αH}
    {mL : MachineMonad αL}
    (hm : MRel (MachineStateRel RestRel) Ra mH mL) :
    MRel (StateRel RestRel ExstRel) Ra
      (Structures_A.do_machine_op mH) (Fl4SpecA64.doMachineOp mL) := by
  unfold Structures_A.do_machine_op Fl4SpecA64.doMachineOp
  refine mrel_bind (mrel_gets fun sH sL hs => hs.machineState_rel) ?_
  intro msH msL hms
  obtain ⟨hfail, h1, h2⟩ := hm msH msL hms
  refine mrel_bind (mrel_selectF (Ra := ProdRel Ra (MachineStateRel RestRel)) hfail ⟨?_, ?_⟩) ?_
  · rintro ⟨aH, msH'⟩ hmH
    obtain ⟨aL, msL', hmL, ha, hms'⟩ := h1 aH msH' hmH
    exact ⟨(aL, msL'), hmL, ha, hms'⟩
  · rintro ⟨aL, msL'⟩ hmL
    obtain ⟨aH, msH', hmH, ha, hms'⟩ := h2 aL msL' hmL
    exact ⟨(aH, msH'), hmH, ha, hms'⟩
  · rintro ⟨aH, msH'⟩ ⟨aL, msL'⟩ ⟨ha, hms'⟩
    simp only [holCaseProd_eq]
    refine mrel_kbind (mrel_modify fun sH sL hs => ?_) (mrel_return ha)
    exact { hs with machineState_rel := hms' }

end
end L4vRefA64.Rel

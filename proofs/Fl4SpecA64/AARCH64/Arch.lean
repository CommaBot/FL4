/-
Top-level AArch64 definitions: VCPU invocations, arch IRQ control, thread
switch hooks, and the ASID, paging, VSpace, SGI and SMC invocations (MCS,
hypervisor mode).

Ports, in theory order:
- `spec/abstract/AARCH64/VCPU_A` (imports TcbAcc_A and InvocationLabels_A, so it
  sits after TcbAcc here, not with VCPUAcc_A in `AARCH64/VCPU`);
- `spec/abstract/AARCH64/Arch_A` (imports TcbAcc_A, VCPU_A, CSpace_A).

Written from the AARCH64 theories. Isabelle `toEnum` on `vcpureg` is
`VCPUReg.toEnum` (`enum ! n`; the decoders check the bound first).
-/
import Fl4SpecA64.CSpace

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

/-- l4v: Word_Lib.Enumeration.toEnum on `vcpureg` (`enum ! n`; unspecified past
the last register). -/
def VCPUReg.toEnum (n : Nat) : VCPUReg := the VCPUReg.enum[n]?

/-! ## VCPU_A -/

section
variable {Z : Type} [StateExt Z]

/-- l4v: VCPU_A.AARCH64_A.arch_check_irq: bounds-check an IRQ number from the
user. -/
def archCheckIrq (irq : Data) : SEMonad Z Unit :=
  NonDetE.whenE (irq > maxIRQ ∨ irq < ucast 64 minIRQ) <|
    NonDetE.throwError (.rangeError (ucast 64 minIRQ) maxIRQ)

/-- l4v: VCPU_A.AARCH64_A.decode_vcpu_set_tcb. -/
def decodeVcpuSetTcb (cap : ArchCap) (extras : List (Cap × CslotPtr)) : SEMonad Z ArchInvocation :=
  match cap, extras with
  | .vcpuCap v, fs :: _ =>
      match fs with
      | (.threadCap t, _) => NonDetE.returnOk (.invokeVCPU (.vcpuSetTCB v t))
      | _ => NonDetE.throwError .illegalOperation
  | .vcpuCap _, _ => NonDetE.throwError .truncatedMessage
  | _, _ => NonDetE.throwError .illegalOperation

/-- l4v: VCPU_A.AARCH64_A.read_vcpu_register. -/
def readVcpuRegister (vcpuPtr : ObjRef) (reg : VCPUReg) : SMonad Z Word := do
  let curVcpu ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
  let (onCurVcpu, active) ← pure (match curVcpu with
    | some (vcpuPtr', a) => (decide (vcpuPtr' = vcpuPtr), a)
    | _ => (false, false))
  if onCurVcpu then
    if vcpuRegSavedWhenDisabled reg = true ∧ ¬active = true
    then vcpuReadReg vcpuPtr reg
    else doMachineOp (readVCPUHardwareReg reg)
  else vcpuReadReg vcpuPtr reg

/-- l4v: VCPU_A.AARCH64_A.write_vcpu_register. -/
def writeVcpuRegister (vcpuPtr : ObjRef) (reg : VCPUReg) (val : Word) : SMonad Z Unit := do
  let curVcpu ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
  let (onCurVcpu, active) ← pure (match curVcpu with
    | some (cv, a) => (decide (cv = vcpuPtr), a)
    | _ => (false, false))
  if onCurVcpu then
    if vcpuRegSavedWhenDisabled reg = true ∧ ¬active = true
    then vcpuWriteReg vcpuPtr reg val
    else doMachineOp (writeVCPUHardwareReg reg val)
  else vcpuWriteReg vcpuPtr reg val

/-- l4v: VCPU_A.AARCH64_A.decode_vcpu_read_register. -/
def decodeVcpuReadRegister (args : List Word) (cap : ArchCap) : SEMonad Z ArchInvocation :=
  match args, cap with
  | reg :: _, .vcpuCap p =>
      if VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1 < unat reg
      then NonDetE.throwError (.invalidArgument 1)
      else NonDetE.returnOk (.invokeVCPU (.vcpuReadRegister p (VCPUReg.toEnum (unat reg))))
  | _, _ => NonDetE.throwError .truncatedMessage

/-- l4v: VCPU_A.AARCH64_A.decode_vcpu_write_register (`maxBound :: vcpureg` is
`VCPURegCNTKCTL_EL1`). -/
def decodeVcpuWriteRegister (args : List Word) (cap : ArchCap) : SEMonad Z ArchInvocation :=
  match args, cap with
  | reg :: val :: _, .vcpuCap p =>
      if VCPUReg.fromEnum .vcpuRegCNTKCTL_EL1 < unat reg
      then NonDetE.throwError (.invalidArgument 1)
      else NonDetE.returnOk (.invokeVCPU (.vcpuWriteRegister p (VCPUReg.toEnum (unat reg)) val))
  | _, _ => NonDetE.throwError .truncatedMessage

/-- l4v: VCPU_A.AARCH64_A.invoke_vcpu_read_register. -/
def invokeVcpuReadRegister (v : ObjRef) (reg : VCPUReg) : SMonad Z (List Data) := do
  let val ← readVcpuRegister v reg
  return [val]

/-- l4v: VCPU_A.AARCH64_A.invoke_vcpu_write_register. -/
def invokeVcpuWriteRegister (v : ObjRef) (reg : VCPUReg) (val : Word) : SMonad Z Unit :=
  writeVcpuRegister v reg val

end

/-- l4v: VCPU_A.AARCH64_A.virq_type_shift: bit position of the type field in
the virq bitfield. -/
def virqTypeShift : Nat := if config_ARM_GIC_V3 then 62 else 28

/-- l4v: VCPU_A.AARCH64_A.eoiirqen_shift: bit position of the eoiirqen field in
the virq bitfield. -/
def eoiirqenShift : Nat := if config_ARM_GIC_V3 then 32 + 9 else 19

/-- l4v: VCPU_A.AARCH64_A.make_virq: the value stored in a VGIC list register
(not exactly what the C does). -/
def makeVirq (grp prio irq : ObjRef) : Virq :=
  let groupShift := if config_ARM_GIC_V3 then 60 else 30
  let prioShift := if config_ARM_GIC_V3 then 48 else 23
  let irqPending : Word := 1 <<< virqTypeShift
  let eoiirqen : Word := 1 <<< eoiirqenShift
  let irqMask : Word := mask (if config_ARM_GIC_V3 then 32 else 10)
  let prioMask : Word := mask (if config_ARM_GIC_V3 then 8 else 5)
  ((grp &&& 1) <<< groupShift) ||| ((prio &&& prioMask) <<< prioShift) ||| (irq &&& irqMask)
    ||| irqPending ||| eoiirqen

/-- l4v: VCPU_A.AARCH64_A.virq_type. -/
def virqType (virq : Virq) : Nat := unat ((virq >>> virqTypeShift) &&& 3)

section
variable {Z : Type} [StateExt Z]

/-- l4v: VCPU_A.AARCH64_A.decode_vcpu_inject_irq. -/
def decodeVcpuInjectIrq (ptrs : List ObjRef) (cap : ArchCap) : SEMonad Z ArchInvocation :=
  match ptrs, cap with
  | mr0 :: _, .vcpuCap p => do
      let vid ← NonDetE.returnOk (mr0 &&& 0xFFFF)
      let priority ← NonDetE.returnOk ((mr0 >>> 16) &&& 0xFF)
      let group ← NonDetE.returnOk ((mr0 >>> 24) &&& 0xFF)
      let index ← NonDetE.returnOk ((mr0 >>> 32) &&& 0xFF)
      rangeCheck vid 0 ((1 <<< 10) - 1)
      rangeCheck priority 0 31
      rangeCheck group 0 1
      let numListRegs ← NonDetE.liftE
        (NonDet.gets fun s : State Z => s.archState.armGicvcpuNumlistregs)
      NonDetE.whenE (index ≥ BitVec.ofNat 64 numListRegs) <|
        NonDetE.throwError (.rangeError 0 (BitVec.ofNat 64 numListRegs - 1))
      let virq ← NonDetE.returnOk (makeVirq group priority vid)
      NonDetE.returnOk (.invokeVCPU (.vcpuInjectIRQ p (unat index) virq))
  | _, _ => NonDetE.throwError .truncatedMessage

/-- l4v: VCPU_A.AARCH64_A.invoke_vcpu_inject_irq. -/
def invokeVcpuInjectIrq (vr : ObjRef) (index : Nat) (virq : Virq) : SMonad Z Unit := do
  let curV ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
  if curV ≠ none ∧ (the curV).1 = vr
  then doMachineOp (setGicVcpuCtrlLr (BitVec.ofNat 64 index) virq)
  else vgicUpdateLr vr index virq

/-- l4v: VCPU_A.AARCH64_A.decode_vcpu_ack_vppi. -/
def decodeVcpuAckVppi (mrs : List ObjRef) (cap : ArchCap) : SEMonad Z ArchInvocation :=
  match mrs, cap with
  | mr0 :: _, .vcpuCap vcpuPtr => do
      archCheckIrq mr0
      match irqVppiEventIndex (ucast irqLen mr0) with
      | none => NonDetE.throwError (.invalidArgument 0)
      | some vppi => NonDetE.returnOk (.invokeVCPU (.vcpuAckVPPI vcpuPtr vppi))
  | _, _ => NonDetE.throwError .truncatedMessage

/-- l4v: VCPU_A.AARCH64_A.invoke_vcpu_ack_vppi. -/
def invokeVcpuAckVppi (vcpuPtr : ObjRef) (vppi : VPPIEventIRQ) : SMonad Z Unit :=
  vcpuUpdate vcpuPtr fun vcpu =>
    { vcpu with vcpuVppiMasked := Function.update vcpu.vcpuVppiMasked vppi false }

/-- l4v: VCPU_A.AARCH64_A.perform_vcpu_invocation. -/
def performVcpuInvocation (iv : VcpuInvocation) : SMonad Z (List Data) :=
  match iv with
  | .vcpuSetTCB vcpu tcb => do associateVcpuTcb vcpu tcb; return []
  | .vcpuReadRegister vcpu reg => invokeVcpuReadRegister vcpu reg
  | .vcpuWriteRegister vcpu reg val => do invokeVcpuWriteRegister vcpu reg val; return []
  | .vcpuInjectIRQ vcpu index vir => do invokeVcpuInjectIrq vcpu index vir; return []
  | .vcpuAckVPPI vcpu vppi => do invokeVcpuAckVppi vcpu vppi; return []

/-- l4v: VCPU_A.AARCH64_A.decode_vcpu_invocation. -/
def decodeVcpuInvocation (label : Word) (args : List Word) (cap : ArchCap)
    (extras : List (Cap × CslotPtr)) : SEMonad Z ArchInvocation :=
  match cap with
  | .vcpuCap _ =>
      match invocationType label with
      | .archInvocationLabel .armVCPUSetTCB => decodeVcpuSetTcb cap extras
      | .archInvocationLabel .armVCPUReadReg => decodeVcpuReadRegister args cap
      | .archInvocationLabel .armVCPUWriteReg => decodeVcpuWriteRegister args cap
      | .archInvocationLabel .armVCPUInjectIRQ => decodeVcpuInjectIrq args cap
      | .archInvocationLabel .armVCPUAckVPPI => decodeVcpuAckVppi args cap
      | _ => NonDetE.throwError .illegalOperation
  | _ => NonDetE.throwError .illegalOperation

/-! ## Arch_A -/

/-- l4v: Arch_A.AARCH64_A.arch_invoke_irq_control. -/
def archInvokeIrqControl (aic : ArchIrqControlInvocation) : PMonad Z Unit :=
  match aic with
  | .armIRQControlInvocation irq handlerSlot controlSlot trigger => withoutPreemption (do
      doMachineOp (setIRQTrigger irq trigger)
      setIrqState .irqSignal irq
      capInsert (.irqHandlerCap irq) controlSlot handlerSlot)
  | .issueSGISignal irq target controlSlot sgiSlot =>
      withoutPreemption (capInsert (.archObjectCap (.sgiSignalCap irq target)) controlSlot sgiSlot)

/-- l4v: Arch_A.AARCH64_A.arch_switch_to_thread: switch to a thread's VCPU,
address space and FPU context. -/
def archSwitchToThread (t : ObjRef) : SMonad Z Unit := do
  let tcb ← NonDet.getsThe (getTcb t)
  vcpuSwitch tcb.tcbArch.tcbVcpu
  setVmRoot t
  lazyFpuRestore t

/-- l4v: Arch_A.AARCH64_A.arch_switch_to_idle_thread. -/
def archSwitchToIdleThread : SMonad Z Unit := do
  vcpuSwitch none
  setGlobalUserVspace

/-- l4v: Arch_A.AARCH64_A.arch_prepare_next_domain. -/
def archPrepareNextDomain : SMonad Z Unit := do
  vcpuFlush
  switchLocalFpuOwner none

/-- l4v: Arch_A.AARCH64_A.arch_activate_idle_thread. -/
def archActivateIdleThread (_t : ObjRef) : SMonad Z Unit := return ()

/-- l4v: Arch_A.AARCH64_A.store_asid_pool_entry. -/
def storeAsidPoolEntry (poolPtr : ObjRef) (asid : Asid) (entry : Option AsidPoolEntry) :
    SMonad Z Unit := do
  let pool ← getAsidPool poolPtr
  let pool' ← pure (Function.update pool (asidLowBitsOf asid) entry)
  setAsidPool poolPtr pool'

/-- l4v: Arch_A.AARCH64_A.perform_asid_control_invocation: create a new ASID pool,
a cap to it, and connect it to the global ASID table. -/
def performAsidControlInvocation (iv : AsidControlInvocation) : SMonad Z Unit :=
  match iv with
  | .makePool frame slot parent base => do
      deleteObjects frame pageBits
      let pcap ← getCap parent
      setCap (maxFreeIndexUpdate pcap) parent
      let _ ← retypeRegion frame 1 0 (.archObject .asidPoolObj) false
      capInsert (.archObjectCap (.asidPoolCap frame base)) parent slot
      NonDet.assert (asidLowBitsOf base = 0)
      let asidTable ← NonDet.gets fun s : State Z => asidTable s
      let asidTable' ← pure (Function.update asidTable (asidHighBitsOf base) (some frame))
      NonDet.modify fun s : State Z =>
        { s with archState := { s.archState with armAsidTable := asidTable' } }

/-- l4v: Arch_A.AARCH64_A.perform_asid_pool_invocation: assign an ASID to a
top-level page table. -/
def performAsidPoolInvocation (iv : AsidPoolInvocation) : SMonad Z Unit :=
  match iv with
  | .assign asid poolPtr ctSlot => do
      let ptCap ← getCap ctSlot
      NonDet.assert (isArchCap ptCap = true)
      let acap ← pure ptCap.theArchCap
      NonDet.assert (acap.isPageTableCap = true)
      setCap (.archObjectCap (updateMapData acap (some (asid, 0)))) ctSlot
      let ptBase ← pure acap.acapObj
      storeAsidPoolEntry poolPtr asid (some (.asidPoolVSpace ptBase))

/-- l4v: Arch_A.AARCH64_A.perform_pg_inv_unmap. -/
def performPgInvUnmap (cap : ArchCap) (ctSlot : CslotPtr) : SMonad Z Unit := do
  NonDet.assert (cap.isFrameCap = true)
  match cap.acapMapData with
  | some (asid, vaddr) => unmapPage cap.acapFsize asid vaddr cap.acapObj
  | _ => return ()
  let oldCap ← getCap ctSlot
  setCap (.archObjectCap (updateMapData oldCap.theArchCap none)) ctSlot

/-- l4v: Arch_A.AARCH64_A.perform_pg_inv_map. -/
def performPgInvMap (cap : ArchCap) (ctSlot : CslotPtr) (pte : PTE) (slot : ObjRef)
    (level : VmLevel) : SMonad Z Unit := do
  let oldPte ← getPte (levelType level) slot
  setCap (.archObjectCap cap) ctSlot
  storePte (levelType level) slot pte
  doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot))
  NonDet.when (oldPte ≠ .invalidPTE) do
    let (asid, vaddr) ← NonDet.assertOpt cap.acapMapData
    invalidateTlbByAsidVa asid vaddr

/-- l4v: Arch_A.AARCH64_A.perform_pg_inv_get_addr. -/
def performPgInvGetAddr (ptr : ObjRef) : SMonad Z (List Data) := return [addrFromPPtr ptr]

end

/-- l4v: Arch_A.AARCH64_A.do_flush. -/
def doFlush (type : FlushType) (vstart vend : VSpaceRef) (pstart : Paddr) : MachineMonad Unit :=
  match type with
  | .clean => cleanCacheRange_RAM vstart vend pstart
  | .invalidate => invalidateCacheRange_RAM vstart vend pstart
  | .cleanInvalidate => cleanInvalidateCacheRange_RAM vstart vend pstart
  | .unify => do
      cleanCacheRange_PoU vstart vend pstart
      dsb
      invalidateCacheRange_I vstart vend pstart
      dsb
      isb

section
variable {Z : Type} [StateExt Z]

/-- l4v: Arch_A.AARCH64_A.perform_flush (VSpace and page invocations; the flush
type tells them apart). -/
def performFlush (type : FlushType) (vstart vend : VSpaceRef) (pstart : Paddr) (_space : ObjRef)
    (_asid : Asid) : SMonad Z Unit := do
  let start ← pure (ptrFromPAddr pstart)
  let «end» ← pure (start + (vend - vstart))
  NonDet.when (start < «end») (doMachineOp (doFlush type start «end» pstart))

/-- l4v: Arch_A.AARCH64_A.perform_page_invocation: map, unmap, query the
physical address of and flush frames. -/
def performPageInvocation (iv : PageInvocation) : SMonad Z (List Data) :=
  match iv with
  | .pageMap cap ctSlot (pte, slot, level) => do
      performPgInvMap cap ctSlot pte slot level
      return []
  | .pageUnmap cap ctSlot => do performPgInvUnmap cap ctSlot; return []
  | .pageGetAddr ptr => performPgInvGetAddr ptr
  | .pageFlush type start «end» pstart space asid => do
      performFlush type start «end» pstart space asid
      return []

/-- l4v: Arch_A.AARCH64_A.perform_pt_inv_map. -/
def performPtInvMap (cap : ArchCap) (ctSlot : CslotPtr) (pte : PTE) (slot : ObjRef)
    (level : VmLevel) : SMonad Z Unit := do
  setCap (.archObjectCap cap) ctSlot
  storePte (levelType level) slot pte
  doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot))

/-- l4v: Arch_A.AARCH64_A.perform_pt_inv_unmap. -/
def performPtInvUnmap (cap : ArchCap) (ctSlot : CslotPtr) : SMonad Z Unit := do
  NonDet.assert (cap.isPageTableCap = true)
  match cap.acapMapData with
  | some (asid, vaddr) => do
      let p ← pure cap.acapObj
      unmapPageTable asid vaddr p
      let slots ← pure (uptoEnumStep p (p + ((1 : Word) <<< pteBits))
        (p + mask (ptBits cap.acapPtType)))
      NonDet.mapMx (fun slot => storePte cap.acapPtType slot .invalidPTE) slots
      doMachineOp (cleanCacheRange_PoU p (p + mask (ptBits cap.acapPtType)) (addrFromPPtr p))
  | _ => return ()
  let oldCap ← NonDet.liftM Cap.theArchCap (getCap ctSlot)
  setCap (.archObjectCap (updateMapData oldCap none)) ctSlot

/-- l4v: Arch_A.AARCH64_A.perform_page_table_invocation. -/
def performPageTableInvocation (iv : PageTableInvocation) : SMonad Z Unit :=
  match iv with
  | .pageTableMap cap ctSlot pte slot level => performPtInvMap cap ctSlot pte slot level
  | .pageTableUnmap cap ctSlot => performPtInvUnmap cap ctSlot

/-- l4v: Arch_A.AARCH64_A.perform_vspace_invocation. -/
def performVspaceInvocation (iv : VSpaceInvocation) : SMonad Z Unit :=
  match iv with
  | .vspaceNothing => return ()
  | .vspaceFlush type start «end» pstart space asid => performFlush type start «end» pstart space asid

/-- l4v: Arch_A.AARCH64_A.perform_sgi_invocation. -/
def performSgiInvocation (iv : SgiSignalInvocation) : SMonad Z Unit :=
  match iv with
  | .sgiSignalGenerate irq target => doMachineOp (sendSGI (ucast 64 irq) (ucast 64 target))

/-- l4v: Arch_A.AARCH64_A.perform_smc_invocation. -/
def performSmcInvocation (iv : SmcInvocation) : SMonad Z (List Word) :=
  match iv with
  | .smcCall args => do
      let (r0, r1, r2, r3, r4, r5, r6, r7) ← doMachineOp (doSMC_mop args)
      return [r0, r1, r2, r3, r4, r5, r6, r7]

/-- l4v: Arch_A.AARCH64_A.arch_no_return (`locale_abbrev`). -/
abbrev archNoReturn (oper : SMonad Z Unit) : SMonad Z (List Data) := do
  oper
  return []

/-- l4v: Arch_A.AARCH64_A.arch_perform_invocation: the dispatcher of the AArch64
system calls. -/
def archPerformInvocation (i : ArchInvocation) : PMonad Z (List Data) :=
  NonDetE.liftE <|
    match i with
    | .invokeVSpace oper => archNoReturn <| performVspaceInvocation oper
    | .invokePageTable oper => archNoReturn <| performPageTableInvocation oper
    | .invokePage oper => performPageInvocation oper
    | .invokeASIDControl oper => archNoReturn <| performAsidControlInvocation oper
    | .invokeASIDPool oper => archNoReturn <| performAsidPoolInvocation oper
    | .invokeVCPU oper => performVcpuInvocation oper
    | .invokeSGISignal oper => archNoReturn <| performSgiInvocation oper
    | .invokeSMCCall oper => performSmcInvocation oper

end

end

end Fl4SpecA64

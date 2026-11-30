/-
The lazy FPU switch, the arch TCB hooks and the VCPU accessors of the AArch64
(hypervisor) spec (MCS).

Ports, in theory order:
- `spec/abstract/AARCH64/FPU_A`;
- `spec/abstract/AARCH64/ArchTcb_A`;
- `spec/abstract/AARCH64/VCPUAcc_A`.

All written from the AARCH64 theories (x86 has no counterpart: its FPU and
ArchTcb parts differ, and it has no VCPUs in l4v). l4v's import graph is
KHeap_A → ArchVSpaceAcc_A → FPU_A → ArchTcb_A → VCPUAcc_A → ArchVSpace_A, so
these come before `AARCH64/VSpace`; VCPU_A (decode/perform, which imports
TcbAcc_A) is in `AARCH64/Arch`.

Encodings: Isabelle `[from .e. to]` on the enumeration `vcpureg` is
`VCPUReg.uptoEnum` (Word_Lib `upto_enum`: the elements of `enum` from
`fromEnum from` to `fromEnum to`); `tcb_cur_fpu_update ⊥` / `⊤` set the flag
to `false` / `true`.
-/
import Fl4SpecA64.KHeap

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

/-- l4v: Word_Lib.Enumeration.upto_enum on `vcpureg` (`[a .e. b] = drop
(fromEnum a) (take (Suc (fromEnum b)) enum)`). -/
def VCPUReg.uptoEnum (a b : VCPUReg) : List VCPUReg :=
  (VCPUReg.enum.take (b.fromEnum + 1)).drop a.fromEnum

section
variable {Z : Type} [StateExt Z]

/-! ## FPU_A -/

/-- l4v: FPU_A.AARCH64_A.save_fpu_state. -/
def saveFpuState (t : ObjRef) : SMonad Z Unit := do
  let fpuState ← doMachineOp readFpuState
  asUser t (setFPUState fpuState)

/-- l4v: FPU_A.AARCH64_A.load_fpu_state. -/
def loadFpuState (t : ObjRef) : SMonad Z Unit := do
  let fpuState ← asUser t getFPUState
  doMachineOp (writeFpuState fpuState)

/-- l4v: FPU_A.AARCH64_A.set_arm_current_fpu_owner. -/
def setArmCurrentFpuOwner (newOwner : Option ObjRef) : SMonad Z Unit := do
  let curFpuOwner ← NonDet.gets fun s : State Z => s.archState.armCurrentFpuOwner
  NonDet.maybeM (archThreadSet fun a => { a with tcbCurFpu := false }) curFpuOwner
  NonDet.modify fun s : State Z =>
    { s with archState := { s.archState with armCurrentFpuOwner := newOwner } }
  NonDet.maybeM (archThreadSet fun a => { a with tcbCurFpu := true }) newOwner

/-- l4v: FPU_A.AARCH64_A.switch_local_fpu_owner. -/
def switchLocalFpuOwner (newOwner : Option ObjRef) : SMonad Z Unit := do
  let curFpuOwner ← NonDet.gets fun s : State Z => s.archState.armCurrentFpuOwner
  doMachineOp enableFpu
  NonDet.maybeM saveFpuState curFpuOwner
  match newOwner with
  | none => doMachineOp disableFpu
  | some tcbPtr => loadFpuState tcbPtr
  setArmCurrentFpuOwner newOwner

/-- l4v: FPU_A.AARCH64_A.fpu_release. -/
def fpuRelease (threadPtr : ObjRef) : SMonad Z Unit := do
  let curFpuOwner ← NonDet.gets fun s : State Z => s.archState.armCurrentFpuOwner
  NonDet.when (curFpuOwner = some threadPtr) (switchLocalFpuOwner none)

/-- l4v: FPU_A.AARCH64_A.lazy_fpu_restore. -/
def lazyFpuRestore (threadPtr : ObjRef) : SMonad Z Unit := do
  let flags ← threadGet Tcb.tcbFlags threadPtr
  if TcbFlag.fpuDisabled ∈ flags then
    doMachineOp disableFpu
  else do
    let curFpuOwner ← NonDet.gets fun s : State Z => s.archState.armCurrentFpuOwner
    if curFpuOwner = some threadPtr then
      doMachineOp enableFpu
    else
      switchLocalFpuOwner (some threadPtr)

end

/-! ## ArchTcb_A -/

/-- l4v: ArchTcb_A.AARCH64_A.sanitise_register. -/
def sanitiseRegister (b : Bool) (r : Register) (v : Word) : Word :=
  match r with
  | .spsrEl1 =>
      if b = true ∧ v &&& 0x1f ∈ ({0, 4, 5} : Set Word) then v else v &&& 0xf0000000 ||| 0x140
  | _ => v

section
variable {Z : Type} [StateExt Z]

/-- l4v: ArchTcb_A.AARCH64_A.arch_get_sanitise_register_info. -/
def archGetSanitiseRegisterInfo (t : ObjRef) : SMonad Z Bool := do
  let vcpu ← archThreadGet ArchTcb.tcbVcpu t
  return decide (vcpu ≠ none)

/-- l4v: ArchTcb_A.AARCH64_A.arch_post_modify_registers. -/
def archPostModifyRegisters (_cur _t : ObjRef) : SMonad Z Unit := return ()

/-- l4v: ArchTcb_A.AARCH64_A.arch_post_set_flags. -/
def archPostSetFlags (t : ObjRef) (flags : TcbFlags) : SMonad Z Unit := do
  let cur ← NonDet.gets fun s : State Z => s.curThread
  if TcbFlag.fpuDisabled ∈ flags then
    fpuRelease t
  else
    NonDet.when (t = cur) (lazyFpuRestore t)

/-! ## VCPUAcc_A: accessors -/

/-- l4v: VCPUAcc_A.AARCH64_A.vcpus_of (`locale_abbrev`). -/
abbrev vcpusOf (s : State Z) : ObjRef → Option Vcpu := optMap (aobjsOf s) vcpuOf

/-- l4v: VCPUAcc_A.AARCH64_A.get_vcpu. -/
def getVcpu (ptr : ObjRef) : SMonad Z Vcpu := NonDet.getsMap vcpusOf ptr

/-- l4v: VCPUAcc_A.AARCH64_A.set_vcpu. -/
def setVcpu (ptr : ObjRef) (vcpu : Vcpu) : SMonad Z Unit :=
  setObject ptr (.archObj (.vcpu vcpu))

/-! ## VCPUAcc_A: VCPU state and registers -/

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_update. -/
def vcpuUpdate (vr : ObjRef) (f : Vcpu → Vcpu) : SMonad Z Unit := do
  let vcpu ← getVcpu vr
  setVcpu vr (f vcpu)

/-- l4v: VCPUAcc_A.AARCH64_A.vgic_update. -/
def vgicUpdate (vr : ObjRef) (f : GicVcpuInterface → GicVcpuInterface) : SMonad Z Unit :=
  vcpuUpdate vr fun vcpu => { vcpu with vcpuVgic := f vcpu.vcpuVgic }

/-- l4v: VCPUAcc_A.AARCH64_A.vgic_update_lr. -/
def vgicUpdateLr (vr : ObjRef) (irqIdx : Nat) (virq : Virq) : SMonad Z Unit :=
  vgicUpdate vr fun vgic => { vgic with vgicLr := Function.update vgic.vgicLr irqIdx virq }

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_save_reg. -/
def vcpuSaveReg (vr : ObjRef) (reg : VCPUReg) : SMonad Z Unit := do
  let rval ← doMachineOp (readVCPUHardwareReg reg)
  vcpuUpdate vr fun vcpu => { vcpu with vcpuRegs := Function.update vcpu.vcpuRegs reg rval }

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_save_reg_range. -/
def vcpuSaveRegRange (vr : ObjRef) (fromReg toReg : VCPUReg) : SMonad Z Unit :=
  NonDet.mapMx (fun reg => vcpuSaveReg vr reg) (VCPUReg.uptoEnum fromReg toReg)

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_restore_reg. -/
def vcpuRestoreReg (vr : ObjRef) (reg : VCPUReg) : SMonad Z Unit := do
  let vcpu ← getVcpu vr
  doMachineOp (writeVCPUHardwareReg reg (vcpu.vcpuRegs reg))

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_restore_reg_range. -/
def vcpuRestoreRegRange (vr : ObjRef) (fromReg toReg : VCPUReg) : SMonad Z Unit :=
  NonDet.mapMx (fun reg => vcpuRestoreReg vr reg) (VCPUReg.uptoEnum fromReg toReg)

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_read_reg. -/
def vcpuReadReg (vr : ObjRef) (reg : VCPUReg) : SMonad Z Word := do
  let vcpu ← getVcpu vr
  return vcpu.vcpuRegs reg

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_write_reg. -/
def vcpuWriteReg (vr : ObjRef) (reg : VCPUReg) (val : Word) : SMonad Z Unit :=
  vcpuUpdate vr fun vcpu => { vcpu with vcpuRegs := Function.update vcpu.vcpuRegs reg val }

/-- l4v: VCPUAcc_A.AARCH64_A.disable_virt_timer. -/
def disableVirtTimer (vcpuPtrOpt : Option ObjRef) : SMonad Z Unit := do
  match vcpuPtrOpt with
  | some vcpuPtr => do
      vcpuSaveReg vcpuPtr .vcpuRegCNTV_CTL
      vcpuSaveReg vcpuPtr .vcpuRegCNTV_CVAL
      vcpuSaveReg vcpuPtr .vcpuRegCNTVOFF
      vcpuSaveReg vcpuPtr .vcpuRegCNTKCTL_EL1
  | none => return ()
  -- with or without VCPU, turn off the timer and return to user-mode timer config
  doMachineOp (writeVCPUHardwareReg .vcpuRegCNTV_CTL 0)
  doMachineOp checkExportArchTimer

end

/-- l4v: VCPUAcc_A.AARCH64_A.irq_vppi_event_index. -/
def irqVppiEventIndex (irq : Irq) : Option VPPIEventIRQ :=
  if irq = irqVTimerEvent then some .vppiEventIRQ_VTimer else none

section
variable {Z : Type} [StateExt Z]

/-- l4v: VCPUAcc_A.AARCH64_A.restore_virt_timer. -/
def restoreVirtTimer (vcpuPtr : ObjRef) : SMonad Z Unit := do
  vcpuRestoreReg vcpuPtr .vcpuRegCNTV_CVAL
  vcpuRestoreReg vcpuPtr .vcpuRegCNTKCTL_EL1
  vcpuRestoreReg vcpuPtr .vcpuRegCNTVOFF
  let vcpu ← getVcpu vcpuPtr
  let masked ← pure (vcpu.vcpuVppiMasked (the (irqVppiEventIndex irqVTimerEvent)))
  -- irqVTimerEvent is not known to be IRQReserved here: check it is active
  let safeToUnmask ← isIrqActive irqVTimerEvent
  NonDet.when (safeToUnmask = true) (doMachineOp (maskInterrupt masked irqVTimerEvent))
  vcpuRestoreReg vcpuPtr .vcpuRegCNTV_CTL

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_disable: turn VCPU mode off on the hardware
level. -/
def vcpuDisable (vcpuPtrOpt : Option ObjRef) : SMonad Z Unit := do
  doMachineOp dsb
  match vcpuPtrOpt with
  | some vr => do
      let hcr ← doMachineOp getGicVcpuCtrlHcr
      vgicUpdate vr fun vgic => { vgic with vgicHcr := hcr }
      vcpuSaveReg vr .vcpuRegSCTLR
      vcpuSaveReg vr .vcpuRegCPACR -- since FPU enabled
      vcpuSaveReg vr .vcpuRegTCR
  | none => return ()
  doMachineOp do
    setGicVcpuCtrlHcr 0 -- turn VGIC off
    dsb -- for GIC memory-mapped register
    setSCTLR sctlrDefault -- turn S1 MMU off
    writeTCR tcrEL1Native
    setHCR hcrNative
    isb
    -- allow FPU instructions in EL0 and EL1 for native threads
    enableFpuEL01
  disableVirtTimer vcpuPtrOpt
  doMachineOp (maskInterrupt true irqVTimerEvent)

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_enable: turn VCPU mode on, on the hardware
level. -/
def vcpuEnable (vr : ObjRef) : SMonad Z Unit := do
  vcpuRestoreReg vr .vcpuRegTCR
  vcpuRestoreReg vr .vcpuRegSCTLR
  let vcpu ← getVcpu vr
  doMachineOp do
    setHCR hcrVCPU
    isb
    setGicVcpuCtrlHcr vcpu.vcpuVgic.vgicHcr
  vcpuRestoreReg vr .vcpuRegCPACR -- FPU
  restoreVirtTimer vr

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_invalidate_active: prepare the current VCPU
for removal. -/
def vcpuInvalidateActive : SMonad Z Unit := do
  let curV ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
  match curV with
  | some (_, true) => vcpuDisable none
  | _ => return ()
  NonDet.modify fun s : State Z =>
    { s with archState := { s.archState with armCurrentVcpu := none } }

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_save: register and context save for VCPUs. -/
def vcpuSave (vb : Option (ObjRef × Bool)) : SMonad Z Unit :=
  match vb with
  | some (vr, active) => do
      doMachineOp dsb
      NonDet.when (active = true) do
        vcpuSaveReg vr .vcpuRegSCTLR
        let hcr ← doMachineOp getGicVcpuCtrlHcr
        vgicUpdate vr fun vgic => { vgic with vgicHcr := hcr }
        disableVirtTimer (some vr)
      let vmcr ← doMachineOp getGicVcpuCtrlVmcr
      vgicUpdate vr fun vgic => { vgic with vgicVmcr := vmcr }
      let apr ← doMachineOp getGicVcpuCtrlApr
      vgicUpdate vr fun vgic => { vgic with vgicApr := apr }
      let numListRegs ← NonDet.gets fun s : State Z => s.archState.armGicvcpuNumlistregs
      let gicIndices ← pure (List.range numListRegs)
      let _ ← NonDet.mapM (fun vreg => do
          let val ← doMachineOp (getGicVcpuCtrlLr (BitVec.ofNat 64 vreg))
          vgicUpdateLr vr vreg val)
        gicIndices
      -- armvVCPUSave
      NonDet.when (active = true) do
        vcpuSaveReg vr .vcpuRegCPACR
        vcpuSaveReg vr .vcpuRegTCR
      vcpuSaveRegRange vr vcpuRegSaveRangeStart vcpuRegSaveRangeEnd
  | _ => NonDet.fail

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_restore: register and context restore for
VCPUs. -/
def vcpuRestore (vr : ObjRef) : SMonad Z Unit := do
  doMachineOp (setGicVcpuCtrlHcr 0) -- turn off VGIC
  doMachineOp isb
  let vcpu ← getVcpu vr -- restore GIC VCPU control state
  let vgic ← pure vcpu.vcpuVgic
  let numListRegs ← NonDet.gets fun s : State Z => s.archState.armGicvcpuNumlistregs
  let gicIndices ← pure (List.range numListRegs)
  doMachineOp do
    setGicVcpuCtrlVmcr vgic.vgicVmcr
    setGicVcpuCtrlApr vgic.vgicApr
    let _ ← NonDet.mapM (fun p => setGicVcpuCtrlLr (BitVec.ofNat 64 p.1) p.2)
      (gicIndices.map fun i => (i, vgic.vgicLr i))
  -- restore banked VCPU registers except those covered by vcpu_enable
  vcpuRestoreRegRange vr vcpuRegSaveRangeStart vcpuRegSaveRangeEnd
  vcpuEnable vr

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_switch: make a new VCPU the active one; with
`none`, mark the current VCPU inactive and disable VCPU mode, keeping its state
cached. -/
def vcpuSwitch (v : Option ObjRef) : SMonad Z Unit :=
  match v with
  | none => do
      let curV ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
      match curV with
      | none => return () -- both null, current cannot be active
      | some (vr, active) => do -- switch to thread without vcpu
          NonDet.when (active = true) do -- save state if not saved already
            vcpuDisable (some vr)
            NonDet.modify fun s : State Z =>
              { s with archState := { s.archState with armCurrentVcpu := some (vr, false) } }
          return ()
  | some new => do
      let curV ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
      match curV with
      | none => do -- switch to the new vcpu with no current one
          vcpuRestore new
          NonDet.modify fun s : State Z =>
            { s with archState := { s.archState with armCurrentVcpu := some (new, true) } }
      | some (vr, active) => -- switch from an existing vcpu
          if vr ≠ new then do -- different vcpu
            vcpuSave curV
            vcpuRestore new
            NonDet.modify fun s : State Z =>
              { s with archState := { s.archState with armCurrentVcpu := some (new, true) } }
          else -- same vcpu
            NonDet.when (¬active = true) do
              doMachineOp isb
              vcpuEnable new
              NonDet.modify fun s : State Z =>
                { s with archState := { s.archState with armCurrentVcpu := some (new, true) } }

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_flush: save and invalidate the current VCPU,
if any. -/
def vcpuFlush : SMonad Z Unit := do
  let curV ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
  NonDet.when (curV ≠ none) do
    vcpuSave curV
    vcpuInvalidateActive

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_flush_if_current: flush the given TCB's VCPU
if it is the current VCPU. -/
def vcpuFlushIfCurrent (t : ObjRef) : SMonad Z Unit := do
  let curVcpu ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
  let vcpu ← archThreadGet ArchTcb.tcbVcpu t
  NonDet.when (vcpu = curVcpu.map Prod.fst) vcpuFlush

/-- l4v: VCPUAcc_A.AARCH64_A.arch_prepare_set_domain (here, not in ArchTcb_A,
as in l4v: a circular dependency otherwise). -/
def archPrepareSetDomain (t : ObjRef) (newDom : Domain) : SMonad Z Unit := do
  let curDomain ← NonDet.gets fun s : State Z => s.curDomain
  NonDet.when (curDomain ≠ newDom) do
    vcpuFlushIfCurrent t
    fpuRelease t

/-- l4v: VCPUAcc_A.AARCH64_A.dissociate_vcpu_tcb: remove the connection between
a TCB and a VCPU. -/
def dissociateVcpuTcb (vr t : ObjRef) : SMonad Z Unit := do
  let tVcpu ← archThreadGet ArchTcb.tcbVcpu t
  let v ← getVcpu vr
  NonDet.assert (tVcpu = some vr ∧ v.vcpuTcb = some t) -- make sure they were associated
  let curV ← NonDet.gets fun s : State Z => s.archState.armCurrentVcpu
  NonDet.when (∃ a, curV = some (vr, a)) vcpuInvalidateActive
  archThreadSet (fun x => { x with tcbVcpu := none }) t
  setVcpu vr { v with vcpuTcb := none }
  asUser t do
    let sr ← getRegister .spsrEl1
    setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr)

/-- l4v: VCPUAcc_A.AARCH64_A.associate_vcpu_tcb: associate a TCB and a VCPU,
removing any existing associations. -/
def associateVcpuTcb (vcpuPtr t : ObjRef) : SMonad Z Unit := do
  let tVcpu ← archThreadGet ArchTcb.tcbVcpu t
  match tVcpu with
  | some p => dissociateVcpuTcb p t
  | _ => return ()
  let v ← getVcpu vcpuPtr
  match v.vcpuTcb with
  | some p => dissociateVcpuTcb vcpuPtr p
  | _ => return ()
  archThreadSet (fun x => { x with tcbVcpu := some vcpuPtr }) t
  setVcpu vcpuPtr { v with vcpuTcb := some t }
  let ct ← NonDet.gets fun s : State Z => s.curThread
  NonDet.when (t = ct) (vcpuSwitch (some vcpuPtr))

/-- l4v: VCPUAcc_A.AARCH64_A.vcpu_finalise: prepare a VCPU for removal. -/
def vcpuFinalise (vr : ObjRef) : SMonad Z Unit := do
  let v ← getVcpu vr
  match v.vcpuTcb with
  | some t => dissociateVcpuTcb vr t
  | none => return ()

end

end

end Fl4SpecA64

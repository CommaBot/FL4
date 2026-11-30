/-
The arguments of the kernel object invocations (MCS, AArch64).

Ports, in theory order:
- `spec/abstract/AARCH64/ArchInvocation_A`;
- `spec/abstract/Invocations_A`.

The Invocations_A part is a near-copy of the x86 port's
`Fl4Spec/Invocations.lean` (generic; Fl4SpecA64/PORTING.md). The
ArchInvocation_A part is written from AARCH64/ArchInvocation_A.

The datatypes hold caps, which have no decidable equality (rights are
sets), so they derive only `Inhabited`. Record-style selectors that l4v
declares on one constructor are `undefined` on the others, as Isabelle's.
-/
import Fl4SpecA64.Structures

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

/-! ## ArchInvocation_A -/

/-- l4v: ArchInvocation_A.AARCH64_A.vspace_invocation. -/
inductive VSpaceInvocation where
  | vspaceNothing
  | vspaceFlush (vsFlushType : FlushType) (vsFlushStart vsFlushEnd : VSpaceRef)
      (vsFlushPstart : Paddr) (vsFlushSpace : ObjRef) (vsFlushAsid : Asid)
deriving DecidableEq, Repr, Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.page_table_invocation. -/
inductive PageTableInvocation where
  | pageTableMap (ptInvCap : ArchCap) (ptInvCslot : CslotPtr) (ptMapPte : PTE)
      (ptMapSlot : ObjRef) (ptMapLevel : VmLevel)
  | pageTableUnmap (ptInvCap : ArchCap) (ptInvCslot : CslotPtr)
deriving Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.pt_inv_cap (selector of two constructors). -/
def PageTableInvocation.ptInvCap : PageTableInvocation → ArchCap
  | .pageTableMap c _ _ _ _ => c
  | .pageTableUnmap c _ => c
/-- l4v: ArchInvocation_A.AARCH64_A.pt_inv_cslot (selector of two constructors). -/
def PageTableInvocation.ptInvCslot : PageTableInvocation → CslotPtr
  | .pageTableMap _ s _ _ _ => s
  | .pageTableUnmap _ s => s

/-- l4v: ArchInvocation_A.AARCH64_A.asid_control_invocation. -/
inductive AsidControlInvocation where
  | makePool (frame : ObjRef) (slot parent : CslotPtr) (base : Asid)
deriving DecidableEq, Repr, Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.asid_pool_invocation. -/
inductive AsidPoolInvocation where
  | assign (asid : Asid) (poolPtr : ObjRef) (ctSlot : CslotPtr)
deriving DecidableEq, Repr, Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.page_invocation. -/
inductive PageInvocation where
  | pageMap (pgInvCap : ArchCap) (pgInvCslot : CslotPtr) (pgInvEntries : PTE × ObjRef × VmLevel)
  | pageUnmap (pgInvCap : ArchCap) (pgInvCslot : CslotPtr)
  | pageGetAddr (pgGetPaddr : ObjRef)
  | pageFlush (pgFlushType : FlushType) (pgFlushStart pgFlushEnd : VSpaceRef)
      (pgFlushPStart : Paddr) (pgFlushSpace : ObjRef) (pgFlushAsid : Asid)
deriving Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.pg_inv_cap (selector of two constructors). -/
def PageInvocation.pgInvCap : PageInvocation → ArchCap
  | .pageMap c _ _ => c
  | .pageUnmap c _ => c
  | _ => undefined
/-- l4v: ArchInvocation_A.AARCH64_A.pg_inv_cslot (selector of two constructors). -/
def PageInvocation.pgInvCslot : PageInvocation → CslotPtr
  | .pageMap _ s _ => s
  | .pageUnmap _ s => s
  | _ => undefined
/-- l4v: ArchInvocation_A.AARCH64_A.pg_inv_entries (selector). -/
def PageInvocation.pgInvEntries : PageInvocation → PTE × ObjRef × VmLevel
  | .pageMap _ _ e => e
  | _ => undefined

/-- l4v: ArchInvocation_A.AARCH64_A.vcpu_invocation. -/
inductive VcpuInvocation where
  | vcpuSetTCB (vcpuInvVcpu vcpuInvTcb : ObjRef)
  | vcpuInjectIRQ (vcpuInvVcpu : ObjRef) (vcpuInvIdx : Nat) (vcpuInvIrq : Virq)
  | vcpuReadRegister (vcpuInvVcpu : ObjRef) (vcpuInvReg : VCPUReg)
  | vcpuWriteRegister (vcpuInvVcpu : ObjRef) (vcpuInvReg : VCPUReg) (vcpuInvVal : Word)
  | vcpuAckVPPI (vcpuInvVcpu : ObjRef) (vcpuInvEirq : VPPIEventIRQ)
deriving DecidableEq, Repr, Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.vcpu_inv_vcpu (selector of every constructor). -/
def VcpuInvocation.vcpuInvVcpu : VcpuInvocation → ObjRef
  | .vcpuSetTCB v _ => v
  | .vcpuInjectIRQ v _ _ => v
  | .vcpuReadRegister v _ => v
  | .vcpuWriteRegister v _ _ => v
  | .vcpuAckVPPI v _ => v

/-- l4v: ArchInvocation_A.AARCH64_A.sgi_signal_invocation. -/
inductive SgiSignalInvocation where
  | sgiSignalGenerate (sgiIrq : SgiIrq) (sgiTarget : SgiTarget)
deriving DecidableEq, Repr, Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.smc_invocation. -/
inductive SmcInvocation where
  | smcCall (smcArgs : EightTuple Word)
deriving DecidableEq, Repr, Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.arch_invocation. -/
inductive ArchInvocation where
  | invokeVSpace (i : VSpaceInvocation)
  | invokePageTable (i : PageTableInvocation)
  | invokePage (i : PageInvocation)
  | invokeASIDControl (i : AsidControlInvocation)
  | invokeASIDPool (i : AsidPoolInvocation)
  | invokeVCPU (i : VcpuInvocation)
  | invokeSGISignal (i : SgiSignalInvocation)
  | invokeSMCCall (i : SmcInvocation)
deriving Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.arch_copy_register_sets. -/
inductive ArchCopyRegisterSets where
  | armNoExtraRegisters
deriving DecidableEq, Repr, Inhabited

/-- l4v: ArchInvocation_A.AARCH64_A.ArchDefaultExtraRegisters. -/
def ArchDefaultExtraRegisters : ArchCopyRegisterSets := .armNoExtraRegisters

/-- l4v: ArchInvocation_A.AARCH64_A.arch_irq_control_invocation. -/
inductive ArchIrqControlInvocation where
  | armIRQControlInvocation (irq : Irq) (dest src : CslotPtr) (trigger : Bool)
  | issueSGISignal (issueSgiIrq : SgiIrq) (issueSgiTarget : SgiTarget)
      (issueControlSlot issueSgiSlot : CslotPtr)
deriving DecidableEq, Repr, Inhabited

/-! ## Invocations_A -/

/-- l4v: Invocations_A.cnode_invocation. -/
inductive CnodeInvocation where
  | insertCall (cap : Cap) (src dest : CslotPtr)
  | moveCall (cap : Cap) (src dest : CslotPtr)
  | revokeCall (slot : CslotPtr)
  | deleteCall (slot : CslotPtr)
  | rotateCall (cap1 cap2 : Cap) (slot1 slot2 slot3 : CslotPtr)
  | cancelBadgedSendsCall (cap : Cap)
deriving Inhabited

/-- l4v: Invocations_A.untyped_invocation. -/
inductive UntypedInvocation where
  | retype (srcSlot : CslotPtr) (reset : Bool) (base retypeBase : ObjRef) (newType : ApiObjectType)
      (objSz : Nat) (slots : List CslotPtr) (isDevice : Bool)
deriving DecidableEq, Repr, Inhabited

/-- l4v: Invocations_A.tcb_invocation. -/
inductive TcbInvocation where
  | writeRegisters (dest : Word) (resume : Bool) (values : List Word) (arch : ArchCopyRegisterSets)
  | readRegisters (src : Word) (suspend : Bool) (n : Word) (arch : ArchCopyRegisterSets)
  | copyRegisters (dest src : Word) (suspendSource resumeTarget transferFrame transferInteger : Bool)
      (arch : ArchCopyRegisterSets)
  | threadControlCaps (tcTarget : Word) (tcSlot : CslotPtr)
      (tcNewFaultHandler : Option (Cap × CslotPtr))
      (tcNewTimeoutHandler : Option (Cap × CslotPtr))
      (tcNewCroot : Option (Cap × CslotPtr))
      (tcNewVroot : Option (Cap × CslotPtr))
      (tcNewBuffer : Option (VSpaceRef × Option (Cap × CslotPtr)))
  | threadControlSched (tcTarget : Word) (tcSlot : CslotPtr)
      (tcNewFaultHandler : Option (Cap × CslotPtr))
      (tcNewMcpriority : Option (Word8 × ObjRef))
      (tcNewPriority : Option (Word8 × ObjRef))
      (tcNewSc : Option (Option ObjRef))
  | suspend (t : ObjRef)
  | resume (t : ObjRef)
  | notificationControl (t : ObjRef) (ntfn : Option ObjRef)
  | setTLSBase (t : ObjRef) (base : Word)
  | setFlags (t : ObjRef) (clear set : TcbFlags)
deriving Inhabited

/-- l4v: Invocations_A.tc_target (selector of two constructors). -/
def TcbInvocation.tcTarget : TcbInvocation → Word
  | .threadControlCaps t _ _ _ _ _ _ => t
  | .threadControlSched t _ _ _ _ _ => t
  | _ => undefined
/-- l4v: Invocations_A.tc_slot (selector of two constructors). -/
def TcbInvocation.tcSlot : TcbInvocation → CslotPtr
  | .threadControlCaps _ s _ _ _ _ _ => s
  | .threadControlSched _ s _ _ _ _ => s
  | _ => undefined
/-- l4v: Invocations_A.tc_new_fault_handler (selector of two constructors). -/
def TcbInvocation.tcNewFaultHandler : TcbInvocation → Option (Cap × CslotPtr)
  | .threadControlCaps _ _ f _ _ _ _ => f
  | .threadControlSched _ _ f _ _ _ => f
  | _ => undefined
/-- l4v: Invocations_A.tc_new_timeout_handler (selector). -/
def TcbInvocation.tcNewTimeoutHandler : TcbInvocation → Option (Cap × CslotPtr)
  | .threadControlCaps _ _ _ t _ _ _ => t
  | _ => undefined
/-- l4v: Invocations_A.tc_new_croot (selector). -/
def TcbInvocation.tcNewCroot : TcbInvocation → Option (Cap × CslotPtr)
  | .threadControlCaps _ _ _ _ c _ _ => c
  | _ => undefined
/-- l4v: Invocations_A.tc_new_vroot (selector). -/
def TcbInvocation.tcNewVroot : TcbInvocation → Option (Cap × CslotPtr)
  | .threadControlCaps _ _ _ _ _ v _ => v
  | _ => undefined
/-- l4v: Invocations_A.tc_new_buffer (selector). -/
def TcbInvocation.tcNewBuffer : TcbInvocation → Option (VSpaceRef × Option (Cap × CslotPtr))
  | .threadControlCaps _ _ _ _ _ _ b => b
  | _ => undefined
/-- l4v: Invocations_A.tc_new_mcpriority (selector). -/
def TcbInvocation.tcNewMcpriority : TcbInvocation → Option (Word8 × ObjRef)
  | .threadControlSched _ _ _ m _ _ => m
  | _ => undefined
/-- l4v: Invocations_A.tc_new_priority (selector). -/
def TcbInvocation.tcNewPriority : TcbInvocation → Option (Word8 × ObjRef)
  | .threadControlSched _ _ _ _ p _ => p
  | _ => undefined
/-- l4v: Invocations_A.tc_new_sc (selector). -/
def TcbInvocation.tcNewSc : TcbInvocation → Option (Option ObjRef)
  | .threadControlSched _ _ _ _ _ sc => sc
  | _ => undefined

/-- l4v: Invocations_A.sched_context_invocation. -/
inductive SchedContextInvocation where
  | invokeSchedContextConsumed (scPtr : ObjRef)
  | invokeSchedContextBind (scPtr : ObjRef) (cap : Cap)
  | invokeSchedContextUnbindObject (scPtr : ObjRef) (cap : Cap)
  | invokeSchedContextUnbind (scPtr : ObjRef)
  | invokeSchedContextYieldTo (scPtr : ObjRef)
deriving Inhabited

/-- l4v: Invocations_A.sched_control_invocation. -/
inductive SchedControlInvocation where
  | invokeSchedControlConfigureFlags (scPtr : ObjRef) (budget period : Ticks) (refills : Nat)
      (badge : Badge) (flags : Data)
deriving DecidableEq, Repr, Inhabited

/-- l4v: Invocations_A.irq_control_invocation. -/
inductive IrqControlInvocation where
  | irqControl (irq : Irq) (handlerSlot controlSlot : CslotPtr)
  | archIRQControl (i : ArchIrqControlInvocation)
deriving DecidableEq, Repr, Inhabited

/-- l4v: Invocations_A.irq_handler_invocation. -/
inductive IrqHandlerInvocation where
  | aCKIrq (irq : Irq)
  | setIRQHandler (irq : Irq) (cap : Cap) (slot : CslotPtr)
  | clearIRQHandler (irq : Irq)
deriving Inhabited

/-- l4v: Invocations_A.domain_invocation. -/
inductive DomainInvocation where
  | invokeDomainSet (domThread : ObjRef) (domDomain : Domain)
  | invokeDomainScheduleSetStart (domIndex : Nat)
  | invokeDomainScheduleConfigure (domIndex : Nat) (domDomain : Domain)
      (domDuration : DomainDuration)
deriving DecidableEq, Repr, Inhabited

/-- l4v: Invocations_A.dom_thread (selector). -/
def DomainInvocation.domThread : DomainInvocation → ObjRef
  | .invokeDomainSet t _ => t
  | _ => undefined
/-- l4v: Invocations_A.dom_domain (selector of two constructors). -/
def DomainInvocation.domDomain : DomainInvocation → Domain
  | .invokeDomainSet _ d => d
  | .invokeDomainScheduleConfigure _ d _ => d
  | _ => undefined
/-- l4v: Invocations_A.dom_index (selector of two constructors). -/
def DomainInvocation.domIndex : DomainInvocation → Nat
  | .invokeDomainScheduleSetStart i => i
  | .invokeDomainScheduleConfigure i _ _ => i
  | _ => undefined
/-- l4v: Invocations_A.dom_duration (selector). -/
def DomainInvocation.domDuration : DomainInvocation → DomainDuration
  | .invokeDomainScheduleConfigure _ _ d => d
  | _ => undefined

/-- l4v: Invocations_A.invocation. -/
inductive Invocation where
  | invokeUntyped (i : UntypedInvocation)
  | invokeEndpoint (ep : ObjRef) (badge : Word) (canGrant canGrantReply : Bool)
  | invokeNotification (ntfn : ObjRef) (badge : Word)
  | invokeReply (reply : ObjRef) (canGrant : Bool)
  | invokeTCB (i : TcbInvocation)
  | invokeDomain (i : DomainInvocation)
  | invokeSchedContext (i : SchedContextInvocation)
  | invokeSchedControl (i : SchedControlInvocation)
  | invokeCNode (i : CnodeInvocation)
  | invokeIRQControl (i : IrqControlInvocation)
  | invokeIRQHandler (i : IrqHandlerInvocation)
  | invokeArchObject (i : ArchInvocation)
deriving Inhabited

end

end Fl4SpecA64

import L4vRefX64.Rel.Embed
import L4vRefX64.Spec.Invocations_A
import L4vRefX64.Spec.InvocationLabels_A

namespace L4vRefX64.Rel

open L4vRefX64.Prim L4vRefX64.Spec
open Fl4Spec

noncomputable section

def embArchInvocationLabel : ArchInvocationLabels_H.arch_invocation_label → ArchInvocationLabel
  | .X64PDPTMap => .x64PDPTMap
  | .X64PDPTUnmap => .x64PDPTUnmap
  | .X64PageDirectoryMap => .x64PageDirectoryMap
  | .X64PageDirectoryUnmap => .x64PageDirectoryUnmap
  | .X64PageTableMap => .x64PageTableMap
  | .X64PageTableUnmap => .x64PageTableUnmap
  | .X64PageMap => .x64PageMap
  | .X64PageUnmap => .x64PageUnmap
  | .X64PageGetAddress => .x64PageGetAddress
  | .X64ASIDControlMakePool => .x64ASIDControlMakePool
  | .X64ASIDPoolAssign => .x64ASIDPoolAssign
  | .X64IOPortControlIssue => .x64IOPortControlIssue
  | .X64IOPortIn8 => .x64IOPortIn8
  | .X64IOPortIn16 => .x64IOPortIn16
  | .X64IOPortIn32 => .x64IOPortIn32
  | .X64IOPortOut8 => .x64IOPortOut8
  | .X64IOPortOut16 => .x64IOPortOut16
  | .X64IOPortOut32 => .x64IOPortOut32
  | .X64IRQIssueIRQHandlerIOAPIC => .x64IRQIssueIRQHandlerIOAPIC
  | .X64IRQIssueIRQHandlerMSI => .x64IRQIssueIRQHandlerMSI

def unembArchInvocationLabel : ArchInvocationLabel → ArchInvocationLabels_H.arch_invocation_label
  | .x64PDPTMap => .X64PDPTMap
  | .x64PDPTUnmap => .X64PDPTUnmap
  | .x64PageDirectoryMap => .X64PageDirectoryMap
  | .x64PageDirectoryUnmap => .X64PageDirectoryUnmap
  | .x64PageTableMap => .X64PageTableMap
  | .x64PageTableUnmap => .X64PageTableUnmap
  | .x64PageMap => .X64PageMap
  | .x64PageUnmap => .X64PageUnmap
  | .x64PageGetAddress => .X64PageGetAddress
  | .x64ASIDControlMakePool => .X64ASIDControlMakePool
  | .x64ASIDPoolAssign => .X64ASIDPoolAssign
  | .x64IOPortControlIssue => .X64IOPortControlIssue
  | .x64IOPortIn8 => .X64IOPortIn8
  | .x64IOPortIn16 => .X64IOPortIn16
  | .x64IOPortIn32 => .X64IOPortIn32
  | .x64IOPortOut8 => .X64IOPortOut8
  | .x64IOPortOut16 => .X64IOPortOut16
  | .x64IOPortOut32 => .X64IOPortOut32
  | .x64IRQIssueIRQHandlerIOAPIC => .X64IRQIssueIRQHandlerIOAPIC
  | .x64IRQIssueIRQHandlerMSI => .X64IRQIssueIRQHandlerMSI

@[simp] theorem unembArchInvocationLabel_emb (label : ArchInvocationLabels_H.arch_invocation_label) :
    unembArchInvocationLabel (embArchInvocationLabel label) = label := by cases label <;> rfl

@[simp] theorem embArchInvocationLabel_unemb (label : ArchInvocationLabel) :
    embArchInvocationLabel (unembArchInvocationLabel label) = label := by cases label <;> rfl

def embGenInvocationLabels : InvocationLabels_H.gen_invocation_labels → GenInvocationLabels
  | .InvalidInvocation => .invalidInvocation
  | .UntypedRetype => .untypedRetype
  | .TCBReadRegisters => .tcbReadRegisters
  | .TCBWriteRegisters => .tcbWriteRegisters
  | .TCBCopyRegisters => .tcbCopyRegisters
  | .TCBConfigure => .tcbConfigure
  | .TCBSetPriority => .tcbSetPriority
  | .TCBSetMCPriority => .tcbSetMCPriority
  | .TCBSetSchedParams => .tcbSetSchedParams
  | .TCBSetTimeoutEndpoint => .tcbSetTimeoutEndpoint
  | .TCBSetIPCBuffer => .tcbSetIPCBuffer
  | .TCBSetSpace => .tcbSetSpace
  | .TCBSuspend => .tcbSuspend
  | .TCBResume => .tcbResume
  | .TCBBindNotification => .tcbBindNotification
  | .TCBUnbindNotification => .tcbUnbindNotification
  | .TCBSetTLSBase => .tcbSetTLSBase
  | .TCBSetFlags => .tcbSetFlags
  | .CNodeRevoke => .cnodeRevoke
  | .CNodeDelete => .cnodeDelete
  | .CNodeCancelBadgedSends => .cnodeCancelBadgedSends
  | .CNodeCopy => .cnodeCopy
  | .CNodeMint => .cnodeMint
  | .CNodeMove => .cnodeMove
  | .CNodeMutate => .cnodeMutate
  | .CNodeRotate => .cnodeRotate
  | .IRQIssueIRQHandler => .irqIssueIRQHandler
  | .IRQAckIRQ => .irqAckIRQ
  | .IRQSetIRQHandler => .irqSetIRQHandler
  | .IRQClearIRQHandler => .irqClearIRQHandler
  | .DomainSetSet => .domainSetSet
  | .DomainScheduleConfigure => .domainScheduleConfigure
  | .DomainScheduleSetStart => .domainScheduleSetStart
  | .SchedControlConfigureFlags => .schedControlConfigureFlags
  | .SchedContextBind => .schedContextBind
  | .SchedContextUnbind => .schedContextUnbind
  | .SchedContextUnbindObject => .schedContextUnbindObject
  | .SchedContextConsumed => .schedContextConsumed
  | .SchedContextYieldTo => .schedContextYieldTo

def unembGenInvocationLabels : GenInvocationLabels → InvocationLabels_H.gen_invocation_labels
  | .invalidInvocation => .InvalidInvocation
  | .untypedRetype => .UntypedRetype
  | .tcbReadRegisters => .TCBReadRegisters
  | .tcbWriteRegisters => .TCBWriteRegisters
  | .tcbCopyRegisters => .TCBCopyRegisters
  | .tcbConfigure => .TCBConfigure
  | .tcbSetPriority => .TCBSetPriority
  | .tcbSetMCPriority => .TCBSetMCPriority
  | .tcbSetSchedParams => .TCBSetSchedParams
  | .tcbSetTimeoutEndpoint => .TCBSetTimeoutEndpoint
  | .tcbSetIPCBuffer => .TCBSetIPCBuffer
  | .tcbSetSpace => .TCBSetSpace
  | .tcbSuspend => .TCBSuspend
  | .tcbResume => .TCBResume
  | .tcbBindNotification => .TCBBindNotification
  | .tcbUnbindNotification => .TCBUnbindNotification
  | .tcbSetTLSBase => .TCBSetTLSBase
  | .tcbSetFlags => .TCBSetFlags
  | .cnodeRevoke => .CNodeRevoke
  | .cnodeDelete => .CNodeDelete
  | .cnodeCancelBadgedSends => .CNodeCancelBadgedSends
  | .cnodeCopy => .CNodeCopy
  | .cnodeMint => .CNodeMint
  | .cnodeMove => .CNodeMove
  | .cnodeMutate => .CNodeMutate
  | .cnodeRotate => .CNodeRotate
  | .irqIssueIRQHandler => .IRQIssueIRQHandler
  | .irqAckIRQ => .IRQAckIRQ
  | .irqSetIRQHandler => .IRQSetIRQHandler
  | .irqClearIRQHandler => .IRQClearIRQHandler
  | .domainSetSet => .DomainSetSet
  | .domainScheduleConfigure => .DomainScheduleConfigure
  | .domainScheduleSetStart => .DomainScheduleSetStart
  | .schedControlConfigureFlags => .SchedControlConfigureFlags
  | .schedContextBind => .SchedContextBind
  | .schedContextUnbind => .SchedContextUnbind
  | .schedContextUnbindObject => .SchedContextUnbindObject
  | .schedContextConsumed => .SchedContextConsumed
  | .schedContextYieldTo => .SchedContextYieldTo

@[simp] theorem unembGenInvocationLabels_emb (label : InvocationLabels_H.gen_invocation_labels) :
    unembGenInvocationLabels (embGenInvocationLabels label) = label := by cases label <;> rfl

@[simp] theorem embGenInvocationLabels_unemb (label : GenInvocationLabels) :
    embGenInvocationLabels (unembGenInvocationLabels label) = label := by cases label <;> rfl


def embInvocationLabel : InvocationLabels_H.invocation_label → InvocationLabel
  | .GenInvocationLabel l => .genInvocationLabel (embGenInvocationLabels l)
  | .ArchInvocationLabel l => .archInvocationLabel (embArchInvocationLabel l)

def unembInvocationLabel : InvocationLabel → InvocationLabels_H.invocation_label
  | .genInvocationLabel l => .GenInvocationLabel (unembGenInvocationLabels l)
  | .archInvocationLabel l => .ArchInvocationLabel (unembArchInvocationLabel l)

@[simp] theorem unembInvocationLabel_emb (x) : unembInvocationLabel (embInvocationLabel x) = x := by cases x <;> simp [embInvocationLabel, unembInvocationLabel]
@[simp] theorem embInvocationLabel_unemb (x) : embInvocationLabel (unembInvocationLabel x) = x := by cases x <;> simp [embInvocationLabel, unembInvocationLabel]
theorem embInvocationLabel_injective : Function.Injective embInvocationLabel := Function.LeftInverse.injective unembInvocationLabel_emb
@[simp] theorem embInvocationLabel_eq_iff (a b) : embInvocationLabel a = embInvocationLabel b ↔ a = b := embInvocationLabel_injective.eq_iff


theorem invocationLabels_enum_eq :
    InvocationLabels_H.enum_invocation_label.map embInvocationLabel = InvocationLabel.enum := rfl

theorem genInvocationLabels_enum_eq :
    InvocationLabels_H.enum_gen_invocation_labels.map embGenInvocationLabels = GenInvocationLabels.enum := rfl

def embVMPageEntry : Arch_Structs_A.vm_page_entry → VMPageEntry
  | .VMPTE pte => .vmPTE (embPTE pte)
  | .VMPDE pde => .vmPDE (embPDE pde)
  | .VMPDPTE pdpte => .vmPDPTE (embPDPTE pdpte)

def embPdptInv : ArchInvocation_A.pdpt_invocation → PdptInvocation
  | .PDPTMap cap slot entry target root => .pdptMap (embCap cap) slot (embPML4E entry) target root
  | .PDPTUnmap cap slot => .pdptUnmap (embCap cap) slot

def embPageDirectoryInv : ArchInvocation_A.page_directory_invocation → PageDirectoryInvocation
  | .PageDirectoryMap cap slot entry target root =>
      .pageDirectoryMap (embCap cap) slot (embPDPTE entry) target root
  | .PageDirectoryUnmap cap slot => .pageDirectoryUnmap (embCap cap) slot

def embPageTableInv : ArchInvocation_A.page_table_invocation → PageTableInvocation
  | .PageTableMap cap slot entry target root => .pageTableMap (embCap cap) slot (embPDE entry) target root
  | .PageTableUnmap cap slot => .pageTableUnmap (embCap cap) slot

def embAsidControlInv : ArchInvocation_A.asid_control_invocation → AsidControlInvocation
  | .MakePool frame slot parent base => .makePool frame slot parent base

def embAsidPoolInv : ArchInvocation_A.asid_pool_invocation → AsidPoolInvocation
  | .Assign asid pool slot => .assign asid pool slot

def embPageInv : ArchInvocation_A.page_invocation → PageInvocation
  | .PageMap cap slot (entry, target) root => .pageMap (embCap cap) slot (embVMPageEntry entry, target) root
  | .PageUnmap cap slot => .pageUnmap (embArchCap cap) slot
  | .PageGetAddr address => .pageGetAddr address

def embIoPortData : ArchInvocation_A.io_port_invocation_data → IoPortInvocationData
  | .IOPortIn8 => .ioPortIn8
  | .IOPortIn16 => .ioPortIn16
  | .IOPortIn32 => .ioPortIn32
  | .IOPortOut8 data => .ioPortOut8 data
  | .IOPortOut16 data => .ioPortOut16 data
  | .IOPortOut32 data => .ioPortOut32 data

def embIoPortInv : ArchInvocation_A.io_port_invocation → IoPortInvocation
  | .IOPortInvocation port data => .ioPortInvocation port (embIoPortData data)

def embIoPortControlInv : ArchInvocation_A.io_port_control_invocation → IoPortControlInvocation
  | .IOPortControlInvocation first last dest control => .ioPortControlInvocation first last dest control

def embArchInv : ArchInvocation_A.arch_invocation → ArchInvocation
  | .InvokePageTable inv => .invokePageTable (embPageTableInv inv)
  | .InvokePageDirectory inv => .invokePageDirectory (embPageDirectoryInv inv)
  | .InvokePDPT inv => .invokePDPT (embPdptInv inv)
  | .InvokePage inv => .invokePage (embPageInv inv)
  | .InvokeASIDControl inv => .invokeASIDControl (embAsidControlInv inv)
  | .InvokeASIDPool inv => .invokeASIDPool (embAsidPoolInv inv)
  | .InvokeIOPort inv => .invokeIOPort (embIoPortInv inv)
  | .InvokeIOPortControl inv => .invokeIOPortControl (embIoPortControlInv inv)

def embArchCopyRegSets : ArchInvocation_A.arch_copy_register_sets → ArchCopyRegisterSets
  | .X64NoExtraRegisters => .x64NoExtraRegisters

def embArchIrqControlInv : ArchInvocation_A.arch_irq_control_invocation → ArchIrqControlInvocation
  | .IssueIRQHandlerIOAPIC irq dest src ioapic pin level polarity vector =>
      .issueIRQHandlerIOAPIC irq dest src ioapic pin level polarity vector
  | .IssueIRQHandlerMSI irq dest src bus dev func handle =>
      .issueIRQHandlerMSI irq dest src bus dev func handle

def embApiObjectType : Structures_A.apiobject_type → ApiObjectType
  | .Untyped => .untyped
  | .TCBObject => .tcbObject
  | .EndpointObject => .endpointObject
  | .NotificationObject => .notificationObject
  | .CapTableObject => .capTableObject
  | .SchedContextObject => .schedContextObject
  | .ReplyObject => .replyObject
  | .ArchObject t => .archObject (embAObjectType t)

def embCnodeInv : Invocations_A.cnode_invocation → CnodeInvocation
  | .InsertCall c s d => .insertCall (embCap c) s d
  | .MoveCall c s d => .moveCall (embCap c) s d
  | .RevokeCall s => .revokeCall s
  | .DeleteCall s => .deleteCall s
  | .RotateCall c1 c2 s1 s2 s3 => .rotateCall (embCap c1) (embCap c2) s1 s2 s3
  | .CancelBadgedSendsCall c => .cancelBadgedSendsCall (embCap c)

def embUntypedInv : Invocations_A.untyped_invocation → UntypedInvocation
  | .Retype sl r b rb nt sz sls d => .retype sl r b rb (embApiObjectType nt) sz sls d

def embTcbInv : Invocations_A.tcb_invocation → TcbInvocation
  | .WriteRegisters d r vs a => .writeRegisters d r vs (embArchCopyRegSets a)
  | .ReadRegisters s susp n a => .readRegisters s susp n (embArchCopyRegSets a)
  | .CopyRegisters d s ss rt tf ti a => .copyRegisters d s ss rt tf ti (embArchCopyRegSets a)
  | .ThreadControlCaps t sl fh th cr vr buf =>
      .threadControlCaps t sl
        (fh.map fun (c, p) => (embCap c, p))
        (th.map fun (c, p) => (embCap c, p))
        (cr.map fun (c, p) => (embCap c, p))
        (vr.map fun (c, p) => (embCap c, p))
        (buf.map fun (v, o) => (v, o.map fun (c, p) => (embCap c, p)))
  | .ThreadControlSched t sl fh mcp prio sc =>
      .threadControlSched t sl
        (fh.map fun (c, p) => (embCap c, p))
        mcp prio sc
  | .Suspend t => .suspend t
  | .Resume t => .resume t
  | .NotificationControl t n => .notificationControl t n
  | .SetTLSBase t b => .setTLSBase t b
  | .SetFlags t cl st => .setFlags t (embTcbFlags cl) (embTcbFlags st)

def embSchedContextInv : Invocations_A.sched_context_invocation → SchedContextInvocation
  | .InvokeSchedContextConsumed p => .invokeSchedContextConsumed p
  | .InvokeSchedContextBind p c => .invokeSchedContextBind p (embCap c)
  | .InvokeSchedContextUnbindObject p c => .invokeSchedContextUnbindObject p (embCap c)
  | .InvokeSchedContextUnbind p => .invokeSchedContextUnbind p
  | .InvokeSchedContextYieldTo p => .invokeSchedContextYieldTo p

def embSchedControlInv : Invocations_A.sched_control_invocation → SchedControlInvocation
  | .InvokeSchedControlConfigureFlags p b per ref bg fl =>
      .invokeSchedControlConfigureFlags p b per ref bg fl

def embIrqControlInv : Invocations_A.irq_control_invocation → IrqControlInvocation
  | .IRQControl i h c => .irqControl (embIrq i) h c
  | .ArchIRQControl a => .archIRQControl (embArchIrqControlInv a)

def embIrqHandlerInv : Invocations_A.irq_handler_invocation → IrqHandlerInvocation
  | .ACKIrq i => .aCKIrq (embIrq i)
  | .SetIRQHandler i c s => .setIRQHandler (embIrq i) (embCap c) s
  | .ClearIRQHandler i => .clearIRQHandler (embIrq i)

def embDomainInv : Invocations_A.domain_invocation → DomainInvocation
  | .InvokeDomainSet t d => .invokeDomainSet t d
  | .InvokeDomainScheduleSetStart i => .invokeDomainScheduleSetStart i
  | .InvokeDomainScheduleConfigure i d dur => .invokeDomainScheduleConfigure i d dur

def embInvocation : Invocations_A.invocation → Invocation
  | .InvokeUntyped i => .invokeUntyped (embUntypedInv i)
  | .InvokeEndpoint ep b cg cgr => .invokeEndpoint ep b cg cgr
  | .InvokeNotification n b => .invokeNotification n b
  | .InvokeReply r cg => .invokeReply r cg
  | .InvokeTCB i => .invokeTCB (embTcbInv i)
  | .InvokeDomain i => .invokeDomain (embDomainInv i)
  | .InvokeSchedContext i => .invokeSchedContext (embSchedContextInv i)
  | .InvokeSchedControl i => .invokeSchedControl (embSchedControlInv i)
  | .InvokeCNode i => .invokeCNode (embCnodeInv i)
  | .InvokeIRQControl i => .invokeIRQControl (embIrqControlInv i)
  | .InvokeIRQHandler i => .invokeIRQHandler (embIrqHandlerInv i)
  | .InvokeArchObject i => .invokeArchObject (embArchInv i)

end
end L4vRefX64.Rel

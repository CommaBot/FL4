/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **the AArch64
invocation dispatcher**, the counterpart of the x86 port's
`Fl4Spec/Ext/Invocation`.

`fl4DecodeInvocation` and `fl4PerformInvocation` are l4v's
`decode_invocation` (Decode_A) and `perform_invocation` (Syscall_A) with
these substitutions:

0. the message label is read in FL4's numbering (`Ext/Label`,
   `fl4LabelOf`); l4v's decoders are given l4v's number of an l4v label
   (`specLabelWord`, 0 for an FL4-only one);
1. untyped caps: FL4's 4 KiB TCBs (`Ext/TcbSize`,
   `decodeUntypedInvocationWith fl4ObjBitsApi fl4DataToObjType`,
   `invokeUntypedWith fl4ObjBitsApi`). `UntypedRetypeShared` decodes as FL4's AArch64 kernel
   answers it (`IllegalOperation`, no shared frames on AArch64); without virtualization a retype into `ArmVcpu` or
   `ArmStage2VSpace` is `InvalidArgument 0` (`fl4DecodeUntypedInvocationVirt`, `Ext/UntypedVirt`);
2. the IRQControl cap: `decodeFl4IrqControl` / `invokeFl4IrqControl`
   (`Ext/IrqControl`: FL4's checks, `GetTriggerCore`, `GetMSI`);
3. thread caps: FL4's `TCBSetFlags`, `TCBReadFPU`, `TCBWriteFPU`,
   `TCBSetTimer` and `TCBSetPACKeys` (`Ext/Tcb`); every other label is l4v's
   `decode_tcb_invocation`;
4. frame caps: `ARMPageDeriveSubframe` and `ARMPageTestAndClearAccessed`
   (`Ext/VSpace`); (P3 S3 gen 33) the cache-maintenance labels of VSpace root
   caps and of frames in l4v's tables are FL4's EL1 decoders
   `decodeFl4VsInvFlush` / `decodeFl4FrInvFlush` (`Ext/VSpace` item 3, l4v's
   invocations); every other arch label is l4v's `arch_decode_invocation`.

`fl4HandleInvocation` is l4v's `handle_invocation` (Syscall_A) with this
dispatcher. FL4's run never replies in `handle_invocation`'s tail: it
leaves its caller in `TS_RUNNING_VM`, or `Running` after its own reply.

5. FL4's AArch64 objects (generation 4; `Ext/ArchTypes`, the in-port `ext`
   hook): Stage-2 VSpace caps (the VSpace cache invocations, `Ext/Stage2`)
   and `ArmHighVSpace` caps (no invocations); (generation 6) frame caps
   mapped in a Stage-2 VSpace (`stage2FrameCap`, FL4's `is_ept`): `ARMPageMap`
   only into a Stage-2 VSpace (`InvalidCapability 1` otherwise), `ARMPageUnmap`,
   the cache labels and `ARMPageTestAndClearAccessed` (`IllegalOperation`)
   as `Ext/Stage2`, every other label l4v's on the frame's plain view; `ARMPageMap` /
   `ARMPageTableMap` with a Stage-2 VSpace or `ArmHighVSpace` cap, and
   `ARMPageUnmap` / `ARMPageTableUnmap` of a frame / table mapped in one
   (`Ext/Stage2`, `Ext/ArmHighVSpace`); `ARMASIDPoolAssign` of either
   (`decodeExtAsidPoolAssign`); untyped retypes to FL4's types 13 and 14
   (`fl4DataToObjType`, `Ext/TcbSize`) with FL4's `vcpu::init` on new VCPUs
   (`fl4InvokeUntypedA64`, `Ext/Finalise`);
6. VCPU caps: `ARMVCPUReadState`, `ARMVCPUWriteState`, `ARMVCPURun`
   (`Ext/ARMVCPURun`; the decode is told whether the invocation is a call),
   and l4v's `ARMVCPUSetTCB` with FL4's run handling first
   (`fl4VcpuSetTcbPre`); `ARMVCPUReadReg`, `WriteReg`, `InjectIRQ` and
   `AckVPPI` are FL4's decoders (`decodeFl4VcpuReadReg`, ...: FL4's 64
   registers and FL4's checks, generation 5), not l4v's;
7. thread caps: `TCBSetHighVSpace` (`Ext/ArmHighVSpace`); l4v's TCB
   invocations perform as `fl4InvokeTcb` and CNode invocations as
   `fl4InvokeCnode` (`Ext/Finalise`: deletion with FL4's finalisation,
   suspension with the end of a run).

The ported modules are not changed.
-/
import Fl4SpecA64.Syscall
import Fl4SpecA64.Ext.Label
import Fl4SpecA64.Ext.TcbSize
import Fl4SpecA64.Ext.UntypedVirt
import Fl4SpecA64.Ext.IrqControl
import Fl4SpecA64.Ext.IrqSignal
import Fl4SpecA64.Ext.VSpace
import Fl4SpecA64.Ext.Tcb
import Fl4SpecA64.Ext.ArmHighVSpace
import Fl4SpecA64.Ext.SchedBudget
import Fl4SpecA64.Ext.Reply

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-- FL4's arch invocations on AArch64: l4v's, the l4h frame ones, those on
FL4's roots and FL4's VCPU ones. -/
inductive Fl4ArchInvocation where
  | spec (i : ArchInvocation)
  | deriveSubframe (i : Fl4SubframeInvocation)
  | testAndClearAccessed (frame : ObjRef)
  | extVSpace (i : ExtVSpaceInvocation)
  | vcpu (i : Fl4VcpuInvocation)
deriving Inhabited

/-- l4v's `invocation` (Invocations_A) with FL4's IRQControl, TCB and arch
invocations. -/
inductive Fl4Invocation where
  | invokeUntyped (i : UntypedInvocation)
  | invokeEndpoint (ep : ObjRef) (badge : Word) (canGrant canGrantReply : Bool)
  | invokeNotification (ntfn : ObjRef) (badge : Word)
  | invokeReply (reply : ObjRef) (canGrant : Bool)
  | invokeTCB (i : TcbInvocation)
  | invokeFl4TCB (i : Fl4TcbInvocation)
  | invokeSetHighVSpace (i : SetHighVSpaceInvocation)
  | invokeDomain (i : DomainInvocation)
  | invokeSchedContext (i : SchedContextInvocation)
  | invokeSchedControl (i : SchedControlInvocation)
  | invokeCNode (i : CnodeInvocation)
  | invokeIRQControl (i : Fl4IrqControlInvocation)
  | invokeIRQHandler (i : IrqHandlerInvocation)
  | invokeArchObject (i : Fl4ArchInvocation)
deriving Inhabited

section
variable {Z : Type} [StateExt Z]

/-- An l4v arch label. -/
abbrev archL (l : ArchInvocationLabel) : Fl4Label := .spec (.archInvocationLabel l)

/-- l4v: ArchDecode_A.AARCH64_A.arch_decode_invocation, with FL4's labels,
the l4h frame invocations, FL4's roots and FL4's VCPU invocations (the
module docstring). -/
def fl4ArchDecodeInvocation (calling : Bool) (l : Fl4Label) (args : List Data) (xSlot : CapRef)
    (cte : CslotPtr) (cap : ArchCap) (extraCaps : List (Cap × CslotPtr)) :
    SEMonad Z Fl4ArchInvocation :=
  let spec : SEMonad Z Fl4ArchInvocation := NonDetE.liftME Fl4ArchInvocation.spec <|
    archDecodeInvocation (specLabelWord l) args xSlot cte cap extraCaps
  let ext := fun (m : SEMonad Z ExtVSpaceInvocation) => NonDetE.liftME Fl4ArchInvocation.extVSpace m
  match cap with
  | .ext (.stage2VSpaceCap _ _) => ext <| decodeS2Flush (specLabelWord l) args (.archObjectCap cap)
  | .ext (.highVSpaceCap _ _) => NonDetE.throwError .illegalOperation
  | .ext (.stage2FrameCap p R sz dev mapped) =>
    -- generation 6: a frame cap mapped in a Stage-2 VSpace (FL4 `decode_frame` with `is_ept`);
    -- the labels without an `is_ept` case are l4v's on the frame's plain view
    let fcap : ArchCap := .frameCap p R sz dev mapped
    if l = .ext .armPageDeriveSubframe then
      NonDetE.liftME Fl4ArchInvocation.deriveSubframe <| decodeDeriveSubframe args cte fcap extraCaps
    else if l = .ext .armPageTestAndClearAccessed then
      NonDetE.liftME Fl4ArchInvocation.testAndClearAccessed <| decodeExtTestAndClearAccessed cap
    else if isPageFlushLabel (invocationType (specLabelWord l)) then
      ext <| decodeExtPageFlush (specLabelWord l) args cap
    else if l = archL .armPageMap ∧ args.length > 2 ∧ extraCaps.length > 0 then
      let vcap := (the extraCaps[0]?).1
      match vcap with
      | .archObjectCap (.ext (.stage2VSpaceCap _ _)) =>
        ext <| decodeS2PageMap cte cap vcap (the args[0]?) (the args[1]?) (the args[2]?)
      | _ => NonDetE.throwError (.invalidCapability 1)
    else if l = archL .armPageUnmap then NonDetE.returnOk (.extVSpace (.pageUnmap .stage2 cap cte))
    else NonDetE.liftME Fl4ArchInvocation.spec <|
      archDecodeInvocation (specLabelWord l) args xSlot cte fcap extraCaps
  | .frameCap _ _ _ _ mapped =>
    if l = .ext .armPageDeriveSubframe then
      NonDetE.liftME Fl4ArchInvocation.deriveSubframe <| decodeDeriveSubframe args cte cap extraCaps
    else if l = .ext .armPageTestAndClearAccessed then do
      let k ← match mapped with
        | some (asid, _) => NonDetE.liftE <| extKindOfAsid asid
        | none => NonDetE.returnOk none
      match k with
      | some _ =>
        NonDetE.liftME Fl4ArchInvocation.testAndClearAccessed <| decodeExtTestAndClearAccessed cap
      | none =>
        NonDetE.liftME Fl4ArchInvocation.testAndClearAccessed <| decodeTestAndClearAccessed cap
    else if isPageFlushLabel (invocationType (specLabelWord l)) then do
      let k ← match mapped with
        | some (asid, _) => NonDetE.liftE <| extKindOfAsid asid
        | none => NonDetE.returnOk none
      match k with
      | some _ => ext <| decodeExtPageFlush (specLabelWord l) args cap
      | none =>
        -- P3 S3 gen 33: FL4's EL1 decoder (`Ext/VSpace` item 3), in place of l4v's EL2 `decode_fr_inv_flush`
        NonDetE.liftME Fl4ArchInvocation.spec <| decodeFl4FrInvFlush (specLabelWord l) args cte cap extraCaps
    else if l = archL .armPageMap ∧ args.length > 2 ∧ extraCaps.length > 0 then
      let vcap := (the extraCaps[0]?).1
      match vcap with
      | .archObjectCap (.ext (.stage2VSpaceCap _ _)) =>
        ext <| decodeS2PageMap cte cap vcap (the args[0]?) (the args[1]?) (the args[2]?)
      | .archObjectCap (.ext (.highVSpaceCap _ _)) =>
        ext <| decodeHighPageMap cte cap vcap (the args[0]?) (the args[1]?) (the args[2]?)
      | _ => spec
    else if l = archL .armPageUnmap then
      match mapped with
      | some (asid, _) => do
        let k ← NonDetE.liftE <| extKindOfAsid asid
        match k with
        | some k => NonDetE.returnOk (.extVSpace (.pageUnmap k cap cte))
        | none => spec
      | none => spec
    else spec
  | .pageTableCap _ .vsRootPtT _ =>
    -- P3 S3 gen 33: FL4's EL1 decoder (`Ext/VSpace` item 3), in place of l4v's EL2 `decode_vs_inv_flush`
    if isVSpaceFlushLabel (invocationType (specLabelWord l)) then
      NonDetE.liftME Fl4ArchInvocation.spec <| decodeFl4VsInvFlush (specLabelWord l) args cte cap extraCaps
    else spec
  | .pageTableCap _ .normalPtT mapped =>
    if l = archL .armPageTableMap ∧ args.length > 1 ∧ extraCaps.length > 0 then
      let vcap := (the extraCaps[0]?).1
      match vcap with
      | .archObjectCap (.ext e) => do
        NonDetE.whenE (mapped ≠ none) <| NonDetE.throwError (.invalidCapability 0)
        match e with
        | .stage2VSpaceCap _ _ => ext <| decodeS2PageTableMap cte cap vcap (the args[0]?)
        | .highVSpaceCap _ _ => ext <| decodeHighPageTableMap cte cap vcap (the args[0]?)
        | .stage2FrameCap _ _ _ _ _ => spec -- no VSpace cap: l4v's `InvalidCapability 1`
      | _ => spec
    else if l = archL .armPageTableUnmap then
      match mapped with
      | some (asid, _) => do
        let k ← NonDetE.liftE <| extKindOfAsid asid
        match k with
        | some k => do
          let final ← NonDetE.liftE <| isFinalCap (.archObjectCap cap)
          NonDetE.unlessE final <| NonDetE.throwError .revokeFirst
          NonDetE.returnOk (.extVSpace (.tableUnmap k cap cte))
        | none => spec
      | none => spec
    else spec
  | .asidPoolCap _ _ =>
    match extraCaps with
    | (.archObjectCap (.ext _), _) :: _ =>
      if l = archL .armASIDPoolAssign then ext <| decodeExtAsidPoolAssign cap extraCaps
      else spec
    | _ => spec
  | .vcpuCap v =>
    if l = .ext .armVCPUReadState then
      NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeVcpuStateTransfer v args extraCaps true
    else if l = .ext .armVCPUWriteState then
      NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeVcpuStateTransfer v args extraCaps false
    else if l = .ext .armVCPURun then
      NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeVcpuRun v args calling
    else if l = archL .armVCPUReadReg then
      NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeFl4VcpuReadReg v args
    else if l = archL .armVCPUWriteReg then
      NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeFl4VcpuWriteReg v args
    else if l = archL .armVCPUInjectIRQ then
      NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeFl4VcpuInjectIrq v args
    else if l = archL .armVCPUAckVPPI then
      NonDetE.liftME Fl4ArchInvocation.vcpu <| decodeFl4VcpuAckVppi v args
    else if l = archL .armVCPUSetTCB then do
      let i ← decodeVcpuSetTcb cap extraCaps
      match i with
      | .invokeVCPU (.vcpuSetTCB v t) => NonDetE.returnOk (.vcpu (.setTcb v t))
      | i => NonDetE.returnOk (.spec i)
    else spec
  | _ => spec

/-- l4v: Arch_A.AARCH64_A.arch_perform_invocation, with FL4's arch
invocations. -/
def fl4ArchPerformInvocation : Fl4ArchInvocation → PMonad Z (List Data)
  | .spec i => archPerformInvocation i
  | .deriveSubframe i => NonDetE.liftE <| do
    performDeriveSubframe i
    return []
  | .testAndClearAccessed f => NonDetE.liftE <| performTestAndClearAccessed f
  | .extVSpace i => NonDetE.liftE <| performExtVSpace i
  | .vcpu i => NonDetE.liftE <| fl4PerformVcpuInv i

/-- l4v: Decode_A.decode_tcb_invocation, with FL4's TCB labels (`Ext/Tcb`,
`Ext/ArmHighVSpace`). -/
def fl4DecodeTcbInvocation (l : Fl4Label) (args : List Data) (cap : Cap) (slot : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) : SEMonad Z Fl4Invocation :=
  match l with
  | .spec (.genInvocationLabel .tcbConfigure) =>
    NonDetE.liftME Fl4Invocation.invokeTCB <| fl4DecodeTcbConfigure args cap slot excaps
  | .spec (.genInvocationLabel .tcbSetSpace) =>
    NonDetE.liftME Fl4Invocation.invokeTCB <| fl4DecodeSetSpace args cap slot excaps
  | .spec (.genInvocationLabel .tcbSetFlags) =>
    NonDetE.liftME Fl4Invocation.invokeFl4TCB <| decodeFl4SetFlags args (objRefOf cap)
  | .ext .tcbSetHighVSpace =>
    NonDetE.liftME Fl4Invocation.invokeSetHighVSpace <| decodeSetHighVSpace (objRefOf cap) slot excaps
  | .ext e =>
    match decodeFl4TcbExt? e args (objRefOf cap) excaps buffer with
    | some d => NonDetE.liftME Fl4Invocation.invokeFl4TCB d
    | none => NonDetE.liftME Fl4Invocation.invokeTCB <| decodeTcbInvocation 0 args cap slot excaps
  | .spec _ =>
    NonDetE.liftME Fl4Invocation.invokeTCB <| decodeTcbInvocation (specLabelWord l) args cap slot excaps

/-- **FL4's AArch64 `decode_invocation`** (the module docstring); `calling`
is whether the invocation is a call (`ARMVCPURun` needs one). -/
def fl4DecodeInvocation (calling firstPhase : Bool) (label : Data) (args : List Data) (capIndex : CapRef)
    (slot : CslotPtr) (cap : Cap) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) :
    SEMonad Z Fl4Invocation :=
  let l := fl4LabelOf label
  let specL := specLabelWord l
  match cap with
  | .endpointCap ptr badge rights =>
    if AllowSend ∈ rights then
      NonDetE.returnOk <| .invokeEndpoint ptr badge (decide (Rights.allowGrant ∈ rights))
        (decide (Rights.allowGrantReply ∈ rights))
    else NonDetE.throwError <| .invalidCapability 0
  | .notificationCap ptr badge rights =>
    if AllowSend ∈ rights then
      NonDetE.returnOk <| .invokeNotification ptr badge
    else NonDetE.throwError <| .invalidCapability 0
  | .replyCap reply rights =>
    NonDetE.returnOk <| .invokeReply reply (decide (Rights.allowGrant ∈ rights))
  | .irqControlCap =>
    NonDetE.liftME Fl4Invocation.invokeIRQControl
      <| decodeFl4IrqControl l args slot (excaps.map Prod.fst)
  | .irqHandlerCap irq =>
    NonDetE.liftME Fl4Invocation.invokeIRQHandler
      <| decodeIrqHandlerInvocation specL irq excaps
  | .threadCap _ptr =>
    if firstPhase
    then NonDetE.throwError <| .invalidCapability 0
    else fl4DecodeTcbInvocation l args cap slot excaps buffer
  | .domainCap =>
    if firstPhase
    then NonDetE.throwError <| .invalidCapability 0
    else NonDetE.liftME Fl4Invocation.invokeDomain <| decodeDomainInvocation specL args excaps
  | .schedContextCap sc _sz =>
    if firstPhase
    then NonDetE.throwError <| .invalidCapability 0
    else NonDetE.liftME Fl4Invocation.invokeSchedContext <|
      decodeSchedContextInvocation specL sc (excaps.map Prod.fst)
  | .schedControlCap =>
    if firstPhase
    then NonDetE.throwError <| .invalidCapability 0
    else NonDetE.liftME Fl4Invocation.invokeSchedControl <|
      decodeFl4SchedControlInvocation specL args (excaps.map Prod.fst)
  | .cnodeCap _ptr _bits _ =>
    if firstPhase
    then NonDetE.throwError <| .invalidCapability 0
    else NonDetE.liftME Fl4Invocation.invokeCNode <|
      decodeCnodeInvocation specL args cap (excaps.map Prod.fst)
  | .untypedCap _dev _ptr _sz _fi =>
    NonDetE.liftME Fl4Invocation.invokeUntyped <|
      fl4DecodeUntypedInvocationVirt specL args slot cap (excaps.map Prod.fst)
  | .archObjectCap archCap =>
    NonDetE.liftME Fl4Invocation.invokeArchObject <|
      fl4ArchDecodeInvocation calling l args capIndex slot archCap excaps
  | _ =>
    NonDetE.throwError <| .invalidCapability 0

/-- FL4 completes these TCB replies inside the invocation. Running for
both Call and Send prevents an empty success reply at entry finish. -/
def fl4FinishTcbReply (call : Bool) (words : List Data) : SMonad Z Unit := do
  let thread ← NonDet.gets fun s : State Z => s.curThread
  NonDet.when call (replyFromKernel thread (0, words))
  setThreadState thread .running

/-- l4v: Syscall_A.perform_invocation, with FL4's untyped, IRQControl, TCB,
CNode and arch invocations, and the FL4 budget and timeout Reply tail. -/
def fl4PerformInvocation : Bool → Bool → Bool → Fl4Invocation → PMonad Z (List Data)
  | _, _, _, .invokeUntyped i => do
    fl4InvokeUntypedA64 i
    NonDetE.returnOk []
  | block, call, canDonate, .invokeEndpoint ep badge canGrant canGrantReply =>
    withoutPreemption <| do
      let thread ← NonDet.gets fun s : State Z => s.curThread
      sendIpc block call badge canGrant canGrantReply canDonate thread ep
      return []
  | _, _, _, .invokeNotification ep badge => do
    withoutPreemption <| sendSignal ep badge
    NonDetE.returnOk []
  | _, call, _, .invokeTCB i@(.readRegisters ..) => do
    let words ← fl4InvokeTcb i
    NonDetE.liftE (fl4FinishTcbReply call words)
    NonDetE.returnOk []
  | _, _, _, .invokeTCB i => fl4InvokeTcb i
  | _, call, _, .invokeFl4TCB i@(.setFlags ..) => do
    let words ← invokeFl4Tcb i
    NonDetE.liftE (fl4FinishTcbReply call words)
    NonDetE.returnOk []
  | _, _, _, .invokeFl4TCB i => invokeFl4Tcb i
  | _, _, _, .invokeSetHighVSpace i => do
    invokeSetHighVSpace i
    NonDetE.returnOk []
  | _, _, _, .invokeDomain domInv =>
    NonDetE.liftE (do
      invokeDomain domInv
      return [])
  | _, _, _, .invokeReply reply grant =>
    NonDetE.liftE (do
      let sender ← NonDet.gets fun s : State Z => s.curThread
      fl4DoReplyTransfer sender reply grant
      return [])
  | _, _, _, .invokeCNode i => do
    fl4InvokeCnode i
    NonDetE.returnOk []
  | _, _, _, .invokeIRQControl i => do
    invokeFl4IrqControl i
    NonDetE.returnOk []
  | _, _, _, .invokeIRQHandler i => do
    NonDetE.liftE <| fl4InvokeIrqHandler i
    NonDetE.returnOk []
  | _, _, _, .invokeSchedContext i =>
    withoutPreemption (invokeSchedContext i)
  | _, _, _, .invokeSchedControl i => do
    NonDetE.liftE <| invokeFl4SchedControlConfigureFlags i
    NonDetE.returnOk []
  | _, _, _, .invokeArchObject i =>
    fl4ArchPerformInvocation i

/-- l4v: Syscall_A.handle_invocation, with FL4's dispatcher
(`fl4DecodeInvocation`, `fl4PerformInvocation`). -/
def fl4HandleInvocation (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) :
    PMonad Z Unit := do
  let thread ← NonDetE.liftE <| NonDet.gets fun s : State Z => s.curThread
  let info ← withoutPreemption <| getMessageInfo thread
  syscall
    (do
       let (cap, slot) ← capFaultOnFailure (ofBl cptr) false <|
                         lookupCapAndSlot thread cptr
       let buffer ← NonDetE.liftE <| lookupIpcBuffer false thread
       let extracaps ← lookupExtraCaps thread buffer info
       NonDetE.returnOk (slot, cap, extracaps, buffer))
    (fun fault => NonDet.when blocking <| handleFault thread fault)
    (fun (slot, cap, extracaps, buffer) => do
          let args ← NonDetE.liftE <| getMrs thread buffer info
          fl4DecodeInvocation calling firstPhase info.miLabel args cptr slot cap extracaps buffer)
    (fun err => NonDet.when calling <|
          replyFromKernel thread <| msgFromSyscallError err)
    (fun oper => do
          withoutPreemption <| setThreadState thread .restart
          let reply ← fl4PerformInvocation blocking calling canDonate oper
          withoutPreemption <| do
              let state ← getThreadState thread
              match state with
              | .restart => do
                NonDet.when calling <|
                  replyFromKernel thread (0, reply)
                setThreadState thread .running
              | _ => return ())

end

end

end Fl4SpecA64

import Fl4Spec
import L4vRefX64.Spec.Structures_A
import L4vRefX64.Spec.Deterministic_A
import L4vRefX64.Spec.Event_H
import L4vRefX64.Spec.InvocationLabels_H

namespace L4vRefX64.Rel

open L4vRefX64.Prim
open L4vRefX64.Spec
open Fl4Spec
open Classical

noncomputable section

abbrev embIrq (i : BitVec 8) : Irq := i

/-! ## Generic bijection helpers for function/set transport -/

theorem set_image_inter {α β : Type} {f : α → β} (hf : Function.Injective f) (S T : Set α) :
    f '' (S ∩ T) = (f '' S) ∩ (f '' T) := Set.image_inter hf

theorem set_image_diff {α β : Type} {f : α → β} (hf : Function.Injective f) (S T : Set α) :
    f '' (S \ T) = (f '' S) \ (f '' T) := Set.image_sdiff hf S T

theorem set_image_union {α β : Type} (f : α → β) (S T : Set α) :
    f '' (S ∪ T) = (f '' S) ∪ (f '' T) := Set.image_union f S T

theorem set_image_univ {α β : Type} {f : α → β} (hf : Function.Surjective f) :
    f '' Set.univ = Set.univ := Set.image_univ_of_surjective hf

theorem fun_update_comp {α β γ : Type} {inst1 : DecidableEq α} {inst2 : DecidableEq β}
    {e : α → β} {u : β → α}
    (heu : ∀ x, u (e x) = x) (hue : ∀ y, e (u y) = y)
    (f : α → γ) (a : α) (v : γ) :
    (fun b => @Function.update α (fun _ => γ) inst1 f a v (u b)) =
      @Function.update β (fun _ => γ) inst2 (fun b => f (u b)) (e a) v := by
  funext b
  by_cases h : b = e a
  · subst h; simp [Function.update, heu]
  · have h' : u b ≠ a := fun h1 => h (by rw [← h1, hue])
    simp [Function.update, h, h']

/-! ## Basic finite enum bijections -/

def embRights : CapRights_A.rights → Rights
  | .AllowRead => .allowRead
  | .AllowWrite => .allowWrite
  | .AllowGrant => .allowGrant
  | .AllowGrantReply => .allowGrantReply

def unembRights : Rights → CapRights_A.rights
  | .allowRead => .AllowRead
  | .allowWrite => .AllowWrite
  | .allowGrant => .AllowGrant
  | .allowGrantReply => .AllowGrantReply

@[simp] theorem unembRights_emb (x) : unembRights (embRights x) = x := by cases x <;> rfl
@[simp] theorem embRights_unemb (x) : embRights (unembRights x) = x := by cases x <;> rfl
theorem embRights_injective : Function.Injective embRights := Function.LeftInverse.injective unembRights_emb
theorem embRights_surjective : Function.Surjective embRights := Function.RightInverse.surjective embRights_unemb

def embRightsSet (S : Set CapRights_A.rights) : CapRights := embRights '' S

@[simp] theorem embRightsSet_mem (r : CapRights_A.rights) (S : Set CapRights_A.rights) :
    embRights r ∈ embRightsSet S ↔ r ∈ S :=
  embRights_injective.mem_set_image

theorem embRightsSet_injective : Function.Injective embRightsSet :=
  Set.image_injective.mpr embRights_injective

@[simp] theorem embRightsSet_eq_iff (S T : Set CapRights_A.rights) :
    embRightsSet S = embRightsSet T ↔ S = T := embRightsSet_injective.eq_iff

@[simp] theorem embRightsSet_empty : embRightsSet ∅ = ∅ := Set.image_empty _
@[simp] theorem embRightsSet_univ : embRightsSet Set.univ = Set.univ := set_image_univ embRights_surjective
@[simp] theorem embRightsSet_insert (r S) : embRightsSet (insert r S) = insert (embRights r) (embRightsSet S) := Set.image_insert_eq
@[simp] theorem embRightsSet_inter (S T) : embRightsSet (S ∩ T) = embRightsSet S ∩ embRightsSet T := set_image_inter embRights_injective S T
@[simp] theorem embRightsSet_union (S T) : embRightsSet (S ∪ T) = embRightsSet S ∪ embRightsSet T := set_image_union _ S T
@[simp] theorem embRightsSet_diff (S T) : embRightsSet (S \ T) = embRightsSet S \ embRightsSet T := set_image_diff embRights_injective S T

def embTcbFlag : Structs_B.tcb_flag → TcbFlag
  | .FpuDisabled => .fpuDisabled

def unembTcbFlag : TcbFlag → Structs_B.tcb_flag
  | .fpuDisabled => .FpuDisabled

@[simp] theorem unembTcbFlag_emb (x) : unembTcbFlag (embTcbFlag x) = x := by cases x; rfl
@[simp] theorem embTcbFlag_unemb (x) : embTcbFlag (unembTcbFlag x) = x := by cases x; rfl
theorem embTcbFlag_injective : Function.Injective embTcbFlag := Function.LeftInverse.injective unembTcbFlag_emb
theorem embTcbFlag_surjective : Function.Surjective embTcbFlag := Function.RightInverse.surjective embTcbFlag_unemb

def embTcbFlags (S : Set Structs_B.tcb_flag) : TcbFlags := embTcbFlag '' S

@[simp] theorem embTcbFlags_mem (f S) : embTcbFlag f ∈ embTcbFlags S ↔ f ∈ S :=
  embTcbFlag_injective.mem_set_image

theorem embTcbFlags_injective : Function.Injective embTcbFlags :=
  Set.image_injective.mpr embTcbFlag_injective

@[simp] theorem embTcbFlags_eq_iff (S T) : embTcbFlags S = embTcbFlags T ↔ S = T := embTcbFlags_injective.eq_iff
@[simp] theorem embTcbFlags_empty : embTcbFlags ∅ = ∅ := Set.image_empty _
@[simp] theorem embTcbFlags_insert (a S) : embTcbFlags (insert a S) = insert (embTcbFlag a) (embTcbFlags S) := Set.image_insert_eq
@[simp] theorem embTcbFlags_inter (S T) : embTcbFlags (S ∩ T) = embTcbFlags S ∩ embTcbFlags T := set_image_inter embTcbFlag_injective S T
@[simp] theorem embTcbFlags_union (S T) : embTcbFlags (S ∪ T) = embTcbFlags S ∪ embTcbFlags T := set_image_union _ S T
@[simp] theorem embTcbFlags_diff (S T) : embTcbFlags (S \ T) = embTcbFlags S \ embTcbFlags T := set_image_diff embTcbFlag_injective S T

def embVMPageSize : MachineTypes.vmpage_size → VMPageSize
  | .X64SmallPage => .x64SmallPage
  | .X64LargePage => .x64LargePage
  | .X64HugePage => .x64HugePage

def unembVMPageSize : VMPageSize → MachineTypes.vmpage_size
  | .x64SmallPage => .X64SmallPage
  | .x64LargePage => .X64LargePage
  | .x64HugePage => .X64HugePage

@[simp] theorem unembVMPageSize_emb (x) : unembVMPageSize (embVMPageSize x) = x := by cases x <;> rfl
@[simp] theorem embVMPageSize_unemb (x) : embVMPageSize (unembVMPageSize x) = x := by cases x <;> rfl
theorem embVMPageSize_injective : Function.Injective embVMPageSize := Function.LeftInverse.injective unembVMPageSize_emb
@[simp] theorem embVMPageSize_eq_iff (a b) : embVMPageSize a = embVMPageSize b ↔ a = b := embVMPageSize_injective.eq_iff

def embVMFaultType : MachineTypes.vmfault_type → VMFaultType
  | .X64DataFault => .x64DataFault
  | .X64InstructionFault => .x64InstructionFault

def embHypFaultType : MachineTypes.hyp_fault_type → HypFaultType
  | .X64NoHypFaults => .x64NoHypFaults

def embSyscall : Event_H.syscall → Syscall
  | .SysCall => .sysCall | .SysReplyRecv => .sysReplyRecv | .SysNBSendRecv => .sysNBSendRecv
  | .SysNBSendWait => .sysNBSendWait | .SysSend => .sysSend | .SysNBSend => .sysNBSend
  | .SysRecv => .sysRecv | .SysYield => .sysYield | .SysNBRecv => .sysNBRecv
  | .SysWait => .sysWait | .SysNBWait => .sysNBWait

def unembSyscall : Syscall → Event_H.syscall
  | .sysCall => .SysCall | .sysReplyRecv => .SysReplyRecv | .sysNBSendRecv => .SysNBSendRecv
  | .sysNBSendWait => .SysNBSendWait | .sysSend => .SysSend | .sysNBSend => .SysNBSend
  | .sysRecv => .SysRecv | .sysYield => .SysYield | .sysNBRecv => .SysNBRecv
  | .sysWait => .SysWait | .sysNBWait => .SysNBWait

@[simp] theorem unembSyscall_emb (x) : unembSyscall (embSyscall x) = x := by cases x <;> rfl
@[simp] theorem embSyscall_unemb (x) : embSyscall (unembSyscall x) = x := by cases x <;> rfl

def embEvent : Event_H.event → Event
  | .SyscallEvent s => .syscallEvent (embSyscall s)
  | .UnknownSyscall n => .unknownSyscall n
  | .UserLevelFault w1 w2 => .userLevelFault w1 w2
  | .Interrupt => .interrupt
  | .VMFaultEvent f => .vmFaultEvent (embVMFaultType f)
  | .HypervisorEvent h => .hypervisorEvent (embHypFaultType h)

def embIrqState : Structures_A.irq_state → IrqState
  | .IRQInactive => .irqInactive
  | .IRQSignal => .irqSignal
  | .IRQTimer => .irqTimer
  | .IRQReserved => .irqReserved

def unembIrqState : IrqState → Structures_A.irq_state
  | .irqInactive => .IRQInactive
  | .irqSignal => .IRQSignal
  | .irqTimer => .IRQTimer
  | .irqReserved => .IRQReserved

@[simp] theorem unembIrqState_emb (x) : unembIrqState (embIrqState x) = x := by cases x <;> rfl
@[simp] theorem embIrqState_unemb (x) : embIrqState (unembIrqState x) = x := by cases x <;> rfl
theorem embIrqState_injective : Function.Injective embIrqState := Function.LeftInverse.injective unembIrqState_emb
@[simp] theorem embIrqState_eq_iff (a b) : embIrqState a = embIrqState b ↔ a = b := embIrqState_injective.eq_iff

def embSchedulerAction : Structures_A.scheduler_action → SchedulerAction
  | .resume_cur_thread => .resumeCurThread
  | .switch_thread t => .switchThread t
  | .choose_new_thread => .chooseNewThread

theorem embSchedulerAction_injective : Function.Injective embSchedulerAction := by
  intro a b h; cases a <;> cases b <;> simp [embSchedulerAction] at h ⊢; exact h

@[simp] theorem embSchedulerAction_eq_iff (a b) :
    embSchedulerAction a = embSchedulerAction b ↔ a = b := embSchedulerAction_injective.eq_iff

/-! ## Faults, Errors, Machine / User Contexts -/

def embLookupFailure : ExceptionTypes_A.lookup_failure → LookupFailure
  | .InvalidRoot => .invalidRoot
  | .MissingCapability n => .missingCapability n
  | .DepthMismatch n m => .depthMismatch n m
  | .GuardMismatch n g => .guardMismatch n g

theorem embLookupFailure_injective : Function.Injective embLookupFailure := by
  intro a b h; cases a <;> cases b <;> simp [embLookupFailure] at h ⊢ <;> exact h

@[simp] theorem embLookupFailure_eq_iff (a b) :
    embLookupFailure a = embLookupFailure b ↔ a = b := embLookupFailure_injective.eq_iff

def embArchFault : Machine_A.arch_fault → ArchFault
  | .VMFault addr data => .vmFault addr data

@[simp] theorem embArchFault_eq_iff (a b) :
    embArchFault a = embArchFault b ↔ a = b := by
  cases a
  cases b
  simp [embArchFault]

def embFault : ExceptionTypes_A.fault → Fault
  | .CapFault a b lf => .capFault a b (embLookupFailure lf)
  | .UnknownSyscallException n => .unknownSyscallException n
  | .UserException n c => .userException n c
  | .Timeout b => .timeout b
  | .ArchFault af => .archFault (embArchFault af)

theorem embFault_injective : Function.Injective embFault := by
  intro a b h; cases a <;> cases b <;> simp [embFault] at h ⊢ <;> exact h

@[simp] theorem embFault_eq_iff (a b) : embFault a = embFault b ↔ a = b := embFault_injective.eq_iff

def embSyscallError : ExceptionTypes_A.syscall_error → SyscallError
  | .InvalidArgument n => .invalidArgument n
  | .InvalidCapability n => .invalidCapability n
  | .IllegalOperation => .illegalOperation
  | .RangeError lo hi => .rangeError lo hi
  | .AlignmentError => .alignmentError
  | .FailedLookup b lf => .failedLookup b (embLookupFailure lf)
  | .TruncatedMessage => .truncatedMessage
  | .DeleteFirst => .deleteFirst
  | .RevokeFirst => .revokeFirst
  | .NotEnoughMemory n => .notEnoughMemory n

theorem embSyscallError_injective : Function.Injective embSyscallError := by
  intro a b h; cases a <;> cases b <;> simp [embSyscallError] at h ⊢ <;> exact h

@[simp] theorem embSyscallError_eq_iff (a b) :
    embSyscallError a = embSyscallError b ↔ a = b := embSyscallError_injective.eq_iff

def embRegister : MachineTypes.register → Register
  | .RAX => .rax
  | .RBX => .rbx
  | .RCX => .rcx
  | .RDX => .rdx
  | .RSI => .rsi
  | .RDI => .rdi
  | .RBP => .rbp
  | .R8 => .r8
  | .R9 => .r9
  | .R10 => .r10
  | .R11 => .r11
  | .R12 => .r12
  | .R13 => .r13
  | .R14 => .r14
  | .R15 => .r15
  | .FaultIP => .faultIP
  | .FS_BASE => .fsBase
  | .GS_BASE => .gsBase
  | .ErrorRegister => .errorRegister
  | .NextIP => .nextIP
  | .CS => .cs
  | .FLAGS => .flags
  | .RSP => .rsp
  | .SS => .ss

def unembRegister : Register → MachineTypes.register
  | .rax => .RAX
  | .rbx => .RBX
  | .rcx => .RCX
  | .rdx => .RDX
  | .rsi => .RSI
  | .rdi => .RDI
  | .rbp => .RBP
  | .r8 => .R8
  | .r9 => .R9
  | .r10 => .R10
  | .r11 => .R11
  | .r12 => .R12
  | .r13 => .R13
  | .r14 => .R14
  | .r15 => .R15
  | .faultIP => .FaultIP
  | .fsBase => .FS_BASE
  | .gsBase => .GS_BASE
  | .errorRegister => .ErrorRegister
  | .nextIP => .NextIP
  | .cs => .CS
  | .flags => .FLAGS
  | .rsp => .RSP
  | .ss => .SS

@[simp] theorem unembRegister_emb (r) : unembRegister (embRegister r) = r := by cases r <;> rfl
@[simp] theorem embRegister_unemb (r) : embRegister (unembRegister r) = r := by cases r <;> rfl

theorem embRegister_injective : Function.Injective embRegister :=
  Function.LeftInverse.injective unembRegister_emb

def embUserRegs (registers : MachineTypes.register → Word) : Register → Word :=
  registers ∘ unembRegister

@[simp] theorem embUserRegs_embRegister (registers : MachineTypes.register → Word)
    (register : MachineTypes.register) :
    embUserRegs registers (embRegister register) = registers register := by
  simp [embUserRegs]

def embUserContext : MachineOps.user_context → UserContext
  | .UserContext fpu regs => { userFpuState := fpu, userRegs := embUserRegs regs }

def embArchTcb (a : Arch_Structs_A.arch_tcb) : ArchTcb :=
  { tcbContext := embUserContext a.tcb_context, tcbCurFpu := a.tcb_cur_fpu }

@[simp] theorem archTcbGetRegisters_eq (a : Arch_Structs_A.arch_tcb) :
    Fl4Spec.archTcbGetRegisters (embArchTcb a) =
      embUserRegs (Arch_Structs_A.arch_tcb_get_registers a) := by
  rcases a with ⟨context, ownsFpu, tail⟩
  cases context
  rfl

@[simp] theorem archTcbSetRegisters_eq (registers : MachineTypes.register → Word)
    (a : Arch_Structs_A.arch_tcb) :
    Fl4Spec.archTcbSetRegisters (embUserRegs registers) (embArchTcb a) =
      embArchTcb (Arch_Structs_A.arch_tcb_set_registers registers a) := by
  rcases a with ⟨context, ownsFpu, tail⟩
  cases context
  rfl

def embVMMapType : MachineTypes.vmmap_type → VMMapType
  | .VMNoMap => .vmNoMap
  | .VMVSpaceMap => .vmVSpaceMap

def embTableAttr : ArchVMAttributes_A.table_attr → TableAttr
  | .Accessed => .accessed
  | .CacheDisabled => .cacheDisabled
  | .WriteThrough => .writeThrough
  | .ExecuteDisable => .executeDisable

def embVMAttribute : ArchVMAttributes_A.vm_attribute → VMAttribute
  | .PTAttr a => .ptAttr (embTableAttr a)
  | .Global => .global
  | .PAT => .pat
  | .Dirty => .dirty

def embTableAttrs (attrs : Set ArchVMAttributes_A.table_attr) : TableAttrs := embTableAttr '' attrs

def embVMAttrs (attrs : Set ArchVMAttributes_A.vm_attribute) : VMAttributes := embVMAttribute '' attrs

def embPTE : Arch_Structs_A.pte → PTE
  | .InvalidPTE => .invalidPTE
  | .SmallPagePTE p attr rights => .smallPagePTE p (embVMAttrs attr) (embRightsSet rights)

def embPDE : Arch_Structs_A.pde → PDE
  | .InvalidPDE => .invalidPDE
  | .PageTablePDE p attr rights => .pageTablePDE p (embTableAttrs attr) (embRightsSet rights)
  | .LargePagePDE p attr rights => .largePagePDE p (embVMAttrs attr) (embRightsSet rights)

def embPDPTE : Arch_Structs_A.pdpte → PDPTE
  | .InvalidPDPTE => .invalidPDPTE
  | .PageDirectoryPDPTE p attr rights =>
      .pageDirectoryPDPTE p (embTableAttrs attr) (embRightsSet rights)
  | .HugePagePDPTE p attr rights => .hugePagePDPTE p (embVMAttrs attr) (embRightsSet rights)

def embPML4E : Arch_Structs_A.pml4e → PML4E
  | .InvalidPML4E => .invalidPML4E
  | .PDPointerTablePML4E p attr rights =>
      .pdPointerTablePML4E p (embTableAttrs attr) (embRightsSet rights)

def embArchCap : Arch_Structs_A.arch_cap → ArchCap
  | .ASIDPoolCap p b => .asidPoolCap p b
  | .ASIDControlCap => .asidControlCap
  | .IOPortCap first last => .ioPortCap first last none
  | .IOPortControlCap => .ioPortControlCap
  | .PageCap d r rs m s info => .pageCap d r (embRightsSet rs) (embVMMapType m) (embVMPageSize s) info
  | .PageTableCap r m => .pageTableCap r m
  | .PageDirectoryCap r m => .pageDirectoryCap r m
  | .PDPointerTableCap r m => .pdPointerTableCap r m
  | .PML4Cap r m => .pml4Cap r m

@[simp] theorem embVMMapType_eq_iff (a b) :
    embVMMapType a = embVMMapType b ↔ a = b := by
  cases a <;> cases b <;> simp [embVMMapType]

theorem embArchCap_injective : Function.Injective embArchCap := by
  intro a b h
  cases a <;> cases b <;> simp [embArchCap] at h ⊢
  all_goals exact h

@[simp] theorem embArchCap_eq_iff (a b) :
    embArchCap a = embArchCap b ↔ a = b := embArchCap_injective.eq_iff

def embArchKobj : Arch_Structs_A.arch_kernel_obj → ArchKernelObj
  | .ASIDPool f => .asidPool f
  | .PageTable f => .pageTable (embPTE ∘ f)
  | .PageDirectory f => .pageDirectory (embPDE ∘ f)
  | .PDPointerTable f => .pdPointerTable (embPDPTE ∘ f)
  | .PageMapL4 f => .pageMapL4 (embPML4E ∘ f)
  | .DataPage d n => .dataPage d (embVMPageSize n)

def embX64IrqState : Arch_Structs_A.X64IRQState → X64IRQState
  | .IRQFree => .irqFree
  | .IRQReserved => .irqReserved
  | .IRQMSI bus dev func handle => .irqMSI bus dev func handle
  | .IRQIOAPIC apic pin level polarity masked => .irqIOAPIC apic pin level polarity masked

def embRegionUse : Arch_Structs_B.x64vspace_region_use → X64VSpaceRegionUse
  | .X64VSpaceUserRegion => .x64VSpaceUserRegion
  | .X64VSpaceInvalidRegion => .x64VSpaceInvalidRegion
  | .X64VSpaceKernelWindow => .x64VSpaceKernelWindow
  | .X64VSpaceDeviceWindow => .x64VSpaceDeviceWindow

def embCr3 : Arch_Structs_A.cr3 → Cr3
  | .mk base pcid => .cr3 base pcid

def embArchState (platform : X64Platform) (a : Arch_Structs_A.arch_state) : ArchState where
  x64AsidTable i := if i.toNat < 8 then a.x64_asid_table (i.setWidth 3) else none
  x64GlobalPml4 := a.x64_global_pml4
  x64KernelVspace := embRegionUse ∘ a.x64_kernel_vspace
  x64GlobalPts := a.x64_global_pts
  x64GlobalPdpts := a.x64_global_pdpts
  x64GlobalPds := a.x64_global_pds
  x64CurrentCr3 := embCr3 a.x64_current_cr3
  x64AllocatedIoPorts := a.x64_allocated_io_ports
  x64NumIoapics := a.x64_num_ioapics
  x64IoapicNirqs := a.x64_ioapic_nirqs
  x64IrqState := embX64IrqState ∘ a.x64_irq_state
  x64CurrentFpuOwner := a.x64_current_fpu_owner
  x64Plat := platform

/-- Transport the base HOL object codes to the port's object types. -/
def embAObjectType : Arch_Structs_A.aobject_type → Fl4Spec.AObjectType
  | .SmallPageObj => .smallPageObj
  | .LargePageObj => .largePageObj
  | .HugePageObj => .hugePageObj
  | .PageTableObj => .pageTableObj
  | .PageDirectoryObj => .pageDirectoryObj
  | .PDPTObj => .pdptObj
  | .PML4Obj => .pml4Obj
  | .ASIDPoolObj => .asidPoolObj

def embCap : Structures_A.cap → Cap
  | .NullCap => .nullCap
  | .UntypedCap d r b fi => .untypedCap d r b fi
  | .EndpointCap r b rs => .endpointCap r b (embRightsSet rs)
  | .NotificationCap r b rs => .notificationCap r b (embRightsSet rs)
  | .ReplyCap r rs => .replyCap r (embRightsSet rs)
  | .CNodeCap r b g => .cnodeCap r b g
  | .ThreadCap r => .threadCap r
  | .DomainCap => .domainCap
  | .SchedContextCap r b => .schedContextCap r b
  | .SchedControlCap => .schedControlCap
  | .IRQControlCap => .irqControlCap
  | .IRQHandlerCap i => .irqHandlerCap (embIrq i)
  | .Zombie r b n => .zombie r b n
  | .ArchObjectCap a => .archObjectCap (embArchCap a)

theorem embCap_injective : Function.Injective embCap := by
  intro a b h; cases a <;> cases b <;> simp [embCap] at h ⊢ <;> exact h

@[simp] theorem embCap_eq_iff (a b) : embCap a = embCap b ↔ a = b := embCap_injective.eq_iff

def embCnodeContents (cs : List Bool → Option Structures_A.cap) : CnodeContents :=
  fun i => (cs i).map embCap

theorem embCnodeContents_injective : Function.Injective embCnodeContents := by
  intro a b h; funext i
  have hi := congrFun h i
  simp only [embCnodeContents] at hi
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢
  exact hi

def embMessageInfo : Structures_A.message_info → MessageInfo
  | .MI l e u lb => ⟨l, e, u, lb⟩

theorem embMessageInfo_injective : Function.Injective embMessageInfo := by
  intro a b h; cases a; cases b; simp [embMessageInfo] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

def embEndpoint : Structures_A.endpoint → Endpoint
  | .IdleEP => .idleEP
  | .SendEP q => .sendEP q
  | .RecvEP q => .recvEP q

theorem embEndpoint_injective : Function.Injective embEndpoint := by
  intro a b h; cases a <;> cases b <;> simp [embEndpoint] at h ⊢ <;> exact h

def embNtfn : Structures_A.ntfn → Ntfn
  | .IdleNtfn => .idleNtfn
  | .WaitingNtfn q => .waitingNtfn q
  | .ActiveNtfn b => .activeNtfn b

theorem embNtfn_injective : Function.Injective embNtfn := by
  intro a b h; cases a <;> cases b <;> simp [embNtfn] at h ⊢ <;> exact h

def embNotification (n : Structures_A.notification) : Notification :=
  ⟨embNtfn n.ntfn_obj, n.ntfn_bound_tcb, n.ntfn_sc⟩

theorem embNotification_injective : Function.Injective embNotification := by
  intro a b h; cases a with | mk o1 b1 s1 u1 => cases b with | mk o2 b2 s2 u2 =>
  cases u1; cases u2; simp [embNotification] at h; rcases h with ⟨h1, rfl, rfl⟩
  rw [embNtfn_injective h1]

def embSenderPayload (p : Structures_A.sender_payload) : SenderPayload :=
  ⟨p.sender_badge, p.sender_can_grant, p.sender_can_grant_reply, p.sender_is_call⟩

theorem embSenderPayload_injective : Function.Injective embSenderPayload := by
  intro a b h; cases a with | mk x1 x2 x3 x4 u1 => cases b with | mk y1 y2 y3 y4 u2 =>
  cases u1; cases u2; simp [embSenderPayload] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

def embReceiverPayload (p : Structures_A.receiver_payload) : ReceiverPayload :=
  ⟨p.receiver_can_grant⟩

theorem embReceiverPayload_injective : Function.Injective embReceiverPayload := by
  intro a b h; cases a with | mk x1 u1 => cases b with | mk y1 u2 =>
  cases u1; cases u2; simp [embReceiverPayload] at h; subst h; rfl

def embThreadState : Structures_A.thread_state → ThreadState
  | .Running => .running
  | .Inactive => .inactive
  | .Restart => .restart
  | .BlockedOnReceive ep ro d => .blockedOnReceive ep ro (embReceiverPayload d)
  | .BlockedOnSend ep d => .blockedOnSend ep (embSenderPayload d)
  | .BlockedOnReply r => .blockedOnReply r
  | .BlockedOnNotification n => .blockedOnNotification n
  | .IdleThreadState => .idleThreadState

theorem embThreadState_injective : Function.Injective embThreadState := by
  intro a b h; cases a <;> cases b <;> simp [embThreadState] at h ⊢
  · rcases h with ⟨rfl, rfl, h3⟩; exact ⟨rfl, rfl, embReceiverPayload_injective h3⟩
  · rcases h with ⟨rfl, h2⟩; exact ⟨rfl, embSenderPayload_injective h2⟩
  · exact h
  · exact h

@[simp] theorem embThreadState_eq_iff (a b) :
    embThreadState a = embThreadState b ↔ a = b := embThreadState_injective.eq_iff

def embTcb (t : Structures_A.tcb) : Tcb :=
  { tcbCtable := embCap t.tcb_ctable,
    tcbVtable := embCap t.tcb_vtable,
    tcbIpcframe := embCap t.tcb_ipcframe,
    tcbFaultHandler := embCap t.tcb_fault_handler,
    tcbTimeoutHandler := embCap t.tcb_timeout_handler,
    tcbState := embThreadState t.tcb_state,
    tcbIpcBuffer := t.tcb_ipc_buffer,
    tcbFault := t.tcb_fault.map embFault,
    tcbBoundNotification := t.tcb_bound_notification,
    tcbMcpriority := t.tcb_mcpriority,
    tcbSchedContext := t.tcb_sched_context,
    tcbYieldTo := t.tcb_yield_to,
    tcbPriority := t.tcb_priority,
    tcbDomain := t.tcb_domain,
    tcbFlags := embTcbFlags t.tcb_flags,
    tcbArch := embArchTcb t.tcb_arch,
    tcbEpt := .nullCap }

def embRefill (r : Structures_A.refill) : Refill := ⟨r.r_time, r.r_amount⟩

theorem embRefill_injective : Function.Injective embRefill := by
  intro a b h; cases a with | mk x1 x2 u1 => cases b with | mk y1 y2 u2 =>
  cases u1; cases u2; simp [embRefill] at h; rcases h with ⟨rfl, rfl⟩; rfl

def embSchedContext (sc : Structures_A.sched_context) : SchedContext :=
  { scPeriod := sc.sc_period,
    scBudget := sc.sc_budget,
    scConsumed := sc.sc_consumed,
    scTcb := sc.sc_tcb,
    scNtfn := sc.sc_ntfn,
    scRefills := sc.sc_refills.map embRefill,
    scRefillMax := sc.sc_refill_max,
    scBadge := sc.sc_badge,
    scYieldFrom := sc.sc_yield_from,
    scReplies := sc.sc_replies,
    scSporadic := sc.sc_sporadic }

def embReply (r : Structures_A.reply) : Reply := ⟨r.reply_tcb, r.reply_sc⟩

def embKernelObject : Structures_A.kernel_object → KernelObject
  | .CNode sz cs => .cnode sz (embCnodeContents cs)
  | .TCB t => .tcb (embTcb t)
  | .Endpoint ep => .endpoint (embEndpoint ep)
  | .Notification n => .notification (embNotification n)
  | .SchedContext sc n => .schedContext (embSchedContext sc) n
  | .Reply r => .reply (embReply r)
  | .ArchObj ao => .archObj (embArchKobj ao)

def embAAType : Arch_Structs_A.aa_type_T → AAType
  | .AASIDPool => .aASIDPool
  | .APageTable => .aPageTable
  | .APageDirectory => .aPageDirectory
  | .APDPointerTable => .aPDPointerTable
  | .APageMapL4 => .aPageMapL4
  | .AUserData sz => .aUserData (embVMPageSize sz)
  | .ADeviceData sz => .aDeviceData (embVMPageSize sz)

theorem embAAType_injective : Function.Injective embAAType := by
  intro a b h
  cases a <;> cases b <;> simp [embAAType] at h ⊢ <;> exact h

def embAType : Structures_A.a_type_T → AType
  | .ATCB => .aTCB
  | .AEndpoint => .aEndpoint
  | .ANTFN => .aNTFN
  | .ASchedContext n => .aSchedContext n
  | .AReply => .aReply
  | .ACapTable n => .aCapTable n
  | .AGarbage n => .aGarbage n
  | .AArch a => .aArch (embAAType a)

def embCapTransfer (ct : Structures_A.captransfer) : CapTransfer :=
  ⟨ct.ct_receive_root, ct.ct_receive_index, ct.ct_receive_depth⟩

def embDetExt (d : Deterministic_A.det_ext) : DetExt :=
  ⟨d.work_units_completed_internal, d.cdt_list_internal⟩

theorem embDetExt_injective : Function.Injective embDetExt := by
  intro a b h; cases a with | mk x1 x2 u1 => cases b with | mk y1 y2 u2 =>
  cases u1; cases u2; simp [embDetExt] at h; rcases h with ⟨rfl, rfl⟩; rfl


end

end L4vRefX64.Rel

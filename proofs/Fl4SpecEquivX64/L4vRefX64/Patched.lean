import Fl4Spec
import L4vRefX64.Spec.ArchDecode_A
import L4vRefX64.Spec.CSpace_A
import L4vRefX64.Spec.Machine_A
import L4vRefX64.Spec.ArchFault_A
import L4vRefX64.Spec.TcbAcc_A
import L4vRefX64.Spec.ArchVSpace_A
import L4vRefX64.Spec.Retype_A
import L4vRefX64.Spec.MiscMachine_A
import L4vRefX64.Rel.Invocation
import L4vRefX64.Rel.Config
import L4vRefX64.Rel.Monad
import L4vRefX64.Equiv.Structures
import Mathlib.Tactic.IntervalCases

namespace L4vRefX64.Patched

open L4vRefX64.Prim
open L4vRefX64.Spec
open L4vRefX64.Rel
open Classical

noncomputable section

/-- Change the user-mode selectors to the FL4 GDT layout and preserve the other fields. -/
def newContext : MachineOps.user_context :=
  match Machine_A.new_context with
  | .UserContext fpu regs =>
    .UserContext fpu (holFunUpd (holFunUpd regs .CS 0x33) .SS 0x2B)

private theorem upstream_cs : MachineTypes.selCS3 = 0x2B := by
  simp [MachineTypes.selCS3, MachineTypes.gdtToSel_masked, MachineTypes.gdtToSel,
    holFromEnum, HolEnum.enumList, MachineTypes.enum_gdtslot, holTheIndex]
  rfl

private theorem upstream_ss : MachineTypes.selDS3 = 0x33 := by
  simp [MachineTypes.selDS3, MachineTypes.gdtToSel_masked, MachineTypes.gdtToSel,
    holFromEnum, HolEnum.enumList, MachineTypes.enum_gdtslot, holTheIndex]
  rfl

/-- The upstream and FL4 initial contexts set the two selectors to opposite values.
The patched context uses the FL4 selector values. -/
theorem newContext_selectors_delta :
    MachineOps.user_context.user_regs Machine_A.new_context .CS = 0x2B ∧
    MachineOps.user_context.user_regs Machine_A.new_context .SS = 0x33 ∧
    MachineOps.user_context.user_regs newContext .CS = Fl4Spec.newContext.userRegs .cs ∧
    MachineOps.user_context.user_regs newContext .SS = Fl4Spec.newContext.userRegs .ss := by
  simp [newContext, Machine_A.new_context, MachineOps.user_context.user_regs,
    MachineOps.case_user_context, holFunUpd, Function.update, upstream_cs, upstream_ss,
    show Fl4Spec.newContext.userRegs .cs = 0x33 from rfl,
    show Fl4Spec.newContext.userRegs .ss = 0x2B from rfl]

theorem newContext_equiv {RestRel} (hop : OpaqueRel RestRel) :
    embUserContext newContext = Fl4Spec.newContext := by
  unfold newContext Fl4Spec.newContext Machine_A.new_context embUserContext
  rw [hop.fpuNullState_eq]
  apply congrArg (Fl4Spec.UserContext.mk MachineOps.FPUNullState)
  funext register
  cases register <;>
    simp [embUserRegs, unembRegister, holFunUpd, Function.update, HolZero.zeroVal,
      HolNumeral.ofNatVal, Fl4Spec.selCS3, Fl4Spec.selDS3]

def default_object (type : Structures_A.apiobject_type) (device : Bool) (bits : Nat)
    (domain : BitVec 8) : Structures_A.kernel_object :=
  match type with
  | .TCBObject =>
    .TCB { Structures_A.default_tcb domain with tcb_arch := ⟨newContext, false, ()⟩ }
  | _ => Retype_A.default_object type device bits domain

def obj_bits_api (type : Structures_A.apiobject_type) (bits : Nat) : Nat :=
  match type with
  | .NotificationObject => 6
  | _ => Retype_A.obj_bits_api type bits

/-- Extend the checked base decoder with FL4's architecture-relative object codes. -/
def decodeObjectType (n : Nat) : Option Fl4Spec.AObjectType :=
  match n with
  | 7 => some .vcpuObj
  | 8 => some .eptPml4Obj
  | 9 => some .eptPdptObj
  | 10 => some .eptPdObj
  | 11 => some .eptPtObj
  | _ => (ArchDecode_A.arch_data_to_obj_type n).map embAObjectType

theorem decodeObjectType_common (n : Nat) (h : n ≤ 6) :
    (ArchDecode_A.arch_data_to_obj_type n).map embAObjectType = Fl4Spec.archDataToObjType n ∧
    decodeObjectType n = Fl4Spec.archDataToObjType n := by
  interval_cases n <;> simp [ArchDecode_A.arch_data_to_obj_type, holEq, holIf,
    HolNumeral.ofNatVal, HolOne.oneVal, HolZero.zeroVal, decodeObjectType, embAObjectType,
    Fl4Spec.archDataToObjType]

/-- Codes 7 through 11 are absent in the checked reference and admitted by FL4. -/
theorem decodeObjectType_codes7to11_delta (n : Nat) (lo : 7 ≤ n) (hi : n ≤ 11) :
    ArchDecode_A.arch_data_to_obj_type n = none ∧
    decodeObjectType n = Fl4Spec.archDataToObjType n ∧ Fl4Spec.archDataToObjType n ≠ none := by
  interval_cases n <;> simp [ArchDecode_A.arch_data_to_obj_type, holEq, holIf,
    HolNumeral.ofNatVal, HolOne.oneVal, HolZero.zeroVal, decodeObjectType,
    Fl4Spec.archDataToObjType]

def ipcBufferAddress (isReceiver : Bool) (buffer : BitVec 64) :
    Structures_A.cap → Option (BitVec 64)
  | .ArchObjectCap (.PageCap _ ptr rights _ size _) =>
    holIf (holDisj (holLe VMRights_A.vm_read_write rights)
      (holConj (holLe VMRights_A.vm_read_only rights) (holNot isReceiver)))
      (some (HolAdd.addVal ptr (holWordAnd buffer (holWordMask (MachineTypes.pageBitsForSize size)))))
      none
  | _ => none

/-- The buffer-frame slot is the only change in this definition. -/
def lookupIpcBufferAt {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (slot : Nat) (isReceiver : Bool) (thread : BitVec 64) :
    HolNonDet (Structures_A.state Z) (Option (BitVec 64)) :=
  holBind (KHeap_A.thread_get Structures_A.tcb_ext.tcb_ipc_buffer thread) fun buffer =>
    holBind (holReturn (thread, Structures_A.tcb_cnode_index slot)) fun cslot =>
      holBind (CSpaceAcc_A.get_cap cslot) fun cap => holReturn (ipcBufferAddress isReceiver buffer cap)

def lookupIpcBuffer {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z] :=
  lookupIpcBufferAt (Z := Z) 2

theorem lookupIpcBuffer_slot_delta {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (isReceiver : Bool) (thread : BitVec 64) :
    ArchVSpace_A.lookup_ipc_buffer (tv_z := Z) isReceiver thread =
      lookupIpcBufferAt 4 isReceiver thread ∧
    lookupIpcBuffer (Z := Z) isReceiver thread = lookupIpcBufferAt 2 isReceiver thread := by
  constructor
  · unfold ArchVSpace_A.lookup_ipc_buffer lookupIpcBufferAt
    congr
    funext buffer
    congr
    funext cslot
    congr
    funext cap
    cases cap with
    | ArchObjectCap arch =>
      cases arch with
      | PageCap =>
        simp only [Structures_A.case_cap, Arch_Structs_A.case_arch_cap, ipcBufferAddress]
        unfold holIf
        split <;> rfl
      | _ => rfl
    | _ => rfl
  · rfl

def reply_from_kernel {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (thread : BitVec 64) (x : BitVec 64 × List (BitVec 64)) :
    HolNonDet (Structures_A.state Z) Unit :=
  holCaseProd (fun msg_label msg =>
    holBind (lookupIpcBuffer true thread) fun ipc_buffer =>
      holBind (KHeap_A.as_user thread (MachineOps.setRegister Machine_A.badge_register 0))
        (holKBind (holBind (TcbAcc_A.set_mrs thread ipc_buffer msg) fun len =>
          TcbAcc_A.set_message_info thread (Structures_A.message_info.MI len 0 0 msg_label)))) x

/-- The retained X64 notification object uses five size bits. The FL4 MCS model uses six. -/
theorem notificationBits_delta :
    Arch_Structs_A.ntfn_bits = 5 ∧ Fl4Spec.ntfnBits = 6 :=
  ⟨rfl, rfl⟩

/-- The high ASID index widens by eight bits while the low index remains nine bits. -/
theorem asidWidths_delta :
    MiscMachine_A.asid_high_bits = 3 ∧ Fl4Spec.asidHighBits = 11 ∧
    MiscMachine_A.asid_low_bits = 9 ∧ Fl4Spec.asidLowBits = 9 ∧
    MiscMachine_A.asid_bits = 12 ∧ Fl4Spec.asidBits = 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The common platform retains the same 12-bit PCID field in CR3. -/
theorem cr3Mask_preserved :
    (ArchVSpace_A.cr3_addr_mask : BitVec 64) = Fl4Spec.cr3AddrMask :=
  rfl

/-- The port embeds the two-field HOL I/O capability with an empty VCPU owner. -/
theorem ioPortOwner_delta (first last : Fl4Spec.IoPort) :
    Rel.embArchCap (.IOPortCap first last) = .ioPortCap first last none :=
  rfl

/-- The reference TCB has no EPT slot. In the base embedding, the additional slot is empty. -/
theorem tcbEptSlot_delta (tcb : Structures_A.tcb) :
    Structures_A.tcb_cnode_map tcb (Structures_A.tcb_cnode_index 5) = none ∧
    Fl4Spec.tcbCnodeMap (Rel.embTcb tcb) (Fl4Spec.tcbCnodeIndex 5) = some .nullCap := by
  have h0 : Structures_A.tcb_cnode_index 5 ≠ Structures_A.tcb_cnode_index 0 := by decide
  have h1 : Structures_A.tcb_cnode_index 5 ≠ Structures_A.tcb_cnode_index 1 := by decide
  have h2 : Structures_A.tcb_cnode_index 5 ≠ Structures_A.tcb_cnode_index 2 := by decide
  have h3 : Structures_A.tcb_cnode_index 5 ≠ Structures_A.tcb_cnode_index 3 := by decide
  have h4 : Structures_A.tcb_cnode_index 5 ≠ Structures_A.tcb_cnode_index 4 := by decide
  constructor
  · simp [Structures_A.tcb_cnode_map, holFunUpd, Function.update,
      HolZero.zeroVal, HolOne.oneVal, HolNumeral.ofNatVal, h0, h1, h2, h3, h4]
  · simp [Fl4Spec.tcbCnodeMap, Rel.embTcb]

/-- Replace the legacy VM fault label and keep the upstream message payload and state. -/
def makeArchFaultMsg {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (fault : Machine_A.arch_fault) (thread : BitVec 64) :
    HolNonDet (Structures_A.state Z) (BitVec 64 × List (BitVec 64)) :=
  holBind (ArchFault_A.make_arch_fault_msg fault thread) fun msg => holReturn (6, msg.2)

theorem makeArchFaultMsg_delta {Z : Type} [Nonempty Z] [Deterministic_A.state_ext_class Z]
    (vaddr thread : BitVec 64) (words : List (BitVec 64)) :
    ArchFault_A.make_arch_fault_msg (tv_z := Z) (.VMFault vaddr words) thread =
      holBind (KHeap_A.as_user thread MachineOps.getRestartPC) (fun pc => holReturn (5, pc :: vaddr :: words)) ∧
    makeArchFaultMsg (Z := Z) (.VMFault vaddr words) thread =
      holBind (KHeap_A.as_user thread MachineOps.getRestartPC) (fun pc => holReturn (6, pc :: vaddr :: words)) := by
  constructor
  · rfl
  · funext state
    apply Prod.ext
    · ext ⟨msg, next⟩
      simp [makeArchFaultMsg, ArchFault_A.make_arch_fault_msg, holBind, holReturn, and_assoc,
        and_comm]
    · simp [makeArchFaultMsg, ArchFault_A.make_arch_fault_msg, holBind, holReturn]

/-- The pinned Rust build's single-domain configuration differs from the PC99 reference.
This comparison does not identify that build with the opaque Lean global. -/
theorem compiledNumDomains_delta (h : Fl4Spec.numDomains = 1) : ¬ Rel.ConfigRel := by
  intro cfg
  exact Nat.one_ne_zero (by
    have heq := cfg.numDomains_eq
    change Fl4Spec.numDomains = 16 at heq
    omega)

/-- Promote the native ASID table to the widened indexing used by FL4. -/
def widen_asid_table (table : BitVec 3 → Option (BitVec 64)) :
    BitVec 11 → Option (BitVec 64) :=
  fun i => if i.toNat < 8 then table (i.setWidth 3) else none

/-- l4v: Deterministic_A.free_asid_select over the widened ASID table. -/
def free_asid_select_p (table : BitVec 11 → Option (BitVec 64)) : BitVec 11 :=
  (holHd (holListFilter
    (holCaseProd fun i entry => holConj (holLe i (2 ^ (11 : Nat) - 1)) (holEq entry none))
    (holAssocs table))).1

/-- A full upstream ASID table has no free index. Its FL4 embedding still
has free indices in the widened range, beginning at high index eight. -/
theorem asidFreeIndex_delta (arch : Arch_Structs_A.arch_state) (platform : Fl4Spec.X64Platform)
    (hfull : ∀ i, arch.x64_asid_table i ≠ none) :
    HolNeg.negVal (holDom arch.x64_asid_table) = (∅ : Set (BitVec 3)) ∧
      (8 : Fl4Spec.AsidHighIndex) ∈ (Fl4Spec.dom (Rel.embArchState platform arch).x64AsidTable)ᶜ ∧
      ¬ Rel.BaseAsid ((Fl4Spec.ucast 64 (8 : Fl4Spec.AsidHighIndex)) <<< Fl4Spec.asidLowBits) := by
  refine ⟨?_, ?_, by change ¬(4096 : Nat) < 2 ^ 12; decide⟩
  · ext i
    change (¬ arch.x64_asid_table i ≠ none) ↔ i ∈ (∅ : Set (BitVec 3))
    simp [hfull]
  · change ¬(if (8 : Fl4Spec.AsidHighIndex).toNat < 8
      then arch.x64_asid_table ((8 : Fl4Spec.AsidHighIndex).setWidth 3) else none) ≠ none
    rw [ite_eq_right (by decide)]
    simp

/-- Extend the reference TCB slots with the empty EPT root of a base FL4 TCB. -/
def tcb_cnode_map (tcb : Structures_A.tcb) (index : Fl4Spec.CnodeIndex) : Option Structures_A.cap :=
  if index = Fl4Spec.tcbCnodeIndex 5 then some .NullCap
  else Structures_A.tcb_cnode_map tcb index

theorem patched_tcbCnodeMap_eq (tcb : Structures_A.tcb) (index : Fl4Spec.CnodeIndex) :
    Fl4Spec.tcbCnodeMap (embTcb tcb) index = (tcb_cnode_map tcb index).map embCap := by
  by_cases h : index = Fl4Spec.tcbCnodeIndex 5
  · subst index
    simp [tcb_cnode_map, Fl4Spec.tcbCnodeMap, embTcb, embCap, Function.update]
  · rw [tcb_cnode_map, ite_eq_right h]
    exact Equiv.Structures.tcbCnodeMap_eq_nonExt tcb index h

/-- Decode the FL4 ABI's positions into the labels shared with the reference. -/
def invocation_type (word : Fl4Spec.Data) : InvocationLabels_H.invocation_label :=
  match (Fl4Spec.InvocationLabel.fl4Numbering[Fl4Spec.dataToNat word]?).bind id with
  | some label => unembInvocationLabel label
  | none => .GenInvocationLabel .InvalidInvocation

private theorem fl4Numbering_at_fromEnum (label : Fl4Spec.InvocationLabel) :
    Fl4Spec.InvocationLabel.fl4Numbering[label.fromEnum]? = some (some label) := by
  cases label with
  | genInvocationLabel label => cases label <;> decide
  | archInvocationLabel label => cases label <;> decide

private theorem fl4Numbering_length : Fl4Spec.InvocationLabel.fl4Numbering.length = 72 := by decide

private theorem fl4Numbering_at
    (n : Nat) (h : n < 72) :
    ((Fl4Spec.InvocationLabel.fl4Numbering[n]?).bind id).all
      (fun label => decide (label.fromEnum = n)) = true := by
  have all : ∀ index < 72,
      ((Fl4Spec.InvocationLabel.fl4Numbering[index]?).bind id).all
        (fun label => decide (label.fromEnum = index)) = true := by decide
  exact all n h

theorem invocationType_equiv (word : Fl4Spec.Data) :
    embInvocationLabel (invocation_type word) = Fl4Spec.invocationType word := by
  unfold invocation_type Fl4Spec.invocationType
  by_cases h : ∃ label : Fl4Spec.InvocationLabel, label.fromEnum = Fl4Spec.dataToNat word
  · rw [ite_eq_left h]
    obtain ⟨label, hlabel⟩ := h
    unfold Fl4Spec.InvocationLabel.toEnum
    rw [← hlabel, fl4Numbering_at_fromEnum]
    exact embInvocationLabel_unemb label
  · rw [ite_eq_right h]
    split
    · rename_i label hl
      exfalso
      apply h
      refine ⟨label, ?_⟩
      by_cases hlt : Fl4Spec.dataToNat word < 72
      · have hn := fl4Numbering_at (Fl4Spec.dataToNat word) hlt
        rw [hl] at hn
        simpa using hn
      · rw [List.getElem?_eq_none (by rw [fl4Numbering_length]; omega)] at hl
        cases hl
    · rfl

private theorem holIndex_witness {α : Type} [Nonempty α] (xs : List α) (label : α)
    (h : label ∈ xs) : xs[holTheIndex xs label]? = some label := by
  induction xs with
  | nil => exact (List.not_mem_nil h).elim
  | cons head tail ih =>
    by_cases he : head = label
    · subst head
      simp [holTheIndex]
    · have ht : label ∈ tail := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      simp [holTheIndex, he, ih ht]

private theorem referenceLabel_mem (label : InvocationLabels_H.invocation_label) :
    label ∈ InvocationLabels_H.enum_invocation_label := by
  have h : embInvocationLabel label ∈ Fl4Spec.InvocationLabel.enum := by
    cases label with
    | GenInvocationLabel label => cases label <;> decide
    | ArchInvocationLabel label => cases label <;> decide
  rw [← invocationLabels_enum_eq] at h
  obtain ⟨someLabel, hmem, heq⟩ := List.mem_map.mp h
  exact embInvocationLabel_injective heq ▸ hmem

theorem invocationLabel_numbering_delta (label : InvocationLabels_H.invocation_label) :
    let upstream := BitVec.ofNat 64 (holFromEnum label)
    let abi := BitVec.ofNat 64 (embInvocationLabel label).fromEnum
    InvocationLabels_A.invocation_type upstream = label ∧
    invocation_type abi = label ∧
    Fl4Spec.invocationType abi = embInvocationLabel label := by
  have hi := holIndex_witness InvocationLabels_H.enum_invocation_label label (referenceLabel_mem label)
  have hindex : holFromEnum label < InvocationLabels_H.enum_invocation_label.length := by
    change holTheIndex InvocationLabels_H.enum_invocation_label label <
      InvocationLabels_H.enum_invocation_label.length
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hsz : InvocationLabels_H.enum_invocation_label.length = 59 := rfl
  have hH : Machine_A.data_to_nat (BitVec.ofNat 64 (holFromEnum label)) = holFromEnum label := by
    change holFromEnum label % 2 ^ 64 = holFromEnum label
    apply Nat.mod_eq_of_lt
    omega
  have hLBound : (embInvocationLabel label).fromEnum < 72 := by
    cases label with
    | GenInvocationLabel label => cases label <;> decide
    | ArchInvocationLabel label => cases label <;> decide
  have hL : Fl4Spec.dataToNat (BitVec.ofNat 64 (embInvocationLabel label).fromEnum) =
      (embInvocationLabel label).fromEnum := by
    change (embInvocationLabel label).fromEnum % 2 ^ 64 = (embInvocationLabel label).fromEnum
    apply Nat.mod_eq_of_lt
    omega
  constructor
  · unfold InvocationLabels_A.invocation_type
    rw [hH]
    have hex : holEx (fun v : InvocationLabels_H.invocation_label =>
        holEq (holFromEnum v) (holFromEnum label)) = true :=
      (holEx_eq_true _).mpr ⟨label, (holEq_eq_true _ _).mpr rfl⟩
    rw [hex, holIf_true]
    unfold holToEnum holNth
    change holTheOpt InvocationLabels_H.enum_invocation_label[holTheIndex
      InvocationLabels_H.enum_invocation_label label]? = label
    rw [hi]
    rfl
  · constructor
    · unfold invocation_type
      rw [hL, fl4Numbering_at_fromEnum]
      exact unembInvocationLabel_emb label
    · rw [← invocationType_equiv]
      unfold invocation_type
      rw [hL, fl4Numbering_at_fromEnum]
      exact embInvocationLabel_unemb _

theorem cnodeRevoke_label_delta :
    InvocationLabels_A.invocation_type (18 : BitVec 64) = .GenInvocationLabel .CNodeRevoke ∧
    Fl4Spec.invocationType (25 : BitVec 64) = .genInvocationLabel .cnodeRevoke := by
  have h := invocationLabel_numbering_delta (.GenInvocationLabel .CNodeRevoke)
  have hidx : holFromEnum (InvocationLabels_H.invocation_label.GenInvocationLabel .CNodeRevoke) = 18 := by
    simp [holFromEnum, HolEnum.enumList, InvocationLabels_H.enum_invocation_label,
      InvocationLabels_H.enum_gen_invocation_labels, holListAppend, holListMap, holTheIndex]
  refine ⟨?_, h.2.2⟩
  change InvocationLabels_A.invocation_type (BitVec.ofNat 64 18) = _
  rw [← hidx]
  exact h.1


/-- The platform capability has no upstream state field. Take the FL4 platform
flag as an input and preserve the upstream program for supported page sizes. -/
def create_mapping_entries {ZH : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH]
    (hugePages : Bool) (base vptr : BitVec 64) (size : MachineTypes.vmpage_size)
    (rights : Set CapRights_A.rights) (attr : Set ArchVMAttributes_A.vm_attribute)
    (root : BitVec 64) :
    HolNonDet (Structures_A.state ZH)
      (Sum ExceptionTypes_A.syscall_error (Arch_Structs_A.vm_page_entry × BitVec 64)) :=
  match size with
  | .X64HugePage =>
    if hugePages then ArchVSpace_A.create_mapping_entries base vptr size rights attr root
    else holThrowError .IllegalOperation
  | _ => ArchVSpace_A.create_mapping_entries base vptr size rights attr root

/-- On a platform without 1 GiB pages, FL4 returns IllegalOperation without
walking the page tables. The original upstream function can return a mapping
when its PDPT lookup succeeds. -/
theorem hugePages_delta {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH]
    (sH sH' : Structures_A.state ZH) (sL : Fl4Spec.State ZL)
    (base vptr root slot : BitVec 64)
    (rightsH : Set CapRights_A.rights) (attrH : Set ArchVMAttributes_A.vm_attribute)
    (rightsL : Fl4Spec.VMRights) (attrL : Fl4Spec.VMAttributes)
    (hdisabled : sL.archState.x64Plat.hugePages = false)
    (hslot : (.inr slot, sH') ∈
      (Exceptions_A.lookup_error_on_failure false
        (ArchVSpaceAcc_A.lookup_pdpt_slot root vptr) sH).1) :
    (Sum.inr (.VMPDPTE (.HugePagePDPTE base (attrH \ ArchVSpace_A.attr_mask') rightsH), slot), sH') ∈
      (ArchVSpace_A.create_mapping_entries base vptr .X64HugePage rightsH attrH root sH).1 ∧
    create_mapping_entries false base vptr .X64HugePage rightsH attrH root sH =
      ({(.inl .IllegalOperation, sH)}, false) ∧
    (Fl4Spec.createMappingEntries base vptr .x64HugePage rightsL attrL root).run sL =
      ({(.error .illegalOperation, sL)}, False) := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [ArchVSpace_A.create_mapping_entries, holFunApp, holBindE, holBind]
    exact ⟨(.inr slot, sH'), hslot, by simp [holReturnOk, holReturn, HolSub.subVal]⟩
  · unfold Fl4Spec.createMappingEntries
    let next : Bool → Fl4Spec.SEMonad ZL (Fl4Spec.VMPageEntry × Fl4Spec.ObjRef) := fun huge => do
      Fl4Spec.NonDetE.unlessE huge (Fl4Spec.NonDetE.throwError .illegalOperation)
      let p ← Fl4Spec.lookupErrorOnFailure false (Fl4Spec.lookupPdptSlot root vptr)
      Fl4Spec.NonDetE.returnOk (.vmPDPTE (.hugePagePDPTE base (attrL \ Fl4Spec.attrMask') rightsL), p)
    have hnext (st : Fl4Spec.State ZL) : (next false).run st =
        ({(.error .illegalOperation, st)}, False) := by
      change Fl4Spec.NonDet.bind (Fl4Spec.NonDet.pure
        (.error Fl4Spec.SyscallError.illegalOperation : Except Fl4Spec.SyscallError Unit))
        (ExceptT.bindCont _) st = _
      simp [Fl4Spec.NonDet.bind, Fl4Spec.NonDet.pure, ExceptT.bindCont, Pure.pure]
    change Fl4Spec.NonDet.bind
      (Fl4Spec.NonDet.bind
        (Fl4Spec.NonDet.gets (fun s : Fl4Spec.State ZL => s.archState.x64Plat.hugePages))
        (fun huge => Fl4Spec.NonDet.pure (.ok huge)))
      (ExceptT.bindCont next) sL = _
    simp [Fl4Spec.NonDet.bind, Fl4Spec.NonDet.gets, Fl4Spec.NonDet.pure,
      ExceptT.bindCont, hdisabled]
    exact hnext sL

/-- A running VM skips the timeout-handler branch that unmodified upstream
takes after successful round-robin and timeout-handler reads. -/
theorem endTimeslice_runningVM_delta {ZH ZL : Type}
    [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [Fl4Spec.StateExt ZL]
    (sH : Structures_A.state ZH) (sL : Fl4Spec.State ZL)
    (hroundH : Sporadic_A.is_round_robin sH.cur_sc sH = ({(false, sH)}, false))
    (hvalid : Ipc_A.is_valid_timeout_handler sH.cur_thread sH = ({(true, sH)}, false))
    (hroundL : Fl4Spec.isRoundRobin sL.curSc sL = ({(false, sL)}, False))
    (hvm : Fl4Spec.getThreadState sL.curThread sL = ({(.runningVM, sL)}, False)) :
    Ipc_A.end_timeslice true sH =
      holBind (KHeap_A.get_sched_context sH.cur_sc) (fun sc =>
        Ipc_A.handle_timeout sH.cur_thread (.Timeout sc.sc_badge)) sH ∧
    Fl4Spec.endTimeslice true sL = (do
      let ready ← Fl4Spec.getScRefillReady sL.curSc
      let sufficient ← Fl4Spec.getScRefillSufficient sL.curSc 0
      if ready ∧ sufficient then Fl4Spec.tcbSchedAction Fl4Spec.tcbSchedAppend sL.curThread
      else Fl4Spec.postpone sL.curSc) sL := by
  constructor
  · unfold Ipc_A.end_timeslice
    rw [hol_bind_singleton_at _ (show holGets _ sH = _ from rfl),
      hol_bind_singleton_at _ hroundH,
      hol_bind_singleton_at _ (show holGets _ sH = _ from rfl),
      hol_bind_singleton_at _ hvalid]
    rfl
  · unfold Fl4Spec.endTimeslice
    simp only [Bind.bind, nonDet_bind_gets_at]
    rw [nonDet_bind_singleton_at _ hroundL, nonDet_bind_gets_at,
      nonDet_bind_singleton_at _ hvm]
    simp only [↓reduceIte]
    change Fl4Spec.NonDet.bind (Fl4Spec.NonDet.pure false) _ sL = _
    rw [nonDet_bind_singleton_at _ (show Fl4Spec.NonDet.pure false sL = _ from rfl)]
    simp only [Bool.false_eq_true, and_false, ↓reduceIte]


/-- The same finalization sequence returns a five-slot upstream TCB zombie
and a six-slot FL4 TCB zombie. The sixth slot holds the EPT root. -/
theorem finaliseTcbZombieSlots_delta {ZH ZL : Type}
    [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [Fl4Spec.StateExt ZL]
    (t : Fl4Spec.ObjRef) :
    CSpace_A.finalise_cap (tv_z := ZH) (.ThreadCap t) true =
      (holBind (IpcCancel_A.unbind_notification t) fun _ =>
        holBind (SchedContext_A.unbind_from_sc t) fun _ =>
          holBind (SchedContext_A.suspend t) fun _ =>
            holBind (ArchVSpace_A.prepare_thread_delete t) fun _ =>
              holReturn (.Zombie t none 5, .NullCap)) ∧
    Fl4Spec.finaliseCap (Z := ZL) (.threadCap t) true = (do
      Fl4Spec.unbindNotification t
      Fl4Spec.unbindFromSc t
      Fl4Spec.suspend t
      Fl4Spec.prepareThreadDelete t
      pure (.zombie t none 6, .nullCap)) := by
  exact ⟨rfl, rfl⟩


/-- The original abstract reference fixes the maximum period at one hour.
The frozen FL4 specification reads its maximum period from the platform. -/
theorem maxPeriodUs_delta :
    Time.MAX_PERIOD_US = (3600000000 : BitVec 64) ∧
      Fl4Spec.MAX_PERIOD_US = Fl4Spec.timeConsts.maxPeriodUs :=
  ⟨rfl, rfl⟩


end

end L4vRefX64.Patched

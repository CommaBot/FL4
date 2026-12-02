/-
AArch64 address spaces: ASIDs and VMIDs, VSpace roots, unmapping, and the
arch parts of cap derivation and finalisation (MCS, hypervisor mode).

Ports, in theory order:
- `spec/abstract/AARCH64/ArchVSpace_A`;
- `spec/abstract/AARCH64/ArchCSpace_A`.

Written from the AARCH64 theories. Encodings: a reader-option function
`state ⇒ 'a option` is a `Lookup (State Z) α`; Isabelle's composition `f ∘
asid_pools_of` of a reader on a heap with the heap projection is written out
as `fun s => f (asidPoolsOf s)`. The `level_type` coercion is explicit
`levelType` (`Fl4SpecA64/PORTING.md`). The datatype discriminators of
`arch_cap` used here (`is_FrameCap`, `is_PageTableCap`, `is_SMCCap`, `is_SGISignalCap`) are
defined here.

Deviation (rt AARCH64 gap, PORTING.md): l4v `rt`'s AARCH64
`lookup_ipc_buffer` reads the non-MCS slot `tcb_cnode_index 4`, which in the
MCS TCB (`tcb_cnode_map`, C MCS `tcbBuffer = 2`) is the timeout handler; the
IPC frame cap is at `tcb_cnode_index 2`, which `lookupIpcBuffer` reads, as
RISCV64 and ARM `rt` do (the x86 port makes the same fix).
-/
import Fl4SpecA64.Retype
import Fl4SpecA64.AARCH64.VCPU

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

/-! ## Discriminators of `arch_cap` -/

/-- l4v: Arch_Structs_A.AARCH64_A.is_FrameCap (datatype discriminator). -/
def ArchCap.isFrameCap : ArchCap → Bool
  | .frameCap .. => true
  | .ext e => e.isFrame -- FL4 hook (generation 6): a Stage-2 frame cap is a frame
  | _ => false
/-- l4v: Arch_Structs_A.AARCH64_A.is_PageTableCap (datatype discriminator). -/
def ArchCap.isPageTableCap : ArchCap → Bool
  | .pageTableCap .. => true
  | _ => false
/-- l4v: Arch_Structs_A.AARCH64_A.is_SMCCap (datatype discriminator). -/
def ArchCap.isSMCCap : ArchCap → Bool
  | .smcCap _ => true
  | _ => false
/-- l4v: Arch_Structs_A.AARCH64_A.is_SGISignalCap (datatype discriminator). -/
def ArchCap.isSGISignalCap : ArchCap → Bool
  | .sgiSignalCap _ _ => true
  | _ => false

/-! ## ArchVSpace_A -/

section
variable {Z : Type} [StateExt Z]

/-- l4v: ArchVSpace_A.AARCH64_A.lookup_ipc_buffer: a thread's IPC buffer, if the
thread may read it (and, for a receiver, write it). Reads slot 2 (the IPC
frame), not l4v `rt`'s non-MCS slot 4 (module header). -/
def lookupIpcBuffer (isReceiver : Bool) (thread : ObjRef) : SMonad Z (Option ObjRef) := do
  let bufferPtr ← threadGet Tcb.tcbIpcBuffer thread
  let bufferFrameSlot ← pure (thread, tcbCnodeIndex 2)
  let bufferCap ← getCap bufferFrameSlot
  match bufferCap with
  | .archObjectCap (.frameCap p R vms false _) =>
      if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬isReceiver = true
      then return some (p + (bufferPtr &&& mask (pageBitsForSize vms)))
      else return none
  | _ => return none

end

/-- l4v: ArchVSpace_A.AARCH64_A.pool_for_asid. -/
def poolForAsid {Z : Type} (asid : Asid) : Lookup (State Z) ObjRef :=
  fun s => asidTable s (asidHighBitsOf asid)

/-- l4v: ArchVSpace_A.AARCH64_A.entry_for_pool. -/
def entryForPool (poolPtr : ObjRef) (asid : Asid) :
    Lookup (ObjRef → Option AsidPool) AsidPoolEntry := do
  let pool ← oapply poolPtr
  fun _ => pool (asidLowBitsOf asid)

/-- l4v: ArchVSpace_A.AARCH64_A.vspace_for_pool. -/
def vspaceForPool (poolPtr : ObjRef) (asid : Asid) : Lookup (ObjRef → Option AsidPool) ObjRef := do
  let entry ← entryForPool poolPtr asid
  Lookup.oreturn entry.apVspace

/-- l4v: ArchVSpace_A.AARCH64_A.entry_for_asid. -/
def entryForAsid {Z : Type} (asid : Asid) : Lookup (State Z) AsidPoolEntry := do
  let poolPtr ← poolForAsid asid
  fun s => entryForPool poolPtr asid (asidPoolsOf s)

section
variable {Z : Type} [StateExt Z]

/-- l4v: ArchVSpace_A.AARCH64_A.update_asid_pool_entry: update an entry in the
ASID map. -/
def updateAsidPoolEntry (f : AsidPoolEntry → Option AsidPoolEntry) (asid : Asid) :
    SMonad Z Unit := do
  let poolPtr ← NonDet.getsThe (poolForAsid asid)
  let pool ← getAsidPool poolPtr
  let idx ← pure (asidLowBitsOf asid)
  let entry ← NonDet.assertOpt (pool idx)
  setAsidPool poolPtr (Function.update pool idx (f entry))

end

/-- l4v: ArchVSpace_A.AARCH64_A.vspace_for_asid. -/
def vspaceForAsid {Z : Type} (asid : Asid) : Lookup (State Z) ObjRef := do
  Lookup.oassert (0 < asid)
  let entry ← entryForAsid asid
  Lookup.oreturn entry.apVspace

section
variable {Z : Type} [StateExt Z]

/-- l4v: ArchVSpace_A.AARCH64_A.find_vspace_for_asid: the top-level page table of
a virtual ASID. -/
def findVspaceForAsid (asid : Asid) : LFMonad Z ObjRef := do
  let vspaceOpt ← NonDetE.liftE (NonDet.gets (vspaceForAsid asid))
  let vspaceOpt ← NonDetE.liftE (NonDet.gets fun s : State Z => vspaceOpt.filter fun r => match s.kheap r with | some (.archObj (.ext _)) => false | _ => true) -- FL4 hook (generation 7): a Stage-2 / `ArmHighVSpace` root is no l4v VSpace (FL4 `find_asid`: `InvalidRoot`)
  NonDetE.throwOpt .invalidRoot vspaceOpt

/-- l4v: ArchVSpace_A.AARCH64_A.load_vmid. -/
def loadVmid (asid : Asid) : SMonad Z (Option Vmid) := do
  let asidMap ← NonDet.gets fun s : State Z => asidMap s
  return asidMap asid

/-- l4v: ArchVSpace_A.AARCH64_A.update_asid_map. -/
def updateAsidMap (asid : Asid) (vmidOpt : Option Vmid) : SMonad Z Unit := do
  let asidMap ← NonDet.gets fun s : State Z => asidMap s
  let asidMap' ← pure (Function.update asidMap asid vmidOpt)
  NonDet.modify fun s : State Z =>
    { s with archState := { s.archState with armAsidMap := asidMap' } }

/-- l4v: ArchVSpace_A.AARCH64_A.store_vmid: associate a VMID with an ASID. -/
def storeVmid (asid : Asid) (hwAsid : Vmid) : SMonad Z Unit := do
  updateAsidMap asid (some hwAsid)
  let vmidTable ← NonDet.gets fun s : State Z => s.archState.armVmidTable
  let vmidTable' ← pure (Function.update vmidTable hwAsid (some asid))
  NonDet.modify fun s : State Z =>
    { s with archState := { s.archState with armVmidTable := vmidTable' } }

/-- l4v: ArchVSpace_A.AARCH64_A.invalidate_tlb_by_asid: clear all TLB mappings
of this ASID. -/
def invalidateTlbByAsid (asid : Asid) : SMonad Z Unit := do
  let maybeVmid ← loadVmid asid
  match maybeVmid with
  | none => return ()
  | some vmid => doMachineOp (invalidateTranslationASID (ucast 64 vmid))

/-- l4v: ArchVSpace_A.AARCH64_A.invalidate_tlb_by_asid_va: clear the TLB mappings
of this ASID and virtual address. -/
def invalidateTlbByAsidVa (asid : Asid) (vaddr : VSpaceRef) : SMonad Z Unit := do
  let maybeVmid ← loadVmid asid
  match maybeVmid with
  | none => return ()
  | some vmid =>
      doMachineOp <| invalidateTranslationSingle <|
        (ucast 64 vmid <<< (wordBits - asidBits)) ||| (vaddr >>> pageBits)

/-- l4v: ArchVSpace_A.AARCH64_A.invalidate_asid: remove any mapping from this
virtual ASID to a VMID. -/
def invalidateAsid (asid : Asid) : SMonad Z Unit := updateAsidMap asid none

/-- l4v: ArchVSpace_A.AARCH64_A.invalidate_vmid_entry: remove any mapping from
this VMID to an ASID. -/
def invalidateVmidEntry (vmid : Vmid) : SMonad Z Unit := do
  let vmidTable ← NonDet.gets fun s : State Z => s.archState.armVmidTable
  let vmidTable' ← pure (Function.update vmidTable vmid none)
  NonDet.modify fun s : State Z =>
    { s with archState := { s.archState with armVmidTable := vmidTable' } }

/-- l4v: ArchVSpace_A.AARCH64_A.invalidate_asid_entry: remove the mappings in
either direction involving this ASID. -/
def invalidateAsidEntry (asid : Asid) : SMonad Z Unit := do
  let maybeVmid ← loadVmid asid
  NonDet.when (maybeVmid ≠ none) (invalidateVmidEntry (the maybeVmid))
  invalidateAsid asid

/-- l4v: ArchVSpace_A.AARCH64_A.find_free_vmid: a VMID not in use, if necessary
by reclaiming one assigned to an ASID. `maxBound` of the word type is
`BitVec.allOnes`. -/
def findFreeVmid : SMonad Z Vmid := do
  let vmidTable ← NonDet.gets fun s : State Z => s.archState.armVmidTable
  let nextVmid ← NonDet.gets fun s : State Z => s.archState.armNextVmid
  let maybeVmid ← pure <| List.find? (fun a => decide (vmidTable a = none))
    (uptoEnum nextVmid (BitVec.allOnes vmidLen) ++ (uptoEnum vmidMin nextVmid).dropLast)
  match maybeVmid with
  | some vmid => return vmid
  | none => do
      invalidateAsid (the (vmidTable nextVmid))
      doMachineOp (invalidateTranslationASID (ucast 64 nextVmid))
      invalidateVmidEntry nextVmid
      let nextVmid' ← pure (if nextVmid = BitVec.allOnes vmidLen then vmidMin else nextVmid + 1)
      NonDet.modify fun s : State Z =>
        { s with archState := { s.archState with armNextVmid := nextVmid' } }
      return nextVmid

/-- l4v: ArchVSpace_A.AARCH64_A.get_vmid: the VMID of an ASID, assigning one if
there is none. -/
def getVmid (asid : Asid) : SMonad Z Vmid := do
  let maybeVmid ← loadVmid asid
  match maybeVmid with
  | some vmid => return vmid
  | none => do
      let newHwAsid ← findFreeVmid
      storeVmid asid newHwAsid
      return newHwAsid

/-- l4v: ArchVSpace_A.AARCH64_A.handle_vm_fault: the VM fault message for a
thread's supervisor. With an active VCPU the address is translated by stage 1
(PAR address bits). 32 is the width of the FSR field in C's VMFault. -/
def handleVmFault (thread : ObjRef) (fault : VMFaultType) : FMonad Z Unit :=
  match fault with
  | .armDataAbort => do
      let addr ← NonDetE.liftE (doMachineOp getFAR)
      let fault ← NonDetE.liftE (doMachineOp getESR)
      let curV ← NonDetE.liftE (NonDet.gets fun s : State Z => s.archState.armCurrentVcpu)
      let addr ← if ∃ v, curV = some (v, true) then do -- VCPU active
          let parEl1Mask ← NonDetE.returnOk (0xfffffffff000 : Word)
          let addr' ← NonDetE.liftE (doMachineOp (addressTranslateS1 addr))
          NonDetE.returnOk ((addr' &&& parEl1Mask) ||| (addr &&& mask pageBits))
        else NonDetE.returnOk addr
      NonDetE.throwError (.archFault (.vmFault addr [0, fault &&& mask 32]))
  | .armPrefetchAbort => do
      let pc ← NonDetE.liftE (asUser thread getRestartPC)
      let fault ← NonDetE.liftE (doMachineOp getESR)
      let curV ← NonDetE.liftE (NonDet.gets fun s : State Z => s.archState.armCurrentVcpu)
      let pc ← if ∃ v, curV = some (v, true) then do -- VCPU active
          let parEl1Mask ← NonDetE.returnOk (0xfffffffff000 : Word)
          let pc' ← NonDetE.liftE (doMachineOp (addressTranslateS1 pc))
          NonDetE.returnOk ((pc' &&& parEl1Mask) ||| (pc &&& mask pageBits))
        else NonDetE.returnOk pc
      NonDetE.throwError (.archFault (.vmFault pc [1, fault &&& mask 32]))

/-- l4v: ArchVSpace_A.AARCH64_A.arm_context_switch: switch to an address space,
with the VMID of the ASID. -/
def armContextSwitch (vspace : ObjRef) (asid : Asid) : SMonad Z Unit := do
  let vmid ← getVmid asid
  doMachineOp (setVSpaceRoot (addrFromPPtr vspace) (ucast 64 vmid))

/-- l4v: ArchVSpace_A.AARCH64_A.set_global_user_vspace: switch to the global user
address space, with the reserved VMID. -/
def setGlobalUserVspace : SMonad Z Unit := do
  let global ← NonDet.gets fun s : State Z => s.archState.armUsGlobalVspace
  doMachineOp (setVSpaceRoot (addrFromKPPtr global) (ucast 64 vmidReserved))

/-- l4v: ArchVSpace_A.AARCH64_A.set_vm_root: switch into a thread's address
space, or the global one if it has none correctly configured. -/
def setVmRoot (tcb : ObjRef) : SMonad Z Unit := do
  let threadRootSlot ← pure (tcb, tcbCnodeIndex 1)
  let threadRoot ← getCap threadRootSlot
  NonDetE.catch
    (match threadRoot with
     | .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, _))) => do
         let pt' ← findVspaceForAsid asid
         NonDetE.whenE (pt ≠ pt') <| NonDetE.throwError .invalidRoot
         NonDetE.liftE (armContextSwitch pt asid)
     | _ => NonDetE.throwError .invalidRoot)
    (fun _ => setGlobalUserVspace)

/-- l4v: ArchVSpace_A.AARCH64_A.delete_asid_pool. -/
def deleteAsidPool (base : Asid) (ptr : ObjRef) : SMonad Z Unit := do
  NonDet.assert (asidLowBitsOf base = 0)
  let asidTable ← NonDet.gets fun s : State Z => asidTable s
  NonDet.when (asidTable (asidHighBitsOf base) = some ptr) do
    let pool ← getAsidPool ptr
    let _ ← NonDet.mapM (fun offset => NonDet.when (pool (ucast asidLowLen offset) ≠ none) do
        invalidateTlbByAsid (base + offset)
        invalidateAsidEntry (base + offset))
      (uptoEnum (0 : Asid) (mask asidLowBits))
    let asidTable' ← pure (Function.update asidTable (asidHighBitsOf base) none)
    NonDet.modify fun s : State Z =>
      { s with archState := { s.archState with armAsidTable := asidTable' } }
    let tcb ← NonDet.gets fun s : State Z => s.curThread
    setVmRoot tcb

/-- l4v: ArchVSpace_A.AARCH64_A.delete_asid. -/
def deleteAsid (asid : Asid) (pt : ObjRef) : SMonad Z Unit := do
  let poolPtrOp ← NonDet.gets (poolForAsid asid)
  match poolPtrOp with
  | none => return ()
  | some poolPtr => do
      let pool ← getAsidPool poolPtr
      NonDet.when (pool (asidLowBitsOf asid) = some (.asidPoolVSpace pt)) do
        invalidateTlbByAsid asid
        invalidateAsidEntry asid
        -- re-read here, because invalidate_asid_entry changes the ASID pool
        let pool ← getAsidPool poolPtr
        let pool' ← pure (Function.update pool (asidLowBitsOf asid) none)
        setAsidPool poolPtr pool'
        let tcb ← NonDet.gets fun s : State Z => s.curThread
        setVmRoot tcb

/-- l4v: ArchVSpace_A.AARCH64_A.unmap_page_table. -/
def unmapPageTable (asid : Asid) (vaddr : VSpaceRef) (pt : ObjRef) : SMonad Z Unit :=
  NonDetE.catch (do
      let topLevelPt ← findVspaceForAsid asid
      let (ptSlot, level) ← ptLookupFromLevel maxPtLevel topLevelPt vaddr pt
      NonDetE.liftE (storePte (levelType level) ptSlot .invalidPTE)
      NonDetE.liftE (doMachineOp (cleanByVA_PoU ptSlot (addrFromPPtr ptSlot)))
      NonDetE.liftE (invalidateTlbByAsid asid))
    (fun _ => return ())

end

/-- l4v: ArchVSpace_A.AARCH64_A.vs_lookup_table: look up an ASID and virtual
address down to `bot_level`; a table at the returned level (higher than
`bot_level` if the walk stopped early at a page or an invalid entry). -/
def vsLookupTable {Z : Type} (botLevel : VmLevel) (asid : Asid) (vptr : VSpaceRef) :
    Lookup (State Z) (VmLevel × ObjRef) := do
  let poolPtr ← poolForAsid asid
  if botLevel = asidPoolLevel then
    Lookup.oreturn (asidPoolLevel, poolPtr)
  else do
    let topLevelPt ← fun s => vspaceForPool poolPtr asid (asidPoolsOf s)
    fun s => ptWalk maxPtLevel botLevel topLevelPt vptr (ptesOf s)

/-- l4v: ArchVSpace_A.AARCH64_A.vs_lookup_slot: as `vs_lookup_table`, a slot in a
table at the returned level (the pool itself at `asid_pool_level`). -/
def vsLookupSlot {Z : Type} (botLevel : VmLevel) (asid : Asid) (vref : VSpaceRef) :
    Lookup (State Z) (VmLevel × ObjRef) := do
  let (level', table) ← vsLookupTable botLevel asid vref
  if level' = asidPoolLevel then
    Lookup.oreturn (level', table)
  else
    Lookup.oreturn (level', ptSlotOffset level' table vref)

section
variable {Z : Type} [StateExt Z]

/-- l4v: ArchVSpace_A.AARCH64_A.unmap_page: unmap a page if the mapping details
are still current. -/
def unmapPage (pgsz : VMPageSize) (asid : Asid) (vptr : VSpaceRef) (pptr : ObjRef) :
    SMonad Z Unit :=
  NonDetE.catch (do
      let topLevelPt ← findVspaceForAsid asid
      let (lev, slot) ← NonDetE.liftE
        (NonDet.getsThe fun s : State Z => ptLookupSlot topLevelPt vptr (ptesOf s))
      NonDetE.unlessE (ptBitsLeft lev = pageBitsForSize pgsz) <| NonDetE.throwError .invalidRoot
      let pte ← NonDetE.liftE (getPte (levelType lev) slot)
      NonDetE.unlessE (pte.isPagePTE = true ∧ pptrFromPte pte = pptr) <|
        NonDetE.throwError .invalidRoot
      NonDetE.liftE (storePte (levelType lev) slot .invalidPTE)
      NonDetE.liftE (doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot)))
      NonDetE.liftE (invalidateTlbByAsidVa asid vptr))
    (fun _ => return ())

/-- l4v: ArchVSpace_A.AARCH64_A.arch_derive_cap: page table caps cannot be copied
until they have an ASID and location. -/
def archDeriveCap (c : ArchCap) : SEMonad Z Cap :=
  match c with
  | .pageTableCap _ _ (some _) => NonDetE.returnOk (.archObjectCap c)
  | .pageTableCap _ _ none => NonDetE.throwError .illegalOperation
  | .frameCap r R sz dev _ => NonDetE.returnOk (.archObjectCap (.frameCap r R sz dev none))
  | .asidControlCap => NonDetE.returnOk (.archObjectCap c)
  | .asidPoolCap _ _ => NonDetE.returnOk (.archObjectCap c)
  | .vcpuCap _ => NonDetE.returnOk (.archObjectCap c)
  | .sgiSignalCap _ _ => NonDetE.returnOk (.archObjectCap c)
  | .smcCap _ => NonDetE.returnOk (.archObjectCap c)
  -- FL4 hook (no l4v case): FL4's `derive_cap` (a Stage-2 frame: an unmapped plain frame), l4v's page
  -- table rule (an unassigned Stage-2 VSpace or `ArmHighVSpace` cap cannot be copied)
  | .ext e => e.deriveWith (fun r R sz d => NonDetE.returnOk (.archObjectCap (.frameCap r R sz d none))) (NonDetE.returnOk (.archObjectCap c)) (NonDetE.throwError .illegalOperation)

end

/-- l4v: ArchVSpace_A.AARCH64_A.arch_update_cap_data: of the AArch64 caps only SMC
caps carry badge data. -/
def archUpdateCapData (preserve : Bool) (data : Data) (c : ArchCap) : Cap :=
  if c.isSMCCap then
    if ¬preserve = true ∧ c.acapSmcBadge = 0 then .archObjectCap (.smcCap data) else .nullCap
  else .archObjectCap c

section
variable {Z : Type} [StateExt Z]

/-- l4v: ArchVSpace_A.AARCH64_A.arch_finalise_cap: actions on finalisation of
AArch64 caps. -/
def archFinaliseCap (c : ArchCap) (x : Bool) : SMonad Z (Cap × Cap) :=
  match c, x with
  | .asidPoolCap ptr b, true => do
      deleteAsidPool b ptr
      return (.nullCap, .nullCap)
  | .pageTableCap ptr .vsRootPtT (some (a, _)), true => do
      deleteAsid a ptr
      return (.nullCap, .nullCap)
  | .pageTableCap ptr .normalPtT (some (a, v)), true => do
      unmapPageTable a v ptr
      return (.nullCap, .nullCap)
  | .frameCap ptr _ sz _ (some (a, v)), _ => do
      unmapPage sz a v ptr
      return (.nullCap, .nullCap)
  | .vcpuCap vcpuRef, true => do
      vcpuFinalise vcpuRef
      return (.nullCap, .nullCap)
  | .sgiSignalCap _ _, _ => return (.nullCap, .nullCap) -- nothing to do for SGISignalCap
  | _, _ => return (.nullCap, .nullCap)

end

/-- l4v: ArchVSpace_A.AARCH64_A.is_valid_vtable_root: a thread's address space cap
must be to a mapped top-level page table. -/
def isValidVtableRoot (c : Cap) : Bool :=
  match c with
  | .archObjectCap (.pageTableCap _ .vsRootPtT (some _)) => true
  | _ => false

section
variable {Z : Type} [StateExt Z]

/-- l4v: ArchVSpace_A.AARCH64_A.check_valid_ipc_buffer. -/
def checkValidIpcBuffer (vptr : VSpaceRef) (c : Cap) : SEMonad Z Unit :=
  match c with
  | .archObjectCap (.frameCap _ _ _ false _) =>
      NonDetE.whenE (¬isAligned vptr msgAlignBits) <| NonDetE.throwError .alignmentError
  | _ => NonDetE.throwError .illegalOperation

end

/-- l4v: ArchVSpace_A.AARCH64_A.in_user_frame: a pointer is inside a user frame
if its top bits point to a non-device data page. -/
def inUserFrame {Z : Type} (p : ObjRef) (s : State Z) : Prop :=
  ∃ sz, s.kheap (p &&& ~~~(mask (pageBitsForSize sz))) = some (.archObj (.dataPage false sz))

/-- l4v: ArchVSpace_A.AARCH64_A.prepare_thread_delete. -/
def prepareThreadDelete {Z : Type} [StateExt Z] (threadPtr : ObjRef) : SMonad Z Unit := do
  let tVcpu ← archThreadGet ArchTcb.tcbVcpu threadPtr
  match tVcpu with
  | some v => dissociateVcpuTcb v threadPtr
  | none => return ()
  fpuRelease threadPtr

/-! ## ArchCSpace_A -/

/-- l4v: ArchCSpace_A.AARCH64_A.cnode_guard_size_bits. -/
def cnodeGuardSizeBits : Nat := 6

/-- l4v: ArchCSpace_A.AARCH64_A.cnode_padding_bits. -/
def cnodePaddingBits : Nat := 0

/-- l4v: ArchCSpace_A.AARCH64_A.update_cnode_cap_data: the new guard size and
guard of a user request to modify a CNode cap. -/
def updateCnodeCapData (w : Data) : Nat × Data :=
  let guardBits := 58
  let guardSize' := unat ((w >>> cnodePaddingBits) &&& mask cnodeGuardSizeBits)
  let guard'' := (w >>> (cnodePaddingBits + cnodeGuardSizeBits)) &&& mask guardBits
  (guardSize', guard'')

/-- l4v: ArchCSpace_A.AARCH64_A.arch_is_physical: whether the cap is to a
physical object. -/
def archIsPhysical (cap : ArchCap) : Bool :=
  match cap with
  | .asidControlCap => false
  | .sgiSignalCap _ _ => false
  | .smcCap _ => false
  | _ => true

/-- l4v: ArchCSpace_A.AARCH64_A.arch_same_region_as: whether the second cap is to
the same object as, or an object inside the region of, the first. -/
def archSameRegionAs : ArchCap → ArchCap → Prop
  | .frameCap r _ sz _ _, c' =>
      c'.isFrameCap = true ∧
        (let r' := c'.acapObj
         let sz' := c'.acapFsize
         let topA := r + ((1 : Word) <<< pageBitsForSize sz) - 1
         let topB := r' + ((1 : Word) <<< pageBitsForSize sz') - 1
         r ≤ r' ∧ topA ≥ topB ∧ r' ≤ topB)
  | .pageTableCap r ptT _, c' => ∃ r' d', c' = .pageTableCap r' ptT d' ∧ r = r'
  | .asidControlCap, c' => c' = .asidControlCap
  | .asidPoolCap r _, c' => ∃ r' d', c' = .asidPoolCap r' d' ∧ r = r'
  | .vcpuCap r, c' => ∃ r', c' = .vcpuCap r' ∧ r = r'
  | .sgiSignalCap irq target, c' => c' = .sgiSignalCap irq target
  | .smcCap _, c' => c'.isSMCCap = true
  -- FL4 hook (no l4v case): FL4's `same_region_as`, a frame's region, a root's kind and object
  | .ext e, c' => e.sameRegionWith c'.isFrameCap c'.acapObj c'.acapFsize (∃ e', c' = .ext e' ∧ e.sameObject e')

/-- l4v: ArchCSpace_A.AARCH64_A.is_irq_control_descendant: whether the cap is a
descendant of the IRQ control cap. -/
def isIrqControlDescendant (acap : ArchCap) : Bool := acap.isSGISignalCap

/-- l4v: ArchCSpace_A.AARCH64_A.same_aobject_as: whether two arch caps are to the
same object. -/
def sameAobjectAs (cp cp' : ArchCap) : Prop :=
  match cp, cp' with
  | .frameCap ref _ sz dev _, .frameCap ref' _ sz' dev' _ =>
      (dev, ref, sz) = (dev', ref', sz') ∧ ref ≤ ref + 2 ^ pageBitsForSize sz - 1
  | .sgiSignalCap _ _, _ => False
  | .ext e, c' => e.sameAobjectWith c'.isFrameCap c'.acapObj c'.acapFsize (archCapIsDevice c') (archSameRegionAs cp cp') -- FL4 hook (generation 6)
  | _, _ => archSameRegionAs cp cp'

/-- l4v: ArchCSpace_A.AARCH64_A.arch_is_cap_revocable. -/
def archIsCapRevocable (newCap srcCap : Cap) : Prop :=
  match newCap with
  | .archObjectCap (.sgiSignalCap _ _) => srcCap = .irqControlCap
  | .archObjectCap (.smcCap badge) => badge ≠ srcCap.theArchCap.acapSmcBadge
  | _ => False

/-- l4v: ArchCSpace_A.AARCH64_A.should_be_arch_parent_of. -/
def shouldBeArchParentOf (acap acap' : ArchCap) (original' : Bool) : Prop :=
  (acap.isSGISignalCap = true → ¬original' = true) ∧
  (acap.isSMCCap = true → acap.acapSmcBadge ≠ 0 →
     acap'.acapSmcBadge = acap.acapSmcBadge ∧ ¬original' = true)

end

end Fl4SpecA64

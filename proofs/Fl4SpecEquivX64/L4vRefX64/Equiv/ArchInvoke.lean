import L4vRefX64.Equiv.ArchCap
import L4vRefX64.Equiv.CSpace
import L4vRefX64.Equiv.Hardware
import L4vRefX64.Equiv.VSpaceUnmap
import L4vRefX64.Equiv.Retype
import L4vRefX64.Spec.Arch_A

namespace L4vRefX64.Equiv.ArchInvoke

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.ArchCap L4vRefX64.Equiv.CSpace L4vRefX64.Equiv.Hardware
open L4vRefX64.Equiv.KHeap L4vRefX64.Equiv.VSpaceRoot L4vRefX64.Equiv.Retype
open L4vRefX64.Equiv.VSpaceAccess L4vRefX64.Equiv.VSpaceUnmap L4vRefX64.Equiv.Machine
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

private theorem portIn_equiv {mH : HolNonDet (MachineTypes.machine_state_ext Unit) Data}
    {mL : MachineMonad Data} (hm : MRel (MachineStateRel RestRel) Eq mH mL) :
    MRel SR Eq (Arch_A.port_in mH) (Fl4Spec.portIn mL) := by
  unfold Arch_A.port_in Fl4Spec.portIn
  refine mrel_bind (mrel_doMachineOp hm) fun wH wL hw => ?_
  subst hw
  exact mrel_return rfl

private theorem portOut_equiv {n : Nat} {fH : BitVec n → HolNonDet (MachineTypes.machine_state_ext Unit) Unit}
    {fL : BitVec n → MachineMonad Unit} (w : BitVec n)
    (hm : MRel (MachineStateRel RestRel) Eq (fH w) (fL w)) :
    MRel SR Eq (Arch_A.port_out fH w) (Fl4Spec.portOut fL w) :=
  mrel_kbind (mrel_doMachineOp hm) (mrel_return rfl)

theorem performIoPortInvocation_equiv (hop : OpaqueRel RestRel)
    (i : ArchInvocation_A.io_port_invocation) :
    MRel SR Eq (Arch_A.perform_io_port_invocation i) (Fl4Spec.performIoPortInvocation (embIoPortInv i)) := by
  obtain ⟨port, data⟩ := i
  cases data
  · exact portIn_equiv (in8_equiv hop port)
  · exact portIn_equiv (in16_equiv hop port)
  · exact portIn_equiv (in32_equiv hop port)
  · rename_i w
    exact portOut_equiv w (out8_equiv hop port w)
  · rename_i w
    exact portOut_equiv w (out16_equiv hop port w)
  · rename_i w
    exact portOut_equiv w (out32_equiv hop port w)

/-- l4v: Arch_A.X64_A.perform_ioport_control_invocation with the FL4 cap insertion. -/
def perform_ioport_control_invocation_p : ArchInvocation_A.io_port_control_invocation →
    HolNonDet (Structures_A.state ZH) Unit
  | .IOPortControlInvocation first last dest control =>
    let cap : Structures_A.cap := .ArchObjectCap (.IOPortCap first last)
    holBind (ArchIpcCancel_A.set_ioport_mask first last true) fun _ =>
      holBind (holReturn cap) fun _ =>
        cap_insert_p cap control dest

/-- [P] The destination admits capability insertion after the I/O mask is updated. -/
def IoportControlSafe (i : ArchInvocation_A.io_port_control_invocation) (s : Structures_A.state ZH) : Prop :=
  match i with
  | .IOPortControlInvocation first last dest control =>
    ∀ t, ((), t) ∈ (ArchIpcCancel_A.set_ioport_mask first last true s).1 →
      CapInsertSafe (.ArchObjectCap (.IOPortCap first last)) control dest t

theorem patched_performIoportControlInvocation_equiv (i : ArchInvocation_A.io_port_control_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hi : IoportControlSafe i sH) :
    MRelStep SR Eq (perform_ioport_control_invocation_p i sH)
      (Fl4Spec.performIoportControlInvocation (embIoPortControlInv i) sL) := by
  obtain ⟨first, last, dest, control⟩ := i
  unfold perform_ioport_control_invocation_p Fl4Spec.performIoportControlInvocation embIoPortControlInv
  refine mrelStep_bind_mem (setIoportMask_equiv first last true sH sL hs) fun u _ _ tH tL ht hmem => ?_
  cases u
  let cap : Structures_A.cap := .ArchObjectCap (.IOPortCap first last)
  refine mrelStep_bind_mem ((mrel_return (Ra := FunRel embCap) (aH := cap) rfl) tH tL ht)
    fun cH _ _ rH rL hr hread => ?_
  have hsame : rH = tH := by simpa [holReturn] using (Prod.mk.inj (Set.mem_singleton_iff.mp hread)).2
  subst rH
  exact patched_capInsert_equiv cap control dest hr (hi tH hmem)

theorem storeAsidPoolEntry_equiv (poolPtr : ObjRef) (asid : Asid) (root : Option ObjRef) :
    MRel SR Eq (Arch_A.store_asid_pool_entry poolPtr asid root) (Fl4Spec.storeAsidPoolEntry poolPtr asid root) := by
  unfold Arch_A.store_asid_pool_entry Fl4Spec.storeAsidPoolEntry
  refine mrel_bind (getAsidPool_equiv poolPtr) fun pH pL hp => ?_
  subst hp
  refine mrel_bind (mrel_return (Ra := Eq) (by
    rw [asidLowBitsOf_eq, holFunUpd_eq]
    funext index
    by_cases h : index = ArchVSpaceAcc_A.asid_low_bits_of asid
    · subst index
      simp
    · simp [Function.update, h])) fun tH tL ht => ?_
  subst ht
  exact setObject_equiv poolPtr (.ArchObj (.ASIDPool tH))

/-- l4v: Arch_A.X64_A.perform_asid_pool_invocation with patched CSlot access. -/
def perform_asid_pool_invocation_p : ArchInvocation_A.asid_pool_invocation →
    HolNonDet (Structures_A.state ZH) Unit
  | .Assign asid pool slot =>
    holBind (get_cap_p slot) fun
      | .ArchObjectCap (.PML4Cap root _) =>
        holBind (set_cap_p (.ArchObjectCap (.PML4Cap root (some asid))) slot) fun _ =>
          Arch_A.store_asid_pool_entry pool asid (some root)
      | _ => holFail

/-- [P] The reached PML4 cap is writable in the common CSlot layout. -/
def AsidPoolPerformSafe (i : ArchInvocation_A.asid_pool_invocation) (s : Structures_A.state ZH) : Prop :=
  match i with
  | .Assign asid _ slot =>
    ∀ root mapping t, (.ArchObjectCap (.PML4Cap root mapping), t) ∈ (get_cap_p slot s).1 →
      SetCapSafe (.ArchObjectCap (.PML4Cap root (some asid))) slot t

theorem patched_performAsidPoolInvocation_equiv (i : ArchInvocation_A.asid_pool_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hi : AsidPoolPerformSafe i sH) :
    MRelStep SR Eq (perform_asid_pool_invocation_p i sH)
      (Fl4Spec.performAsidPoolInvocation (embAsidPoolInv i) sL) := by
  obtain ⟨asid, pool, slot⟩ := i
  unfold perform_asid_pool_invocation_p Fl4Spec.performAsidPoolInvocation embAsidPoolInv
  refine mrelStep_bind_mem (patched_getCap_equiv slot sH sL hs) fun capH capL hcap tH tL ht hmem => ?_
  subst hcap
  cases capH with
  | ArchObjectCap arch =>
    cases arch with
    | PML4Cap root mapping =>
      refine mrelStep_bind_mem (patched_setCap_equiv_at _ slot ht (hi root mapping tH hmem))
        fun _ _ _ uH uL hu _ => ?_
      exact storeAsidPoolEntry_equiv pool asid (some root) uH uL hu
    | _ => exact mrel_fail tH tL ht
  | _ => exact mrel_fail tH tL ht

private def set_asid_table_entry (base : Asid) (frame : ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (holGets fun s => s.arch_state.x64_asid_table) fun table =>
    holBind (holReturn (Function.update table (ArchVSpaceAcc_A.asid_high_bits_of base) (some frame))) fun next =>
      holModify (Structures_A.abstract_state.arch_state_update
        (Arch_Structs_A.arch_state.x64_asid_table_update (fun _ => next)))

private theorem setAsidTableEntry_equiv (base : Asid) (frame : ObjRef) (hbase : BaseAsid base) :
    MRel SR Eq (set_asid_table_entry base frame)
      (do
        let table ← NonDet.gets fun s : State ZL => s.archState.x64AsidTable
        let next ← pure (Function.update table (Fl4Spec.asidHighBitsOf base) (some frame))
        NonDet.modify fun s => { s with archState := { s.archState with x64AsidTable := next } }) := by
  unfold set_asid_table_entry
  refine mrel_bind (Ra := fun tH tL => tL = Patched.widen_asid_table tH)
    (mrel_gets fun _ _ h => by rw [h.archState_eq]; rfl) fun tH tL ht => ?_
  subst tL
  refine mrel_bind (Ra := fun tH tL => tL = Patched.widen_asid_table tH) (mrel_return ?_) fun nH nL hn => ?_
  · rw [← asidHighBitsOf_cast base]
    exact widenAsidTable_update _ _ _ (asidHighBitsOf_lt base hbase)
  subst nL
  refine mrel_modify fun _ _ hs => ?_
  have harch := congrArg (fun ar : ArchState => { ar with x64AsidTable := Patched.widen_asid_table nH }) hs.archState_eq
  exact { hs with archState_eq := harch }

/-- l4v: Arch_A.X64_A.perform_asid_control_invocation with base-carrier retype and CSlot access. -/
def perform_asid_control_invocation_p : ArchInvocation_A.asid_control_invocation →
    HolNonDet (Structures_A.state ZH) Unit
  | .MakePool frame slot parent base =>
    holBind (Retype_A.delete_objects frame MachineTypes.pageBits) fun _ =>
      holBind (get_cap_p parent) fun cap =>
        holBind (set_cap_p (CSpace_A.max_free_index_update cap) parent) fun _ =>
          holBind (retype_region_p frame 1 0 (.ArchObject .ASIDPoolObj) false) fun _ =>
            holBind (cap_insert_p (.ArchObjectCap (.ASIDPoolCap frame base)) parent slot) fun _ =>
              holBind (holAssert (holEq (ArchVSpaceAcc_A.asid_low_bits_of base) 0)) fun _ =>
                set_asid_table_entry base frame

/-- [P] MakePool uses a common-range ASID base and the reached parent and destination admit writes. -/
def AsidControlPerformSafe (i : ArchInvocation_A.asid_control_invocation) (s : Structures_A.state ZH) : Prop :=
  match i with
  | .MakePool frame slot parent base =>
    BaseAsid base ∧
    ∀ t, ((), t) ∈ (Retype_A.delete_objects frame MachineTypes.pageBits s).1 →
      ∀ cap u, (cap, u) ∈ (get_cap_p parent t).1 →
        SetCapSafe (CSpace_A.max_free_index_update cap) parent u ∧
        ∀ v, ((), v) ∈ (set_cap_p (CSpace_A.max_free_index_update cap) parent u).1 →
          ∀ objects w, (objects, w) ∈ (retype_region_p frame 1 0 (.ArchObject .ASIDPoolObj) false v).1 →
            CapInsertSafe (.ArchObjectCap (.ASIDPoolCap frame base)) parent slot w

theorem patched_performAsidControlInvocation_equiv (hop : OpaqueRel RestRel)
    (i : ArchInvocation_A.asid_control_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hi : AsidControlPerformSafe i sH) :
    MRelStep SR Eq (perform_asid_control_invocation_p i sH)
      (Fl4Spec.performAsidControlInvocation (embAsidControlInv i) sL) := by
  obtain ⟨frame, slot, parent, base⟩ := i
  unfold perform_asid_control_invocation_p Fl4Spec.performAsidControlInvocation embAsidControlInv
  obtain ⟨hbase, hi⟩ := hi
  refine mrelStep_bind_mem (deleteObjects_equiv frame _ sH sL hs) fun a _ _ tH tL ht hmem => ?_
  cases a
  refine mrelStep_bind_mem (patched_getCap_equiv parent tH tL ht) fun capH capL hcap uH uL hu hread => ?_
  subst hcap
  obtain ⟨hwrite, hins⟩ := hi tH hmem capH uH hread
  rw [maxFreeIndexUpdate_eq]
  refine mrelStep_bind_mem (patched_setCap_equiv_at _ parent hu hwrite) fun b _ _ vH vL hv hw => ?_
  cases b
  refine mrelStep_bind_mem (patched_retypeRegion_equiv hop frame 1 0 (.ArchObject .ASIDPoolObj) false vH vL hv)
    fun objs _ _ wH wL hw' hobjects => ?_
  refine mrelStep_bind_mem (patched_capInsert_equiv _ parent slot hw' (hins vH hw objs wH hobjects))
    fun _ _ _ xH xL hx _ => ?_
  exact mrel_kbind (mrel_assert (by rw [asidLowBitsOf_eq, holEq_eq_true]))
    (setAsidTableEntry_equiv base frame hbase) xH xL hx

private def store_mapping_entry (entry : Arch_Structs_A.vm_page_entry) (target : ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  match entry with
  | .VMPTE pte => ArchVSpaceAcc_A.store_pte target pte
  | .VMPDE pde => ArchVSpaceAcc_A.store_pde target pde
  | .VMPDPTE pdpte => ArchVSpaceAcc_A.store_pdpte target pdpte

private theorem storeMappingEntry_equiv (entry : Arch_Structs_A.vm_page_entry) (target : ObjRef) :
    MRel SR Eq (store_mapping_entry entry target)
      (match embVMPageEntry entry with
      | .vmPTE pte => Fl4Spec.storePte target pte
      | .vmPDE pde => Fl4Spec.storePde target pde
      | .vmPDPTE pdpte => Fl4Spec.storePdpte target pdpte) := by
  cases entry
  · exact storePte_equiv _ _
  · exact storePde_equiv _ _
  · exact storePdpte_equiv _ _

private def perform_native_map {α : Type} (cap : Structures_A.cap) (slot : CslotPtr)
    (store : HolNonDet (Structures_A.state ZH) Unit) (asid : Option Asid)
    (after : Asid → HolNonDet (Structures_A.state ZH) α) :
    HolNonDet (Structures_A.state ZH) α :=
  holBind (set_cap_p cap slot) fun _ =>
    holBind store fun _ => holBind (asid.elim holFail holReturn) after

private theorem performNativeMap_equiv {α : Type} (cap : Structures_A.cap)
    (slot : CslotPtr) (asid : Option Asid)
    {storeH : HolNonDet (Structures_A.state ZH) Unit} {storeL : SMonad ZL Unit}
    {afterH : Asid → HolNonDet (Structures_A.state ZH) α} {afterL : Asid → SMonad ZL α}
    (hstore : MRel SR Eq storeH storeL) (hafter : ∀ a, MRel SR Eq (afterH a) (afterL a))
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hw : SetCapSafe cap slot sH) :
    MRelStep SR Eq (perform_native_map cap slot storeH asid afterH sH)
      ((do
        Fl4Spec.setCap (embCap cap) slot
        storeL
        let a ← asid.elim NonDet.fail NonDet.pure
        afterL a) sL) := by
  unfold perform_native_map
  refine mrelStep_bind_mem (patched_setCap_equiv_at cap slot hs hw) fun _ _ _ tH tL ht _ => ?_
  refine mrel_kbind hstore (mrel_bind (Rb := Eq) (Ra := Eq) ?_ ?_) tH tL ht
  · cases asid
    · exact mrel_fail
    · exact mrel_return rfl
  · intro a b hab
    subst hab
    exact hafter a

private theorem invalidateNativeMap_equiv (hop : OpaqueRel RestRel) (root : ObjRef) (a : Asid) :
    MRel SR Eq (ArchVSpace_A.invalidate_page_structure_cache_asid (Platform.addrFromPPtr root) a)
      (Fl4Spec.invalidatePageStructureCacheAsid (Fl4Spec.addrFromPPtr root) a) := by
  rw [addrFromPPtr_eq]
  exact invalidatePageStructureCacheAsid_equiv hop (Fl4Spec.addrFromPPtr root) a

/-- l4v: the PageMap branch of Arch_A.X64_A.perform_page_invocation, with base-slot writes. -/
def perform_page_map_p (cap : Structures_A.cap) (slot : CslotPtr)
    (entry : Arch_Structs_A.vm_page_entry) (target root : ObjRef) :
    HolNonDet (Structures_A.state ZH) (List Data) :=
  perform_native_map cap slot (store_mapping_entry entry target)
    (match cap with
    | .ArchObjectCap (.PageCap _ _ _ _ _ (some (asid, _))) => some asid
    | _ => none) fun a =>
      holBind (ArchVSpace_A.invalidate_page_structure_cache_asid (Platform.addrFromPPtr root) a)
        fun _ => holReturn []

/-- [P] The capability slot admits this mapping-capability write. -/
theorem patched_performPageMap_equiv (hop : OpaqueRel RestRel)
    (cap : Structures_A.cap) (slot : CslotPtr) (entry : Arch_Structs_A.vm_page_entry) (target root : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hw : SetCapSafe cap slot sH) :
    MRelStep SR Eq (perform_page_map_p cap slot entry target root sH)
      (Fl4Spec.performPageInvocation (embPageInv (.PageMap cap slot (entry, target) root)) sL) := by
  have hmap := performNativeMap_equiv cap slot
    (match cap with
    | .ArchObjectCap (.PageCap _ _ _ _ _ (some (asid, _))) => some asid
    | _ => none) (storeMappingEntry_equiv entry target)
    (fun a => mrel_kbind (invalidateNativeMap_equiv hop root a)
      (mrel_return (show ([] : List Data) = [] from rfl))) hs hw
  cases cap with
  | ArchObjectCap arch =>
    cases arch with
    | PageCap dev ptr rights mt size mapping =>
      cases mapping
      · cases entry <;> exact hmap
      · rename_i pair
        rcases pair with ⟨asid, addr⟩
        cases entry <;> exact hmap
    | _ => cases entry <;> exact hmap
  | _ => cases entry <;> exact hmap

/-- l4v: the PageTableMap branch of Arch_A.X64_A.perform_page_table_invocation, with base-slot writes. -/
def perform_page_table_map_p (cap : Structures_A.cap) (slot : CslotPtr)
    (entry : Arch_Structs_A.pde) (target root : ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  perform_native_map cap slot (ArchVSpaceAcc_A.store_pde target entry)
    (match cap with
    | .ArchObjectCap (.PageTableCap _ (some (asid, _))) => some asid
    | _ => none) (ArchVSpace_A.invalidate_page_structure_cache_asid (Platform.addrFromPPtr root))

/-- [P] The capability slot admits this mapping-capability write. -/
theorem patched_performPageTableMap_equiv (hop : OpaqueRel RestRel)
    (cap : Structures_A.cap) (slot : CslotPtr) (entry : Arch_Structs_A.pde) (target root : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hw : SetCapSafe cap slot sH) :
    MRelStep SR Eq (perform_page_table_map_p cap slot entry target root sH)
      (Fl4Spec.performPageTableInvocation (embPageTableInv (.PageTableMap cap slot entry target root)) sL) := by
  have hmap := performNativeMap_equiv cap slot
    (match cap with
    | .ArchObjectCap (.PageTableCap _ (some (asid, _))) => some asid
    | _ => none) (storePde_equiv target entry) (invalidateNativeMap_equiv hop root) hs hw
  cases cap with
  | ArchObjectCap arch =>
    cases arch with
    | PageTableCap obj mapping =>
      cases mapping
      · exact hmap
      · rename_i pair
        rcases pair with ⟨asid, addr⟩
        exact hmap
    | _ => exact hmap
  | _ => exact hmap

/-- l4v: the PageDirectoryMap branch of Arch_A.X64_A.perform_page_directory_invocation, with base-slot writes. -/
def perform_page_directory_map_p (cap : Structures_A.cap) (slot : CslotPtr)
    (entry : Arch_Structs_A.pdpte) (target root : ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  perform_native_map cap slot (ArchVSpaceAcc_A.store_pdpte target entry)
    (match cap with
    | .ArchObjectCap (.PageDirectoryCap _ (some (asid, _))) => some asid
    | _ => none) (ArchVSpace_A.invalidate_page_structure_cache_asid (Platform.addrFromPPtr root))

/-- [P] The capability slot admits this mapping-capability write. -/
theorem patched_performPageDirectoryMap_equiv (hop : OpaqueRel RestRel)
    (cap : Structures_A.cap) (slot : CslotPtr) (entry : Arch_Structs_A.pdpte) (target root : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hw : SetCapSafe cap slot sH) :
    MRelStep SR Eq (perform_page_directory_map_p cap slot entry target root sH)
      (Fl4Spec.performPageDirectoryInvocation (embPageDirectoryInv (.PageDirectoryMap cap slot entry target root)) sL) := by
  have hmap := performNativeMap_equiv cap slot
    (match cap with
    | .ArchObjectCap (.PageDirectoryCap _ (some (asid, _))) => some asid
    | _ => none) (storePdpte_equiv target entry) (invalidateNativeMap_equiv hop root) hs hw
  cases cap with
  | ArchObjectCap arch =>
    cases arch with
    | PageDirectoryCap obj mapping =>
      cases mapping
      · exact hmap
      · rename_i pair
        rcases pair with ⟨asid, addr⟩
        exact hmap
    | _ => exact hmap
  | _ => exact hmap

/-- l4v: the PDPTMap branch of Arch_A.X64_A.perform_pdpt_invocation, with base-slot writes. -/
def perform_pdpt_map_p (cap : Structures_A.cap) (slot : CslotPtr)
    (entry : Arch_Structs_A.pml4e) (target root : ObjRef) :
    HolNonDet (Structures_A.state ZH) Unit :=
  perform_native_map cap slot (ArchVSpaceAcc_A.store_pml4e target entry)
    (match cap with
    | .ArchObjectCap (.PDPointerTableCap _ (some (asid, _))) => some asid
    | _ => none) (ArchVSpace_A.invalidate_page_structure_cache_asid (Platform.addrFromPPtr root))

/-- [P] The capability slot admits this mapping-capability write. -/
theorem patched_performPdptMap_equiv (hop : OpaqueRel RestRel)
    (cap : Structures_A.cap) (slot : CslotPtr) (entry : Arch_Structs_A.pml4e) (target root : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hw : SetCapSafe cap slot sH) :
    MRelStep SR Eq (perform_pdpt_map_p cap slot entry target root sH)
      (Fl4Spec.performPdptInvocation (embPdptInv (.PDPTMap cap slot entry target root)) sL) := by
  have hmap := performNativeMap_equiv cap slot
    (match cap with
    | .ArchObjectCap (.PDPointerTableCap _ (some (asid, _))) => some asid
    | _ => none) (storePml4e_equiv target entry) (invalidateNativeMap_equiv hop root) hs hw
  cases cap with
  | ArchObjectCap arch =>
    cases arch with
    | PDPointerTableCap obj mapping =>
      cases mapping
      · exact hmap
      · rename_i pair
        rcases pair with ⟨asid, addr⟩
        exact hmap
    | _ => exact hmap
  | _ => exact hmap

private theorem nonDetBindAssoc {σ α β γ : Type} (m : NonDet σ α)
    (f : α → NonDet σ β) (g : β → NonDet σ γ) :
    NonDet.bind (NonDet.bind m f) g = NonDet.bind m (fun x => NonDet.bind (f x) g) := by
  funext s
  apply Prod.ext
  · ext pair
    simp only [NonDet.bind, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨x, hx, hy⟩, h⟩
      exact ⟨x, hx, y, hy, h⟩
    · rintro ⟨x, hx, y, hy, h⟩
      exact ⟨y, ⟨x, hx, hy⟩, h⟩
  · simp only [NonDet.bind, Set.mem_ofPred_eq]
    apply propext
    constructor
    · rintro ((hm | ⟨x, hx, hf⟩) | ⟨y, ⟨x, hx, hy⟩, hg⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨x, hx, Or.inl hf⟩
      · exact Or.inr ⟨x, hx, Or.inr ⟨y, hy, hg⟩⟩
    · rintro (hm | ⟨x, hx, hf | ⟨y, hy, hg⟩⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr ⟨x, hx, hf⟩)
      · exact Or.inr ⟨y, ⟨x, hx, hy⟩, hg⟩

private def clear_mapping_cap_p (slot : CslotPtr) (mt : Option MachineTypes.vmmap_type) :
    HolNonDet (Structures_A.state ZH) Unit :=
  holBind (get_cap_p slot) fun cap =>
    set_cap_p (.ArchObjectCap (ArchVSpace_A.update_map_data cap.the_arch_cap none mt)) slot

private def mappingCapSupported (cap : Structures_A.cap) (mt : Option MachineTypes.vmmap_type) : Prop :=
  match cap with
  | .ArchObjectCap (.PageCap ..) => mt.isSome = true
  | .ArchObjectCap (.PageTableCap ..) | .ArchObjectCap (.PageDirectoryCap ..)
  | .ArchObjectCap (.PDPointerTableCap ..) => True
  | _ => False

/-- [P] A successful slot read supplies a native mapping cap and permits its write-back. -/
def ClearMappingCapSafe (slot : CslotPtr) (mt : Option MachineTypes.vmmap_type)
    (s : Structures_A.state ZH) : Prop :=
  ∀ cap t, (cap, t) ∈ (get_cap_p slot s).1 →
    mappingCapSupported cap mt ∧
      SetCapSafe (.ArchObjectCap (ArchVSpace_A.update_map_data cap.the_arch_cap none mt)) slot t

private theorem updatedMapCap_eq (cap : Structures_A.cap) (mt : Option MachineTypes.vmmap_type)
    (h : mappingCapSupported cap mt) :
    embArchCap (ArchVSpace_A.update_map_data cap.the_arch_cap none mt) =
      Fl4Spec.updateMapData (embCap cap).theArchCap none (mt.map embVMMapType) := by
  cases cap <;> try contradiction
  rename_i arch
  cases arch <;> try contradiction
  case PageCap =>
    cases mt
    · contradiction
    · rfl
  all_goals rfl

private theorem clearMappingCap_equiv (slot : CslotPtr) (mt : Option MachineTypes.vmmap_type)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hc : ClearMappingCapSafe slot mt sH) :
    MRelStep SR Eq (clear_mapping_cap_p slot mt sH)
      ((do
        let arch ← NonDet.liftM Cap.theArchCap (Fl4Spec.getCap slot)
        Fl4Spec.setCap (.archObjectCap (Fl4Spec.updateMapData arch none
          (mt.map embVMMapType))) slot) sL) := by
  change MRelStep SR Eq _ (NonDet.bind (NonDet.liftM Cap.theArchCap (Fl4Spec.getCap slot))
    (fun arch => Fl4Spec.setCap (.archObjectCap (Fl4Spec.updateMapData arch none
      (mt.map embVMMapType))) slot) sL)
  rw [NonDet.liftM, nonDetBindAssoc]
  unfold clear_mapping_cap_p
  refine mrelStep_bind_mem (patched_getCap_equiv slot sH sL hs) fun capH capL hcap tH tL ht hread => ?_
  subst hcap
  rw [IpcCancel.nonDet_bind_pure_left]
  obtain ⟨hk, hw⟩ := hc capH tH hread
  have hset := patched_setCap_equiv_at _ slot ht hw
  change MRelStep SR Eq _ (Fl4Spec.setCap (.archObjectCap
    (embArchCap (ArchVSpace_A.update_map_data capH.the_arch_cap none mt))) slot tL) at hset
  rw [updatedMapCap_eq capH mt hk] at hset
  exact hset

private theorem clearMappingAfterPure_equiv (slot : CslotPtr) (mt : Option MachineTypes.vmmap_type)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hc : ∀ t, ((), t) ∈ (holReturn () sH).1 → ClearMappingCapSafe slot mt t) :
    MRelStep SR Eq (holBind (holReturn ()) (fun _ => clear_mapping_cap_p slot mt) sH)
      ((do
        let arch ← NonDet.liftM Cap.theArchCap (Fl4Spec.getCap slot)
        Fl4Spec.setCap (.archObjectCap (Fl4Spec.updateMapData arch none
          (mt.map embVMMapType))) slot) sL) := by
  rw [KHeap.holBind_return_left]
  exact clearMappingCap_equiv slot mt hs (hc sH (by simp [holReturn]))

private def mapped_page_unmap (size : MachineTypes.vmpage_size) (base : ObjRef)
    (mapping : Option (Asid × VSpaceRef)) : HolNonDet (Structures_A.state ZH) Unit :=
  mapping.elim (holReturn ()) fun (asid, addr) => ArchVSpace_A.unmap_page size asid addr base

/-- l4v: Arch_A.X64_A.perform_page_invocation_unmap with base-slot reads and writes. -/
def perform_page_invocation_unmap_p (cap : Arch_Structs_A.arch_cap) (slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  match cap with
  | .PageCap _ base _ _ size mapping =>
    holBind (mapped_page_unmap size base mapping) fun _ => clear_mapping_cap_p slot (some .VMNoMap)
  | _ => holFail

/-- [P] Frame unmapping admits the original ASID range and the reached cap update. -/
def PageUnmapSafe (cap : Arch_Structs_A.arch_cap) (slot : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  match cap with
  | .PageCap _ base _ _ size mapping =>
    (∀ asid addr, mapping = some (asid, addr) → BaseAsid asid) ∧
    ∀ t, ((), t) ∈ (mapped_page_unmap size base mapping s).1 → ClearMappingCapSafe slot (some .VMNoMap) t
  | _ => True

theorem patched_performPageInvocationUnmap_equiv (hop : OpaqueRel RestRel)
    (cap : Arch_Structs_A.arch_cap) (slot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) (hi : PageUnmapSafe cap slot sH) :
    MRelStep SR Eq (perform_page_invocation_unmap_p cap slot sH)
      (Fl4Spec.performPageInvocationUnmap (embArchCap cap) slot sL) := by
  cases cap <;> try exact mrel_fail sH sL hs
  case PageCap dev base rights mt size mapping =>
    obtain ⟨ha, hc⟩ := hi
    cases mapping with
    | none =>
      exact clearMappingAfterPure_equiv slot (some .VMNoMap) hs hc
    | some pair =>
      obtain ⟨asid, addr⟩ := pair
      refine mrelStep_bind_mem (unmapPage_equiv hop size asid addr base (ha asid addr rfl) hs hb)
        fun _ _ _ tH tL ht hm => ?_
      exact clearMappingCap_equiv slot (some .VMNoMap) ht (hc tH hm)

private def mapped_page_table_unmap (p : ObjRef) (mapping : Option (Asid × VSpaceRef)) :
    HolNonDet (Structures_A.state ZH) Unit :=
  mapping.elim (holReturn ()) fun (asid, addr) =>
    holBind (ArchVSpace_A.unmap_page_table asid addr p) fun _ =>
      holMapMx (fun slot => ArchVSpaceAcc_A.store_pte slot .InvalidPTE)
        (holUptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
          (p + ((1 : Word) <<< Arch_Structs_A.pt_bits) - 1))

/-- l4v: the PageTableUnmap branch of Arch_A.X64_A.perform_page_table_invocation. -/
def perform_page_table_unmap_p (cap : Structures_A.cap) (slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  match cap with
  | .ArchObjectCap (.PageTableCap p mapping) =>
    holBind (mapped_page_table_unmap p mapping) fun _ => clear_mapping_cap_p slot none
  | _ => holFail

/-- [P] Table unmapping admits the original ASID range and the reached cap update. -/
def PageTableUnmapSafe (cap : Structures_A.cap) (slot : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  match cap with
  | .ArchObjectCap (.PageTableCap p mapping) =>
    (∀ asid addr, mapping = some (asid, addr) → BaseAsid asid) ∧
    ∀ t, ((), t) ∈ (mapped_page_table_unmap p mapping s).1 → ClearMappingCapSafe slot none t
  | _ => True

theorem patched_performPageTableUnmap_equiv (hop : OpaqueRel RestRel)
    (cap : Structures_A.cap) (slot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) (hi : PageTableUnmapSafe cap slot sH) :
    MRelStep SR Eq (perform_page_table_unmap_p cap slot sH)
      (Fl4Spec.performPageTableInvocation (embPageTableInv (.PageTableUnmap cap slot)) sL) := by
  cases cap <;> try exact mrel_fail sH sL hs
  rename_i arch
  cases arch <;> try exact mrel_fail sH sL hs
  case PageTableCap p mapping =>
    obtain ⟨ha, hc⟩ := hi
    cases mapping with
    | none =>
      exact clearMappingAfterPure_equiv slot none hs hc
    | some pair =>
      obtain ⟨asid, addr⟩ := pair
      have hunmap := unmapPageTable_equiv hop asid addr p (ha asid addr rfl) hs hb
      have hclear : MRel SR Eq
          (holMapMx (fun target => ArchVSpaceAcc_A.store_pte target .InvalidPTE)
            (holUptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Arch_Structs_A.pt_bits) - 1)))
          (NonDet.mapMx (fun target => Fl4Spec.storePte target .invalidPTE)
            (Fl4Spec.uptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Fl4Spec.ptBits) - 1))) := by
        rw [holUptoEnumStep_eq]
        exact mrel_mapMx (Rb := Eq) (fun a _ hab =>
          hab ▸ storePte_equiv a .InvalidPTE) (listRel_eq _)
      have hprefix := mrelStep_bind_mem hunmap fun _ _ _ tH tL ht _ => hclear tH tL ht
      simp only [Fl4Spec.performPageTableInvocation, embPageTableInv, embCap, embArchCap,
        Bind.bind, Pure.pure, IpcCancel.nonDet_bind_pure_left]
      change MRelStep SR Eq _ (NonDet.bind (Fl4Spec.unmapPageTable asid addr p)
        (fun _ => NonDet.bind
          (NonDet.mapMx (fun target => Fl4Spec.storePte target .invalidPTE)
            (Fl4Spec.uptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Fl4Spec.ptBits) - 1)))
          (fun _ => do
            let arch ← NonDet.liftM Cap.theArchCap (Fl4Spec.getCap slot)
            Fl4Spec.setCap (.archObjectCap (Fl4Spec.updateMapData arch none none)) slot)) sL)
      rw [← nonDetBindAssoc]
      refine mrelStep_bind_mem hprefix fun _ _ _ tH tL ht hm => ?_
      exact clearMappingCap_equiv slot none ht (hc tH hm)

private def mapped_page_directory_unmap (p : ObjRef) (mapping : Option (Asid × VSpaceRef)) :
    HolNonDet (Structures_A.state ZH) Unit :=
  mapping.elim (holReturn ()) fun (asid, addr) =>
    holBind (ArchVSpace_A.unmap_pd asid addr p) fun _ =>
      holMapMx (fun slot => ArchVSpaceAcc_A.store_pde slot .InvalidPDE)
        (holUptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
          (p + ((1 : Word) <<< Arch_Structs_A.pd_bits) - 1))

/-- l4v: the PageDirectoryUnmap branch of Arch_A.X64_A.perform_page_directory_invocation. -/
def perform_page_directory_unmap_p (cap : Structures_A.cap) (slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  match cap with
  | .ArchObjectCap (.PageDirectoryCap p mapping) =>
    holBind (mapped_page_directory_unmap p mapping) fun _ => clear_mapping_cap_p slot none
  | _ => holFail

/-- [P] Table unmapping admits the original ASID range and the reached cap update. -/
def PageDirectoryUnmapSafe (cap : Structures_A.cap) (slot : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  match cap with
  | .ArchObjectCap (.PageDirectoryCap p mapping) =>
    (∀ asid addr, mapping = some (asid, addr) → BaseAsid asid) ∧
    ∀ t, ((), t) ∈ (mapped_page_directory_unmap p mapping s).1 → ClearMappingCapSafe slot none t
  | _ => True

theorem patched_performPageDirectoryUnmap_equiv (hop : OpaqueRel RestRel)
    (cap : Structures_A.cap) (slot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) (hi : PageDirectoryUnmapSafe cap slot sH) :
    MRelStep SR Eq (perform_page_directory_unmap_p cap slot sH)
      (Fl4Spec.performPageDirectoryInvocation (embPageDirectoryInv (.PageDirectoryUnmap cap slot)) sL) := by
  cases cap <;> try exact mrel_fail sH sL hs
  rename_i arch
  cases arch <;> try exact mrel_fail sH sL hs
  case PageDirectoryCap p mapping =>
    obtain ⟨ha, hc⟩ := hi
    cases mapping with
    | none =>
      exact clearMappingAfterPure_equiv slot none hs hc
    | some pair =>
      obtain ⟨asid, addr⟩ := pair
      have hunmap := unmapPd_equiv hop asid addr p (ha asid addr rfl) hs hb
      have hclear : MRel SR Eq
          (holMapMx (fun target => ArchVSpaceAcc_A.store_pde target .InvalidPDE)
            (holUptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Arch_Structs_A.pd_bits) - 1)))
          (NonDet.mapMx (fun target => Fl4Spec.storePde target .invalidPDE)
            (Fl4Spec.uptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Fl4Spec.pdBits) - 1))) := by
        rw [holUptoEnumStep_eq]
        exact mrel_mapMx (Rb := Eq) (fun a _ hab =>
          hab ▸ storePde_equiv a .InvalidPDE) (listRel_eq _)
      have hprefix := mrelStep_bind_mem hunmap fun _ _ _ tH tL ht _ => hclear tH tL ht
      simp only [Fl4Spec.performPageDirectoryInvocation, embPageDirectoryInv, embCap, embArchCap,
        Bind.bind, Pure.pure, IpcCancel.nonDet_bind_pure_left]
      change MRelStep SR Eq _ (NonDet.bind (Fl4Spec.unmapPd asid addr p)
        (fun _ => NonDet.bind
          (NonDet.mapMx (fun target => Fl4Spec.storePde target .invalidPDE)
            (Fl4Spec.uptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Fl4Spec.pdBits) - 1)))
          (fun _ => do
            let arch ← NonDet.liftM Cap.theArchCap (Fl4Spec.getCap slot)
            Fl4Spec.setCap (.archObjectCap (Fl4Spec.updateMapData arch none none)) slot)) sL)
      rw [← nonDetBindAssoc]
      refine mrelStep_bind_mem hprefix fun _ _ _ tH tL ht hm => ?_
      exact clearMappingCap_equiv slot none ht (hc tH hm)

private def mapped_pdpt_unmap (p : ObjRef) (mapping : Option (Asid × VSpaceRef)) :
    HolNonDet (Structures_A.state ZH) Unit :=
  mapping.elim (holReturn ()) fun (asid, addr) =>
    holBind (ArchVSpace_A.unmap_pdpt asid addr p) fun _ =>
      holMapMx (fun slot => ArchVSpaceAcc_A.store_pdpte slot .InvalidPDPTE)
        (holUptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
          (p + ((1 : Word) <<< Arch_Structs_A.pdpt_bits) - 1))

/-- l4v: the PDPTUnmap branch of Arch_A.X64_A.perform_pdpt_invocation. -/
def perform_pdpt_unmap_p (cap : Structures_A.cap) (slot : CslotPtr) :
    HolNonDet (Structures_A.state ZH) Unit :=
  match cap with
  | .ArchObjectCap (.PDPointerTableCap p mapping) =>
    holBind (mapped_pdpt_unmap p mapping) fun _ => clear_mapping_cap_p slot none
  | _ => holFail

/-- [P] Table unmapping admits the original ASID range and the reached cap update. -/
def PdptUnmapSafe (cap : Structures_A.cap) (slot : CslotPtr) (s : Structures_A.state ZH) : Prop :=
  match cap with
  | .ArchObjectCap (.PDPointerTableCap p mapping) =>
    (∀ asid addr, mapping = some (asid, addr) → BaseAsid asid) ∧
    ∀ t, ((), t) ∈ (mapped_pdpt_unmap p mapping s).1 → ClearMappingCapSafe slot none t
  | _ => True

theorem patched_performPdptUnmap_equiv (hop : OpaqueRel RestRel)
    (cap : Structures_A.cap) (slot : CslotPtr)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) (hi : PdptUnmapSafe cap slot sH) :
    MRelStep SR Eq (perform_pdpt_unmap_p cap slot sH)
      (Fl4Spec.performPdptInvocation (embPdptInv (.PDPTUnmap cap slot)) sL) := by
  cases cap <;> try exact mrel_fail sH sL hs
  rename_i arch
  cases arch <;> try exact mrel_fail sH sL hs
  case PDPointerTableCap p mapping =>
    obtain ⟨ha, hc⟩ := hi
    cases mapping with
    | none =>
      exact clearMappingAfterPure_equiv slot none hs hc
    | some pair =>
      obtain ⟨asid, addr⟩ := pair
      have hunmap := unmapPdpt_equiv hop asid addr p (ha asid addr rfl) hs hb
      have hclear : MRel SR Eq
          (holMapMx (fun target => ArchVSpaceAcc_A.store_pdpte target .InvalidPDPTE)
            (holUptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Arch_Structs_A.pdpt_bits) - 1)))
          (NonDet.mapMx (fun target => Fl4Spec.storePdpte target .invalidPDPTE)
            (Fl4Spec.uptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Fl4Spec.pdptBits) - 1))) := by
        rw [holUptoEnumStep_eq]
        exact mrel_mapMx (Rb := Eq) (fun a _ hab =>
          hab ▸ storePdpte_equiv a .InvalidPDPTE) (listRel_eq _)
      have hprefix := mrelStep_bind_mem hunmap fun _ _ _ tH tL ht _ => hclear tH tL ht
      simp only [Fl4Spec.performPdptInvocation, embPdptInv, embCap, embArchCap,
        Bind.bind, Pure.pure, IpcCancel.nonDet_bind_pure_left]
      change MRelStep SR Eq _ (NonDet.bind (Fl4Spec.unmapPdpt asid addr p)
        (fun _ => NonDet.bind
          (NonDet.mapMx (fun target => Fl4Spec.storePdpte target .invalidPDPTE)
            (Fl4Spec.uptoEnumStep p (p + ((1 : Word) <<< Fl4Spec.wordSizeBits))
              (p + ((1 : Word) <<< Fl4Spec.pdptBits) - 1)))
          (fun _ => do
            let arch ← NonDet.liftM Cap.theArchCap (Fl4Spec.getCap slot)
            Fl4Spec.setCap (.archObjectCap (Fl4Spec.updateMapData arch none none)) slot)) sL)
      rw [← nonDetBindAssoc]
      refine mrelStep_bind_mem hprefix fun _ _ _ tH tL ht hm => ?_
      exact clearMappingCap_equiv slot none ht (hc tH hm)

/-- l4v: Arch_A.X64_A.perform_page_invocation with related base-slot updates. -/
def perform_page_invocation_p : ArchInvocation_A.page_invocation →
    HolNonDet (Structures_A.state ZH) (List Data)
  | .PageMap cap slot (entry, target) root => perform_page_map_p cap slot entry target root
  | .PageUnmap cap slot =>
    match cap with
    | .PageCap _ _ _ mt _ mapping =>
      holBind (match mapping with
        | none => holReturn ()
        | some _ => match mt with
          | .VMVSpaceMap => perform_page_invocation_unmap_p cap slot
          | _ => holFail) fun _ => holReturn []
    | _ => holFail
  | .PageGetAddr ptr => holReturn [Platform.addrFromPPtr ptr]

/-- [P] Native frame invocations admit their actual writes and use ASIDs in the common range. -/
def PagePerformSafe (i : ArchInvocation_A.page_invocation) (s : Structures_A.state ZH) : Prop :=
  match i with
  | .PageMap cap slot _ _ => SetCapSafe cap slot s
  | .PageUnmap (.PageCap d p r .VMVSpaceMap sz (some a)) slot =>
    PageUnmapSafe (.PageCap d p r .VMVSpaceMap sz (some a)) slot s
  | _ => True

theorem patched_performPageInvocation_equiv (hop : OpaqueRel RestRel)
    (i : ArchInvocation_A.page_invocation) {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (hb : BaseCarriers sL) (hi : PagePerformSafe i sH) :
    MRelStep SR Eq (perform_page_invocation_p i sH) (Fl4Spec.performPageInvocation (embPageInv i) sL) := by
  cases i with
  | PageMap cap slot data root =>
    obtain ⟨entry, target⟩ := data
    exact patched_performPageMap_equiv hop cap slot entry target root hs hi
  | PageGetAddr ptr => exact mrel_return (show [Platform.addrFromPPtr ptr] = _ by rw [addrFromPPtr_eq]) sH sL hs
  | PageUnmap cap slot =>
    cases cap <;> try exact mrel_fail sH sL hs
    case PageCap dev base rights mt size mapping =>
      cases mapping with
      | none =>
        change MRelStep SR Eq (holBind (holReturn ()) (fun _ => holReturn []) sH) _
        rw [KHeap.holBind_return_left]
        exact mrel_return rfl sH sL hs
      | some pair =>
        obtain ⟨asid, addr⟩ := pair
        cases mt
        all_goals
          first
          | exact mrelStep_bind_mem
              (patched_performPageInvocationUnmap_equiv hop _ slot hs hb hi)
              (fun _ _ _ tH tL ht _ => mrel_return rfl tH tL ht)
          | exact mrel_kbind (Ra := Eq) mrel_fail (mrel_return (show ([] : List Data) = [] from rfl)) sH sL hs

private def arch_no_return_p (m : HolNonDet (Structures_A.state ZH) Unit) :
    HolNonDet (Structures_A.state ZH) (List Data) := holBind m fun _ => holReturn []

/-- l4v: Arch_A.X64_A.arch_perform_invocation with the checked base carriers. -/
def arch_perform_invocation_p (i : ArchInvocation_A.arch_invocation) :
    HolNonDet (Structures_A.state ZH) (Sum Unit (List Data)) :=
  holLiftE <| match i with
  | .InvokePageTable (.PageTableMap cap slot entry target root) =>
    arch_no_return_p (perform_page_table_map_p cap slot entry target root)
  | .InvokePageTable (.PageTableUnmap cap slot) => arch_no_return_p (perform_page_table_unmap_p cap slot)
  | .InvokePageDirectory (.PageDirectoryMap cap slot entry target root) =>
    arch_no_return_p (perform_page_directory_map_p cap slot entry target root)
  | .InvokePageDirectory (.PageDirectoryUnmap cap slot) =>
    arch_no_return_p (perform_page_directory_unmap_p cap slot)
  | .InvokePDPT (.PDPTMap cap slot entry target root) => arch_no_return_p (perform_pdpt_map_p cap slot entry target root)
  | .InvokePDPT (.PDPTUnmap cap slot) => arch_no_return_p (perform_pdpt_unmap_p cap slot)
  | .InvokePage oper => perform_page_invocation_p oper
  | .InvokeASIDControl oper => arch_no_return_p (perform_asid_control_invocation_p oper)
  | .InvokeASIDPool oper => arch_no_return_p (perform_asid_pool_invocation_p oper)
  | .InvokeIOPort oper => Arch_A.perform_io_port_invocation oper
  | .InvokeIOPortControl oper => arch_no_return_p (perform_ioport_control_invocation_p oper)

/-- [P] The selected architecture operation admits the native cap, ASID and retype carriers. -/
def ArchPerformSafe (i : ArchInvocation_A.arch_invocation) (s : Structures_A.state ZH) : Prop :=
  match i with
  | .InvokePageTable (.PageTableMap cap slot ..)
  | .InvokePageDirectory (.PageDirectoryMap cap slot ..)
  | .InvokePDPT (.PDPTMap cap slot ..) => SetCapSafe cap slot s
  | .InvokePageTable (.PageTableUnmap cap slot) => PageTableUnmapSafe cap slot s
  | .InvokePageDirectory (.PageDirectoryUnmap cap slot) => PageDirectoryUnmapSafe cap slot s
  | .InvokePDPT (.PDPTUnmap cap slot) => PdptUnmapSafe cap slot s
  | .InvokePage oper => PagePerformSafe oper s
  | .InvokeASIDControl oper => AsidControlPerformSafe oper s
  | .InvokeASIDPool oper => AsidPoolPerformSafe oper s
  | .InvokeIOPort _ => True
  | .InvokeIOPortControl oper => IoportControlSafe oper s

private theorem archNoReturn_equiv {mH : HolNonDet (Structures_A.state ZH) Unit}
    {mL : SMonad ZL Unit} {sH : Structures_A.state ZH} {sL : State ZL}
    (hm : MRelStep SR Eq (mH sH) (mL sL)) :
    MRelStep SR Eq (arch_no_return_p mH sH) (Fl4Spec.archNoReturn mL sL) :=
  mrelStep_bind_mem hm fun _ _ _ tH tL ht _ => mrel_return rfl tH tL ht

theorem patched_archPerformInvocation_equiv (hop : OpaqueRel RestRel) (i : ArchInvocation_A.arch_invocation)
    {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL) (hb : BaseCarriers sL)
    (hi : ArchPerformSafe i sH) :
    MRelStep SR (SumExceptRel Eq Eq) (arch_perform_invocation_p i sH)
      ((Fl4Spec.archPerformInvocation (embArchInv i)).run sL) := by
  cases i with
  | InvokePage oper => exact mrelStep_liftE (patched_performPageInvocation_equiv hop oper hs hb hi)
  | InvokePageTable oper =>
    cases oper
    · exact mrelStep_liftE (archNoReturn_equiv (patched_performPageTableMap_equiv hop _ _ _ _ _ hs hi))
    · exact mrelStep_liftE (archNoReturn_equiv (patched_performPageTableUnmap_equiv hop _ _ hs hb hi))
  | InvokePageDirectory oper =>
    cases oper
    · exact mrelStep_liftE (archNoReturn_equiv (patched_performPageDirectoryMap_equiv hop _ _ _ _ _ hs hi))
    · exact mrelStep_liftE (archNoReturn_equiv (patched_performPageDirectoryUnmap_equiv hop _ _ hs hb hi))
  | InvokePDPT oper =>
    cases oper
    · exact mrelStep_liftE (archNoReturn_equiv (patched_performPdptMap_equiv hop _ _ _ _ _ hs hi))
    · exact mrelStep_liftE (archNoReturn_equiv (patched_performPdptUnmap_equiv hop _ _ hs hb hi))
  | InvokeASIDControl oper =>
    exact mrelStep_liftE (archNoReturn_equiv (patched_performAsidControlInvocation_equiv hop oper hs hi))
  | InvokeASIDPool oper =>
    exact mrelStep_liftE (archNoReturn_equiv (patched_performAsidPoolInvocation_equiv oper hs hi))
  | InvokeIOPort oper => exact mrelStep_liftE (performIoPortInvocation_equiv hop oper sH sL hs)
  | InvokeIOPortControl oper =>
    exact mrelStep_liftE (archNoReturn_equiv (patched_performIoportControlInvocation_equiv oper hs hi))

end

end L4vRefX64.Equiv.ArchInvoke

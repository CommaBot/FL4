/-
AArch64 data types of the seL4 abstract specification (MCS, hypervisor mode).

Ports, in theory order:
- `spec/abstract/AARCH64/ArchVMAttributes_A`;
- `spec/design/skel/Structs_B` (Haskell `SEL4/Object/Structures.lhs`, only
  `TcbFlag`, `tcbFlagToWord`, `tcbFlagMask`; generic, a near-copy of the x86
  port's `Fl4Spec/X64/Structs.lean` section);
- `spec/design/skel/AARCH64/Arch_Structs_B` (Haskell
  `SEL4/Model/StateData/AARCH64.hs` `ArmVSpaceRegionUse`,
  `SEL4/API/Invocation/AARCH64.hs` `FlushType`,
  `SEL4/Object/Structures/AARCH64.hs` `parseTimeArg`,
  `SEL4/Machine/Hardware/AARCH64.hs` `timerPrecision`);
- `spec/abstract/AARCH64/Arch_Structs_A`.

The one change is the in-port `ext` hook (Fl4SpecA64/PORTING.md, "The
`ext` hook"): the constructors `ArchCap.ext`, `ArchKernelObj.ext`,
`AObjectType.ext`, `AAType.ext`, the field `Vcpu.vcpuExt`, and their arms
in the total data functions (`acap_obj`, `arch_obj_size`, `arch_kobj_size`,
`arch_default_cap`, `default_arch_object`, `aa_type`), and (generation 6) the
frame functions' arms for a Stage-2 frame cap (`acap_rights`, `acap_fsize`,
`acap_is_device`, `acap_map_data`, `update_map_data`, `arch_cap_is_device`,
`acap_rights_update`); payloads in `Ext/ArchTypes`.

Isabelle's `value_type`s whose size depends on `Kernel_Config` are `BitVec` /
`Fin` of the configuration-dependent length: `ppn` is `BitVec (ipaSize -
pageBits)`, `vm_level` is `Fin vmLevelCount` (4 or 5 levels; Isabelle numeral
types and `Fin` both have modular arithmetic). The coercion `level_type :
vm_level ⇒ pt_type` that Arch_Structs_A declares is not a Lean coercion: later
modules call `levelType` explicitly.
-/
import Fl4SpecA64.Types
import Fl4SpecA64.Ext.ArchTypes

namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

/-! ## ArchVMAttributes_A -/

/-- l4v: ArchVMAttributes_A.AARCH64_A.vm_attribute: attributes and non-seL4
rights the kernel uses on pages and page tables, including kernel-only ones. -/
inductive VMAttribute where
  | global
  | execute
  | device
deriving DecidableEq, Repr, Inhabited

/-- l4v: ArchVMAttributes_A.AARCH64_A.vm_attributes. -/
abbrev VMAttributes := Set VMAttribute

/-- l4v: ArchVMAttributes_A.AARCH64_A.arch_raw_vmattrs. -/
abbrev ArchRawVmattrs := Word

/-- l4v: ArchVMAttributes_A.AARCH64_A.attribs_from_word
(`{attr. ¬w!!0 ∧ attr = Device ∨ ¬w!!2 ∧ attr = Execute}`). -/
def attribsFromWord (w : Word) : VMAttributes :=
  {attr | (testBit w 0 = false ∧ attr = .device) ∨ (testBit w 2 = false ∧ attr = .execute)}

/-- l4v: ArchVMAttributes_A.AARCH64_A.attribs_to_word. -/
def attribsToWord (attribs : VMAttributes) : Word :=
  let V : Word := if VMAttribute.device ∈ attribs then 0 else 1
  let V' := if VMAttribute.execute ∈ attribs then V else V + 4
  V'

/-! ## Structs_B -/

/-- l4v: Structs_B.tcb_flag (Haskell `TcbFlag`). -/
inductive TcbFlag where
  | fpuDisabled
deriving DecidableEq, Repr, Inhabited

/-- l4v: Structs_B.tcbFlagToWord. -/
def tcbFlagToWord : TcbFlag → Word
  | .fpuDisabled => (1 : Word) <<< 0

/-- l4v: Structs_B.tcbFlagMask. -/
def tcbFlagMask : Word := if config_HAVE_FPU then tcbFlagToWord .fpuDisabled else 0

-- l4v Structs_B.ticks_len / ticks: see `Ticks` (Machine, from Time).

/-- l4v: Structs_B.timeArgLen. -/
def timeArgLen : Nat := 64 / 64

/-! ## Arch_Structs_B -/

/-- l4v: Arch_Structs_B.AARCH64_H.arm_vspace_region_use (Haskell
`ArmVSpaceRegionUse`). -/
inductive ArmVSpaceRegionUse where
  | armVSpaceUserRegion
  | armVSpaceInvalidRegion
  | armVSpaceKernelWindow
  | armVSpaceDeviceWindow
deriving DecidableEq, Repr, Inhabited

/-- l4v: Arch_Structs_B.AARCH64_H.flush_type (Haskell `FlushType`). -/
inductive FlushType where
  | clean
  | invalidate
  | cleanInvalidate
  | unify
deriving DecidableEq, Repr, Inhabited

/-- l4v: Arch_Structs_B.AARCH64_H.parseTimeArg (Haskell `fromIntegral (args !! i)`;
`Word` and `Time` are both 64-bit). -/
def parseTimeArg (i : Nat) (args : List Word) : Time := the args[i]?

/-- l4v: Arch_Structs_B.AARCH64_H.timerPrecision (Haskell `usToTicks 1`;
`usToTicks` is the abbreviation for `us_to_ticks`). -/
def timerPrecision : Word64 := usToTicks 1

/-! ## Arch_Structs_A -/

/-! ### Architecture-specific capabilities -/

/-- l4v: Arch_Structs_A.AARCH64_A.arch_cap: ASID pools and the ASID controller,
frames and page tables, VCPUs, software-generated interrupts and SMC calls. -/
inductive ArchCap where
  | asidPoolCap (acapObj : ObjRef) (acapAsidBase : Asid)
  | asidControlCap
  | frameCap (acapObj : ObjRef) (acapRights : CapRights) (acapFsize : VMPageSize)
      (acapIsDevice : Bool) (acapMapData : Option (Asid × VSpaceRef))
  | pageTableCap (acapObj : ObjRef) (acapPtType : PtType)
      (acapMapData : Option (Asid × VSpaceRef))
  | vcpuCap (acapObj : ObjRef)
  | sgiSignalCap (acapSgiIrq : SgiIrq) (acapSgiTarget : SgiTarget)
  | smcCap (acapSmcBadge : Word)
  /-- **FL4 hook** (PORTING.md, "The `ext` hook"): FL4's AArch64 caps
  (`Ext/ArchTypes`). -/
  | ext (c : ExtArchCap)
deriving Inhabited

/-- l4v: Arch_Structs_A.AARCH64_A.acap_obj (selector of four constructors). -/
def ArchCap.acapObj : ArchCap → ObjRef
  | .asidPoolCap p _ => p
  | .frameCap p _ _ _ _ => p
  | .pageTableCap p _ _ => p
  | .vcpuCap p => p
  | .ext c => c.objRef -- FL4 hook: the cap's object
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_asid_base (selector). -/
def ArchCap.acapAsidBase : ArchCap → Asid
  | .asidPoolCap _ b => b
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_rights (selector). -/
def ArchCap.acapRights : ArchCap → CapRights
  | .frameCap _ r _ _ _ => r
  | .ext e => e.rights -- FL4 hook (generation 6): a Stage-2 frame cap's rights
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_fsize (selector). -/
def ArchCap.acapFsize : ArchCap → VMPageSize
  | .frameCap _ _ sz _ _ => sz
  | .ext e => e.fsize -- FL4 hook (generation 6)
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_is_device (selector). -/
def ArchCap.acapIsDevice : ArchCap → Bool
  | .frameCap _ _ _ d _ => d
  | .ext e => e.acapIsDevice -- FL4 hook (generation 6)
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_map_data (selector of two constructors). -/
def ArchCap.acapMapData : ArchCap → Option (Asid × VSpaceRef)
  | .frameCap _ _ _ _ m => m
  | .pageTableCap _ _ m => m
  | .ext e => e.frameMapData -- FL4 hook (generation 6)
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_pt_type (selector). -/
def ArchCap.acapPtType : ArchCap → PtType
  | .pageTableCap _ t _ => t
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_sgi_irq (selector). -/
def ArchCap.acapSgiIrq : ArchCap → SgiIrq
  | .sgiSignalCap i _ => i
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_sgi_target (selector). -/
def ArchCap.acapSgiTarget : ArchCap → SgiTarget
  | .sgiSignalCap _ t => t
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.acap_smc_badge (selector). -/
def ArchCap.acapSmcBadge : ArchCap → Word
  | .smcCap b => b
  | _ => undefined

/-- l4v: Arch_Structs_A.AARCH64_A.update_map_data: the mapping data saved in a
frame or page table cap (nonexhaustive `case`). -/
def updateMapData (cap : ArchCap) (m : Option (Asid × VSpaceRef)) : ArchCap :=
  match cap with
  | .frameCap p R sz dev _ => .frameCap p R sz dev m
  | .pageTableCap p t _ => .pageTableCap p t m
  | .ext e => .ext (e.updateMapData m) -- FL4 hook (generation 6)
  | _ => undefined

/-! ### Page tables -/

/-- l4v: Arch_Structs_A.AARCH64_A.ppn_len (`value_type ppn_len = ipa_size - pageBits`). -/
abbrev ppnLen : Nat := ipaSize - pageBits
/-- l4v: Arch_Structs_A.AARCH64_A.ppn: the significant bits (from `ipa_size`
down to `pageBits`) of a next-level table's physical address. -/
abbrev Ppn := BitVec ppnLen

/-- l4v: Arch_Structs_A.AARCH64_A.pte. -/
inductive PTE where
  | invalidPTE
  | pagePTE (ptePageAddr : Paddr) (pteIsSmallPage : Bool) (pteAttr : VMAttributes)
      (pteRights : VMRights)
  | pageTablePTE (ptePpn : Ppn)
deriving Inhabited

/-- l4v: Arch_Structs_A.AARCH64_A.pte_page_addr (selector). -/
def PTE.ptePageAddr : PTE → Paddr
  | .pagePTE a _ _ _ => a
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.pte_is_small_page (selector). -/
def PTE.pteIsSmallPage : PTE → Bool
  | .pagePTE _ s _ _ => s
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.pte_attr (selector). -/
def PTE.pteAttr : PTE → VMAttributes
  | .pagePTE _ _ a _ => a
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.pte_rights (selector). -/
def PTE.pteRights : PTE → VMRights
  | .pagePTE _ _ _ r => r
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.pte_ppn (selector). -/
def PTE.ptePpn : PTE → Ppn
  | .pageTablePTE p => p
  | _ => undefined

/-- l4v: Arch_Structs_A.AARCH64_A.is_InvalidPTE (discriminator). -/
def PTE.isInvalidPTE : PTE → Bool
  | .invalidPTE => true
  | _ => false
/-- l4v: Arch_Structs_A.AARCH64_A.is_PagePTE (discriminator). -/
def PTE.isPagePTE : PTE → Bool
  | .pagePTE _ _ _ _ => true
  | _ => false
/-- l4v: Arch_Structs_A.AARCH64_A.is_PageTablePTE (discriminator). -/
def PTE.isPageTablePTE : PTE → Bool
  | .pageTablePTE _ => true
  | _ => false

/-- l4v: Arch_Structs_A.AARCH64_A.paddr_from_ppn. -/
def paddrFromPpn (addr : Ppn) : Paddr := ucast 64 addr <<< pageBits

/-- l4v: Arch_Structs_A.AARCH64_A.pte_base_addr. -/
def pteBaseAddr (pte : PTE) : Paddr :=
  if pte.isPageTablePTE then paddrFromPpn pte.ptePpn else pte.ptePageAddr

/-- l4v: Arch_Structs_A.AARCH64_A.ppn_from_pptr. -/
def ppnFromPptr (p : ObjRef) : Ppn := ucast ppnLen (addrFromPPtr p >>> pageBits)

/-- l4v: Arch_Structs_A.AARCH64_A.asid_pool_entry (`ASIDPoolVSpace ap_vspace`). -/
inductive AsidPoolEntry where
  | asidPoolVSpace (apVspace : ObjRef)
deriving DecidableEq, Repr, Inhabited

/-- l4v: Arch_Structs_A.AARCH64_A.ap_vspace (selector). -/
def AsidPoolEntry.apVspace : AsidPoolEntry → ObjRef
  | .asidPoolVSpace p => p

/-- l4v: Arch_Structs_A.AARCH64_A.asid_pool. -/
abbrev AsidPool := AsidLowIndex → Option AsidPoolEntry

/-- l4v: Arch_Structs_A.AARCH64_A.pt: a top-level (`VSRootPT`, `vs_index`
entries) or normal (`NormalPT`, `pt_index` entries) page table. -/
inductive PT where
  | vsRootPT (theVs : VsIndex → PTE)
  | normalPT (thePt : PtIndex → PTE)
deriving Inhabited

/-- l4v: Arch_Structs_A.AARCH64_A.the_vs (selector). -/
def PT.theVs : PT → VsIndex → PTE
  | .vsRootPT f => f
  | _ => undefined
/-- l4v: Arch_Structs_A.AARCH64_A.the_pt (selector). -/
def PT.thePt : PT → PtIndex → PTE
  | .normalPT f => f
  | _ => undefined

/-- l4v: Arch_Structs_A.AARCH64_A.pt_type (the function). -/
def ptType (pt : PT) : PtType :=
  match pt with
  | .vsRootPT _ => .vsRootPtT
  | .normalPT _ => .normalPtT

/-! ### VCPU -/

-- l4v Arch_Structs_A.AARCH64_A.virq: the same synonym as MachineTypes' (`Virq`).

/-- l4v: Arch_Structs_A.AARCH64_A.vcpu (`record vcpu = vcpu_state + vcpu_tcb
vcpu_vppi_masked`). -/
structure Vcpu extends VcpuState where
  vcpuTcb : Option ObjRef
  vcpuVppiMasked : VPPIEventIRQ → Bool
  /-- **FL4 hook** (PORTING.md, "The `ext` hook"): FL4's VCPU words
  (`Ext/ArchTypes`). -/
  vcpuExt : ExtVcpu

instance : Inhabited Vcpu :=
  ⟨{ toVcpuState := default, vcpuTcb := none, vcpuVppiMasked := fun _ => false,
     vcpuExt := ExtVcpu.blank }⟩

/-- l4v: Arch_Structs_A.AARCH64_A.vcpu_sctlr. -/
def vcpuSctlr (vcpu : Vcpu) : Word := vcpu.vcpuRegs .vcpuRegSCTLR

/-- l4v: Arch_Structs_A.AARCH64_A.default_gic_vcpu_interface (the one the
abstract spec uses; MachineTypes' is `MachineTypes.defaultGicVcpuInterface`). -/
def defaultGicVcpuInterface : GicVcpuInterface :=
  { vgicHcr := vgicHCREN ||| vgicHCRTALL0, vgicVmcr := 0, vgicApr := 0, vgicLr := fun _ => 0 }

/-- l4v: Arch_Structs_A.AARCH64_A.default_vcpu. -/
def defaultVcpu : Vcpu :=
  { vcpuVgic := defaultGicVcpuInterface,
    vcpuRegs := Function.update (fun _ => 0) .vcpuRegSCTLR sctlrEL1VM,
    vcpuTcb := none,
    vcpuVppiMasked := fun _ => false,
    vcpuExt := ExtVcpu.blank }

/-! ### Kernel objects -/

/-- l4v: Arch_Structs_A.AARCH64_A.arch_kernel_obj. -/
inductive ArchKernelObj where
  | asidPool (pool : AsidPool)
  | pageTable (pt : PT)
  | dataPage (isDevice : Bool) (size : VMPageSize)
  | vcpu (v : Vcpu)
  /-- **FL4 hook** (PORTING.md, "The `ext` hook"): FL4's AArch64 objects
  (`Ext/ArchTypes`). -/
  | ext (o : ExtArchObj PTE)
deriving Inhabited

/-- l4v: Arch_Structs_A.AARCH64_A.is_ASIDPool (`discs_sels`). -/
def ArchKernelObj.isAsidPool : ArchKernelObj → Bool
  | .asidPool _ => true
  | _ => false
/-- l4v: Arch_Structs_A.AARCH64_A.is_PageTable (`discs_sels`). -/
def ArchKernelObj.isPageTable : ArchKernelObj → Bool
  | .pageTable _ => true
  | _ => false
/-- l4v: Arch_Structs_A.AARCH64_A.is_DataPage (`discs_sels`). -/
def ArchKernelObj.isDataPage : ArchKernelObj → Bool
  | .dataPage _ _ => true
  | _ => false
/-- l4v: Arch_Structs_A.AARCH64_A.is_VCPU (`discs_sels`). -/
def ArchKernelObj.isVcpu : ArchKernelObj → Bool
  | .vcpu _ => true
  | _ => false

/-- l4v: Arch_Structs_A.AARCH64_A.asid_pool_of. -/
def asidPoolOf (ko : ArchKernelObj) : Option AsidPool :=
  match ko with
  | .asidPool pool => some pool
  | _ => none

/-- l4v: Arch_Structs_A.AARCH64_A.pt_of. -/
def ptOf (ko : ArchKernelObj) : Option PT :=
  match ko with
  | .pageTable pt => some pt
  | _ => none

/-- l4v: Arch_Structs_A.AARCH64_A.vcpu_of. -/
def vcpuOf (ko : ArchKernelObj) : Option Vcpu :=
  match ko with
  | .vcpu v => some v
  | _ => none

/-- l4v: Arch_Structs_A.AARCH64_A.pte_bits. -/
def pteBits : Nat := wordSizeBits

/-- l4v: Arch_Structs_A.AARCH64_A.table_size. -/
def tableSize (ptT : PtType) : Nat := ptTranslationBits ptT + pteBits

/-- l4v: Arch_Structs_A.AARCH64_A.pt_bits. -/
def ptBits (ptT : PtType) : Nat := tableSize ptT

/-- l4v: Arch_Structs_A.AARCH64_A.arch_obj_size. -/
def archObjSize : ArchCap → Nat
  | .asidPoolCap _ _ => pageBits
  | .asidControlCap => 0
  | .frameCap _ _ sz _ _ => pageBitsForSize sz
  | .pageTableCap _ ptT _ => tableSize ptT
  | .vcpuCap _ => vcpuBits
  | .sgiSignalCap _ _ => 0
  | .smcCap _ => 0
  | .ext c => c.objSize -- FL4 hook

/-- l4v: Arch_Structs_A.AARCH64_A.arch_cap_is_device. -/
def archCapIsDevice : ArchCap → Bool
  | .frameCap _ _ _ isDev _ => isDev
  | .ext e => e.isDevice -- FL4 hook (generation 6): a Stage-2 frame cap's device flag
  | _ => false

/-- l4v: Arch_Structs_A.AARCH64_A.arch_cap_badge: only SMC caps have a badge. -/
def archCapBadge (acap : ArchCap) : Option Word :=
  match acap with
  | .smcCap smcBadge => some smcBadge
  | _ => none

/-- l4v: Arch_Structs_A.AARCH64_A.cte_level_bits. -/
def cteLevelBits : Nat := 5
/-- l4v: Arch_Structs_A.AARCH64_A.tcb_bits. -/
def tcbBits : Nat := 11
/-- l4v: Arch_Structs_A.AARCH64_A.endpoint_bits. -/
def endpointBits : Nat := 4
/-- l4v: Arch_Structs_A.AARCH64_A.ntfn_bits. rt AARCH64 gap (PORTING.md, audit):
the AARCH64 theory still has the non-MCS value 5; this is the MCS value 6 (C
`libsel4/sel4_arch_include/aarch64/sel4/sel4_arch/constants.h`
`seL4_NotificationBits` with `CONFIG_KERNEL_MCS`; RISCV64 `rt` `ntfn_bits`;
fl4-abi `bits::NOTIFICATION`). -/
def ntfnBits : Nat := 6
/-- l4v: Arch_Structs_A.AARCH64_A.reply_bits. -/
def replyBits : Nat := 5
/-- l4v: Arch_Structs_A.AARCH64_A.untyped_min_bits. -/
def untypedMinBits : Nat := 4
/-- l4v: Arch_Structs_A.AARCH64_A.untyped_max_bits. -/
def untypedMaxBits : Nat := 47

/-- l4v: Arch_Structs_A.AARCH64_A.arch_kobj_size. -/
def archKobjSize : ArchKernelObj → Nat
  | .asidPool _ => pageBits
  | .pageTable pt => tableSize (ptType pt)
  | .dataPage _ sz => pageBitsForSize sz
  | .vcpu _ => vcpuBits
  | .ext o => o.objSize -- FL4 hook

/-- l4v: Arch_Structs_A.AARCH64_A.aobj_ref. -/
def aobjRef : ArchCap → Option ObjRef
  | .asidControlCap => none
  | .sgiSignalCap _ _ => none
  | .smcCap _ => none
  | c => some c.acapObj

/-- l4v: Arch_Structs_A.AARCH64_A.acap_rights_update. -/
def acapRightsUpdate (R : CapRights) (acap : ArchCap) : ArchCap :=
  match acap with
  | .frameCap ref _ sz dev as => .frameCap ref (validateVmRights R) sz dev as
  | .ext e => .ext (e.rightsUpdate R) -- FL4 hook (generation 6): FL4 masks a Stage-2 frame's rights too
  | _ => acap

/-! ### Object types and default objects -/

/-- l4v: Arch_Structs_A.AARCH64_A.aobject_type. `ASIDPoolObj` is used internally,
not on the API level. -/
inductive AObjectType where
  | smallPageObj
  | largePageObj
  | hugePageObj
  | pageTableObj
  | vspaceObj
  | asidPoolObj
  | vcpuObj
  /-- **FL4 hook** (PORTING.md, "The `ext` hook"): FL4's AArch64 object
  types 13 and 14 (`Ext/ArchTypes`). -/
  | ext (t : ExtAObjectType)
deriving DecidableEq, Repr, Inhabited

/-- l4v: Arch_Structs_A.AARCH64_A.arch_is_frame_type. -/
def archIsFrameType (aobj : AObjectType) : Bool :=
  match aobj with
  | .smallPageObj => true
  | .largePageObj => true
  | .hugePageObj => true
  | _ => false

/-- l4v: Arch_Structs_A.AARCH64_A.arch_default_cap. -/
def archDefaultCap (tp : AObjectType) (r : ObjRef) (_n : Nat) (dev : Bool) : ArchCap :=
  match tp with
  | .smallPageObj => .frameCap r vmReadWrite .armSmallPage dev none
  | .largePageObj => .frameCap r vmReadWrite .armLargePage dev none
  | .hugePageObj => .frameCap r vmReadWrite .armHugePage dev none
  | .pageTableObj => .pageTableCap r .normalPtT none
  | .vspaceObj => .pageTableCap r .vsRootPtT none
  | .vcpuObj => .vcpuCap r
  | .asidPoolObj => .asidPoolCap r 0 -- unused, but nicer properties when defined
  | .ext t => .ext (t.defaultCap r) -- FL4 hook

/-- l4v: Arch_Structs_A.AARCH64_A.default_arch_object. -/
def defaultArchObject (tp : AObjectType) (dev : Bool) (_n : Nat) : ArchKernelObj :=
  match tp with
  | .smallPageObj => .dataPage dev .armSmallPage
  | .largePageObj => .dataPage dev .armLargePage
  | .hugePageObj => .dataPage dev .armHugePage
  | .pageTableObj => .pageTable (.normalPT fun _ => .invalidPTE)
  | .vspaceObj => .pageTable (.vsRootPT fun _ => .invalidPTE)
  | .vcpuObj => .vcpu defaultVcpu
  | .asidPoolObj => .asidPool fun _ => none
  | .ext t => .ext (t.defaultObject .invalidPTE) -- FL4 hook

/-- l4v: Arch_Structs_A.AARCH64_A.arm_vspace_region_uses. -/
abbrev ArmVSpaceRegionUses := VSpaceRef → ArmVSpaceRegionUse

/-! ### Page-table levels -/

/-- The number of `vm_level`s: l4v `value_type vm_level = (if
config_ARM_PA_SIZE_BITS_40 then 4 else 5)`. Four page-table levels (three with
40-bit PAs) plus the ASID pool level. -/
def vmLevelCount : Nat := if config_ARM_PA_SIZE_BITS_40 then 4 else 5

instance : NeZero vmLevelCount := ⟨by unfold vmLevelCount; split <;> decide⟩

example : vmLevelCount = 5 := rfl
example : (Ppn : Type) = BitVec 32 := rfl

/-- l4v: Arch_Structs_A.AARCH64_A.vm_level: the levels of the virtual memory
tables, the ASID pool level highest, the bottom-level page tables (only
`InvalidPTE`s and `PagePTE`s) level 0. -/
abbrev VmLevel := Fin vmLevelCount

example : (VmLevel : Type) = Fin 5 := rfl

/-- l4v: Arch_Structs_A.AARCH64_A.asid_pool_level (`maxBound`). -/
def asidPoolLevel : VmLevel :=
  ⟨vmLevelCount - 1, by have := NeZero.ne vmLevelCount; omega⟩

/-- l4v: Arch_Structs_A.AARCH64_A.max_pt_level. -/
def maxPtLevel : VmLevel := asidPoolLevel - 1

/-- l4v: Arch_Structs_A.AARCH64_A.level_type (also an Isabelle coercion; see the
module header). -/
def levelType (level : VmLevel) : PtType :=
  if level = maxPtLevel then .vsRootPtT else .normalPtT

/-! ### Architecture-specific state -/

/-- l4v: Arch_Structs_A.AARCH64_A.arch_state. -/
structure ArchState where
  armAsidTable : AsidHighIndex → Option ObjRef
  armKernelVspace : ArmVSpaceRegionUses
  armAsidMap : Asid → Option Vmid
  armVmidTable : Vmid → Option Asid
  armNextVmid : Vmid
  armUsGlobalVspace : ObjRef
  armCurrentVcpu : Option (ObjRef × Bool)
  armGicvcpuNumlistregs : Nat
  armCurrentFpuOwner : Option ObjRef
deriving Inhabited

/-! ### Type declarations for invariant definitions -/

/-- l4v: Arch_Structs_A.AARCH64_A.aa_type (the datatype). -/
inductive AAType where
  | aASIDPool
  | aPageTable (aPtT : PtType)
  | aVCPU
  | aUserData (sz : VMPageSize)
  | aDeviceData (sz : VMPageSize)
  | ext (t : ExtAAType) -- FL4 hook (Ext/ArchTypes)
deriving DecidableEq, Repr, Inhabited

/-- l4v: Arch_Structs_A.AARCH64_A.a_pt_t (selector). -/
def AAType.aPtT : AAType → PtType
  | .aPageTable t => t
  | _ => undefined

/-- l4v: Arch_Structs_A.AARCH64_A.aa_type (the function). -/
def aaType (ao : ArchKernelObj) : AAType :=
  match ao with
  | .pageTable pt => .aPageTable (ptType pt)
  | .dataPage dev sz => if dev then .aDeviceData sz else .aUserData sz
  | .asidPool _ => .aASIDPool
  | .vcpu _ => .aVCPU
  | .ext o => .ext o.aaType -- FL4 hook (Ext/ArchTypes)

/-- l4v: Arch_Structs_A.AARCH64_A.badge_bits. -/
def badgeBits : Nat := 64

/-! ### Arch-specific TCB -/

/-- l4v: Arch_Structs_A.AARCH64_A.arch_tcb. `tcb_cur_fpu` is a ghost flag
recording whether the TCB is the current FPU owner. -/
structure ArchTcb where
  tcbContext : UserContext
  tcbVcpu : Option ObjRef
  tcbCurFpu : Bool
deriving Inhabited

/-- l4v: Arch_Structs_A.AARCH64_A.default_arch_tcb. -/
def defaultArchTcb : ArchTcb := { tcbContext := newContext, tcbVcpu := none, tcbCurFpu := false }

/-- l4v: Arch_Structs_A.AARCH64_A.arch_tcb_context_set. -/
def archTcbContextSet (uc : UserContext) (aTcb : ArchTcb) : ArchTcb :=
  { aTcb with tcbContext := uc }

/-- l4v: Arch_Structs_A.AARCH64_A.arch_tcb_context_get. -/
def archTcbContextGet (aTcb : ArchTcb) : UserContext := aTcb.tcbContext

/-- l4v: Arch_Structs_A.AARCH64_A.arch_tcb_set_registers. -/
def archTcbSetRegisters (regs : Register → Word) (aTcb : ArchTcb) : ArchTcb :=
  { aTcb with tcbContext := ⟨aTcb.tcbContext.userFpuState, regs⟩ }

/-- l4v: Arch_Structs_A.AARCH64_A.arch_tcb_get_registers. -/
def archTcbGetRegisters (aTcb : ArchTcb) : Register → Word := aTcb.tcbContext.userRegs

/-! ### Time -/

/-- l4v: Arch_Structs_A.AARCH64_A.parse_time_arg (`ucast (args ! i)`). Named
`parseTimeArgA` to keep it apart from Arch_Structs_B's `parseTimeArg`. -/
def parseTimeArgA (i : Nat) (args : List Word) : Time := ucast 64 (the args[i]?)

/-- l4v: Arch_Structs_A.AARCH64_A.words_from_time. -/
def wordsFromTime (t : Time) : List Word := [ucast 64 t]

end

end Fl4SpecA64

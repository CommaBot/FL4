/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **`ArmHighVSpace`**
and `seL4_TCB_SetHighVSpace`, an FL4 extension with no seL4 / l4v
counterpart (`crates/fl4-core/src/arch/aarch64/vspace.rs`, `arch/aarch64/tcb.rs`):
a per-thread TTBR1 (upper-half) EL0 window, usable without EL2.

The object (FL4's type 14, `bits::HIGH_VSPACE` = 13) is a pair of tables, the
TTBR1 level-0 table and the level-1 table its entry 511 points to; the
level-0 table is fixed at creation (`init_high_vspace`), so the state is the
level-1 table (`ExtArchObj.highVSpace`, `Ext/ArchTypes`), and FL4's walk of
the window starts there (`highGeom`: shifts 30, 21, 12; `lookup_pt_slot` from
level 0 always passes entry 511). The window is `HIGH_VSPACE_BASE ..<
HIGH_VSPACE_TOP` (level-1 entries 384..495).

* `ARMASIDPoolAssign` of an unassigned `ArmHighVSpace` cap: `Ext/Stage2`'s
  `decodeExtAsidPoolAssign` (FL4 tags the entry `ROOT_HIGH`; here the entry
  names the `ArmHighVSpace` object);
* `decodeHighPageMap`: `ARMPageMap` into it (`decode_high_page_map`: 4 KiB
  pages and 2 MiB / 1 GiB blocks within the window, made as in a VSpace);
* `decodeHighPageTableMap`: `ARMPageTableMap` into it
  (`map_high_page_table`: a level-2 or level-3 table within the window);
* `ARMPageUnmap` / `ARMPageTableUnmap` of what is mapped in it and its
  finalisation: `Ext/Stage2`'s `extUnmapPage` / `extUnmapTable` with
  `.high`, `Ext/Finalise`'s `fl4FinaliseCap`;
* `TCBSetHighVSpace(high_vspace)`: `decodeSetHighVSpace` /
  `invokeSetHighVSpace` (`decode_set_high_vspace`): a copy (`derive_cap`) of
  an assigned `ArmHighVSpace` cap whose ASID still names it, or with a null
  cap none, installed in the seventh TCB slot (`install_tcb_cap`, slot 6;
  `fl4InstallTcbCap`). Any other cap is `InvalidCapability 1`.

Not modelled (no abstract effect, as `Ext/Stage2`): the address-space switch
that installs the window (`set_vm_root`'s `Arch::set_high_vspace`, a TTBR1
register effect; it leaves the window out for a thread in `TS_RUNNING_VM`)
and the window's TLB invalidations for every ASID.

The ported modules are not changed.
-/
import Fl4SpecA64.Ext.Finalise

namespace Fl4SpecA64

open Fl4Spec

noncomputable section
open Classical

/-- FL4: the size in bits of an `ArmHighVSpace` (`bits::HIGH_VSPACE`). -/
def highVSpaceBits : Nat := extObjBits

/-- FL4: the lowest TTBR1 address an `ArmHighVSpace` maps
(`HIGH_VSPACE_BASE`). -/
def highVSpaceBase : Word := 0xffffffe000000000

/-- FL4: the end of the TTBR1 window of an `ArmHighVSpace`
(`HIGH_VSPACE_TOP`, exclusive). -/
def highVSpaceTop : Word := 0xfffffffc00000000

/-- The walk of the window, from its level-1 table. -/
def highGeom : ExtGeom := ExtRootKind.high.geom

section
variable {Z : Type} [StateExt Z]

/-- **`decode_high_page_map`** (`ARMPageMap` into an `ArmHighVSpace`; `vcap`
the extra cap). -/
def decodeHighPageMap (cte : CslotPtr) (frame : ArchCap) (vcap : Cap) (vaddr rightsMask attr : Data) :
    SEMonad Z ExtVSpaceInvocation :=
  match frame with
  | .frameCap p R pgsz dev mapped => do
    let (r, asid) ← checkExtRoot .high vcap 1
    checkVpAlignment pgsz vaddr
    match mapped with
    | some (asid', vaddr') => do
      NonDetE.whenE (asid' ≠ asid) <| NonDetE.throwError (.invalidCapability 1)
      NonDetE.whenE (vaddr' ≠ vaddr) <| NonDetE.throwError (.invalidArgument 0)
    | none => NonDetE.returnOk ()
    let last := vaddr + mask (pageBitsForSize pgsz)
    NonDetE.whenE (vaddr < highVSpaceBase ∨ last ≥ highVSpaceTop ∨ last < vaddr) <|
      NonDetE.throwError (.invalidArgument 0)
    let pos ← NonDetE.liftE <| NonDet.gets fun s : State Z => extLookupSlot s highGeom r vaddr
    NonDetE.unlessE (pos.shift = pageBitsForSize pgsz) <|
      NonDetE.throwError (.failedLookup false (.missingCapability pos.shift))
    let vm := maskVmRights R (dataToRights rightsMask)
    NonDetE.returnOk <| .map (.frameCap p R pgsz dev (some (asid, vaddr))) cte
      (makeUserPte (addrFromPPtr p) (attribsFromWord attr) vm R pgsz) pos.slot
  | _ => NonDetE.liftE NonDet.fail

/-- **`map_high_page_table`** (`ARMPageTableMap` into an `ArmHighVSpace`;
the table cap's own checks, done by the caller, come first). -/
def decodeHighPageTableMap (cte : CslotPtr) (ptCap : ArchCap) (vcap : Cap) (vaddr : Data) :
    SEMonad Z ExtVSpaceInvocation :=
  match ptCap with
  | .pageTableCap p t _ => do
    let (r, asid) ← checkExtRoot .high vcap 1
    NonDetE.whenE (vaddr < highVSpaceBase ∨ vaddr ≥ highVSpaceTop) <|
      NonDetE.throwError (.invalidArgument 0)
    let pos ← NonDetE.liftE <| NonDet.gets fun s : State Z => extLookupSlot s highGeom r vaddr
    let old ← NonDetE.liftE <| NonDet.gets fun s : State Z => pos.slot.read s
    NonDetE.whenE (pos.shift = pageBits ∨ old ≠ .invalidPTE) <| NonDetE.throwError .deleteFirst
    NonDetE.returnOk <| .map (.pageTableCap p t (some (asid, vaddr &&& ~~~(mask pos.shift)))) cte
      (.pageTablePTE (ppnFromPptr p)) pos.slot
  | _ => NonDetE.liftE NonDet.fail

/-- `TCBSetHighVSpace`'s invocation: the target, its cap slot, and the new
cap (null to unbind) with its source. -/
structure SetHighVSpaceInvocation where
  target : ObjRef
  slot : CslotPtr
  newCap : Cap
  srcSlot : CslotPtr
deriving Inhabited

/-- **`decode_set_high_vspace`** (module docstring). -/
def decodeSetHighVSpace (target : ObjRef) (slot : CslotPtr) (excaps : List (Cap × CslotPtr)) :
    SEMonad Z SetHighVSpaceInvocation :=
  match excaps with
  | [] => NonDetE.throwError .truncatedMessage
  | (c, src) :: _ =>
    match c with
    | .nullCap => NonDetE.returnOk ⟨target, slot, .nullCap, src⟩
    | .archObjectCap (.ext (.highVSpaceCap p (some asid))) => do
      let r ← NonDetE.liftE <| NonDetE.catch (do
          let r ← findExtRoot .high asid
          NonDetE.returnOk (some r))
        (fun _ => pure none)
      NonDetE.unlessE (r = some p) <| NonDetE.throwError (.invalidCapability 1)
      let derived ← deriveCap src c
      NonDetE.returnOk ⟨target, slot, derived, src⟩
    | _ => NonDetE.throwError (.invalidCapability 1)

/-- **`TCBSetHighVSpace`**: `install_tcb_cap` of the seventh slot. -/
def invokeSetHighVSpace (i : SetHighVSpaceInvocation) : PMonad Z Unit :=
  fl4InstallTcbCap i.target i.slot tcbHighVSpaceSlot (some (i.newCap, i.srcSlot))

end

end

end Fl4SpecA64

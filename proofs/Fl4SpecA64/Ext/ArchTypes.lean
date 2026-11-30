/-
FL4 differences (Fl4SpecA64/PORTING.md, "Ext boundary", "The `ext` hook"):
**the payloads of the in-port `ext` hook**, the data FL4's AArch64 kernel
adds to l4v's closed types. A leaf module (it imports only `Machine` and
`Types`), so that `AARCH64/Structs` and `Structures` can import it; the
layout of the x86 port's `Fl4Spec/Ext/VirtObj.lean`.

Each closed type of the port has **one** uniform hook, its sole in-port
change (PORTING.md, "The `ext` hook"):

| port type (l4v)                     | hook                            | payload          |
|-------------------------------------|---------------------------------|------------------|
| `ArchCap` (`arch_cap`)              | `| ext (c : ExtArchCap)`        | `ExtArchCap`     |
| `ArchKernelObj` (`arch_kernel_obj`) | `| ext (o : ExtArchObj PTE)`    | `ExtArchObj`     |
| `AObjectType` (`aobject_type`)      | `| ext (t : ExtAObjectType)`    | `ExtAObjectType` |
| `AAType` (`aa_type`)                | `| ext (t : ExtAAType)`         | `ExtAAType`      |
| `ThreadState` (`thread_state`)      | `| ext (st : ExtThreadState)`   | `ExtThreadState` |
| `Tcb` (`tcb`)                       | field `tcbExt : ExtTcb Cap`     | `ExtTcb`         |
| `Vcpu` (`vcpu`)                     | field `vcpuExt : ExtVcpu`       | `ExtVcpu`        |

The payloads (FL4's Rust: `crates/fl4-core/src/capability.rs`,
`arch/aarch64/{layout,objects,vspace,ept,vcpu}.rs`, `fl4_abi::consts`):

* `ExtArchCap`: `Cap::Ept { level: 0 }` (a Stage-2 VSpace, object type 13;
  FL4's AArch64 kernel makes no other level) and `Cap::HighVSpace` (an
  `ArmHighVSpace`, object type 14), each with its ASID once assigned
  (`mapped`, `asid`; the Stage-2 cap's `vaddr` is always 0);
* `ExtArchObj P` (P is the port's `PTE`, which this leaf cannot name): a
  Stage-2 root (`Stage2Root`, 8 KiB, `bits::STAGE2_VSPACE` = 13; the
  root table of the IPA walk: 1024 entries for a 40-bit IPA, the first 32
  or all 512 for 44 or 48 bits, `ept.rs` `geom`) and an `ArmHighVSpace`
  (8 KiB, `bits::HIGH_VSPACE` = 13): only its level-1 table's 512 entries
  are state, since its level-0 table is fixed at creation (entries 0..510
  the kernel's, entry 511 its own level-1 table; `vspace.rs`
  `init_high_vspace`). Stage-2 and high-window intermediate tables are the
  port's own `PageTable` objects (FL4 maps a `Cap::PageTable` into both);
  their entries are the port's `PTE`s, read as Stage-2 descriptors in a
  Stage-2 walk (`Ext/Stage2`);
* `ExtAObjectType`: FL4's object types 13 and 14;
* `ExtAAType`: the `aa_type` of the two FL4 objects (a Stage-2 root, an
  `ArmHighVSpace`);
* `ExtThreadState`: `TS_RUNNING_VM` (8), the state of a thread in an
  `ARMVCPURun` (`Ext/ARMVCPURun`);
* `ExtTcb C` (C is the port's `Cap`): the sixth and seventh TCB slots
  (`SLOT_EPT` = 5, `SLOT_HIGH_VSPACE` = 6) and the thread's running VCPU
  (`tl::RUN_VCPU`). FL4's AArch64 kernel writes slot 5 from no invocation
  (`TCBSetEPTRoot` is x86-only; a guest thread's Stage-2 root is its
  VSpace, slot 1, as in seL4's ARM hypervisor mode), so it stays null; it
  is still a slot of the TCB's CNode (deleted with the TCB);
* `ExtVcpu`: FL4's VCPU words beyond l4v's `vcpu` record (`vcpu.rs`'s 4
  KiB object: `OWNER_CPU`, `RUN_CALLER`, `RUN_OFFSET`, `RUN_OUT_MASK`, and
  the register file's FL4-only indices 25..63, `fl4_abi::consts::vcpu_reg`;
  indices 0..24 are l4v's `vcpureg`, held in l4v's `vcpu_regs`, and the
  VGIC words l4v has are l4v's `vcpu_vgic`; `Ext/ARMVCPURun` gives the
  64-register view).

The pure data functions of l4v that are total over the closed types (sizes,
references, default caps and objects, discriminations) get their `ext` arm
from the functions here (`ExtArchCap.objRef`, `ExtAObjectType.defaultCap`,
...), FL4's values; every operation's `ext` arm is l4v's "other" case or
the monad's failure (PORTING.md lists each).
-/
import Fl4SpecA64.Types

namespace Fl4SpecA64

open Fl4Spec

/-! ## Capabilities -/

/-- FL4: the AArch64 caps l4v's `arch_cap` does not have (module docstring). -/
inductive ExtArchCap where
  /-- `Cap::Ept { ptr, level: 0, mapped, asid }`: a Stage-2 VSpace. -/
  | stage2VSpaceCap (obj : ObjRef) (mapData : Option Asid)
  /-- `Cap::HighVSpace { ptr, mapped, asid }`: an `ArmHighVSpace`. -/
  | highVSpaceCap (obj : ObjRef) (mapData : Option Asid)
deriving DecidableEq, Repr, Inhabited

/-- The object of an FL4 cap (`Cap::ptr`). -/
def ExtArchCap.objRef : ExtArchCap → ObjRef
  | .stage2VSpaceCap p _ => p
  | .highVSpaceCap p _ => p

/-- The ASID an FL4 cap is assigned (`mapped`, `asid`). -/
def ExtArchCap.mapData : ExtArchCap → Option Asid
  | .stage2VSpaceCap _ m => m
  | .highVSpaceCap _ m => m

/-- The cap with another ASID assignment. -/
def ExtArchCap.withMapData (m : Option Asid) : ExtArchCap → ExtArchCap
  | .stage2VSpaceCap p _ => .stage2VSpaceCap p m
  | .highVSpaceCap p _ => .highVSpaceCap p m

/-- FL4: the object size of both (`objects.rs` `obj_bits`:
`bits::STAGE2_VSPACE` = `bits::HIGH_VSPACE` = 13). -/
def extObjBits : Nat := 13

/-- `arch_obj_size` of an FL4 cap. -/
def ExtArchCap.objSize (_c : ExtArchCap) : Nat := extObjBits

/-- `arch_same_region_as` / `same_aobject_as` of two FL4 caps
(`objects.rs` `same_region_as`: the same kind and object). -/
def ExtArchCap.sameObject : ExtArchCap → ExtArchCap → Prop
  | .stage2VSpaceCap p _, .stage2VSpaceCap p' _ => p = p'
  | .highVSpaceCap p _, .highVSpaceCap p' _ => p = p'
  | _, _ => False

/-! ## Objects -/

/-- FL4: the AArch64 objects l4v's `arch_kernel_obj` does not have (module
docstring); `P` is the port's `PTE`. -/
inductive ExtArchObj (P : Type) where
  /-- a Stage-2 root table (`ept.rs`; object type 13) -/
  | stage2Root (entries : Fin 1024 → P)
  /-- an `ArmHighVSpace`'s level-1 table (`vspace.rs`; object type 14) -/
  | highVSpace (l1 : Fin 512 → P)

instance {P : Type} [Inhabited P] : Inhabited (ExtArchObj P) := ⟨.stage2Root fun _ => default⟩

/-- `arch_kobj_size` of an FL4 object. -/
def ExtArchObj.objSize {P : Type} (_o : ExtArchObj P) : Nat := extObjBits

/-- FL4: the `aa_type` values of the FL4 objects l4v's `aa_type` does not
have, one per `ExtArchObj` kind, so that invariants can tell a Stage-2
root from an `ArmHighVSpace`. -/
inductive ExtAAType where
  /-- a Stage-2 root table -/
  | aStage2Root
  /-- an `ArmHighVSpace` -/
  | aHighVSpace
deriving DecidableEq, Repr, Inhabited

/-- `aa_type` of an FL4 object. -/
def ExtArchObj.aaType {P : Type} : ExtArchObj P → ExtAAType
  | .stage2Root _ => .aStage2Root
  | .highVSpace _ => .aHighVSpace

/-! ## Object types -/

/-- FL4: the AArch64 object types l4v's `aobject_type` does not have
(`fl4_abi::consts::object`). -/
inductive ExtAObjectType where
  /-- `seL4_ARM_Stage2VSpaceObject` (13) -/
  | stage2VSpaceObj
  /-- `seL4_ARM_HighVSpaceObject` (14) -/
  | highVSpaceObj
deriving DecidableEq, Repr, Inhabited

/-- FL4's object type number (`fl4_abi::consts::object`). -/
def ExtAObjectType.num : ExtAObjectType → Nat
  | .stage2VSpaceObj => 13
  | .highVSpaceObj => 14

/-- `arch_default_cap` of an FL4 object type (`arch/aarch64/objects.rs`
`create_cap`: unmapped). -/
def ExtAObjectType.defaultCap (t : ExtAObjectType) (r : ObjRef) : ExtArchCap :=
  match t with
  | .stage2VSpaceObj => .stage2VSpaceCap r none
  | .highVSpaceObj => .highVSpaceCap r none

/-- `default_arch_object` of an FL4 object type, given the invalid PTE: a
retyped Stage-2 root or high window maps nothing (FL4 zeroes it;
`init_high_vspace` writes only the fixed level-0 table). -/
def ExtAObjectType.defaultObject {P : Type} (inv : P) : ExtAObjectType → ExtArchObj P
  | .stage2VSpaceObj => .stage2Root fun _ => inv
  | .highVSpaceObj => .highVSpace fun _ => inv

/-! ## Thread states -/

/-- FL4: the AArch64 thread states l4v's `thread_state` does not have. -/
inductive ExtThreadState where
  /-- `TS_RUNNING_VM`: in an `ARMVCPURun`, running a VCPU's guest. -/
  | runningVM
deriving DecidableEq, Repr, Inhabited

/-- `runnable` of an FL4 thread state (`sched.rs` `is_runnable`: a thread
in `TS_RUNNING_VM` is scheduled, its guest runs on its time). -/
def ExtThreadState.runnable : ExtThreadState → Bool
  | .runningVM => true

/-! ## TCBs -/

/-- FL4: the TCB fields l4v's `tcb` does not have (module docstring); `C`
is the port's `Cap`. -/
structure ExtTcb (C : Type) where
  /-- the sixth slot (`SLOT_EPT` = 5) -/
  tcbStage2 : C
  /-- the seventh slot (`SLOT_HIGH_VSPACE` = 6): `TCBSetHighVSpace`'s cap -/
  tcbHighVSpace : C
  /-- `RUN_VCPU`: the VCPU this thread runs in an `ARMVCPURun` -/
  tcbRunVcpu : Option ObjRef
deriving Inhabited

/-- A new TCB's FL4 fields: empty slots, no run. -/
def ExtTcb.default {C : Type} (null : C) : ExtTcb C := ⟨null, null, none⟩

/-- FL4: the TCB slot index of the sixth slot. -/
def tcbStage2Slot : Nat := 5
/-- FL4: the TCB slot index of the seventh slot. -/
def tcbHighVSpaceSlot : Nat := 6
/-- FL4: the number of TCB cap slots (l4v's five and FL4's two). -/
def fl4TcbSlotCount : Nat := 7

/-! ## VCPUs -/

/-- FL4: the VCPU words l4v's `vcpu` does not have (module docstring). -/
structure ExtVcpu where
  /-- the register file at FL4's indices; only 25..63 are read (0..24 and
  the VGIC words l4v has are in l4v's fields, `Ext/ARMVCPURun`) -/
  regs : Fin 64 → Word
  /-- `OWNER_CPU`: 1 + the core whose registers last held the VCPU, 0 if none -/
  ownerCpu : Word
  /-- `RUN_CALLER`: the thread in an `ARMVCPURun` of this VCPU -/
  runCaller : Option ObjRef
  /-- `RUN_OFFSET`: the run's state window offset in the caller's IPC frame -/
  runOffset : Word
  /-- `RUN_OUT_MASK`: the state groups the run copies out at its end -/
  runOutMask : Word
deriving Inhabited

/-- A retyped VCPU's FL4 words before `vcpu::init` writes the register
defaults (`Ext/ARMVCPURun`, `fl4VcpuInit`): all zero. -/
def ExtVcpu.blank : ExtVcpu := ⟨fun _ => 0, 0, none, 0, 0⟩

end Fl4SpecA64

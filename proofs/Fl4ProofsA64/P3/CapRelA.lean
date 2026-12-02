/-
P3 (aarch64, A64-P3 S3 gen 1): **the abstraction of AArch64 capabilities**, the A64 twin of x86's `P3/CapRel`
(`absCap`, `CapWf`, `CapRel`), against `Fl4SpecA64` (l4v `rt` AARCH64 with the `ext` hook).

FL4's AArch64 kernel reuses x86's `capability.Cap` constructors (`Fl4CoreA64/Types.lean`; `arch/aarch64/objects.rs`
`create_cap`): the VSpace root is `Cap::Pml4`, page tables of every level are `Cap::PageTable`, a Stage-2 VSpace is
`Cap::Ept { level: 0 }`, an `ArmHighVSpace` is `Cap::HighVSpace`. The spec side is l4v's AARCH64 `arch_cap` with
the `ext` hook (`Fl4SpecA64/Ext/ArchTypes`):

| FL4 cap | `absCapA` | x86 counterpart |
|---|---|---|
| `Pml4 p m asid` | `pageTableCap p VSRootPT_T (asid, 0)` | `pml4Cap` |
| `PageTable p m asid va` | `pageTableCap p NormalPT_T (asid, va)` | `pageTableCap` |
| `Frame p sz r dev m ept asid va` | `absFrameE ept …`: `frameCap p (vm rights) sz dev (asid, va)`, or (S3 gen 18) `ext (stage2FrameCap …)` if `ept` | `pageCap` |
| `Vcpu p` | `vcpuCap p` | `vcpuCap` |
| `Ept p 0 m asid _` | `ext (stage2VSpaceCap p asid)` | `eptCap` |
| `HighVSpace p m asid` | `ext (highVSpaceCap p asid)` | none |
| `AsidControl`, `AsidPool p b` | `asidControlCap`, `asidPoolCap p b` | same |
| `PageDirectory`, `Pdpt`, `IoPortControl`, `IoPort`, `TdxControl` | `nullCap`, and `CapWfA` is `False` | x86 caps |

l4v's `SGISignalCap` and `SMCCap` are the image of no FL4 cap (FL4's AArch64 ABI has neither).

Losses, deliberate as on x86: `SchedControl { cpu }` is `schedControlCap` (the per-core SchedControl is
`Ext/MultiCore`'s business); `IrqHandler { irq }` is the 13-bit `irq` (`CapWfA`: `irq < 5376`, `fl4IrqCount`);
`SchedContext { size_bits }` is relative to `min_sched_context_bits`; `Reply { grant }` is
`{AllowGrant, AllowWrite}` or `{AllowWrite}`; a mapped cap's 64-bit ASID word is cut to l4v's 16-bit `asid`
(`CapWfA`: below `2^16`).

**Gen 12 (ruling 15:01Z item 2): pointers are named by `specPtr`** (`P3/PtrA`, the uniform shift of FL4's kernel
window into l4v's): every object pointer of `absCapA` is `specPtr p` (was `p.bv`); badges, guards, virtual addresses
and ASIDs are unchanged. `CapWfA` gains `SpNoOvA` for untyped and frame caps (the region does not wrap at the shifted
name; it held for free under the identity naming via A64 P1's `UtInvA.reg`).

No named premise. New definitions only.
-/
import Fl4ProofsA64.P3.PtrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64

noncomputable section

/-- The low `n` bits of `x`, most significant first (l4v `drop (64 - n) (to_bl x)`; x86 `bitsOf`). -/
def bitsOfA (x : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => x.testBit n :: bitsOfA x n

/-- The rights set of the flags `write`, `read`, `grant`, `grantReply` (x86 `rightsOf`). -/
def rightsOfA (w r g gr : Bool) : Fl4SpecA64.CapRights :=
  {x | match x with
    | .allowWrite => w = true
    | .allowRead => r = true
    | .allowGrant => g = true
    | .allowGrantReply => gr = true}

/-- Reply cap rights (x86 `replyRights`). -/
def replyRightsA (grant : Bool) : Fl4SpecA64.CapRights :=
  if grant then {.allowGrant, .allowWrite} else {.allowWrite}

/-- FL4's `VM_*` rights word (`capability.rs`: 1 kernel only, 2 read only, 3 read write; the same numbers on both
architectures) as l4v VM rights. -/
def vmRightsOfA (r : U64) : Fl4SpecA64.VMRights :=
  if r.val = 3 then Fl4SpecA64.vmReadWrite else if r.val = 2 then Fl4SpecA64.vmReadOnly else Fl4SpecA64.vmKernelOnly

/-- FL4's frame sizes as l4v AARCH64 page sizes (4 KiB, 2 MiB, 1 GiB). -/
def frameSizeOfA : capability.FrameSize → Fl4SpecA64.VMPageSize
  | .Small => .armSmallPage
  | .Large => .armLargePage
  | .Huge => .armHugePage

/-- Zombie type `65` is a TCB (`capability::ZOMBIE_TCB`), otherwise the CNode radix. -/
def zombieBitsA (zt : U64) : Option Nat := if zt.val = 65 then none else some zt.val

/-- An FL4 ASID word as l4v's 16-bit `asid`. -/
def asidOfA (w : U64) : Fl4SpecA64.Asid := BitVec.ofNat 16 w.val

/-- A mapped cap's map data: the ASID and the virtual address (l4v `acap_map_data`). -/
def mapDataA (m : Bool) (asid va : U64) : Option (Fl4SpecA64.Asid × Fl4SpecA64.VSpaceRef) :=
  if m then some (asidOfA asid, va.bv) else none

/-- A root cap's assignment: the ASID (`ExtArchCap` map data). -/
def asidDataA (m : Bool) (asid : U64) : Option Fl4SpecA64.Asid := if m then some (asidOfA asid) else none

/-- The abstract cap of an FL4 frame (`Cap::Frame { is_ept, .. }`): the spec's Stage-2 frame cap if `is_ept`
(`Ext/ArchTypes` `stage2FrameCap`, ExtVsA gen 3), else l4v's frame cap (ExtVsA gen 3's `P3/ExtVsTopA` definition,
moved here at S3 gen 18 for `absCapA`). -/
def absFrameE (isEpt : Bool) (p : Fl4SpecA64.ObjRef) (Rt : Fl4SpecA64.CapRights) (sz : Fl4SpecA64.VMPageSize)
    (dev : Bool) (m : Option (Fl4SpecA64.Asid × Fl4SpecA64.VSpaceRef)) : Fl4SpecA64.ArchCap :=
  if isEpt then .ext (.stage2FrameCap p Rt sz dev m) else .frameCap p Rt sz dev m

/-- **The abstract cap of a decoded FL4 AArch64 cap** (module docstring's table). Faithful under `CapWfA`. -/
def absCapA : capability.Cap → Fl4SpecA64.Cap
  | .Null => .nullCap
  | .Untyped p sb fi dev => .untypedCap dev (specPtr p) sb.val fi.val
  | .Endpoint p b s r g gr => .endpointCap (specPtr p) b.bv (rightsOfA s r g gr)
  | .Notification p b s r => .notificationCap (specPtr p) b.bv (rightsOfA s r false false)
  | .Reply p g => .replyCap (specPtr p) (replyRightsA g)
  | .CNode p r gs g => .cnodeCap (specPtr p) r.val (bitsOfA g.val gs.val)
  | .Thread p => .threadCap (specPtr p)
  | .IrqControl => .irqControlCap
  | .IrqHandler i => .irqHandlerCap (BitVec.ofNat 13 i.val)
  | .Zombie p zt n => .zombie (specPtr p) (zombieBitsA zt) n.val
  | .Domain => .domainCap
  | .SchedContext p sb => .schedContextCap (specPtr p) (sb.val - Fl4SpecA64.minSchedContextBits)
  | .SchedControl _ => .schedControlCap
  | .Frame p sz r dev m ept asid va =>
    .archObjectCap (absFrameE ept (specPtr p) (vmRightsOfA r) (frameSizeOfA sz) dev (mapDataA m asid va))
  | .PageTable p m asid va => .archObjectCap (.pageTableCap (specPtr p) .normalPtT (mapDataA m asid va))
  | .Pml4 p m asid => .archObjectCap (.pageTableCap (specPtr p) .vsRootPtT (mapDataA m asid 0#u64))
  | .Vcpu p => .archObjectCap (.vcpuCap (specPtr p))
  | .Ept p _ m asid _ => .archObjectCap (.ext (.stage2VSpaceCap (specPtr p) (asidDataA m asid)))
  | .HighVSpace p m asid => .archObjectCap (.ext (.highVSpaceCap (specPtr p) (asidDataA m asid)))
  | .AsidControl => .archObjectCap .asidControlCap
  | .AsidPool p base => .archObjectCap (.asidPoolCap (specPtr p) (asidOfA base))
  | .PageDirectory .. => .nullCap
  | .Pdpt .. => .nullCap
  | .IoPortControl => .nullCap
  | .IoPort .. => .nullCap
  | .TdxControl => .nullCap

/-- (gen 12) **A region's last byte does not wrap under the spec naming** (`specPtr`): l4v's `r ≤ r + (1 << n) - 1`
at `r = specPtr p`. It holds for every region inside FL4's kernel window (`specPtr` maps the window into
`[2^39, 2^47 + 2^39)`); `CapWfA` asks it of untyped and frame caps, so `same_region_as` of such a cap with itself is
l4v's (`InsDisA.srA_shape`). -/
def SpNoOvA (p : U64) (n : Nat) : Prop := specPtr p ≤ specPtr p + ((1 : BitVec 64) <<< n) - 1

/-- **The well-formedness under which `absCapA` is faithful** (x86 `CapWf`, plus the AArch64 cuts): a CNode cap's
radix, guard size and guard fit; an IRQ handler is one of FL4's 5376 IRQs; an SC cap is at least
`min_sched_context_bits`; a frame's rights word is 1..3; a mapped cap's ASID fits l4v's 16 bits; (gen 12) an untyped's or a frame's range
does not wrap under `specPtr` (`SpNoOvA`); (S3 gen 34, ruling F4) an unmapped frame cap has ASID 0 (l4v's
`Option (asid × vaddr)`: FL4 writes `asid: 0` with `mapped: false` on every path, `vspace.rs` 659–660, 782, 889,
`capability.rs` 374–383, and `derive_cap` keeps `(mapped, asid)`; carried beside the 16-bit bound); a mapped frame has a nonzero ASID, and a Stage-2 frame is mapped
(the frame writers use assigned ASIDs or reset mapping metadata together); a Stage-2 root cap is
level 0 (FL4's AArch64 kernel makes no other level); an ASID pool base is aligned to 512 (l4v `valid_cap`;
FL4's boot masks off the low nine bits and MakePool shifts the index left by nine); the x86-only caps never occur. -/
def CapWfA : capability.Cap → Prop
  | .CNode _ r gs g => r.val < 64 ∧ gs.val < 64 ∧ g.val < 2 ^ gs.val
  | .IrqHandler i => i.val < Fl4SpecA64.fl4IrqCount
  | .Zombie _ zt _ => zt.val ≤ 64 ∨ zt.val = 65
  | .SchedContext _ sb => Fl4SpecA64.minSchedContextBits ≤ sb.val
  | .Untyped p sb _ _ => SpNoOvA p sb.val
  | .Frame p sz r _ m ept asid _ => 1 ≤ r.val ∧ r.val ≤ 3 ∧
    (asid.val < 2 ^ 16 ∧ (m = false → asid.val = 0) ∧ (m = true → asid ≠ 0#u64) ∧
      (ept = true → m = true)) ∧ SpNoOvA p (Fl4SpecA64.pageBitsForSize (frameSizeOfA sz))
  | .PageTable _ _ asid _ => asid.val < 2 ^ 16
  | .Pml4 _ _ asid => asid.val < 2 ^ 16
  | .Ept _ level _ asid _ => level.val = 0 ∧ asid.val < 2 ^ 16
  | .HighVSpace _ _ asid => asid.val < 2 ^ 16
  | .AsidPool _ base => base.val < 2 ^ 16 ∧ base.val % 512 = 0
  | .PageDirectory .. => False
  | .Pdpt .. => False
  | .IoPortControl => False
  | .IoPort .. => False
  | .TdxControl => False
  | _ => True

/-- **The capability relation**: FL4 cap `c` represents abstract cap `a` (x86 `CapRel`). -/
def CapRelA (c : capability.Cap) (a : Fl4SpecA64.Cap) : Prop := CapWfA c ∧ absCapA c = a

theorem CapRelA.null : CapRelA .Null .nullCap := ⟨trivial, rfl⟩

end

end Fl4ProofsA64.P3

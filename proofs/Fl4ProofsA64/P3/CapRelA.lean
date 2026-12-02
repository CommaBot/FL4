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

/-- 48-bit sign-extension (matching `CapRt.unpackF` on 48-bit values): when a Stage-2 `PageTable`
    cap stores a 48-bit IPA `va' < 2^48`, `Cap::decode` sign-extends bit 47 into bits `63..48`,
    while `ept::unmap_table` / `ept::map_table` only index bits `47..21`. -/
def unpack48A (va : BitVec 64) : BitVec 64 :=
  if va &&& 0x800000000000#64 = 0#64 then va else va ||| 0xffff000000000000#64

/-- **Normalized capability equality** (S3 gen 40, Architect 09:59Z ruling 1): identical to
    `absCapA c = a`, except that a mapped `PageTable` cap may carry `unpack48A va'` when
    `va'.toNat < 2 ^ 48` (Stage-2 IPA with bit 47 set). For Stage-1 (`va' < 2^47`) and
    HighVSpace (`va' ≥ 2^48`), this forces `va.bv = va'` strictly. -/
def CapEqA : capability.Cap → Fl4SpecA64.Cap → Prop
  | .PageTable p true asid va, .archObjectCap (.pageTableCap p' .normalPtT (some (asid', va'))) =>
    specPtr p = p' ∧ asidOfA asid = asid' ∧
      (va.bv = va' ∨ (va.bv = unpack48A va' ∧ va'.toNat < 2 ^ 48))
  | c, a => absCapA c = a

/-- **The capability relation**: FL4 cap `c` represents abstract cap `a` (x86 `CapRel`). -/
def CapRelA (c : capability.Cap) (a : Fl4SpecA64.Cap) : Prop := CapWfA c ∧ CapEqA c a

theorem CapEqA.of_abs {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : absCapA c = a) : CapEqA c a := by
  cases c with
  | PageTable p m asid va =>
    cases m
    · exact h
    · subst h
      exact ⟨rfl, rfl, Or.inl rfl⟩
  | _ => exact h

/-- `CapEqA` is `absCapA` equality except at a mapped Stage-2 `PageTable` cap. -/
theorem CapEqA.eq_or_pt {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : CapEqA c a) :
    a = absCapA c ∨ ∃ p' asid' va', a = .archObjectCap (.pageTableCap p' .normalPtT (some (asid', va'))) := by
  cases c with
  | PageTable p m asid va =>
    cases m
    · exact Or.inl h.symm
    · cases a <;> first | exact Or.inl h.symm | skip
      case archObjectCap ac =>
        cases ac <;> first | exact Or.inl h.symm | skip
        case pageTableCap p' ty mv =>
          cases ty <;> first | exact Or.inl h.symm | skip
          case normalPtT =>
            cases mv with
            | none => exact Or.inl h.symm
            | some pr => exact Or.inr ⟨_, pr.1, pr.2, rfl⟩
  | _ => exact Or.inl h.symm

theorem CapRelA.of_abs {c : capability.Cap} {a : Fl4SpecA64.Cap} (hw : CapWfA c) (h : absCapA c = a) :
    CapRelA c a := ⟨hw, CapEqA.of_abs h⟩

theorem CapRelA.null : CapRelA .Null .nullCap := ⟨trivial, rfl⟩

/-- On a 48-bit value, masking `unpack48A va'` to 48 bits recovers `va'`. -/
theorem unpack48A_and_m48 {va' : BitVec 64} (h : va'.toNat < 2 ^ 48) :
    unpack48A va' &&& 0xffffffffffff#64 = va' := by
  unfold unpack48A
  have hm : va' &&& 0xffffffffffff#64 = va' := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact (Nat.and_two_pow_sub_one_eq_mod va'.toNat 48).trans (Nat.mod_eq_of_lt h)
  split_ifs
  · exact hm
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    have hhi : (0xffff000000000000 : Nat) = (2 ^ 16 - 1) * 2 ^ 48 := by norm_num
    have hlo : (0xffffffffffff : Nat) = 2 ^ 48 - 1 := by norm_num
    change ((va'.toNat.testBit i || (0xffff000000000000 : Nat).testBit i) && (0xffffffffffff : Nat).testBit i) =
      va'.toNat.testBit i
    rw [hhi, hlo, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 48
    · have h0 : ((2 ^ 16 - 1) * 2 ^ 48).testBit i = false := by
        rw [Nat.testBit_mul_two_pow]; simp [Nat.not_le.mpr hi]
      rw [h0, Bool.or_false, decide_eq_true hi, Bool.and_true]
    · have h0 : va'.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)))
      rw [h0, decide_eq_false hi, Bool.and_false]

/-- For any mapped `PageTable` related by `CapEqA` whose spec address is `< 2^47` (Stage-1),
    the concrete and abstract virtual addresses are equal. -/
theorem CapEqA.pt_va_eq_of_lt47 {p asid va : U64} {p' : Fl4SpecA64.ObjRef} {asid' : Fl4SpecA64.Asid}
    {va' : Fl4SpecA64.VSpaceRef}
    (h : CapEqA (.PageTable p true asid va) (.archObjectCap (.pageTableCap p' .normalPtT (some (asid', va')))))
    (hlt : va'.toNat < 2 ^ 47) : va.bv = va' := by
  rcases h.2.2 with hv | ⟨hv, _⟩
  · exact hv
  · have hbit : va' &&& 0x800000000000#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
      have h47 : (0x800000000000 : Nat) = 2 ^ 47 := by norm_num
      apply Nat.eq_of_testBit_eq
      intro i
      change (va'.toNat &&& (0x800000000000 : Nat)).testBit i = (0 : Nat).testBit i
      rw [h47, Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i = 47
      · subst hi; rw [Nat.testBit_lt_two_pow hlt, Bool.false_and]
      · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm hi), Bool.and_false]
    rw [hv, unpack48A, if_pos hbit]

/-- For any mapped `PageTable` related by `CapEqA` whose spec address is `≥ 2^48` (HighVSpace),
    the concrete and abstract virtual addresses are equal. -/
theorem CapEqA.pt_va_eq_of_ge48 {p asid va : U64} {p' : Fl4SpecA64.ObjRef} {asid' : Fl4SpecA64.Asid}
    {va' : Fl4SpecA64.VSpaceRef}
    (h : CapEqA (.PageTable p true asid va) (.archObjectCap (.pageTableCap p' .normalPtT (some (asid', va')))))
    (hge : 2 ^ 48 ≤ va'.toNat) : va.bv = va' := by
  rcases h.2.2 with hv | ⟨_, hlt⟩
  · exact hv
  · omega

/-- For any mapped `PageTable` related by `CapEqA` whose spec address is `< 2^48` (Stage-2),
    masking `va.bv` to 48 bits recovers `va'`. -/
theorem CapEqA.pt_va_mask48 {p asid va : U64} {p' : Fl4SpecA64.ObjRef} {asid' : Fl4SpecA64.Asid}
    {va' : Fl4SpecA64.VSpaceRef}
    (h : CapEqA (.PageTable p true asid va) (.archObjectCap (.pageTableCap p' .normalPtT (some (asid', va')))))
    (hlt : va'.toNat < 2 ^ 48) : va.bv &&& 0xffffffffffff#64 = va' := by
  rcases h.2.2 with hv | ⟨hv, _⟩
  · rw [hv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact (Nat.and_two_pow_sub_one_eq_mod va'.toNat 48).trans (Nat.mod_eq_of_lt hlt)
  · rw [hv]; exact unpack48A_and_m48 hlt

/-- `CapEqA` on a mapped `PageTable` always implies `a` is an `archObjectCap (.pageTableCap … .normalPtT (some …))`. -/
theorem CapEqA.pt_mapped_iff {p asid va : U64} {a : Fl4SpecA64.Cap} :
    CapEqA (.PageTable p true asid va) a ↔
      ∃ asid' va', a = .archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va'))) ∧
        asidOfA asid = asid' ∧ (va.bv = va' ∨ (va.bv = unpack48A va' ∧ va'.toNat < 2 ^ 48)) := by
  cases a with
  | archObjectCap ac =>
    cases ac with
    | pageTableCap p' ty md =>
      cases ty with
      | normalPtT =>
        cases md with
        | none => exact ⟨fun h => by simp [CapEqA, absCapA, mapDataA] at h, fun ⟨_, _, h, _⟩ => by cases h⟩
        | some av =>
          rcases av with ⟨asid', va'⟩
          constructor
          · rintro ⟨rfl, ha, hv⟩
            exact ⟨asid', va', rfl, ha, hv⟩
          · rintro ⟨_, _, h, ha, hv⟩
            cases h
            exact ⟨rfl, ha, hv⟩
      | vsRootPtT => exact ⟨fun h => by simp [CapEqA, absCapA, mapDataA] at h, fun ⟨_, _, h, _⟩ => by cases h⟩
    | _ => exact ⟨fun h => by simp [CapEqA, absCapA, mapDataA] at h, fun ⟨_, _, h, _⟩ => by cases h⟩
  | _ => exact ⟨fun h => by simp [CapEqA, absCapA, mapDataA] at h, fun ⟨_, _, h, _⟩ => by cases h⟩

/-- For any cap that is not a mapped `PageTable`, `CapEqA c a` is `absCapA c = a`. -/
theorem CapEqA.eq_abs {c : capability.Cap} {a : Fl4SpecA64.Cap}
    (h : CapEqA c a) (hne : ∀ p asid va, c ≠ .PageTable p true asid va) : absCapA c = a := by
  cases c with
  | PageTable p m asid va =>
    cases m
    · exact h
    · exact absurd rfl (hne p asid va)
  | _ => exact h

/-- `CapEqA` preserves `isCnodeCap`. -/
theorem CapEqA.isCnode_eq {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : CapEqA c a) :
    Fl4SpecA64.isCnodeCap a = Fl4SpecA64.isCnodeCap (absCapA c) := by
  cases c with
  | PageTable p m asid va =>
    cases m
    · rw [← h]
    · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h
      rfl
  | _ => rw [← h]

end

end Fl4ProofsA64.P3

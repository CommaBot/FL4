/-
P3 (aarch64, A64-P3 S3 gen 1): **the CSpace and CDT parts of the A64 state relation** — the twins of x86's
`P3/StateRel` (`TypedHeap`, `StateRel`), `P3/Mdb` (`MdbGhost`, `AbsSlot`, `CdtRel`) and the placement part of
`P3/Layout`, between FL4's AArch64 memory (a `LawfulStore` view `mem : U64 → U64`) and `Fl4SpecA64.State Unit`.

* `TypedHeapA` (x86 `TypedHeap`): the ghost kinds of the objects (CNodes of a radix, TCBs, `other` of a byte size).
* `capAtA mem a` (x86 `capAt`): the cap the slot at `a` holds, decoded by A64 P1's total `CapRt.decodeF` (so it is
  A64 P1's `capA st s a` at `mem = L.mem s`, definitionally).
* **`StateRelA th mem σ`** (x86 `StateRel`): every CNode of `th` is a well-formed `cnode r cs` of the spec at the same
  pointer, slot `idx` the 32-byte slot at `p + 32 · of_bl idx`, `CapRelA`-related; every TCB of `th` is a spec TCB
  whose **seven** cap slots (`tcb_cnode_map` with the `ext` hook's slots 5 and 6, `fl4TcbSlotCount`) are related to
  FL4's seven (`layout.tcb::SLOT_*`, at `t + 32 i`). x86 has six.
* `MdbGhostA` (x86 `MdbGhost`): chains of slot addresses in `NEXT` order and the parent map. **`CdtRelA th mem σ G`**
  (x86 `CdtRel`, plus x86 `MdbLinks.tree` / `members`): the ghost is `Mdb.MdbOK` (x86 `MdbTree`, memory-free, as
  A64 P1's `TreeA` uses it), its members are the non-null slots of `th`, the spec's `cdt` is the ghost parent map
  through `cslotAddrA`, `is_original_cap` is the slot's `MDB_REVOCABLE` bit (`NEXT` word bit 48, `obj.rs`). The
  `PREV` / `NEXT` link words are A64 P1's `MdbLk` (same ghost; not duplicated here).
* **`PlaceA th ksb`** (x86 `Placed` with `TopPlaced.tko`): `th`'s objects aligned to their size, inside the address
  space, pairwise apart and apart from the kernel-state block `[ksb, ksb + 788736)` (`ks::SIZE` on AArch64, 128
  nodes; A64-Boot's `BootLay`).

Pointers are the identity (`U64.bv`), as on x86. No named premise; new definitions and the boot-form lemma
`CdtRelA.empty` only.
-/
import Fl4ProofsA64.P3.CapRelA
import Fl4Proofs.P3.MdbTree
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The typed heap and slots -/

/-- The kind of an object at a pointer (x86 `ObjKind`). -/
inductive ObjKindA where
  | cnode (radix : Nat)
  | tcb
  | other (size : Nat)
deriving DecidableEq

/-- Ghost typed heap (x86 `TypedHeap`). -/
abbrev TypedHeapA := U64 → Option ObjKindA

/-- An object's size in bytes: a CNode of radix `r` has `2^r` 32-byte slots; an AArch64 TCB is 4 KiB (FL4
`bits::TCB = 12`, `Ext/TcbSize`). -/
def ObjKindA.size : ObjKindA → Nat
  | .cnode r => 2 ^ (r + 5)
  | .tcb => 4096
  | .other z => z

/-- Address of slot `i` of the object at `p` (`Slot::index`, `Tcb::slot`: `p + 32 i`, wrapping). -/
def slotAddrA (p i : BitVec 64) : U64 := ⟨p + i * 32#64⟩

/-- The address of an abstract slot (x86 `cslotAddr`). -/
def cslotAddrA (sl : Fl4SpecA64.CslotPtr) : U64 := slotAddrA sl.1 (Fl4SpecA64.ofBl sl.2)

/-- The cap the slot at `a` holds (x86 `capAt`; A64 P1's `capA`). -/
def capAtA (mem : U64 → U64) (a : U64) : capability.Cap :=
  Fl4ProofsA64.P1.CapRt.decodeF (mem a).bv (mem (wa a 8#u64)).bv

/-- The slot's `MDB_REVOCABLE` bit (`obj::Slot::revocable`: bit 48 of the `NEXT` word at `+24`). -/
def revA (mem : U64 → U64) (a : U64) : Bool := (mem (wa a 24#u64) &&& 281474976710656#u64) != 0#u64

/-- FL4's number of TCB cap slots on AArch64 (`layout.tcb::NUM_SLOTS`; the spec's `fl4TcbSlotCount`). -/
def tcbSlotsA : Nat := 7

/-- The slot at `a` holds a cap related to the abstract slot contents (x86 `SlotRel`). -/
def SlotRelA (mem : U64 → U64) (a : U64) (oc : Option Fl4SpecA64.Cap) : Prop :=
  ∃ ac, oc = some ac ∧ CapRelA (capAtA mem a) ac

/-- A slot address of an object of `th` (x86 `IsSlot`). -/
def IsSlotA (th : TypedHeapA) (a : U64) : Prop :=
  ∃ p, (∃ r, th p = some (.cnode r) ∧ ∃ i < 2 ^ r, a = slotAddrA p.bv (BitVec.ofNat 64 i)) ∨
    (th p = some .tcb ∧ ∃ i < tcbSlotsA, a = slotAddrA p.bv (BitVec.ofNat 64 i))

/-- A slot of the typed heap, as the spec names it (x86 `AbsSlot`). -/
def AbsSlotA (th : TypedHeapA) (sl : Fl4SpecA64.CslotPtr) : Prop :=
  ∃ p, sl.1 = p.bv ∧ (th p = some (.cnode sl.2.length) ∨
    (th p = some .tcb ∧ ∃ i, i < tcbSlotsA ∧ sl.2 = Fl4SpecA64.tcbCnodeIndex i))

/-! ## The CSpace relation -/

/-- **The CSpace part of the state relation** (module docstring; x86 `StateRel`). -/
structure StateRelA (th : TypedHeapA) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop where
  cnode : ∀ p r, th p = some (.cnode r) → ∃ cs, σ.kheap p.bv = some (.cnode r cs) ∧
    Fl4SpecA64.wellFormedCnodeN r cs ∧
    ∀ idx : List Bool, idx.length = r → SlotRelA mem (slotAddrA p.bv (Fl4SpecA64.ofBl idx)) (cs idx)
  tcb : ∀ t, th t = some .tcb → ∃ x, σ.kheap t.bv = some (.tcb x) ∧
    ∀ i : Nat, i < tcbSlotsA →
      SlotRelA mem (slotAddrA t.bv (BitVec.ofNat 64 i)) (Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex i))

/-! ## The CDT relation -/

/-- Ghost state of the derivation tree (x86 `MdbGhost`). -/
structure MdbGhostA where
  chains : List (List U64)
  par : U64 → Option U64

/-- **The CDT relation** (module docstring; x86 `CdtRel` with `MdbLinks.tree` / `members`). -/
structure CdtRelA (th : TypedHeapA) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) : Prop where
  tree : Fl4Proofs.P3.Mdb.MdbOK G.par G.chains
  members : ∀ a, a ∈ G.chains.flatten ↔ IsSlotA th a ∧ capAtA mem a ≠ .Null
  cdt : ∀ sl, AbsSlotA th sl → (σ.cdt sl).map cslotAddrA = G.par (cslotAddrA sl)
  cdt_slot : ∀ sl q, σ.cdt sl = some q → AbsSlotA th sl ∧ AbsSlotA th q
  orig : ∀ sl, AbsSlotA th sl → σ.isOriginalCap sl = revA mem (cslotAddrA sl)
  par_slot : ∀ a b, G.par a = some b → ∃ sl, AbsSlotA th sl ∧ cslotAddrA sl = a

/-! ## Placement -/

/-- AArch64 `ks::SIZE` (the nodes start at 223488, 128 nodes of 4288 bytes, then the tail; A64-Boot's `BootLay`). -/
def ksSizeA : Nat := 788736

/-- **The typed heap's placement** (module docstring; x86 `Placed` + `TopPlaced.tko`). -/
structure PlaceA (th : TypedHeapA) (ksb : U64) : Prop where
  align : ∀ p k, th p = some k → p.val % k.size = 0
  fit : ∀ p k, th p = some k → p.val + k.size ≤ 2 ^ 64
  apart : ∀ p q kp kq, th p = some kp → th q = some kq → p ≠ q → p.val + kp.size ≤ q.val ∨ q.val + kq.size ≤ p.val
  ks : ∀ p k, th p = some k → p.val + k.size ≤ ksb.val ∨ ksb.val + ksSizeA ≤ p.val

/-! ## Boot forms -/

/-- **`CdtRelA` with the empty ghost**: no non-null slot of `th`, no spec `cdt` edge, no original cap and every
slot's revocable bit clear (the boot state). -/
theorem CdtRelA.empty {th : TypedHeapA} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (hnull : ∀ a, IsSlotA th a → capAtA mem a = .Null) (hcdt : ∀ sl, σ.cdt sl = none)
    (horig : ∀ sl, AbsSlotA th sl → σ.isOriginalCap sl = revA mem (cslotAddrA sl)) :
    CdtRelA th mem σ ⟨[], fun _ => none⟩ where
  tree := ⟨by simp, by simp, fun a b e => by cases e⟩
  members a := by
    simp only [List.flatten_nil, List.not_mem_nil, false_iff, not_and, not_not]
    exact hnull a
  cdt sl _ := by rw [hcdt sl]; rfl
  cdt_slot sl q h := by rw [hcdt sl] at h; cases h
  orig := horig
  par_slot a b e := by cases e

end

end Fl4ProofsA64.P3

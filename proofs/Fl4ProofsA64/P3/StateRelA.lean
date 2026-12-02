/-
P3 (aarch64, A64-P3 S3 gens 1–2): **the CSpace and CDT parts of the A64 state relation** — the twins of x86's
`P3/StateRel` (`TypedHeap`, `StateRel`), `P3/Mdb` (`MdbGhost`, `AbsSlot`, `CdtRel`) and the placement part of
`P3/Layout`, between FL4's AArch64 memory (a `LawfulStore` view `mem : U64 → U64`) and `Fl4SpecA64.State Unit`.

* `TypedHeapA` (x86 `TypedHeap`): the ghost kinds of the objects (CNodes of a radix, TCBs, `other` of a byte size).
* `capAtA mem a` (x86 `capAt`): the cap the slot at `a` holds, decoded by A64 P1's total `CapRt.decodeF` (so it is
  A64 P1's `capA st s a` at `mem = L.mem s`, definitionally).
* **`StateRelA th mem σ`** (x86 `StateRel`): every CNode of `th` is a well-formed `cnode r cs` of the spec at the same
  pointer, slot `idx` the 32-byte slot at `p + 32 · of_bl idx`, `CapRelA`-related; every TCB of `th` is a spec TCB
  whose **seven** cap slots (`tcb_cnode_map` with the `ext` hook's slots 5 and 6, `fl4TcbSlotCount`) are related to
  FL4's seven (`layout.tcb::SLOT_*`, at `t + 32 i`). x86 has six.
* `MdbGhostA` (x86 `MdbGhost`): chains of slot addresses in `NEXT` order and the parent map. **`CdtRelA st th s σ G`**
  (x86 `CdtRel`, plus x86 `MdbLinks`): **A64 P1's `TreeA` directly** (Architect's ruling 08:46Z item 4) over the slot
  set `{a | IsSlotA th a}` with the ghost's chains and parent map (`MdbLk`: the `PREV` / `NEXT` link words and the
  members, `Mdb.MdbOK`, `UtInvA`), the spec's `cdt` is the ghost parent map through `cslotAddrA`, `is_original_cap`
  is the slot's `MDB_REVOCABLE` bit (`NEXT` word bit 48, `obj.rs`). `capAtA (L.mem s) = capA st s` by `rfl`.
* **`PlaceA th ksb`** (x86 `Placed` with `TopPlaced.tko` and `IntLayout.node`): `th`'s objects aligned to their
  size, inside the address space, pairwise apart and (gen 3, relaxed by the ruling of 09:59Z item 2) apart from the
  kernel-state block `[ksb, ksb + 788736)` (`ks::SIZE` on AArch64, 128 nodes; A64-Boot's `BootLay`) **unless they are
  IRQ-node slots** (`IrqNodeA`), and FL4's 5376 IRQ-node slots `ksb + 43232 + 32 i` are one-slot CNodes of `th`
  (`irq`), so they join `th` and the CSpace / CDT relations cover them.

**S3 gen 18 (ruling 18:13Z items 2, 4).** `PlaceA.nz`: no object of `th` is at address 0 (gen 16's decode-site
`hnz`, now `PlaceA.slot_ne0`). `CapValidA` gains a frame arm: a mapped plain frame cap's address is `VaOkE` (a Stage-1
or a high-window address; moved here from `P3/ExtVsTopA`), so `JAtZA.cv` carries ExtVsA gen 3's `hVa`.

Pointers are named by `specPtr` (gen 12, ruling 15:01Z item 2: every object kind shares the shift of `P3/PtrA`;
x86 names them by the identity). No named premise; new definitions, `capAtA_eq` and the boot-form
lemma `CdtRelA.empty` only.
-/
import Fl4ProofsA64.P3.CapRelA
import Fl4ProofsA64.P1.MdbTreeA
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

/-- Address of slot `i` of the object the spec names `p` (`Slot::index`, `Tcb::slot`: `p + 32 i`, wrapping; gen 12:
`p` is the spec name `specPtr q` of the FL4 object `q`, so the slot is `q + 32 i`, `slotAddrA_sp`). -/
def slotAddrA (p i : BitVec 64) : U64 := ⟨p - pptrShiftA + i * 32#64⟩

/-- (gen 12) The slot address of a spec-named FL4 object (`specPtr`) is FL4's `q + 32 i`. -/
theorem slotAddrA_sp (q : U64) (i : BitVec 64) : slotAddrA (specPtr q) i = ⟨q.bv + i * 32#64⟩ := by
  unfold slotAddrA; rw [specPtr_def, BitVec.add_sub_cancel]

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
  ∃ p, (∃ r, th p = some (.cnode r) ∧ ∃ i < 2 ^ r, a = slotAddrA (specPtr p) (BitVec.ofNat 64 i)) ∨
    (th p = some .tcb ∧ ∃ i < tcbSlotsA, a = slotAddrA (specPtr p) (BitVec.ofNat 64 i))

/-- A slot of the typed heap, as the spec names it (x86 `AbsSlot`). -/
def AbsSlotA (th : TypedHeapA) (sl : Fl4SpecA64.CslotPtr) : Prop :=
  ∃ p, sl.1 = specPtr p ∧ (th p = some (.cnode sl.2.length) ∨
    (th p = some .tcb ∧ ∃ i, i < tcbSlotsA ∧ sl.2 = Fl4SpecA64.tcbCnodeIndex i))

/-- The TCB slot indices are distinct (seven of FL4's, in a 3-bit index). -/
theorem tcbIdx_inj : ∀ i < 8, ∀ j < 8, Fl4SpecA64.tcbCnodeIndex i = Fl4SpecA64.tcbCnodeIndex j → i = j := by
  decide

theorem tcbIdx_eq {i j : Nat} (hi : i < 8) (hj : j < 8) :
    Fl4SpecA64.tcbCnodeIndex i = Fl4SpecA64.tcbCnodeIndex j ↔ i = j :=
  ⟨tcbIdx_inj i hi j hj, fun h => h ▸ rfl⟩

/-- A TCB slot index read back as a slot number. -/
theorem ofBl_tcbIdx : ∀ i < 8, (Fl4SpecA64.ofBl (Fl4SpecA64.tcbCnodeIndex i) : BitVec 64) = BitVec.ofNat 64 i := by
  decide

/-- **The address of a mapped plain frame cap** (ExtVsA gen 3, moved here at S3 gen 18 from `P3/ExtVsTopA`): a
Stage-1 address (`va ≤ USER_TOP`, `consts.rs:129`) or one in the high window (`HIGH_VSPACE_BASE ≤ va <
HIGH_VSPACE_TOP`, `consts.rs:265`), as FL4's map checks write it (`decode_page_map`'s `last > USER_TOP`,
`decode_high_page_map`'s window check). Part of `CapValidA` (S3 gen 18), so `JAtZA.cv` carries it for every slot. -/
abbrev VaOkE (va : U64) : Prop :=
  va.val ≤ 0x7fffffffffff ∨ (0xffffffe000000000 ≤ va.val ∧ va.val < 0xfffffffc00000000)

/-- (gen 9) **A cap names the typed-heap object the CSpace walk reads** (x86 `CapValid`'s CNode / thread part): a
CNode cap names a CNode of `th` of its radix, and the radix is at least 1 (as on x86: the walk and the spec disagree
only on a radix-0, guard-0 CNode cap; FL4's radix-0 CNodes are the IRQ-node slots, which no CNode cap names); a
thread cap names a TCB of `th`; (S3 gen 18, ruling 18:13Z item 4) a mapped plain frame cap's address is
`VaOkE` (the frame half of the `ext` integration: FL4's `unmap_page` walk for it is the spec's, `ExtVsTopA`). -/
def CapValidA (th : TypedHeapA) : capability.Cap → Prop
  | .CNode p r _ _ => th p = some (.cnode r.val) ∧ r.val ≠ 0
  | .Thread p => th p = some .tcb
  | .Frame _ _ _ _ m ept _ va => m = true → ept = false → VaOkE va
  | _ => True

/-! ## The CSpace relation -/

/-- **The CSpace part of the state relation** (module docstring; x86 `StateRel`). -/
structure StateRelA (th : TypedHeapA) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop where
  cnode : ∀ p r, th p = some (.cnode r) → ∃ cs, σ.kheap (specPtr p) = some (.cnode r cs) ∧
    Fl4SpecA64.wellFormedCnodeN r cs ∧
    ∀ idx : List Bool, idx.length = r → SlotRelA mem (slotAddrA (specPtr p) (Fl4SpecA64.ofBl idx)) (cs idx)
  tcb : ∀ t, th t = some .tcb → ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧
    ∀ i : Nat, i < tcbSlotsA →
      SlotRelA mem (slotAddrA (specPtr t) (BitVec.ofNat 64 i)) (Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex i))

/-! ## The CDT relation -/

/-- Ghost state of the derivation tree (x86 `MdbGhost`). -/
structure MdbGhostA where
  chains : List (List U64)
  par : U64 → Option U64

section cdt
variable {S : Type} (st : machine.Store S) [L : Fl4ProofsA64.P1.LawfulStore st]

/-- **The CDT relation** (module docstring; x86 `CdtRel` with `MdbLinks`): A64 P1's `TreeA` over the slots of `th`. -/
structure CdtRelA (th : TypedHeapA) (s : S) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) : Prop where
  tree : Fl4ProofsA64.P1.W7.R.ST.TreeA st {a | IsSlotA th a} G.chains G.par s
  cdt : ∀ sl, AbsSlotA th sl → (σ.cdt sl).map cslotAddrA = G.par (cslotAddrA sl)
  cdt_slot : ∀ sl q, σ.cdt sl = some q → AbsSlotA th sl ∧ AbsSlotA th q
  orig : ∀ sl, AbsSlotA th sl → σ.isOriginalCap sl = revA (L.mem s) (cslotAddrA sl)
  par_slot : ∀ a b, G.par a = some b → ∃ sl, AbsSlotA th sl ∧ cslotAddrA sl = a
  /-- (gen 7, ruling 12:26Z item 2) **Every ghost parent's slot is revocable** (x86 `MdbInv.orig`: a parent is an
  original cap); with `orig`, every spec `cdt` parent is an original cap (`CdtRelA.po`). -/
  prev : ∀ a p, G.par a = some p → revA (L.mem s) p = true

end cdt

section cdt2
variable {S : Type} {st : machine.Store S} [L : Fl4ProofsA64.P1.LawfulStore st]

/-- (gen 7) The spec-side form of `CdtRelA.prev`: every `cdt` parent is an original cap (x86 `MdbInv.orig`). -/
def SpecPOA (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ sl q, σ.cdt sl = some q → σ.isOriginalCap q = true

/-- (gen 7) `CdtRelA.prev` read on the spec side. -/
theorem CdtRelA.po {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}
    (h : CdtRelA st th s σ G) : SpecPOA σ := by
  intro sl q hq
  obtain ⟨hs, hq'⟩ := h.cdt_slot sl q hq
  have e := h.cdt sl hs
  rw [hq] at e
  rw [h.orig q hq']
  exact h.prev _ _ (by rw [← e]; rfl)

/-- (gen 7) **`CdtRelA` from its first five fields and `SpecPOA`** (`prev` read back through `cdt` / `orig`). -/
theorem CdtRelA.mkA {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}
    (tree : Fl4ProofsA64.P1.W7.R.ST.TreeA st {a | IsSlotA th a} G.chains G.par s)
    (cdt : ∀ sl, AbsSlotA th sl → (σ.cdt sl).map cslotAddrA = G.par (cslotAddrA sl))
    (cdt_slot : ∀ sl q, σ.cdt sl = some q → AbsSlotA th sl ∧ AbsSlotA th q)
    (orig : ∀ sl, AbsSlotA th sl → σ.isOriginalCap sl = revA (L.mem s) (cslotAddrA sl))
    (par_slot : ∀ a b, G.par a = some b → ∃ sl, AbsSlotA th sl ∧ cslotAddrA sl = a)
    (po : SpecPOA σ) : CdtRelA st th s σ G := by
  refine ⟨tree, cdt, cdt_slot, orig, par_slot, fun a p hp => ?_⟩
  obtain ⟨sl, hsl, rfl⟩ := par_slot a p hp
  have e := cdt sl hsl
  rw [hp] at e
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [← orig q (cdt_slot sl q hq).2]
  exact po sl q hq

end cdt2

/-- `capAtA` at a store state is A64 P1's `capA` (definitionally). -/
theorem capAtA_eq {S : Type} {st : machine.Store S} [L : Fl4ProofsA64.P1.LawfulStore st] (s : S) (a : U64) :
    capAtA (L.mem s) a = Fl4ProofsA64.P1.W7.R.ST.capA st s a := rfl

/-! ## Placement -/

/-- AArch64 `ks::SIZE` (the nodes start at 223488, 128 nodes of 4288 bytes, then the tail; A64-Boot's `BootLay`). -/
def ksSizeA : Nat := 788736

/-- **The IRQ-node slots** (gen 3, ruling 09:59Z item 2): the slot of IRQ `i < 5376` at `ksb + IRQ_NODE + 32 i`
(`interrupt::irq_slot`, `ks::IRQ_NODE` = 43232; A64 P1's `IslN` / `irqSlotA`). -/
abbrev IrqNodeA (ksb p : U64) : Prop := Fl4ProofsA64.P1.W7.R.ST.IslN ksb p

/-- **The typed heap's placement** (module docstring; x86 `Placed` + `TopPlaced.tko` + `IntLayout.node`). -/
structure PlaceA (th : TypedHeapA) (ksb : U64) : Prop where
  align : ∀ p k, th p = some k → p.val % k.size = 0
  fit : ∀ p k, th p = some k → p.val + k.size ≤ 2 ^ 64
  apart : ∀ p q kp kq, th p = some kp → th q = some kq → p ≠ q → p.val + kp.size ≤ q.val ∨ q.val + kq.size ≤ p.val
  /-- (gen 3, relaxed: ruling 09:59Z item 2) Every object but an IRQ-node slot is off the kernel-state block. -/
  ks : ∀ p k, th p = some k → ¬ IrqNodeA ksb p → p.val + k.size ≤ ksb.val ∨ ksb.val + ksSizeA ≤ p.val
  /-- (gen 3) **FL4's 5376 IRQ-node slots are one-slot CNodes of `th`**, placed explicitly inside the block (x86
  `IntLayout.node`, there 128 slots at `ksb + 1248 + 32 i`). -/
  irq : ∀ i : U64, i.val < 5376 → th (Fl4ProofsA64.P1.irqSlotA ksb i) = some (.cnode 0)
  /-- (S3 gen 18, ruling 18:13Z item 2; x86 `Placed`'s objects above 0) **No object of `th` is at address 0**, so
  no slot is (`PlaceA.slot_ne0`; gen 16's decode-site hypothesis `hnz`). -/
  nz : ∀ p k, th p = some k → p ≠ 0#u64

/-- An IRQ-node slot by value (x86 `nodeA_val`). -/
theorem irqSlotA_val {kb i : U64} (hf : kb.val + ksSizeA ≤ 2 ^ 64) (hi : i.val < 5376) :
    (Fl4ProofsA64.P1.irqSlotA kb i).val = kb.val + 43232 + 32 * i.val := by
  unfold Fl4ProofsA64.P1.irqSlotA
  unfold ksSizeA at hf
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

/-- An object of `th` at an IRQ-node slot is that one-slot CNode. -/
theorem PlaceA.irqK {th : TypedHeapA} {ksb p : U64} {k : ObjKindA} (P : PlaceA th ksb) (hp : th p = some k)
    (hn : IrqNodeA ksb p) : k = .cnode 0 := by
  obtain ⟨i, hi, rfl⟩ := hn
  rw [P.irq i hi] at hp
  exact (Option.some.inj hp).symm

/-! ## Boot forms -/

/-- **`CdtRelA` with the empty ghost**: no non-null slot of `th`, no spec `cdt` edge, no original cap and every
slot's revocable bit clear (the boot state). -/
theorem CdtRelA.empty {S : Type} {st : machine.Store S} [L : Fl4ProofsA64.P1.LawfulStore st] {th : TypedHeapA}
    {s : S} {σ : Fl4SpecA64.State Unit}
    (hnull : ∀ a, IsSlotA th a → capAtA (L.mem s) a = .Null) (hcdt : ∀ sl, σ.cdt sl = none)
    (horig : ∀ sl, AbsSlotA th sl → σ.isOriginalCap sl = revA (L.mem s) (cslotAddrA sl)) :
    CdtRelA st th s σ ⟨[], fun _ => none⟩ where
  tree := Fl4ProofsA64.P1.W7.R.ST.TreeA.empty fun a ha => hnull a ha
  cdt sl _ := by rw [hcdt sl]; rfl
  cdt_slot sl q h := by rw [hcdt sl] at h; cases h
  orig := horig
  par_slot a b e := by cases e
  prev a b e := by cases e

end

end Fl4ProofsA64.P3

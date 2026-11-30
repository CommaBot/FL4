/-
P3 (aarch64, A64-P3 VS gen 1–4): **the A64 VSpace relation `VsRelA`** — FL4's AArch64 ASID table, ASID pools and
Stage-1 page tables against `Fl4SpecA64`'s `arm_asid_table`, `ASIDPool` objects and 4-level `PageTable` objects
(`AARCH64/VSpace`, `AARCH64/Structs`), with the `ArmHighVSpace` windows' level-1 tables (`Ext/ArmHighVSpace`), and
the hardware-root tie `HwTieA` of the ghost `Z.hw`. The twin of x86's `P3/VsRel` (`VsRel`: ASID table and pools) and
`P3/VsPt` (`PtRel`: the page tables of each level), in one record.

**The AArch64 layout** (`vspace.rs`, `layout.rs`; PORTING.md "Concrete widths"): the ASID table is 128 words at
`ks + 772352` (`ks::ASID_TABLE`, `N_ASID_POOLS = 1 << 7`, l4v `asid_high_len = 7`); an ASID pool is a 4 KiB page of
512 words (l4v `asid_low_len = 9`), each `0` or a 4 KiB-aligned root with its kind in the low two bits (`ROOT_S1` = 0,
`ROOT_S2` = 1, `ROOT_HIGH` = 2); a page table is a 4 KiB page of 512 descriptors (`vs_index` = `pt_index` = 9 bits,
`config_ARM_PA_SIZE_BITS_40 = false`); FL4's walk depth `k` (0 for a root, 3 for the last level) is l4v's level
`3 - k` (`max_pt_level = 3`). The addresses are A64 P1's `atAF ksb hi` / `peAF p lo` (`VmRootRd`), the ghost sets are
A64 P1's `VsTy` vocabulary: pools `Pp`, page tables `Tb` with their depth `Lv`, and the joint relation's Stage-2
roots `X` and high windows `Y` (`XSetsA`).

* **`PteRelA Tb Lv k w pte`** (x86 `PML4ERel` … `PTERel`): descriptor word `w` at depth `k` against l4v's `pte`:
  `InvalidPTE` ↔ valid bit clear; `PageTablePTE ppn` ↔ a table descriptor (`e & 3 = 3`) above the last level whose
  address bits (`ADDR_MASK`) are below 2^44 and are `ppn`'s (`ppn_from_pptr`), naming (`table_of`: `pptr(e &
  ADDR_MASK)`) a table of `Tb` one level down; `PagePTE` ↔ a page (`k = 3`, `e & 3 = 3`) or block (`k ∈ {1, 2}`,
  `e & 3 = 1`) descriptor with l4v's `pte_page_addr` FL4's `page_base`, `pte_rights` FL4's `rights_of` (AP[2:1]),
  and the attributes FL4's (`Execute` ↔ UXN clear, `Device` ↔ a non-normal MAIR index, never `Global`: nG is set).
* **`VsRelA Pp Tb Lv X Y mem ksb σ`** (x86 `VsRel` + `PtRel`): `table` (the spec's ASID table entry `hi` is FL4's
  table word, 0 for none), `tmem` (nonzero table words are pools), `pool` (each pool is a spec `ASIDPool` whose
  entry `lo` is FL4's word, untagged: `poolEntA`), `kind` (a nonzero entry's tag names a Stage-1 root of `Tb` at
  depth 0, a Stage-2 root of `X` or a high window of `Y`: `EntKindA`), `pt` (each table of `Tb` is a spec `PageTable`
  of type `VSRootPT_T` at depth 0, `NormalPT_T` below, whose 512 entries are `PteRelA` at its depth), `high` (each
  window of `Y` is the spec's `ext (highVSpace l1)` whose 512 entries are its level-1 table's, `y + 4096`, at depth
  1), `lv` (depths at most 3), `al` (gen 3: every table of `Tb`, the Stage-1 roots included, is page-aligned,
  `4096 ∣ p`; A64 P2's `VsLayA` alignment), and (gen 4) `pal` (pools page-aligned, `bits::ASID_POOL = 12`), `yal`
  (windows 8 KiB-aligned, `bits::HIGH_VSPACE = 13`, so `y + 4096` is page-aligned and `≠ y`), `ytb` (a window's
  level-1 table `y + 4096` is no Stage-1 table of `Tb`). Stage-2 roots' own entries are the next step (Stage-2 descriptor format, P1's
  `QueueS2Ty`); `Stage2CoreA` already relates the objects.
* **The footprint `VsFootA Pp Tb Y ksb`** (x86 `VsLay`'s words): the 128 ASID-table words, the 512 words of every
  pool, every table, and every window's level-1 table. Every such word is a word of A64 P1's `VsR ksb (VsPtA Pp Tb Y)`
  (`VsFootA.vsR`: `PtW` page words or `AsW` table words), so the P1 frames over `VsR` / `VsZ` apply. In `FrameA`'s
  vocabulary they are **non-slot** words: `VsRelA` adds one `FootNA` constructor (`vs`) at integration.
* **Frame lemmas**: `VsRelA.of_mem` (the footprint's words kept), **`VsRelA.of_writesIn`** (a step whose `WritesIn`
  set misses the footprint: the implementation-side frame), `VsFootA.aligned` (the footprint is aligned at aligned
  objects); spec side `VsRelA.of_spec` (the ASID table and the related objects kept) and `VsRelA.of_specSlot` (a
  `SpecSlotA` step, which changes only CNodes, keeps every related object).
* **`vmRootA σ t`** (l4v `set_vm_root`'s choice, x86 `Cr3`'s spec field): the root and ASID `set_vm_root t` installs
  — the thread's slot-1 cap a mapped `VSRootPT_T` page-table cap whose ASID's `vspace_for_asid` is its table: that
  table and ASID; else the global user VSpace with no ASID. **`HwTieA Z s2 σ`** (gen 2, ruling Q3 / Q4): the
  Stage-1 tie `HwS1TieA` (`Z.hw = vmRootA σ σ.curThread`) and the Stage-2 tie `HwS2TieA s2 σ` (a thread with a bound
  VCPU: the ghost VTTBR_EL2 root `s2` is `vmS2RootA`, FL4's `set_stage2_root` choice; vacuous otherwise), a
  separate flat predicate beside `JAtZA` (false between a slot-1 change and the next `set_vm_root`, as in seL4).

**Gen 2 (Architect ruling 13:38Z)**: objects are named by the shifted pointer `specPtr p` (`PtrA`, Q1) in `table`
(`optPtrA`), `pool` / `poolEntA`, `pt`, `high` and `VsObjPA`; new field **`asid0`** (Q5: the pool of ASID-table
entry 0 has entry 0 empty); `HwTieA` split (Q4). `Tb` here is the P3 Stage-1 ghost subset of A64 P1's `Tb` (Q2:
P1's `Tb` also holds the windows' level-0 tables and kernel tables, which are no spec `PageTable`s); integration
passes it as a separate ghost `S1Tb ⊆ Tb`.

**Gen 3 (Architect ruling 14:12Z)**: new field **`al`** (every table of `Tb`, the Stage-1 roots included, is
page-aligned; `VsRelA.al_mod`), so the walk lemmas (`VsWalkA`) and the leaf helpers (`VsLeafA`) need no external
alignment hypothesis. No statement here assumes FL4's RAM below l4v's 511 GiB window (ruling: relations are relative
to `specPtr`'s image).

**Gen 4 (Architect ruling 14:37Z)**: new fields **`pal`**, **`yal`**, **`ytb`**, so a Stage-1 table word is off the
pools and windows by construction (`VsLeafA`'s `VsRelA.slot_offA`); `w0` has no pools, tables or windows
(`VsBootA` vacuous).

No named premise (definitions and lemmas only; the physical-memory bound `paddr < 2^44`, PORTING.md's **[P]**, is a
field of `PteRelA` to be established, not assumed). No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.PtrA
import Fl4ProofsA64.P1.VmRootRd
import Fl4ProofsA64.P1.QueueVsTy
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Descriptor fields (`vspace.rs`, Arm ARM D8.3) -/

/-- The address bits of a descriptor (`ADDR_MASK = 0x0000_ffff_ffff_f000`). -/
def dAddrA (w : U64) : U64 := w &&& 281474976706560#u64

/-- The kernel pointer of the table a table descriptor names (`table_of`: `pptr(e & ADDR_MASK)`, `PPTR_BASE =
0xffff_8000_0000_0000`). -/
def dTabA (w : U64) : U64 := wa (dAddrA w) 18446603336221196288#u64

/-- Bit `k` of a descriptor. -/
def dBitA (w : U64) (k : Nat) : Bool := w.bv.getLsbD k

/-- The shift of the addresses a slot at depth `k` maps (`TOP_LEVEL_SHIFT - 9 k`). -/
def shiftA (k : Nat) : Nat := 39 - 9 * k

/-- A page or block descriptor's output address (`page_base`: the address bits above the shift). -/
def pageBaseA (w : U64) (k : Nat) : Fl4SpecA64.Paddr :=
  (dAddrA w).bv &&& ~~~(BitVec.ofNat 64 (2 ^ shiftA k - 1))

/-- A table descriptor's `ppn` (l4v `ppn_from_pptr`: the address bits from 12 to 44). -/
def ppnA (w : U64) : Fl4SpecA64.Ppn := BitVec.ofNat 32 ((dAddrA w).val / 4096)

/-- AP[2:1] of a descriptor (bits 6–7). -/
def apA (w : U64) : Nat := (w.val / 64) % 4

/-- The rights of a page or block descriptor (`rights_of`, seL4 `vmRightsFromPTE`: AP 1 read-write, 3 read-only,
else kernel only). -/
def pteRightsA (w : U64) : Fl4SpecA64.VMRights :=
  if apA w = 1 then Fl4SpecA64.vmReadWrite else if apA w = 3 then Fl4SpecA64.vmReadOnly
  else Fl4SpecA64.vmKernelOnly

/-- The MAIR index of a descriptor (AttrIndx, bits 2–4; FL4's `ATTR_NORMAL = 0`). -/
def attrIdxA (w : U64) : Nat := (w.val / 4) % 8

/-- The attributes of a page or block descriptor (`make_user_page`): `Execute` iff UXN (bit 54) is clear, `Device`
iff the MAIR index is not normal memory, never `Global` (FL4 sets nG, l4v's `make_user_pte` drops `Global`). -/
structure PteAttrsA (w : U64) (a : Fl4SpecA64.VMAttributes) : Prop where
  exec : Fl4SpecA64.VMAttribute.execute ∈ a ↔ dBitA w 54 = false
  dev : Fl4SpecA64.VMAttribute.device ∈ a ↔ attrIdxA w ≠ 0
  glob : Fl4SpecA64.VMAttribute.global ∉ a

/-- The l4v table type at FL4's depth `k` (`level_type (3 - k)`: the root `VSRootPT_T`, the rest `NormalPT_T`). -/
def ptTyA (k : Nat) : Fl4SpecA64.PtType := if k = 0 then .vsRootPtT else .normalPtT

/-- **A descriptor at depth `k` against l4v's `pte`** (module docstring; x86 `PML4ERel` … `PTERel`). -/
def PteRelA (Tb : Set U64) (Lv : U64 → Nat) (k : Nat) (w : U64) : Fl4SpecA64.PTE → Prop
  | .invalidPTE => dBitA w 0 = false
  | .pageTablePTE ppn => k < 3 ∧ dBitA w 0 = true ∧ dBitA w 1 = true ∧ (dAddrA w).val < 2 ^ 44 ∧ ppn = ppnA w ∧
      dTabA w ∈ Tb ∧ Lv (dTabA w) = k + 1
  | .pagePTE a small attrs rights => 0 < k ∧ k ≤ 3 ∧ dBitA w 0 = true ∧ (dBitA w 1 = true ↔ k = 3) ∧
      small = decide (k = 3) ∧ a = pageBaseA w k ∧ (dAddrA w).val < 2 ^ 44 ∧ rights = pteRightsA w ∧
      PteAttrsA w attrs

/-- A zero word is the invalid descriptor and nothing else. -/
theorem pteRelA_zero {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} {pte : Fl4SpecA64.PTE}
    (h : PteRelA Tb Lv k 0#u64 pte) : pte = .invalidPTE := by
  cases pte with
  | invalidPTE => rfl
  | pageTablePTE _ => exact absurd h.2.1 (by decide)
  | pagePTE _ _ _ _ => exact absurd h.2.2.1 (by decide)

theorem pteRelA_zero_inv (Tb : Set U64) (Lv : U64 → Nat) (k : Nat) : PteRelA Tb Lv k 0#u64 .invalidPTE := by
  show dBitA 0#u64 0 = false; decide

/-! ## ASID pool entries -/

/-- An entry's root, its tag cleared (`raw & !ROOT_TAG`). -/
def untagA (w : U64) : U64 := w &&& 18446744073709551612#u64

/-- An entry's tag (`raw & ROOT_TAG`). -/
def tagA (w : U64) : Nat := w.val % 4

/-- **FL4's pool entry as l4v's `asid_pool_entry`**: `0` is none, else `ASIDPoolVSpace` of the untagged root (the
kind is the object's, `Ext/Stage2` `rootKindAt`). -/
def poolEntA (w : U64) : Option Fl4SpecA64.AsidPoolEntry :=
  if w = 0#u64 then none else some (.asidPoolVSpace (specPtr (untagA w)))

/-- **FL4's ASID-table word as l4v's `arm_asid_table` entry** (gen 2): `0` is none, else the pool's pointer shifted
(`specPtr`, `PtrA`). -/
def optPtrA (w : U64) : Option Fl4SpecA64.ObjRef := if w = 0#u64 then none else some (specPtr w)

/-- **A pool entry's kind** (module docstring): `0`, or tag `ROOT_S1` naming a root of `Tb` (depth 0), tag
`ROOT_S2` a Stage-2 root of `X`, tag `ROOT_HIGH` a high window of `Y`. -/
def EntKindA (Tb : Set U64) (Lv : U64 → Nat) (X Y : Set U64) (w : U64) : Prop :=
  w = 0#u64 ∨ (tagA w = 0 ∧ untagA w ∈ Tb ∧ Lv (untagA w) = 0) ∨ (tagA w = 1 ∧ untagA w ∈ X) ∨
    (tagA w = 2 ∧ untagA w ∈ Y)

/-! ## The relation -/

/-- **The A64 VSpace relation** (module docstring; x86 `VsRel` with `PtRel`). -/
structure VsRelA (Pp Tb : Set U64) (Lv : U64 → Nat) (X Y : Set U64) (mem : U64 → U64) (ksb : U64)
    (σ : Fl4SpecA64.State Unit) : Prop where
  table : ∀ hi : U64, hi.val < 128 →
    σ.archState.armAsidTable (BitVec.ofNat 7 hi.val) = optPtrA (mem (atAF ksb hi))
  tmem : ∀ hi : U64, hi.val < 128 → mem (atAF ksb hi) ≠ 0#u64 → mem (atAF ksb hi) ∈ Pp
  pool : ∀ p ∈ Pp, ∃ f, σ.kheap (specPtr p) = some (.archObj (.asidPool f)) ∧
    ∀ lo : U64, lo.val < 512 → f (BitVec.ofNat 9 lo.val) = poolEntA (mem (peAF p lo))
  kind : ∀ p ∈ Pp, ∀ lo : U64, lo.val < 512 → EntKindA Tb Lv X Y (mem (peAF p lo))
  asid0 : mem (atAF ksb 0#u64) ≠ 0#u64 → mem (peAF (mem (atAF ksb 0#u64)) 0#u64) = 0#u64
  pt : ∀ p ∈ Tb, ∃ t, σ.kheap (specPtr p) = some (.archObj (.pageTable t)) ∧ Fl4SpecA64.ptType t = ptTyA (Lv p) ∧
    ∀ i : U64, i.val < 512 → PteRelA Tb Lv (Lv p) (mem (peAF p i)) (Fl4SpecA64.ptApply t i.bv)
  high : ∀ y ∈ Y, ∃ l1, σ.kheap (specPtr y) = some (.archObj (.ext (.highVSpace l1))) ∧
    ∀ i : U64, (h : i.val < 512) → PteRelA Tb Lv 1 (mem (peAF (wa y 4096#u64) i)) (l1 ⟨i.val, h⟩)
  lv : ∀ p ∈ Tb, Lv p ≤ 3
  al : ∀ p ∈ Tb, 4096 ∣ p.val
  pal : ∀ p ∈ Pp, 4096 ∣ p.val
  yal : ∀ y ∈ Y, 8192 ∣ y.val
  ytb : ∀ y ∈ Y, wa y 4096#u64 ∉ Tb

/-- A related table is page-aligned (the field `al`, as a remainder). -/
theorem VsRelA.al_mod {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {p : U64} (hp : p ∈ Tb) : p.val % 4096 = 0 :=
  Nat.mod_eq_zero_of_dvd (R.al p hp)

/-! ## The footprint -/

/-- **The words `VsRelA` reads** (module docstring). -/
inductive VsFootA (Pp Tb Y : Set U64) (ksb : U64) : U64 → Prop
  | asid (hi : U64) : hi.val < 128 → VsFootA Pp Tb Y ksb (atAF ksb hi)
  | pool (p lo : U64) : p ∈ Pp → lo.val < 512 → VsFootA Pp Tb Y ksb (peAF p lo)
  | pt (p i : U64) : p ∈ Tb → i.val < 512 → VsFootA Pp Tb Y ksb (peAF p i)
  | high (y i : U64) : y ∈ Y → i.val < 512 → VsFootA Pp Tb Y ksb (peAF (wa y 4096#u64) i)

/-- The pages `VsRelA` reads (pools, tables, the windows' level-1 tables), as A64 P1's `PtW` set. -/
def VsPtA (Pp Tb Y : Set U64) : Set U64 := {p | p ∈ Pp ∨ p ∈ Tb ∨ ∃ y ∈ Y, p = wa y 4096#u64}

theorem wm8_valA {x : U64} (hx : x.val < 512) : (core.num.U64.wrapping_mul x 8#u64).val = 8 * x.val := by
  have := mul8_val (x := x) (by omega); omega

/-- **The footprint is A64 P1's `VsR` vocabulary** (module docstring): every word is a `PtW` page word of `VsPtA`
or an `AsW` ASID-table word. -/
theorem VsFootA.vsR {Pp Tb Y : Set U64} {ksb b : U64} (h : VsFootA Pp Tb Y ksb b) : VsR ksb (VsPtA Pp Tb Y) b := by
  cases h with
  | asid hi hh =>
    refine Or.inr ⟨wa 772352#u64 (core.num.U64.wrapping_mul hi 8#u64), ?_, ?_, ?_, rfl⟩ <;>
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits] <;>
      omega
  | pool p lo hp hl =>
    exact Or.inl ⟨p, Or.inl hp, _, by rw [wm8_valA hl]; omega, by rw [wm8_valA hl]; omega, rfl⟩
  | pt p i hp hi =>
    exact Or.inl ⟨p, Or.inr (Or.inl hp), _, by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩
  | high y i hy hi =>
    exact Or.inl ⟨_, Or.inr (Or.inr ⟨y, hy, rfl⟩), _, by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩

theorem peAF_valA {p lo : U64} (hp : p.val + 4096 ≤ 2 ^ 64) (hl : lo.val < 512) :
    (peAF p lo).val = p.val + 8 * lo.val := by
  unfold peAF
  rw [wa_valm, wm8_valA hl]
  omega

theorem atAF_valA {kb hi : U64} (hk : kb.val + 788736 ≤ 2 ^ 64) (hh : hi.val < 128) :
    (atAF kb hi).val = kb.val + 772352 + 8 * hi.val := by
  have hkb := kb.hBounds
  have hib := hi.hBounds
  unfold atAF
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
    UScalar.size] at hkb hib ⊢
  omega

/-- **The footprint is aligned** at an aligned kernel-state block and page-aligned pools, tables and windows (A64
P1's `VsLayA.al`; the windows are 8 KiB objects, `bits::HIGH_VSPACE = 13`). -/
theorem VsFootA.aligned {Pp Tb Y : Set U64} {ksb : U64} (hk : ksb.val % 8 = 0 ∧ ksb.val + 788736 ≤ 2 ^ 64)
    (hP : ∀ p, p ∈ Pp ∨ p ∈ Tb → p.val % 4096 = 0 ∧ p.val + 4096 ≤ 2 ^ 64)
    (hY : ∀ y ∈ Y, y.val % 4096 = 0 ∧ y.val + 8192 ≤ 2 ^ 64) :
    ∀ b, VsFootA Pp Tb Y ksb b → Aligned b := by
  intro b h
  cases h with
  | asid hi hh => show _ % 8 = 0; rw [atAF_valA hk.2 hh]; omega
  | pool p lo hp hl =>
    have := hP p (Or.inl hp); show _ % 8 = 0; rw [peAF_valA this.2 hl]; omega
  | pt p i hp hi =>
    have := hP p (Or.inr hp); show _ % 8 = 0; rw [peAF_valA this.2 hi]; omega
  | high y i hy hi =>
    have := hY y hy
    have e : (wa y 4096#u64).val = y.val + 4096 := by
      rw [wa_valm]
      have : (4096#u64 : U64).val = 4096 := rfl
      rw [this]; omega
    show _ % 8 = 0
    rw [peAF_valA (by omega) hi, e]; omega

/-! ## Frame lemmas, implementation side -/

section frame
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {ksb : U64} {σ : Fl4SpecA64.State Unit}

/-- **`VsRelA` reads only its footprint** (x86 `VsRel` / `PtRel` frames). -/
theorem VsRelA.of_mem {mem mem' : U64 → U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (h : ∀ b, VsFootA Pp Tb Y ksb b → mem' b = mem b) : VsRelA Pp Tb Lv X Y mem' ksb σ where
  table hi hh := by rw [h _ (.asid hi hh)]; exact R.table hi hh
  tmem hi hh h0 := by
    rw [h _ (.asid hi hh)] at h0 ⊢; exact R.tmem hi hh h0
  pool p hp := by
    obtain ⟨f, hk, hf⟩ := R.pool p hp
    exact ⟨f, hk, fun lo hl => by rw [h _ (.pool p lo hp hl)]; exact hf lo hl⟩
  kind p hp lo hl := by rw [h _ (.pool p lo hp hl)]; exact R.kind p hp lo hl
  asid0 h0 := by
    rw [h _ (.asid 0#u64 (by decide))] at h0 ⊢
    rw [h _ (.pool _ 0#u64 (R.tmem 0#u64 (by decide) h0) (by decide))]
    exact R.asid0 h0
  pt p hp := by
    obtain ⟨t, hk, ht, he⟩ := R.pt p hp
    exact ⟨t, hk, ht, fun i hi => by rw [h _ (.pt p i hp hi)]; exact he i hi⟩
  high y hy := by
    obtain ⟨l1, hk, he⟩ := R.high y hy
    exact ⟨l1, hk, fun i hi => by rw [h _ (.high y i hy hi)]; exact he i hi⟩
  lv := R.lv
  al := R.al
  pal := R.pal
  yal := R.yal
  ytb := R.ytb

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The implementation-side frame** (module docstring): a step that writes only `W` words (A64 P1's `WritesIn`),
none of them a footprint word, keeps `VsRelA` (the kernel base is kept by `WritesIn`). -/
theorem VsRelA.of_writesIn {s s' : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {W : U64 → Prop}
    (hw : WritesIn st s s' W) (hW : ∀ b, W b → ¬ VsFootA Pp Tb Y (L.ksb s) b)
    (hal : ∀ b, VsFootA Pp Tb Y (L.ksb s) b → Aligned b) : VsRelA Pp Tb Lv X Y (L.mem s') (L.ksb s') σ := by
  rw [hw.1]
  exact R.of_mem fun b hb => hw.2.2 b (hal b hb) fun e => hW b e hb

end

/-! ## Frame lemmas, spec side -/

/-- An object `VsRelA` relates: a pool, a table or a window. -/
def VsObjPA (Pp Tb Y : Set U64) (p : Fl4SpecA64.ObjRef) : Prop :=
  (∃ q ∈ Pp, specPtr q = p) ∨ (∃ q ∈ Tb, specPtr q = p) ∨ (∃ q ∈ Y, specPtr q = p)

/-- **The spec-side frame**: the ASID table and the related objects kept. -/
theorem VsRelA.of_spec {mem : U64 → U64} {σ' : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hk : ∀ p, VsObjPA Pp Tb Y p → σ'.kheap p = σ.kheap p) : VsRelA Pp Tb Lv X Y mem ksb σ' where
  table hi hh := by rw [ht]; exact R.table hi hh
  tmem := R.tmem
  pool p hp := by rw [hk _ (Or.inl ⟨p, hp, rfl⟩)]; exact R.pool p hp
  kind := R.kind
  asid0 := R.asid0
  pt p hp := by rw [hk _ (Or.inr (Or.inl ⟨p, hp, rfl⟩))]; exact R.pt p hp
  high y hy := by rw [hk _ (Or.inr (Or.inr ⟨y, hy, rfl⟩))]; exact R.high y hy
  lv := R.lv
  al := R.al
  pal := R.pal
  yal := R.yal
  ytb := R.ytb

/-- The related objects are no CNodes. -/
theorem VsRelA.not_cnode {mem : U64 → U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {p : Fl4SpecA64.ObjRef}
    (hp : VsObjPA Pp Tb Y p) {r : Nat} {cs : Fl4SpecA64.CnodeContents} : σ.kheap p ≠ some (.cnode r cs) := by
  intro e
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨f, hk, -⟩ := R.pool q hq; rw [hk] at e; cases e
  · obtain ⟨t, hk, -⟩ := R.pt q hq; rw [hk] at e; cases e
  · obtain ⟨l1, hk, -⟩ := R.high q hq; rw [hk] at e; cases e

/-- The related objects are no TCBs. -/
theorem VsRelA.not_tcb {mem : U64 → U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {p : Fl4SpecA64.ObjRef}
    (hp : VsObjPA Pp Tb Y p) {x : Fl4SpecA64.Tcb} : σ.kheap p ≠ some (.tcb x) := by
  intro e
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨f, hk, -⟩ := R.pool q hq; rw [hk] at e; cases e
  · obtain ⟨t, hk, -⟩ := R.pt q hq; rw [hk] at e; cases e
  · obtain ⟨l1, hk, -⟩ := R.high q hq; rw [hk] at e; cases e

/-- **`VsRelA` across a slot-only spec step** (`SpecSlotA`, `FrameA`: every object kept or a CNode before and after;
the ASID table kept, which `SpecSlotA` does not record). -/
theorem VsRelA.of_specSlot {mem : U64 → U64} {σ' : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (HS : SpecSlotA σ σ') (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable) :
    VsRelA Pp Tb Lv X Y mem ksb σ' :=
  R.of_spec ht fun p hp => by
    rcases HS.kh p with e | ⟨r, cs, cs', h1, -⟩ | ⟨x, x', h1, -⟩
    · exact e
    · exact absurd h1 (R.not_cnode hp)
    · exact absurd h1 (R.not_tcb hp)

end frame

/-! ## The hardware-root tie -/

/-- The cap in a thread's slot 1 (`tcb_vtable`), if the thread is a TCB. -/
def vtCapA (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : Option Fl4SpecA64.Cap :=
  match σ.kheap t with
  | some (.tcb x) => Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex 1)
  | _ => none

/-- **The root `set_vm_root t` installs** (module docstring; l4v `set_vm_root`: `arm_context_switch pt asid` for a
mapped `VSRootPT_T` cap whose ASID's `vspace_for_asid` is its table, else `set_global_user_vspace`). -/
def vmRootA (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : HwRootA :=
  match vtCapA σ t with
  | some (.archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, _)))) =>
      if Fl4SpecA64.vspaceForAsid asid σ = some pt then ⟨pt, some asid⟩
      else ⟨σ.archState.armUsGlobalVspace, none⟩
  | _ => ⟨σ.archState.armUsGlobalVspace, none⟩

/-- **The Stage-1 tie** (module docstring; x86 `x64_current_cr3`): the ghost root is what `set_vm_root` of the
current thread installs. -/
def HwS1TieA (Z : XSetsA) (σ : Fl4SpecA64.State Unit) : Prop := Z.hw = vmRootA σ σ.curThread

/-- The VCPU bound to a thread (l4v `tcb_vcpu`), if the thread is a TCB. -/
def vcpuOfA (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : Option Fl4SpecA64.ObjRef :=
  match σ.kheap t with
  | some (.tcb x) => x.tcbArch.tcbVcpu
  | _ => none

/-- **The Stage-2 root `set_vm_root t` installs for a VCPU thread** (gen 2, ruling Q4; FL4 `set_stage2_root`,
`vspace.rs` 345–353): the thread's slot-1 cap an assigned Stage-2 VSpace cap whose ASID still names it as a
Stage-2 root (`ept::find`, `Ext/Stage2` `findExtRoot .stage2`): that root and ASID; else `none` (VTTBR_EL2 `0`,
VMID `0`). -/
def vmS2RootA (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : Option HwRootA :=
  match vtCapA σ t with
  | some (.archObjectCap (.ext (.stage2VSpaceCap r (some asid)))) =>
      if Fl4SpecA64.vspaceForAsid asid σ = some r ∧ Fl4SpecA64.rootKindAt σ r = .stage2 then some ⟨r, some asid⟩
      else none
  | _ => none

/-- **The Stage-2 tie** (gen 2, ruling Q4): when the current thread has a bound VCPU, the ghost Stage-2 root `s2`
(VTTBR_EL2: `none` for `0`) is what FL4's `set_vm_root` installs (`set_kernel_vm_root` + `set_stage2_root`); vacuous
for a thread with no VCPU (every thread at `w0` / `w1`, where `Z.V = ∅`). The ghost `s2` is not a field of
`XSetsA` (JointA is not edited): a parameter until the merge (handoff). The `TS_RUNNING_VM` case (a native thread
running a guest's Stage-2 root, `vspace.rs` 394–402) is not covered: no Stage-2 operation yet. -/
def HwS2TieA (s2 : Option HwRootA) (σ : Fl4SpecA64.State Unit) : Prop :=
  vcpuOfA σ σ.curThread ≠ none → s2 = vmS2RootA σ σ.curThread

/-- **The hardware-root tie** (module docstring; gen 2: the Stage-1 / Stage-2 split of ruling Q4). -/
def HwTieA (Z : XSetsA) (s2 : Option HwRootA) (σ : Fl4SpecA64.State Unit) : Prop :=
  HwS1TieA Z σ ∧ HwS2TieA s2 σ

/-- A thread without a VCPU makes the Stage-2 tie vacuous. -/
theorem HwS2TieA.of_none {s2 : Option HwRootA} {σ : Fl4SpecA64.State Unit} (h : vcpuOfA σ σ.curThread = none) :
    HwS2TieA s2 σ := fun h' => absurd h h'

/-- A thread whose slot 1 holds no mapped `VSRootPT_T` cap runs on the global user VSpace. -/
theorem vmRootA_global {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef}
    (h : ∀ pt asid v, vtCapA σ t ≠ some (.archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, v))))) :
    vmRootA σ t = ⟨σ.archState.armUsGlobalVspace, none⟩ := by
  unfold vmRootA
  split
  next pt asid v heq => exact absurd heq (h pt asid v)
  next => rfl

/-- The Stage-1 tie across a spec step that keeps the current thread's TCB, the global VSpace, and
`vspace_for_asid`. -/
theorem HwS1TieA.of_spec {Z : XSetsA} {σ σ' : Fl4SpecA64.State Unit} (h : HwS1TieA Z σ)
    (hc : σ'.curThread = σ.curThread) (hk : σ'.kheap σ.curThread = σ.kheap σ.curThread)
    (hg : σ'.archState.armUsGlobalVspace = σ.archState.armUsGlobalVspace)
    (hv : ∀ a, Fl4SpecA64.vspaceForAsid a σ' = Fl4SpecA64.vspaceForAsid a σ) : HwS1TieA Z σ' := by
  unfold HwS1TieA at h ⊢
  rw [h, hc]
  have e : vtCapA σ' σ.curThread = vtCapA σ σ.curThread := by unfold vtCapA; rw [hk]
  unfold vmRootA
  rw [e, hg]
  simp only [hv]

/-- The Stage-2 tie across the same steps, the root kinds kept. -/
theorem HwS2TieA.of_spec {s2 : Option HwRootA} {σ σ' : Fl4SpecA64.State Unit} (h : HwS2TieA s2 σ)
    (hc : σ'.curThread = σ.curThread) (hk : σ'.kheap σ.curThread = σ.kheap σ.curThread)
    (hv : ∀ a, Fl4SpecA64.vspaceForAsid a σ' = Fl4SpecA64.vspaceForAsid a σ)
    (hr : ∀ r, Fl4SpecA64.rootKindAt σ' r = Fl4SpecA64.rootKindAt σ r) : HwS2TieA s2 σ' := by
  unfold HwS2TieA at h ⊢
  have e : vtCapA σ' σ.curThread = vtCapA σ σ.curThread := by unfold vtCapA; rw [hk]
  have ev : vcpuOfA σ' σ.curThread = vcpuOfA σ σ.curThread := by unfold vcpuOfA; rw [hk]
  rw [hc, ev]
  intro hn
  rw [h hn]
  unfold vmS2RootA
  rw [e]
  simp only [hv, hr]

/-- **The tie across a spec step** keeping the current thread's TCB, the global VSpace, `vspace_for_asid` and the
root kinds. -/
theorem HwTieA.of_spec {Z : XSetsA} {s2 : Option HwRootA} {σ σ' : Fl4SpecA64.State Unit} (h : HwTieA Z s2 σ)
    (hc : σ'.curThread = σ.curThread) (hk : σ'.kheap σ.curThread = σ.kheap σ.curThread)
    (hg : σ'.archState.armUsGlobalVspace = σ.archState.armUsGlobalVspace)
    (hv : ∀ a, Fl4SpecA64.vspaceForAsid a σ' = Fl4SpecA64.vspaceForAsid a σ)
    (hr : ∀ r, Fl4SpecA64.rootKindAt σ' r = Fl4SpecA64.rootKindAt σ r) : HwTieA Z s2 σ' :=
  ⟨h.1.of_spec hc hk hg hv, h.2.of_spec hc hk hv hr⟩

end

end Fl4ProofsA64.P3

/-
P3 (aarch64, A64-P3 ExtVsA gen 1): **the Stage-2 / `ArmHighVSpace` relation `ExtVsRelA`** — FL4's Stage-2 roots and
Stage-2 page tables (`ept.rs`, object type 13 and the `Cap::PageTable`s mapped below it) and the high windows'
level-0 entry (`vspace.rs` `init_high_vspace`) against `Fl4SpecA64/Ext/Stage2`'s `stage2Root` objects and normal
`PageTable`s, under `specPtr`. A sibling record of `VsRelA` (which already relates the windows' level-1 tables and
the Stage-1 tables below them); it is stated over `VsRelA`'s ghosts `Pp` / `Tb` / `Y` and the joint relation's `X`,
plus two new ghosts: the Stage-2 tables `T2` and the shift `Sh2 t` of the addresses an entry of `t` maps.
x86 counterpart: `P3/EptRel` (`EptRel`, the EPT tables) and the EPT half of `VmEptState`.

* **`DescRelE G sh w pte`** — a descriptor word `w` at a slot of shift `sh` against the spec's `pte`, for any table
  vocabulary `G t sh'` ("`t` is a table whose entries map `2^sh'` bytes"): invalid ↔ bit 0 clear; `PageTablePTE`
  ↔ a table descriptor (`e & 3 = 3`) above the page level whose address bits are `ppn`'s and name a `G` table one
  level down (`table_of`); `PagePTE` ↔ a leaf (bit 0; bit 1 iff `sh = 12`) whose base is FL4's `page_base` /
  `leaf_base` at `sh` (`baseShE`). It is the shift-indexed form of VS's `PteRelA` (`descE_of_pteRel`: a `PteRelA`
  at depth `k ≥ 1` is a `DescRelE (G1E Tb Lv)` at shift `39 - 9k`), and the Stage-2 format's common part (`ept.rs`
  `is_table` / `is_leaf` / `leaf_base` have the Stage-1 bit layout); `S2AttrE` adds a Stage-2 leaf's `S2AP`
  rights, `XN` and `MemAttr`.
* **`GoodTabE G mem σ`** — every `G` table is page-aligned, a spec normal `PageTable` at `specPtr t`, and its 512
  entries are `DescRelE` at its shift: the walk's only requirement on the tables below a root. `VsRelA.goodE`
  (Stage-1 tables under a window, `G1E`) and `ExtVsRelA.goodE` (Stage-2 tables, `G2E`).
* **`ExtVsRelA Pp Tb X Y T2 Sh2 mem σ`** — `s2root` (each root of `X` is the spec's `stage2Root es`, its first
  `s2Geom.topMask + 1` entries `DescRelE` / `S2AttrE` at `s2Geom.topShift`), `s2pt` (each table of `T2` a spec
  normal `PageTable` with `DescRelE` / `S2AttrE` entries at `Sh2 t`), `tsh` (`12 ≤ Sh2 t ≤ 39`), `wl0` (each window's
  level-0 entry `HIGH_L0_INDEX = 511` is the table descriptor of its level-1 table `y + 4096`, as
  `init_high_vspace` writes it), `wlo` (gen 3: its level-0 entries `0..255` are zero), `xal` / `tal` (roots 8 KiB-, tables 4 KiB-aligned: `bits::STAGE2_VSPACE = 13`),
  and the page disjointness `pgd` / `t2x` / `ypg` (a Stage-2 page is no pool, Stage-1 table, window level-1 table or
  window; a Stage-2 table is no page of a root; a window's level-0 page is no `VsRelA` page).
* **Footprint `ExtFootE X Y T2`** — the two pages of every root, every Stage-2 table's 512 words, every window's
  level-0 entry `511` and (gen 3) entries `0..255`: all **non-slot** words of `FrameA`'s vocabulary (at integration one `FootNA.ext` constructor, beside
  `FootNA.vs`). `ExtFootE.pgE`: each is a word `peAF q j` of a page-aligned page `q` of `S2PgE X T2` or a window.
* **Frame lemmas**: `ExtVsRelA.of_mem` (footprint words kept), **`ExtVsRelA.of_writesIn`** (a step whose `WritesIn`
  set misses the footprint), `ExtVsRelA.of_spec` (the roots and Stage-2 tables kept), `ExtVsRelA.foot_alignedE`;
  the cross frames **`VsRelA.of_s2WriteE`** (a write into a Stage-2 page keeps `VsRelA` on both sides) and
  **`ExtVsRelA.of_vsWriteE`** (a write into a `VsRelA` page keeps `ExtVsRelA`).

**How it joins `JAtZA` later**: `XSetsA` gains `T2` / `Sh2`; `JAtZA.ext : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2
(L.mem s) σ` beside `JAtZA.vs`; `FootNA.ext (w) : ExtFootE Z.X Z.Y Z.T2 w → FootNA Z s w`, `SlotApA.ext` (the words lie
in no slot / TCB, as `SlotApA.vs`); `of_slot` / `of_spec` carry it by `ExtVsRelA.of_mem` / `of_spec` (no `SpecSlotA`
step touches a root or a page table). The fields `xal` / `tal` / `pgd` / `t2x` / `ypg` / `wl0` come from A64 P1's
`S2Ty` / `VsTy` / `HiTy` typing at that point.

No named premise (definitions and frame lemmas). No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.VsUnmapA
import Fl4ProofsA64.P3.ExtVsSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Descriptors at a shift -/

/-- The output address of a leaf at shift `sh` (`page_base` / `leaf_base`). -/
def baseShE (w : U64) (sh : Nat) : Fl4SpecA64.Paddr := (dAddrA w).bv &&& ~~~(BitVec.ofNat 64 (2 ^ sh - 1))

/-- **A descriptor at a slot of shift `sh`** (module docstring). -/
abbrev DescRelE (G : U64 → Nat → Prop) (sh : Nat) (w : U64) : Fl4SpecA64.PTE → Prop
  | .invalidPTE => dBitA w 0 = false
  | .pageTablePTE ppn => 12 < sh ∧ dBitA w 0 = true ∧ dBitA w 1 = true ∧ (dAddrA w).val < 2 ^ 44 ∧ ppn = ppnA w ∧
      G (dTabA w) (sh - 9)
  | .pagePTE a _ _ _ => dBitA w 0 = true ∧ (dBitA w 1 = true ↔ sh = 12) ∧ a = baseShE w sh ∧ (dAddrA w).val < 2 ^ 44

theorem descRelE_zero (G : U64 → Nat → Prop) (sh : Nat) : DescRelE G sh 0#u64 .invalidPTE := by
  show dBitA 0#u64 0 = false; decide

/-- A Stage-2 leaf's rights (`s2_rights_of`: `S2AP` 3 read-write, 1 read-only, else none). -/
def s2RightsE (w : U64) : Fl4SpecA64.VMRights :=
  if apA w = 3 then Fl4SpecA64.vmReadWrite else if apA w = 1 then Fl4SpecA64.vmReadOnly else Fl4SpecA64.vmKernelOnly

/-- **A Stage-2 leaf's attributes** (`make_s2_leaf`): small iff the page level, the rights `s2RightsE`, `Execute`
iff `XN` (bit 54) clear, `Device` iff `MemAttr` (bits 2–5) is not normal write-back, never `Global`. -/
abbrev S2AttrE (sh : Nat) (w : U64) : Fl4SpecA64.PTE → Prop
  | .pagePTE _ small attrs rights => small = decide (sh = 12) ∧ rights = s2RightsE w ∧
      (Fl4SpecA64.VMAttribute.execute ∈ attrs ↔ dBitA w 54 = false) ∧
      (Fl4SpecA64.VMAttribute.device ∈ attrs ↔ (w.val / 4) % 16 ≠ 15) ∧ Fl4SpecA64.VMAttribute.global ∉ attrs
  | _ => True

/-- The Stage-1 tables below a window: a table of `Tb` below the root level, at its depth's shift. -/
abbrev G1E (Tb : Set U64) (Lv : U64 → Nat) (t : U64) (sh : Nat) : Prop := t ∈ Tb ∧ 1 ≤ Lv t ∧ sh = 39 - 9 * Lv t

/-- The Stage-2 tables at their shift. -/
abbrev G2E (T2 : Set U64) (Sh2 : U64 → Nat) (t : U64) (sh : Nat) : Prop := t ∈ T2 ∧ Sh2 t = sh

/-- **The tables below a root are walkable** (module docstring). -/
abbrev GoodTabE (G : U64 → Nat → Prop) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t sh, G t sh → 12 ≤ sh ∧ sh ≤ 39 ∧ t.val % 4096 = 0 ∧ ∃ pt, σ.kheap (specPtr t) = some (.archObj (.pageTable pt)) ∧
    Fl4SpecA64.ptType pt = .normalPtT ∧ ∀ i : U64, i.val < 512 →
      DescRelE G sh (mem (peAF t i)) (Fl4SpecA64.ptApply pt i.bv)

/-- **A Stage-1 descriptor below the root is a `DescRelE` at its depth's shift** (module docstring). -/
theorem descE_of_pteRel {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} {w : U64} {pte : Fl4SpecA64.PTE} (hk1 : 1 ≤ k)
    (hk3 : k ≤ 3) (h : PteRelA Tb Lv k w pte) : DescRelE (G1E Tb Lv) (39 - 9 * k) w pte := by
  cases pte with
  | invalidPTE => exact h
  | pageTablePTE ppn =>
    obtain ⟨hk, h0, h1, h44, hp, hT, hL⟩ := h
    exact ⟨by omega, h0, h1, h44, hp, hT, by omega, by rw [hL]; omega⟩
  | pagePTE a sm at' rt =>
    obtain ⟨-, -, h0, h1, -, ha, h44, -⟩ := h
    exact ⟨h0, h1.trans ⟨fun e => by omega, fun e => by omega⟩, ha, h44⟩

/-- **`VsRelA`'s Stage-1 tables below the root level are walkable** (module docstring). -/
theorem VsRelA.goodE {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) : GoodTabE (G1E Tb Lv) mem σ := by
  rintro t sh ⟨ht, h1, rfl⟩
  have h3 := R.lv t ht
  obtain ⟨pt, hk, hty, he⟩ := R.pt t ht
  refine ⟨by omega, by omega, R.al_mod ht, pt, hk, ?_, fun i hi => descE_of_pteRel h1 h3 (he i hi)⟩
  rw [hty]; unfold ptTyA; rw [if_neg (by omega)]

/-! ## The relation -/

/-- The pages of the Stage-2 objects: every table of `T2`, both pages of every root of `X`. -/
def S2PgE (X T2 : Set U64) : Set U64 := {q | q ∈ T2 ∨ ∃ r ∈ X, q = r ∨ q = wa r 4096#u64}

/-- **The Stage-2 / high-window relation** (module docstring). -/
structure ExtVsRelA (Pp Tb X Y T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) :
    Prop where
  s2root : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) ∧
    ∀ i : U64, (h : i.val < 1024) → i.val < Fl4SpecA64.s2Geom.topMask + 1 →
      DescRelE (G2E T2 Sh2) Fl4SpecA64.s2Geom.topShift (mem (peAF r i)) (es ⟨i.val, h⟩) ∧
      S2AttrE Fl4SpecA64.s2Geom.topShift (mem (peAF r i)) (es ⟨i.val, h⟩)
  s2pt : ∀ t ∈ T2, ∃ pt, σ.kheap (specPtr t) = some (.archObj (.pageTable pt)) ∧
    Fl4SpecA64.ptType pt = .normalPtT ∧ ∀ i : U64, i.val < 512 →
      DescRelE (G2E T2 Sh2) (Sh2 t) (mem (peAF t i)) (Fl4SpecA64.ptApply pt i.bv) ∧
      S2AttrE (Sh2 t) (mem (peAF t i)) (Fl4SpecA64.ptApply pt i.bv)
  tsh : ∀ t ∈ T2, 12 ≤ Sh2 t ∧ Sh2 t ≤ 39
  wl0 : ∀ y ∈ Y, dBitA (mem (peAF y 511#u64)) 0 = true ∧ dBitA (mem (peAF y 511#u64)) 1 = true ∧
    dTabA (mem (peAF y 511#u64)) = wa y 4096#u64
  /-- (ExtVsA gen 3) the window's level-0 entries `0..255` are zero (`init_high_vspace` copies the kernel's TTBR1
  level-0 entries, which map nothing below index 256). -/
  wlo : ∀ y ∈ Y, ∀ i : U64, i.val < 256 → mem (peAF y i) = 0#u64
  xal : ∀ r ∈ X, 8192 ∣ r.val
  tal : ∀ t ∈ T2, 4096 ∣ t.val
  pgd : ∀ q ∈ S2PgE X T2, q ∉ VsPtA Pp Tb Y ∧ q ∉ Y
  t2x : ∀ t ∈ T2, ∀ r ∈ X, t ≠ r ∧ t ≠ wa r 4096#u64
  ypg : ∀ y ∈ Y, y ∉ VsPtA Pp Tb Y
  ypp : ∀ y ∈ Y, wa y 4096#u64 ∉ Pp

section rel
variable {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- **The Stage-2 tables are walkable** (module docstring). -/
theorem ExtVsRelA.goodE {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) : GoodTabE (G2E T2 Sh2) mem σ := by
  rintro t sh ⟨ht, rfl⟩
  obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
  exact ⟨(E.tsh t ht).1, (E.tsh t ht).2, Nat.mod_eq_zero_of_dvd (E.tal t ht), pt, hk, hty, fun i hi => (he i hi).1⟩

end rel

/-! ## Words and pages -/

theorem peAF_val1kE {p i : U64} (hp : p.val + 8192 ≤ 2 ^ 64) (hi : i.val < 1024) :
    (peAF p i).val = p.val + 8 * i.val := by
  unfold peAF
  rw [wa_valP]
  have e : (core.num.U64.wrapping_mul i 8#u64).val = 8 * i.val := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  rw [e]
  simp only [Nat.reducePow] at hp ⊢
  omega

theorem al8kE {r : U64} (hr : 8192 ∣ r.val) : r.val + 8192 ≤ 2 ^ 64 := by
  have hb : r.val < 2 ^ 64 := r.bv.isLt
  simp only [Nat.reducePow] at hb ⊢
  omega

/-- **A root's word lies in one of its two pages** (`bits::STAGE2_VSPACE = 13`: 1024 entries). -/
theorem rootWordE {r i : U64} (hr : 8192 ∣ r.val) (hi : i.val < 1024) :
    ∃ q j : U64, (q = r ∨ q = wa r 4096#u64) ∧ j.val < 512 ∧ peAF r i = peAF q j := by
  by_cases h : i.val < 512
  · exact ⟨r, i, Or.inl rfl, h, rfl⟩
  · have hj : (⟨BitVec.ofNat 64 (i.val - 512)⟩ : U64).val = i.val - 512 := by
      show (BitVec.ofNat 64 (i.val - 512)).toNat = _
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      simp only [Nat.reducePow]
      omega
    refine ⟨wa r 4096#u64, ⟨BitVec.ofNat 64 (i.val - 512)⟩, Or.inr rfl, by rw [hj]; omega, ?_⟩
    apply UScalar.eq_of_val_eq
    have h8 := al8kE hr
    rw [peAF_val1kE h8 hi, peAF_valA (by rw [waWin_valA hr]; omega) (by rw [hj]; omega), waWin_valA hr, hj]
    omega

/-- Words of two different page-aligned pages differ. -/
theorem pgNeE {p q i j : U64} (hp : 4096 ∣ p.val) (hq : 4096 ∣ q.val) (hi : i.val < 512) (hj : j.val < 512)
    (hne : p ≠ q) : peAF p i ≠ peAF q j :=
  fun e => hne (peAF_injA (Nat.mod_eq_zero_of_dvd hp) (Nat.mod_eq_zero_of_dvd hq) hi hj e).1

theorem al4kE {r : U64} (hr : 8192 ∣ r.val) : 4096 ∣ r.val := Nat.dvd_trans (by decide) hr

theorem al4kHiE {r : U64} (hr : 8192 ∣ r.val) : 4096 ∣ (wa r 4096#u64).val :=
  Nat.dvd_of_mod_eq_zero (waWin_modA hr)

/-- Two windows (or roots) never share a page: `y + 4096 ≠ y'` for 8 KiB-aligned objects. -/
theorem hiNeE {y y' : U64} (hy : 8192 ∣ y.val) (hy' : 8192 ∣ y'.val) : wa y 4096#u64 ≠ y' := fun e => by
  have := congrArg UScalar.val e
  rw [waWin_valA hy] at this
  omega

/-! ## The footprint -/

/-- **The words `ExtVsRelA` reads** (module docstring). -/
inductive ExtFootE (X Y T2 : Set U64) : U64 → Prop
  | s2lo (r i : U64) : r ∈ X → i.val < 512 → ExtFootE X Y T2 (peAF r i)
  | s2hi (r i : U64) : r ∈ X → i.val < 512 → ExtFootE X Y T2 (peAF (wa r 4096#u64) i)
  | s2pt (t i : U64) : t ∈ T2 → i.val < 512 → ExtFootE X Y T2 (peAF t i)
  | wl0 (y : U64) : y ∈ Y → ExtFootE X Y T2 (peAF y 511#u64)
  | wlo (y i : U64) : y ∈ Y → i.val < 256 → ExtFootE X Y T2 (peAF y i)

theorem rootFootE {X Y T2 : Set U64} {r i : U64} (hX : r ∈ X) (hr : 8192 ∣ r.val) (hi : i.val < 1024) :
    ExtFootE X Y T2 (peAF r i) := by
  obtain ⟨q, j, hq | hq, hj, e⟩ := rootWordE hr hi <;> rw [e, hq]
  · exact .s2lo r j hX hj
  · exact .s2hi r j hX hj

section foot
variable {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- **Every footprint word is a word of a page-aligned Stage-2 page or of a window's level-0 page.** -/
theorem ExtFootE.pgE {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) (hY : ∀ y ∈ Y, 8192 ∣ y.val)
    {b : U64} (h : ExtFootE X Y T2 b) :
    ∃ q j : U64, j.val < 512 ∧ b = peAF q j ∧ 4096 ∣ q.val ∧ (q ∈ S2PgE X T2 ∨ q ∈ Y) := by
  cases h with
  | s2lo r i hr hi => exact ⟨r, i, hi, rfl, al4kE (E.xal r hr), Or.inl (Or.inr ⟨r, hr, Or.inl rfl⟩)⟩
  | s2hi r i hr hi => exact ⟨_, i, hi, rfl, al4kHiE (E.xal r hr), Or.inl (Or.inr ⟨r, hr, Or.inr rfl⟩)⟩
  | s2pt t i ht hi => exact ⟨t, i, hi, rfl, E.tal t ht, Or.inl (Or.inl ht)⟩
  | wl0 y hy => exact ⟨y, 511#u64, by decide, rfl, al4kE (hY y hy), Or.inr hy⟩
  | wlo y i hy hi => exact ⟨y, i, by omega, rfl, al4kE (hY y hy), Or.inr hy⟩

/-- **The footprint is aligned** (roots, tables and windows page-aligned). -/
theorem ExtVsRelA.foot_alignedE {mem : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hY : ∀ y ∈ Y, 8192 ∣ y.val) : ∀ b, ExtFootE X Y T2 b → Aligned b := by
  intro b h
  obtain ⟨q, j, hj, rfl, hq, -⟩ := ExtFootE.pgE E hY h
  exact peAF_alignedA (Nat.mod_eq_zero_of_dvd hq) hj

/-- **`ExtVsRelA` reads only its footprint.** -/
theorem ExtVsRelA.of_mem {mem mem' : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (h : ∀ b, ExtFootE X Y T2 b → mem' b = mem b) : ExtVsRelA Pp Tb X Y T2 Sh2 mem' σ where
  s2root r hr := by
    obtain ⟨es, hk, he⟩ := E.s2root r hr
    exact ⟨es, hk, fun i hi hm => by rw [h _ (rootFootE hr (E.xal r hr) hi)]; exact he i hi hm⟩
  s2pt t ht := by
    obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
    exact ⟨pt, hk, hty, fun i hi => by rw [h _ (.s2pt t i ht hi)]; exact he i hi⟩
  tsh := E.tsh
  wl0 y hy := by rw [h _ (.wl0 y hy)]; exact E.wl0 y hy
  wlo y hy i hi := by rw [h _ (.wlo y i hy hi)]; exact E.wlo y hy i hi
  xal := E.xal
  tal := E.tal
  pgd := E.pgd
  t2x := E.t2x
  ypg := E.ypg
  ypp := E.ypp

/-- **The spec-side frame**: the roots and the Stage-2 tables kept. -/
theorem ExtVsRelA.of_spec {mem : U64 → U64} {σ' : Fl4SpecA64.State Unit} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hk : ∀ q, q ∈ X ∨ q ∈ T2 → σ'.kheap (specPtr q) = σ.kheap (specPtr q)) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem σ' where
  s2root r hr := by rw [hk r (Or.inl hr)]; exact E.s2root r hr
  s2pt t ht := by rw [hk t (Or.inr ht)]; exact E.s2pt t ht
  tsh := E.tsh
  wl0 := E.wl0
  wlo := E.wlo
  xal := E.xal
  tal := E.tal
  pgd := E.pgd
  t2x := E.t2x
  ypg := E.ypg
  ypp := E.ypp

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The implementation-side frame** (module docstring): a step writing only `W` words, none in the footprint. -/
theorem ExtVsRelA.of_writesIn {s s' : S} (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) {W : U64 → Prop}
    (hw : WritesIn st s s' W) (hW : ∀ b, W b → ¬ ExtFootE X Y T2 b) (hY : ∀ y ∈ Y, 8192 ∣ y.val) :
    ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s') σ :=
  E.of_mem fun b hb => hw.2.2 b (E.foot_alignedE hY b hb) fun e => hW b e hb

end

/-! ## Cross frames -/

theorem s2Pg_ne_vsE {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    {q : U64} (hq : q ∉ VsPtA Pp Tb Y) (hqa : 4096 ∣ q.val) {j : U64} (hj : j.val < 512) :
    ∀ b, VsFootA Pp Tb Y ksb b → ¬ AsW ksb (peAF q j) → b ≠ peAF q j := by
  intro b h hA e
  cases h with
  | asid hi hh => exact hA (e ▸ atAF_asWA hh)
  | pool p lo hp hl => exact pgNeE (R.pal p hp) hqa hl hj (fun e' => hq (e' ▸ Or.inl hp)) e
  | pt p i hp hi => exact pgNeE (R.al p hp) hqa hi hj (fun e' => hq (e' ▸ Or.inr (Or.inl hp))) e
  | high y i hy hi =>
    exact pgNeE (Nat.dvd_of_mod_eq_zero (waWin_modA (R.yal y hy))) hqa hi hj
      (fun e' => hq (Or.inr (Or.inr ⟨y, hy, e'.symm⟩))) e

/-- **A write into a Stage-2 page keeps `VsRelA`** (module docstring): FL4's word `peAF P j` of a Stage-2 page
changes (no ASID-table word, `hA`), and the spec changes one object of a Stage-2 page `q` (`extSlotWriteX`). -/
theorem VsRelA.of_s2WriteE {Lv : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
    (R : VsRelA Pp Tb Lv X Y mem ksb σ) {mem0 : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem0 σ)
    {P j q : U64} (hP : P ∈ S2PgE X T2) (hPa : 4096 ∣ P.val) (hj : j.val < 512) (hA : ¬ AsW ksb (peAF P j))
    (hK : Aligned ksb) (hm : ∀ b, Aligned b → b ≠ peAF P j → mem' b = mem b) (hq : q ∈ S2PgE X T2)
    {sl : Fl4SpecA64.ExtSlot} (hsl : extSlotObjX sl = specPtr q) (pte : Fl4SpecA64.PTE) :
    VsRelA Pp Tb Lv X Y mem' ksb (extSlotWriteX σ sl pte) := by
  have R1 := R.of_mem fun b hb => hm b (R.foot_alignedA hK b hb) (s2Pg_ne_vsE R (E.pgd P hP).1 hPa hj b hb hA)
  refine R1.of_spec rfl fun p hp => kheap_writeX ?_
  rw [hsl]
  obtain ⟨hq1, hq2⟩ := E.pgd q hq
  rcases hp with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩ <;> intro e <;> have e' := specPtr_inj e <;>
    subst e'
  · exact hq1 (Or.inl hq')
  · exact hq1 (Or.inr (Or.inl hq'))
  · exact hq2 hq'

/-- **A write into a `VsRelA` page keeps `ExtVsRelA`** (module docstring): FL4's word `peAF P j` of a pool, a
Stage-1 table or a window's level-1 table changes, and the spec changes one object `specPtr q` of a Stage-1 table or
a window. -/
theorem ExtVsRelA.of_vsWriteE {mem mem' : U64 → U64} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hY : ∀ y ∈ Y, 8192 ∣ y.val) {P j q : U64} (hP : P ∈ VsPtA Pp Tb Y) (hPa : 4096 ∣ P.val) (hj : j.val < 512)
    (hm : ∀ b, Aligned b → b ≠ peAF P j → mem' b = mem b) (hq : q ∈ Tb ∨ q ∈ Y) {sl : Fl4SpecA64.ExtSlot}
    (hsl : extSlotObjX sl = specPtr q) (pte : Fl4SpecA64.PTE) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem' (extSlotWriteX σ sl pte) := by
  have E1 := E.of_mem fun b hb => hm b (E.foot_alignedE hY b hb) (by
    obtain ⟨q', j', hj', rfl, hq', hc⟩ := ExtFootE.pgE E hY hb
    refine pgNeE hq' hPa hj' hj fun e => ?_
    subst e
    rcases hc with h | h
    · exact (E.pgd _ h).1 hP
    · exact E.ypg _ h hP)
  refine E1.of_spec fun q' hq' => kheap_writeX ?_
  rw [hsl]
  intro e
  have e' := specPtr_inj e
  subst e'
  have h2 : q' ∈ S2PgE X T2 := by
    rcases hq' with h | h
    · exact Or.inr ⟨q', h, Or.inl rfl⟩
    · exact Or.inl h
  rcases hq with h | h
  · exact (E.pgd _ h2).1 (Or.inr (Or.inl h))
  · exact (E.pgd _ h2).2 h

end foot

end

end Fl4ProofsA64.P3

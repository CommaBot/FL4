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

**S3 gen 18.** The definitions, the footprint and `of_mem` / `of_spec` moved to `P3/ExtVsDefA` (imported by
`P3/JointA`: **`JAtZA.ext`**, `FootNA.ext`, `SlotApA.ext`); new **`UnmapRelA.extE`**: `ExtVsRelA` at every l4v
outcome of a Stage-1 unmap (`unmap_pageA`, `unmap_page_tableA`, the Stage-1 branches of the combined tops), from
`SpecOkA`'s `KeepTbA` and the page disjointness `pgd` / `ypg`.

No named premise (definitions and frame lemmas). No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.VsUnmapA
import Fl4ProofsA64.P3.ExtVsSpecA
import Fl4ProofsA64.P3.ExtVsDefA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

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

/-- Reachable Stage-1 tables below a window: a `VsReachA` table of `Tb` below the root level, at its depth's shift. -/
abbrev G1ReachE (Pp Tb Y : Set U64) (Lv : U64 → Nat) (mem : U64 → U64) (ksb : U64) (t : U64) (sh : Nat) : Prop :=
  G1E Tb Lv t sh ∧ VsReachA Pp Tb Y mem ksb t

/-- **`VsRelA`'s reachable Stage-1 tables below the root level are walkable** (module docstring). -/
theorem VsRelA.goodE {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) :
    GoodTabE (G1ReachE Pp Tb Y Lv mem ksb) mem σ := by
  rintro t sh ⟨⟨ht, h1, rfl⟩, hreach⟩
  have h3 := R.lv t ht
  obtain ⟨pt, hk, hty, he⟩ := R.pt t ht
  refine ⟨by omega, by omega, R.al_mod ht, pt, hk, ?_, fun i hi => ?_⟩
  · rw [hty]; unfold ptTyA; rw [if_neg (by omega)]
  · refine (descE_of_pteRel h1 h3 (he hreach i hi)).mono fun hb0 hb1 h12 hg => ⟨hg, ?_⟩
    obtain ⟨tag, sh0, htag, hpath⟩ := hreach
    have hsh0 : sh0 = 39 - 9 * Lv t := by
      rcases (R.path_props hpath).2 with ⟨-, -, hsh0⟩ | ⟨-, -, y, hy, -, hq⟩
      · exact hsh0
      · exact absurd (hq ▸ ht) (R.ytb y hy)
    exact ⟨tag, sh0 - 9, htag, .child hpath (Or.inl ht) (by omega) hi ((and3_bitsA _).2 ⟨hb0, hb1⟩)⟩

/-- Words of two different page-aligned pages differ. -/
theorem pgNeE {p q i j : U64} (hp : 4096 ∣ p.val) (hq : 4096 ∣ q.val) (hi : i.val < 512) (hj : j.val < 512)
    (hne : p ≠ q) : peAF p i ≠ peAF q j :=
  fun e => hne (peAF_injA (Nat.mod_eq_zero_of_dvd hp) (Nat.mod_eq_zero_of_dvd hq) hi hj e).1


section foot
variable {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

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
    (hm : ∀ b, Aligned b → b ≠ peAF P j → mem' b = mem b) (hq : q ∈ Tb ∨ q ∈ Y) (hqP : q ∉ Pp)
    {sl : Fl4SpecA64.ExtSlot} (hsl : extSlotObjX sl = specPtr q) (pte : Fl4SpecA64.PTE) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem' (extSlotWriteX σ sl pte) := by
  have E1 := E.of_mem fun b hb => hm b (E.foot_alignedE hY b hb) (by
    obtain ⟨q', j', hj', rfl, hq', hc⟩ := ExtFootE.pgE E hY hb
    refine pgNeE hq' hPa hj' hj fun e => ?_
    subst e
    rcases hc with h | h
    · exact (E.pgd _ h).1 hP
    · exact E.ypg _ h hP)
  refine E1.of_spec rfl fun q' hq' => kheap_writeX ?_
  rw [hsl]
  intro e
  have e' := specPtr_inj e
  subst e'
  rcases hq' with hp | hq'
  · exact hqP hp
  · have h2 : q' ∈ S2PgE X T2 := by
      rcases hq' with h | h
      · exact Or.inr ⟨q', h, Or.inl rfl⟩
      · exact Or.inl h
    rcases hq with h | h
    · exact (E.pgd _ h2).1 (Or.inr (Or.inl h))
    · exact (E.pgd _ h2).2 h

/-! ## (S3 gen 18) `ExtVsRelA` at l4v's Stage-1 unmap outcomes -/

section s1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (S3 gen 18, ruling 18:13Z item 4) **`ExtVsRelA` across a Stage-1 unmap** (VS gen 4's `unmap_pageA` /
`unmap_page_tableA` and the combined tops' Stage-1 branches, all concluding `UnmapRelA`): FL4's zero write lands in
a Stage-1 table of `Tb`, a page no Stage-2 page or window shares (`pgd`, `ypg`), and l4v's outcomes change only
Stage-1 tables (`SpecOkA`'s `KeepTbA`), so every outcome is also `ExtVsRelA`-related to the written memory. -/
theorem UnmapRelA.extE {A : Type} {Lv : U64 → Nat} {s : S} {a : A} {fl : Result A} {r : Result (S × A)}
    {W : Set (Unit × Fl4SpecA64.State Unit) × Prop}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (h : UnmapRelA Pp Tb Lv X Y σ st s a fl r W) :
    (r = ok (s, a) ∧ W = ({((), σ)}, False)) ∨
    ∃ slot, (∃ p ∈ Tb, ∃ i : U64, i.val < 512 ∧ slot = peAF p i) ∧
      r = (do let a1 ← fl; ok (L.wr s slot 0#u64, a1)) ∧
      SpecOkA Pp Tb Lv X Y (L.mem (L.wr s slot 0#u64)) (L.ksb (L.wr s slot 0#u64)) σ W ∧
      ∀ x ∈ W.1, ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s slot 0#u64)) x.2 := by
  rcases h with h | ⟨slot, ⟨p, hp, i, hi, rfl⟩, hr, hS, hAsid⟩
  · exact Or.inl h
  refine Or.inr ⟨_, ⟨p, hp, i, hi, rfl⟩, hr, hS, fun x hx => ?_⟩
  have hpa : 4096 ∣ p.val := Nat.dvd_of_mod_eq_zero (R.al_mod hp)
  have hPV : p ∈ VsPtA Pp Tb Y := Or.inr (Or.inl hp)
  have hsa := peAF_alignedA (R.al_mod hp) hi
  have hnp : ∀ q, (q ∈ S2PgE X T2 ∨ q ∈ Y) → q ≠ p := by
    rintro q (hq | hq) rfl
    · exact (E.pgd _ hq).1 hPV
    · exact E.ypg _ hq hPV
  have E1 : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s (peAF p i) 0#u64)) σ := E.of_mem fun b hb => by
    rw [L.mem_wr _ _ _ _ hsa (E.foot_alignedE R.yal b hb), if_neg ?_]
    obtain ⟨q, j, hj, rfl, hq, hc⟩ := ExtFootE.pgE E R.yal hb
    exact pgNeE hpa hq hi hj (fun e => hnp q hc e.symm)
  refine E1.of_spec (hAsid x hx) fun q hq => (hS.2.2 x hx).2 _ fun p' hp' e => ?_
  have e' := specPtr_inj e
  subst e'
  rcases hq with hq | hq
  · obtain ⟨f, h1, -⟩ := R.pool q hq
    obtain ⟨t, h2, -⟩ := R.pt q hp'
    rw [h1] at h2; cases h2
  · have hq' : q ∈ S2PgE X T2 := by
      rcases hq with hq | hq
      · exact Or.inr ⟨q, hq, Or.inl rfl⟩
      · exact Or.inl hq
    exact (E.pgd _ hq').1 (Or.inr (Or.inl hp'))

end s1

end foot

end

end Fl4ProofsA64.P3
/-
P3 (aarch64, A64-P3 ExtVsA gen 1): **FL4's Stage-2 and high-window walks against `Ext/Stage2`'s** — the
correspondences of the `ExtVsA` line on top of `ExtVsRelA`.

* **FL4's words** (`ept.rs`): `ept::is_table` / `table_of` / `is_leaf` / `leaf_base` are `vspace.rs`'s
  (`ept_is_tableE`, `ept_table_ofE`, `ept_is_leafE`, `ept_leaf_baseE`), `ept::entry_addr` with mask `2^k - 1` is
  `peAF t (idxME v sh k)` (`ept_entry_addrE`); so **`ept::lookup_slot`'s loop is `vspace::lookup_pt_slot`'s**
  (`ept_lookup_loopE`). `vs_is_tableE` (`is_table` at any shift), `isPgE` / `is_pageE` (`is_page` at a shift),
  `ept_geomE` (`ept::geom` is `s2GeomOf`).
* **Slots** (`SlotRelE G Top a sl sh`): FL4's word `a` is the spec's slot `sl` — a word of a `G` table (the spec's
  `.pt` slot at its shifted pointer) or a top slot (`Top`: a root's entry). `TopOkE`: the top slots' entries are
  `DescRelE`. Instances: `TopS2E X` (a Stage-2 root's entry `j < topMask + 1`) with `topOkS2E`, `TopHiE Y` (a
  window's level-1 entry, word `y + 4096 + 8j`) with `topOkHiE`.
* **One step** (`descStepE`): FL4's `is_table` at a related descriptor is the spec's `extIsTable`, and a table
  descriptor is `PageTablePTE (ppnA w)` naming the `G` table `table_of w` one level down, whose slot of `va` is the
  spec's `extNextSlot` (`nextSlotE`). `pageMatchE`: FL4's `is_page ∧ page_base = paddr(pptr)` is the spec's
  `isPagePTE ∧ pptrFromPte = pptr` (x86 `EptUnmapCore`'s leaf check; Stage-1 twin VS gen 4's `pageMatchA`).
* **The walks**: **`lookup_loopE`** — FL4's `lookup_pt_slot` loop (hence `ept::lookup_slot`'s) against `extWalkN`,
  with an optional first step through a window's level-0 entry (`P0`: the high window's walk starts at FL4's level
  0, the spec's at the level-1 table); **`unmap_pt_loopE`** — `vspace::unmap_page_table`'s loop from a window's
  level-1 table against `extFindTableN`; **`ept_unmap_table_loopE`** — `ept::unmap_table`'s loop from a Stage-2
  root (mask `topMask`, then 511) against `extFindTableN`. Twins of VS gen 3's `lookup_pt_slot_loopA` /
  `unmap_page_table_loopA` (x86: `EptUnmapCore.lookup_of_path` / `guestUnmap_reach`).
* **Root tags** (`rawKindE`): a raw ASID lookup's `Ok w` under `VsRelA` is tag `ROOT_S1` / `ROOT_S2` /
  `ROOT_HIGH` exactly when l4v's `vspace_for_asid` names a `stage1` / `stage2` / `high` root (`rootKindAt`), the
  untagged word shifted; `tag1E` / `tag2E` (FL4's `r & ROOT_TAG` tests); with `extRootResX`
  (`ExtVsSpecA`) this is FL4's `ept::find` / `ROOT_HIGH` branch against the spec's `findExtRoot` (`ept_findE`).

Hypotheses: `VsRelA` / `ExtVsRelA` (through `GoodTabE` / `TopOkE`), `hX` (`Stage2CoreA.obj`). No named premise. No
`Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.ExtVsRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "wm" => core.num.U64.wrapping_mul

/-! ## FL4's words -/

theorem pageBits12E : vspace.PAGE_BITS = 12#u64 := by unfold vspace.PAGE_BITS; rfl

/-- `is_table` at any shift. -/
theorem vs_is_tableE (e sh : U64) :
    vspace.is_table e sh = ok (decide (12 < sh.val ∧ (e &&& 3#u64) = 3#u64)) := by
  by_cases h : 12 < sh.val
  · rw [is_table_eqA e sh h]; simp [h]
  · unfold vspace.is_table
    rw [pageBits12E, if_neg (by scalar_tac)]
    simp [h]

theorem ept_is_tableE (e sh : U64) : ept.is_table e sh = vspace.is_table e sh := by
  unfold ept.is_table vspace.is_table
  rw [eq_of_spec_fd P0.Consts.ept.D_VALID.spec, eq_of_spec_fd P0.Consts.ept.D_TABLE_OR_PAGE.spec,
    eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec,
    show ept.PAGE_BITS = vspace.PAGE_BITS by unfold ept.PAGE_BITS vspace.PAGE_BITS; rfl]

theorem ept_is_leafE (e sh : U64) : ept.is_leaf e sh = vspace.is_page e sh := by
  unfold ept.is_leaf vspace.is_page
  rw [eq_of_spec_fd P0.Consts.ept.D_VALID.spec, eq_of_spec_fd P0.Consts.ept.D_TABLE_OR_PAGE.spec,
    eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec,
    show ept.PAGE_BITS = vspace.PAGE_BITS by unfold ept.PAGE_BITS vspace.PAGE_BITS; rfl]

theorem ept_table_ofE (e : U64) : ept.table_of e = vspace.table_of e := by
  unfold ept.table_of vspace.table_of ept.ADDR_MASK vspace.ADDR_MASK; rfl

theorem ept_leaf_baseE (e sh : U64) : ept.leaf_base e sh = vspace.page_base e sh := by
  unfold ept.leaf_base vspace.page_base ept.ADDR_MASK vspace.ADDR_MASK; rfl

theorem ept_entry511E (t v sh : U64) : ept.entry_addr t v sh 511#u64 = vspace.entry_addr t v sh := by
  unfold ept.entry_addr vspace.entry_addr; rfl

/-- The `k`-bit index of `v` at shift `sh` (`(v >> sh) & (2^k - 1)`). -/
def idxME (v sh : U64) (k : Nat) : U64 := ⟨BitVec.ofNat 64 (v.val / 2 ^ sh.val % 2 ^ k)⟩

theorem idxME_val (v sh : U64) {k : Nat} (hk : k ≤ 10) : (idxME v sh k).val = v.val / 2 ^ sh.val % 2 ^ k := by
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h1 := Nat.mod_lt (v.val / 2 ^ sh.val) (Nat.two_pow_pos k)
  have h2 : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hk
  simp only [Nat.reducePow] at h2 ⊢
  omega

theorem idxME9 (v sh : U64) : idxME v sh 9 = idxA v sh := rfl

/-- **`ept::entry_addr`** with a mask `2^k - 1`. -/
theorem ept_entry_addrE (t v sh m : U64) {k : Nat} (hs : sh.val < 64) (hm : m.val = 2 ^ k - 1) :
    ept.entry_addr t v sh m = ok (peAF t (idxME v sh k)) := by
  unfold ept.entry_addr
  simp only [lift, bind_ok]
  have e63 : (sh &&& 63#u64) = sh :=
    UScalar.eq_of_val_eq (by rw [and_maskA sh 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  rw [e63]
  obtain ⟨i, ei, vi⟩ := shrA v sh (2 ^ sh.val) hs rfl
  rw [ei]
  simp only [bind_ok]
  have e : (i &&& m) = idxME v sh k := by
    apply UScalar.eq_of_val_eq
    rw [and_maskA i k m hm, vi]
    show _ = (BitVec.ofNat 64 _).toNat
    rw [BitVec.toNat_ofNat]
    refine (Nat.mod_eq_of_lt ?_).symm
    have h1 : v.val / 2 ^ sh.val ≤ v.val := Nat.div_le_self _ _
    have h2 := Nat.mod_le (v.val / 2 ^ sh.val) (2 ^ k)
    have h3 : v.val < 2 ^ 64 := v.bv.isLt
    omega
  rw [e]; rfl

theorem ept_lookup_bodyE {S : Type} (st : machine.Store S) (s : S) (ipa sh sl rem : U64) :
    ept.lookup_slot_loop.body st s ipa sh sl rem = vspace.lookup_pt_slot_loop.body st s ipa sh sl rem := by
  unfold ept.lookup_slot_loop.body vspace.lookup_pt_slot_loop.body
  simp only [ept_is_tableE, ept_table_ofE, ept_entry511E]

/-- **`ept::lookup_slot`'s loop is `lookup_pt_slot`'s** (module docstring). -/
theorem ept_lookup_loopE {S : Type} (st : machine.Store S) (s : S) (ipa sh sl rem : U64) :
    ept.lookup_slot_loop st s ipa sh sl rem = vspace.lookup_pt_slot_loop st s ipa sh sl rem := by
  unfold ept.lookup_slot_loop vspace.lookup_pt_slot_loop
  congr 1
  funext x
  obtain ⟨a, b, c⟩ := x
  exact ept_lookup_bodyE st s ipa a b c

/-- **`ept::geom` is `s2GeomOf`.** -/
theorem ept_geomE (n : U64) : ∃ g, ept.geom n = ok g ∧ g.top_shift.val = (Fl4SpecA64.s2GeomOf n.val).topShift ∧
    g.top_mask.val = (Fl4SpecA64.s2GeomOf n.val).topMask ∧ g.levels.val = (Fl4SpecA64.s2GeomOf n.val).levels := by
  unfold ept.geom Fl4SpecA64.s2GeomOf
  by_cases h1 : n.val ≤ 42
  · rw [if_pos (by scalar_tac), if_pos h1]; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rw [if_neg (by scalar_tac), if_neg h1]
    by_cases h2 : n.val = 44
    · rw [if_pos (UScalar.eq_of_val_eq (by rw [h2]; rfl)), if_pos h2]; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · rw [if_neg (fun e => h2 (by rw [e]; rfl)), if_neg h2]; exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The Stage-2 geometry's numbers: top shift 30 or 39, mask `2^k - 1` with `k ∈ {10, 5, 9}`, 3 or 4 levels. -/
theorem s2GeomNumE : (Fl4SpecA64.s2Geom.topShift = 30 ∨ Fl4SpecA64.s2Geom.topShift = 39) ∧
    (∃ k, k ≤ 10 ∧ Fl4SpecA64.s2Geom.topMask = 2 ^ k - 1) ∧ Fl4SpecA64.s2Geom.topMask + 1 ≤ 1024 ∧
    (Fl4SpecA64.s2Geom.levels = 3 ∨ Fl4SpecA64.s2Geom.levels = 4) ∧
    (Fl4SpecA64.s2Geom.topShift = 30 ↔ Fl4SpecA64.s2Geom.levels = 3) := by
  rcases s2Geom_casesX with h | h | h <;> rw [h]
  · exact ⟨Or.inl rfl, ⟨10, by decide, rfl⟩, by decide, Or.inl rfl, by decide⟩
  · exact ⟨Or.inr rfl, ⟨5, by decide, rfl⟩, by decide, Or.inr rfl, by decide⟩
  · exact ⟨Or.inr rfl, ⟨9, by decide, rfl⟩, by decide, Or.inr rfl, by decide⟩

/-! ## Descriptor steps -/

/-- l4v-side read of a related table's slot. -/
theorem readPtE {σ : Fl4SpecA64.State Unit} {t i : U64} {pt : Fl4SpecA64.PT}
    (hk : σ.kheap (specPtr t) = some (.archObj (.pageTable pt))) (hty : Fl4SpecA64.ptType pt = .normalPtT)
    (ha : t.val % 4096 = 0) (hi : i.val < 512) :
    Fl4SpecA64.ExtSlot.read σ (.pt (specPtr (peAF t i))) = Fl4SpecA64.ptApply pt i.bv := by
  show (Fl4SpecA64.ptesOf σ .normalPtT (specPtr (peAF t i))).getD .invalidPTE = _
  rw [ptesOf_atA hk hty ha hi]; rfl

/-- **One step at a related descriptor** (module docstring). -/
theorem descStepE {G : U64 → Nat → Prop} {sh : Nat} {w : U64} {pte : Fl4SpecA64.PTE} (hd : DescRelE G sh w pte) :
    (Fl4SpecA64.extIsTable pte sh = true ↔ (12 < sh ∧ (w &&& 3#u64) = 3#u64)) ∧
    (Fl4SpecA64.extIsTable pte sh = true →
      pte = .pageTablePTE (ppnA w) ∧ G (dTabA w) (sh - 9) ∧ (dAddrA w).val < 2 ^ 44) := by
  rw [extIsTable_iffX]
  cases pte with
  | invalidPTE =>
    exact ⟨⟨fun h => absurd h.2 Bool.false_ne_true,
      fun h => absurd (hd.symm.trans ((and3_bitsA w).1 h.2).1) Bool.false_ne_true⟩,
      fun h => absurd h.2 Bool.false_ne_true⟩
  | pageTablePTE ppn =>
    obtain ⟨h12, h0, h1, h44, hp, hG⟩ := hd
    exact ⟨⟨fun _ => ⟨h12, (and3_bitsA w).2 ⟨h0, h1⟩⟩, fun _ => ⟨h12, rfl⟩⟩, fun _ => ⟨by rw [hp], hG, h44⟩⟩
  | pagePTE a sm at' rt =>
    obtain ⟨h0, h1, -, -⟩ := hd
    exact ⟨⟨fun h => absurd h.2 Bool.false_ne_true,
      fun ⟨h12, h3⟩ => absurd (h1.1 ((and3_bitsA w).1 h3).2) (by omega)⟩,
      fun h => absurd h.2 Bool.false_ne_true⟩

theorem nextOffE (va s9 : U64) :
    ((va.bv >>> s9.val) &&& Fl4SpecA64.mask 9) <<< Fl4SpecA64.pteBits = (wm (idxA va s9) 8#u64).bv := by
  apply BitVec.eq_of_toNat_eq
  rw [pteBits3, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, mask9_toNatA]
  show _ = (wm (idxA va s9) 8#u64).val
  rw [wm8_valA (idxA_lt va s9), idxA_val, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have e : va.bv.toNat = va.val := rfl
  rw [e]
  generalize va.val / 2 ^ s9.val = x
  simp only [Nat.reducePow]
  omega

/-- **The spec's next slot is FL4's** (module docstring). -/
theorem nextSlotE (va : U64) {w : U64} (h44 : (dAddrA w).val < 2 ^ 44) {sh : Nat} (s9 : U64) (hs9 : s9.val = sh - 9) :
    Fl4SpecA64.extNextSlot va.bv (.pageTablePTE (ppnA w)) sh = .pt (specPtr (peAF (dTabA w) (idxA va s9))) := by
  unfold Fl4SpecA64.extNextSlot
  rw [pptrFromPte_tabA w h44, ptTB9X, ← hs9, nextOffE va s9]
  unfold peAF
  rw [specPtr_wa]

/-- FL4's `is_page` at a shift. -/
def isPgE (w : U64) (sh : Nat) : Bool := isPageA w (if sh = 12 then 3 else 0)

theorem is_pageE (e sh : U64) : vspace.is_page e sh = ok (isPgE e sh.val) := by
  rw [is_page_eqA]
  unfold isPgE isPageA
  by_cases h : sh.val = 12
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [h]; rfl)), if_pos h, if_pos rfl]
  · rw [if_neg (fun e => h (by rw [e]; rfl)), if_neg h, if_neg (by decide)]

theorem page_baseE (e sh : U64) (hs : sh.val < 64) : vspace.page_base e sh = ok ⟨baseShE e sh.val⟩ :=
  page_base_eqA e sh hs

/-- **The leaf check** (module docstring). -/
theorem pageMatchE {G : U64 → Nat → Prop} {sh : Nat} {w : U64} {pte : Fl4SpecA64.PTE} (hd : DescRelE G sh w pte)
    (pptr : U64) :
    (pte.isPagePTE = true ∧ Fl4SpecA64.pptrFromPte pte = specPtr pptr) ↔
      (isPgE w sh = true ∧ (⟨baseShE w sh⟩ : U64) = core.num.U64.wrapping_sub pptr layout.PPTR_BASE) := by
  unfold isPgE
  rw [isPageA_iff]
  cases pte with
  | invalidPTE =>
    have h0 : dBitA w 0 = false := hd
    constructor
    · rintro ⟨h, -⟩; exact absurd h Bool.false_ne_true
    · rintro ⟨⟨h, -⟩, -⟩; rw [h0] at h; exact absurd h Bool.false_ne_true
  | pageTablePTE ppn =>
    obtain ⟨h12, -, hb1, -⟩ := hd
    constructor
    · rintro ⟨h, -⟩; exact absurd h Bool.false_ne_true
    · rintro ⟨⟨-, hi⟩, -⟩
      have := hi.1 hb1
      split at this <;> omega
  | pagePTE pa sm pat prt =>
    obtain ⟨hb0, hb1, ha, -⟩ := hd
    have hpp : Fl4SpecA64.pptrFromPte (.pagePTE pa sm pat prt) = specPtr ⟨pa + fl4PptrBaseA⟩ := ptrFromPAddr_eq pa
    rw [hpp, specPtr_iff, ha, paddr_iffA]
    have hb1' : (dBitA w 1 = true ↔ (if sh = 12 then 3 else 0) = 3) := by
      rw [hb1]; split <;> simp_all
    exact ⟨fun h => ⟨⟨hb0, hb1'⟩, h.2⟩, fun h => ⟨rfl, h.2⟩⟩

/-! ## Slots -/

/-- **FL4's word `a` is the spec's slot `sl` at shift `sh`** (module docstring). -/
abbrev SlotRelE (G : U64 → Nat → Prop) (Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop) (a : U64)
    (sl : Fl4SpecA64.ExtSlot) (sh : Nat) : Prop :=
  (∃ t i : U64, G t sh ∧ i.val < 512 ∧ a = peAF t i ∧ sl = .pt (specPtr (peAF t i))) ∨ Top a sl sh

/-- The top slots' entries are related. -/
abbrev TopOkE (G : U64 → Nat → Prop) (Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop) (mem : U64 → U64)
    (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ a sl sh, Top a sl sh → 12 ≤ sh ∧ sh ≤ 39 ∧ DescRelE G sh (mem a) (Fl4SpecA64.ExtSlot.read σ sl)

/-- A Stage-2 root's entry `j` (`j < topMask + 1`). -/
abbrev TopS2E (X : Set U64) (a : U64) (sl : Fl4SpecA64.ExtSlot) (sh : Nat) : Prop :=
  ∃ r j : U64, r ∈ X ∧ j.val < Fl4SpecA64.s2Geom.topMask + 1 ∧ a = peAF r j ∧ sl = .root (specPtr r) j.val ∧
    sh = Fl4SpecA64.s2Geom.topShift

/-- An active Stage-2 root's entry `j` (`j < topMask + 1`). -/
abbrev TopS2ReachE (Pp X : Set U64) (σ : Fl4SpecA64.State Unit) (a : U64) (sl : Fl4SpecA64.ExtSlot)
    (sh : Nat) : Prop :=
  ∃ r j : U64, r ∈ X ∧ ActiveS2RootA Pp X σ r ∧ j.val < Fl4SpecA64.s2Geom.topMask + 1 ∧ a = peAF r j ∧
    sl = .root (specPtr r) j.val ∧ sh = Fl4SpecA64.s2Geom.topShift

/-- A window's level-1 entry `j` (word `y + 4096 + 8j`). -/
abbrev TopHiE (Y : Set U64) (a : U64) (sl : Fl4SpecA64.ExtSlot) (sh : Nat) : Prop :=
  ∃ y j : U64, y ∈ Y ∧ j.val < 512 ∧ a = peAF (wa y 4096#u64) j ∧ sl = .root (specPtr y) j.val ∧ sh = 30

/-- An active window's level-1 entry `j` (word `y + 4096 + 8j`). -/
abbrev TopHiReachE (Pp Y : Set U64) (mem : U64 → U64) (ksb : U64) (a : U64) (sl : Fl4SpecA64.ExtSlot)
    (sh : Nat) : Prop :=
  ∃ y j : U64, y ∈ Y ∧ ActiveHighRootA mem ksb Pp y ∧ j.val < 512 ∧ a = peAF (wa y 4096#u64) j ∧
    sl = .root (specPtr y) j.val ∧ sh = 30

theorem SlotRelE.mono {G G' : U64 → Nat → Prop} {Top Top' : U64 → Fl4SpecA64.ExtSlot → Nat → Prop}
    {a : U64} {sl : Fl4SpecA64.ExtSlot} {sh : Nat} (h : SlotRelE G Top a sl sh)
    (hG : ∀ t s, G t s → G' t s) (hTop : ∀ x l s, Top x l s → Top' x l s) :
    SlotRelE G' Top' a sl sh := by
  rcases h with ⟨t, i, hg, hi, ha, hsl⟩ | ht
  · exact Or.inl ⟨t, i, hG t sh hg, hi, ha, hsl⟩
  · exact Or.inr (hTop a sl sh ht)

theorem TopS2ReachE.toTopS2E {Pp X : Set U64} {σ : Fl4SpecA64.State Unit} {a : U64} {sl : Fl4SpecA64.ExtSlot}
    {sh : Nat} (h : TopS2ReachE Pp X σ a sl sh) : TopS2E X a sl sh := by
  obtain ⟨r, j, hr, -, hj, ha, hsl, hsh⟩ := h
  exact ⟨r, j, hr, hj, ha, hsl, hsh⟩

theorem TopHiReachE.toTopHiE {Pp Y : Set U64} {mem : U64 → U64} {ksb : U64} {a : U64} {sl : Fl4SpecA64.ExtSlot}
    {sh : Nat} (h : TopHiReachE Pp Y mem ksb a sl sh) : TopHiE Y a sl sh := by
  obtain ⟨y, j, hy, -, hj, ha, hsl, hsh⟩ := h
  exact ⟨y, j, hy, hj, ha, hsl, hsh⟩

section slots
variable {G : U64 → Nat → Prop} {Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop} {σ : Fl4SpecA64.State Unit}

theorem descAtE {mem : U64 → U64} (hG : GoodTabE G mem σ) (hT : TopOkE G Top mem σ) {a : U64}
    {sl : Fl4SpecA64.ExtSlot} {sh : Nat} (h : SlotRelE G Top a sl sh) :
    12 ≤ sh ∧ sh ≤ 39 ∧ DescRelE G sh (mem a) (Fl4SpecA64.ExtSlot.read σ sl) := by
  rcases h with ⟨t, i, ht, hi, rfl, rfl⟩ | h
  · obtain ⟨h1, h2, ha, pt, hk, hty, he⟩ := hG t sh ht
    exact ⟨h1, h2, by rw [readPtE hk hty ha hi]; exact he i hi⟩
  · exact hT a sl sh h

theorem readRootE {σ : Fl4SpecA64.State Unit} {r : Fl4SpecA64.ObjRef} {o : Fl4SpecA64.ExtArchObj Fl4SpecA64.PTE}
    (hk : σ.kheap r = some (.archObj (.ext o))) (j : Nat) :
    Fl4SpecA64.ExtSlot.read σ (.root r j) = o.entry j := by
  rw [read_root_eqX, extObjAt_someX.2 hk]; rfl

theorem topOkS2E {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) :
    TopOkE (G2ReachE Pp X T2 Sh2 mem σ) (TopS2ReachE Pp X σ) mem σ := by
  rintro a sl sh ⟨r, j, hr, hact, hj, rfl, rfl, rfl⟩
  obtain ⟨hts, -, h1k, -, -⟩ := s2GeomNumE
  obtain ⟨es, hk, he⟩ := E.s2root r hr
  have hj1 : j.val < 1024 := by omega
  refine ⟨by rcases hts with h | h <;> omega, by rcases hts with h | h <;> omega, ?_⟩
  rw [readRootE hk]
  show DescRelE _ _ _ (if h : j.val < 1024 then es ⟨j.val, h⟩ else .invalidPTE)
  rw [dif_pos hj1]
  exact (he hact j hj1 hj).1.mono fun hb0 hb1 _ hg =>
    ⟨hg, .stepRoot hact hj ((and3_bitsA _).2 ⟨hb0, hb1⟩) hg.1⟩

theorem topOkHiE {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    (R : VsRelA Pp Tb Lv X Y mem ksb σ) :
    TopOkE (G1ReachE Pp Tb Y Lv mem ksb) (TopHiReachE Pp Y mem ksb) mem σ := by
  rintro a sl sh ⟨y, j, hy, hact, hj, rfl, rfl, rfl⟩
  obtain ⟨l1, hk, he⟩ := R.high y hy
  refine ⟨by omega, by omega, ?_⟩
  rw [readRootE hk]
  show DescRelE _ _ _ (if h : j.val < 512 then l1 ⟨j.val, h⟩ else .invalidPTE)
  rw [dif_pos hj]
  refine (descE_of_pteRel (k := 1) le_rfl (by omega) (he hact j hj)).mono fun hb0 hb1 _ hg => ⟨hg, ?_⟩
  obtain ⟨asid, raw, ha, htag2, rfl⟩ := hact
  exact ⟨2#u64, 21, Or.inr rfl,
    .child (.high ha htag2 hy) (Or.inr ⟨_, hy, rfl⟩) (by decide) hj ((and3_bitsA _).2 ⟨hb0, hb1⟩)⟩

end slots

/-! ## The lookup walk -/

/-- **The lookup loop's invariant** (module docstring): FL4's `(shift, slot, level)` against a spec position whose
walk of `level` more steps is the whole walk `W`. -/
abbrev WkE (G : U64 → Nat → Prop) (Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop) (σ : Fl4SpecA64.State Unit)
    (va : U64) (W : Fl4SpecA64.ExtPos) (x : U64 × U64 × U64) : Prop :=
  ∃ pos : Fl4SpecA64.ExtPos, Fl4SpecA64.extWalkN σ va.bv x.2.2.val pos = W ∧ pos.shift = x.1.val ∧
    SlotRelE G Top x.2.1 pos.slot pos.shift

/-- Where the lookup stops: the spec's position `W`, FL4's shift and slot its. -/
abbrev WkPostE (G : U64 → Nat → Prop) (Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop) (W : Fl4SpecA64.ExtPos)
    (r : U64 × U64) : Prop :=
  W.shift = r.1.val ∧ SlotRelE G Top r.2 W.slot W.shift

section walk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {G : U64 → Nat → Prop} {Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop} {σ : Fl4SpecA64.State Unit}

theorem wsub9E {sh : U64} (h : 9 ≤ sh.val) : (core.num.U64.wrapping_sub sh 9#u64).val = sh.val - 9 := by
  have hx : sh.val ≤ 18446744073709551615 := by scalar_tac
  simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega

set_option maxHeartbeats 4000000 in
/-- **FL4's lookup loop against `extWalkN`** (module docstring). -/
theorem lookup_loopE {s : S} (hG : GoodTabE G (L.mem s) σ) (hT : TopOkE G Top (L.mem s) σ) (va : U64)
    (W : Fl4SpecA64.ExtPos) (P0 : Prop) (a0 : U64)
    (hP0 : P0 → (L.mem s a0 &&& 3#u64) = 3#u64 ∧ ∀ s1 l1 : U64, s1.val = 30 → l1.val = 2 →
      WkE G Top σ va W (s1, peAF (dTabA (L.mem s a0)) (idxA va s1), l1))
    (shift slot level : U64)
    (hi : WkE G Top σ va W (shift, slot, level) ∨ (P0 ∧ (shift, slot, level) = (39#u64, a0, 3#u64))) :
    vspace.lookup_pt_slot_loop st s va shift slot level ⦃ r => WkPostE G Top W r ⦄ := by
  unfold vspace.lookup_pt_slot_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := fun x => WkE G Top σ va W x ∨ (P0 ∧ x = (39#u64, a0, 3#u64)))
  · rintro ⟨sh, sl, lv⟩ hx
    dsimp only
    unfold vspace.lookup_pt_slot_loop.body
    rcases hx with ⟨pos, hw, hsh, hsr⟩ | ⟨h0, hx⟩
    · simp only at hw hsh hsr
      obtain ⟨h12, h39, hd⟩ := descAtE hG hT hsr
      obtain ⟨hiff, htab⟩ := descStepE hd
      split
      · rename_i hpos
        obtain ⟨m, hm⟩ : ∃ m, lv.val = m + 1 := ⟨lv.val - 1, by scalar_tac⟩
        rw [hm, extWalkN_succX] at hw
        rw [L.read_eq, bind_ok, vs_is_tableE, bind_ok]
        by_cases hc : 12 < pos.shift ∧ (L.mem s sl &&& 3#u64) = 3#u64
        · rw [if_pos (decide_eq_true (by rw [← hsh]; exact hc))]
          have hT1 := hiff.2 hc
          obtain ⟨hpe, hGn, h44⟩ := htab hT1
          rw [if_pos hT1, hpe] at hw
          step as ⟨lv1, hlv1⟩
          have h9 := wsub9E (sh := sh) (by omega)
          simp only [lift, bind_ok, table_of_eqA]
          rw [entry_addr_eqA _ _ _ (by rw [h9]; omega)]
          simp only [bind_ok]
          refine (WP.spec_ok _).2 ⟨Or.inl ⟨_, by rw [show lv1.val = m by omega]; exact hw, ?_,
            Or.inl ⟨_, _, hGn, idxA_lt va _, rfl, nextSlotE va h44 (sh := pos.shift) _ (by rw [h9, hsh])⟩⟩, ?_⟩
          · show pos.shift - 9 = _
            rw [h9, hsh]
          · show lv1.val < lv.val
            omega
        · rw [if_neg (fun h => hc (by rw [hsh]; exact of_decide_eq_true h))]
          rw [if_neg (fun h => hc (hiff.1 h))] at hw
          refine (WP.spec_ok _).2 ?_
          rw [← hw]
          exact ⟨hsh, hsr⟩
      · have h0 : lv.val = 0 := by scalar_tac
        rw [h0, extWalkN_zeroX] at hw
        refine (WP.spec_ok _).2 ?_
        rw [← hw]
        exact ⟨hsh, hsr⟩
    · simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      obtain ⟨h3, hW⟩ := hP0 h0
      split
      · rw [L.read_eq, bind_ok, vs_is_tableE, bind_ok,
          if_pos (decide_eq_true ⟨by show (12 : Nat) < 39; decide, h3⟩)]
        step as ⟨lv1, hlv1⟩
        have h9 : (core.num.U64.wrapping_sub 39#u64 9#u64).val = 30 := by
          simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
        simp only [lift, bind_ok, table_of_eqA]
        rw [entry_addr_eqA _ _ _ (by rw [h9]; omega)]
        simp only [bind_ok]
        have hl2 : lv1.val = 2 := by scalar_tac
        refine (WP.spec_ok _).2 ⟨Or.inl (hW _ _ h9 hl2), ?_⟩
        show lv1.val < (3#u64 : U64).val
        rw [hl2]; decide
      · rename_i hz
        exact absurd hz (by scalar_tac)
  · exact hi

/-! ## The table searches -/

/-- **The search's post** (module docstring): `none` is the spec's `none`; `some a` a word that is the spec's
slot. -/
abbrev FdPostE (G : U64 → Nat → Prop) (Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop)
    (W : Option Fl4SpecA64.ExtSlot) : Option U64 → Prop
  | none => W = none
  | some a => ∃ sl sh, W = some sl ∧ SlotRelE G Top a sl sh

/-- `vspace::unmap_page_table`'s loop state `(table, shift, level)` (level = FL4 depth, at most 3). -/
abbrev FdVE (G : U64 → Nat → Prop) (Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop) (σ : Fl4SpecA64.State Unit)
    (va pt : U64) (W : Option Fl4SpecA64.ExtSlot) (x : U64 × U64 × U64) : Prop :=
  x.2.2.val ≤ 3 ∧ ∃ pos : Fl4SpecA64.ExtPos, Fl4SpecA64.extFindTableN σ va.bv (specPtr pt) (3 - x.2.2.val) pos = W ∧
    pos.shift = x.2.1.val ∧ SlotRelE G Top (peAF x.1 (idxA va x.2.1)) pos.slot pos.shift

/-- **The search step at a related descriptor** (module docstring). -/
theorem findStepE {sh : Nat} {w : U64} {sl : Fl4SpecA64.ExtSlot}
    (hd : DescRelE G sh w (Fl4SpecA64.ExtSlot.read σ sl)) (va pt : U64) (n : Nat) (s9 : U64) (hs9 : s9.val = sh - 9) :
    Fl4SpecA64.extFindTableN σ va.bv (specPtr pt) (n + 1) ⟨sl, sh⟩ =
      if 12 < sh ∧ (w &&& 3#u64) = 3#u64 then
        (if dTabA w = pt then some sl
         else Fl4SpecA64.extFindTableN σ va.bv (specPtr pt) n ⟨.pt (specPtr (peAF (dTabA w) (idxA va s9))), sh - 9⟩)
      else none := by
  obtain ⟨hiff, htab⟩ := descStepE hd
  rw [extFindTableN_succX]
  dsimp only
  by_cases hc : 12 < sh ∧ (w &&& 3#u64) = 3#u64
  · obtain ⟨hpe, -, h44⟩ := htab (hiff.2 hc)
    rw [if_neg (not_not.2 (hiff.2 hc)), if_pos hc, hpe, pptrFromPte_tabA _ h44, nextSlotE va h44 s9 hs9]
    by_cases hq : dTabA w = pt
    · rw [if_pos (by rw [hq]), if_pos hq]
    · rw [if_neg (fun e => hq (specPtr_inj e)), if_neg hq]
  · rw [if_pos (fun h => hc (hiff.1 h)), if_neg hc]

set_option maxHeartbeats 4000000 in
/-- **`vspace::unmap_page_table`'s search against `extFindTableN`** (module docstring). -/
theorem unmap_pt_loopE {s : S} (hG : GoodTabE G (L.mem s) σ) (hT : TopOkE G Top (L.mem s) σ) (va pt : U64)
    (W : Option Fl4SpecA64.ExtSlot) (table shift level : U64) (hi : FdVE G Top σ va pt W (table, shift, level)) :
    vspace.unmap_page_table_loop st s va pt table shift level ⦃ r => FdPostE G Top W r ⦄ := by
  unfold vspace.unmap_page_table_loop
  apply loop.spec_decr_nat (measure := fun x => 3 - x.2.2.val) (inv := FdVE G Top σ va pt W)
  · rintro ⟨tb, sh, lv⟩ ⟨hl3, ⟨psl, psh⟩, hw, hsh, hsr⟩
    simp only at hl3 hw hsh hsr
    subst hsh
    dsimp only
    unfold vspace.unmap_page_table_loop.body
    obtain ⟨h12, h39, hd⟩ := descAtE hG hT hsr
    split
    · rename_i hlt
      have hlt' : lv.val < 3 := by scalar_tac
      obtain ⟨m, hm⟩ : ∃ m, 3 - lv.val = m + 1 := ⟨2 - lv.val, by omega⟩
      have h9 := wsub9E (sh := sh) (by omega)
      rw [hm, findStepE hd va pt m _ h9] at hw
      rw [entry_addr_eqA _ _ _ (by omega), bind_ok, L.read_eq, bind_ok, vs_is_tableE, bind_ok]
      by_cases hc : 12 < sh.val ∧ (L.mem s (peAF tb (idxA va sh)) &&& 3#u64) = 3#u64
      · rw [if_pos (decide_eq_true hc)]
        rw [if_pos hc] at hw
        obtain ⟨-, hGn, -⟩ := (descStepE hd).2 ((descStepE hd).1.2 hc)
        rw [table_of_eqA, bind_ok]
        by_cases hq : dTabA (L.mem s (peAF tb (idxA va sh))) = pt
        · rw [if_pos hq]
          rw [if_pos hq] at hw
          exact (WP.spec_ok _).2 ⟨_, _, hw.symm, hsr⟩
        · rw [if_neg hq]
          rw [if_neg hq] at hw
          simp only [lift, bind_ok]
          obtain ⟨lv1, hle, hlv1⟩ := spec_ex_fd (U64.add_spec (x := lv) (y := 1#u64) (by scalar_tac))
          rw [hle, bind_ok]
          have hl1 : lv1.val = lv.val + 1 := by scalar_tac
          have e3 : 3 - lv1.val = m := by omega
          have hinv : FdVE G Top σ va pt W (dTabA (L.mem s (peAF tb (idxA va sh))),
              core.num.U64.wrapping_sub sh 9#u64, lv1) :=
            ⟨by dsimp only; omega, ⟨.pt (specPtr (peAF (dTabA (L.mem s (peAF tb (idxA va sh))))
              (idxA va (core.num.U64.wrapping_sub sh 9#u64)))), sh.val - 9⟩,
              by dsimp only; rw [e3]; exact hw, by dsimp only; rw [h9],
              Or.inl ⟨dTabA (L.mem s (peAF tb (idxA va sh))), idxA va (core.num.U64.wrapping_sub sh 9#u64), hGn,
                idxA_lt _ _, rfl, rfl⟩⟩
          have hmeas : 3 - lv1.val < 3 - lv.val := by omega
          exact (WP.spec_ok _).2 ⟨hinv, hmeas⟩
      · rw [if_neg (fun h => hc (of_decide_eq_true h))]
        rw [if_neg hc] at hw
        exact (WP.spec_ok _).2 hw.symm
    · rename_i hge
      have h3 : lv.val = 3 := by scalar_tac
      rw [h3] at hw
      exact (WP.spec_ok _).2 (by rw [← hw]; rfl)
  · exact hi

/-- `ept::unmap_table`'s loop state `(table, shift, mask, rem)`, the mask `2^k - 1`. -/
abbrev FdEE (G : U64 → Nat → Prop) (Top : U64 → Fl4SpecA64.ExtSlot → Nat → Prop) (σ : Fl4SpecA64.State Unit)
    (va pt : U64) (W : Option Fl4SpecA64.ExtSlot) (x : U64 × U64 × U64 × U64) : Prop :=
  ∃ k, k ≤ 10 ∧ x.2.2.1.val = 2 ^ k - 1 ∧ ∃ pos : Fl4SpecA64.ExtPos,
    Fl4SpecA64.extFindTableN σ va.bv (specPtr pt) x.2.2.2.val pos = W ∧ pos.shift = x.2.1.val ∧
    SlotRelE G Top (peAF x.1 (idxME va x.2.1 k)) pos.slot pos.shift

set_option maxHeartbeats 4000000 in
/-- **`ept::unmap_table`'s search against `extFindTableN`** (module docstring). -/
theorem ept_unmap_table_loopE {s : S} (hG : GoodTabE G (L.mem s) σ) (hT : TopOkE G Top (L.mem s) σ) (va pt : U64)
    (W : Option Fl4SpecA64.ExtSlot) (table shift mask rem : U64)
    (hi : FdEE G Top σ va pt W (table, shift, mask, rem)) :
    ept.unmap_table_loop st s va pt table shift mask rem ⦃ r => FdPostE G Top W r ⦄ := by
  unfold ept.unmap_table_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.2.val) (inv := FdEE G Top σ va pt W)
  · rintro ⟨tb, sh, mk, rm⟩ ⟨k, hk, hmk, ⟨psl, psh⟩, hw, hsh, hsr⟩
    simp only at hmk hw hsh hsr
    subst hsh
    dsimp only
    unfold ept.unmap_table_loop.body
    obtain ⟨h12, h39, hd⟩ := descAtE hG hT hsr
    split
    · rename_i hpos
      obtain ⟨m, hm⟩ : ∃ m, rm.val = m + 1 := ⟨rm.val - 1, by scalar_tac⟩
      have h9 := wsub9E (sh := sh) (by omega)
      rw [hm, findStepE hd va pt m _ h9] at hw
      rw [ept_entry_addrE _ _ _ _ (by omega) hmk, bind_ok, L.read_eq, bind_ok, ept_is_tableE, vs_is_tableE, bind_ok]
      by_cases hc : 12 < sh.val ∧ (L.mem s (peAF tb (idxME va sh k)) &&& 3#u64) = 3#u64
      · rw [if_pos (decide_eq_true hc)]
        rw [if_pos hc] at hw
        obtain ⟨-, hGn, -⟩ := (descStepE hd).2 ((descStepE hd).1.2 hc)
        rw [ept_table_ofE, table_of_eqA, bind_ok]
        by_cases hq : dTabA (L.mem s (peAF tb (idxME va sh k))) = pt
        · rw [if_pos hq]
          rw [if_pos hq] at hw
          exact (WP.spec_ok _).2 ⟨_, _, hw.symm, hsr⟩
        · rw [if_neg hq]
          rw [if_neg hq] at hw
          simp only [lift, bind_ok]
          obtain ⟨rm1, hle, hrm1⟩ := spec_ex_fd (U64.sub_spec (x := rm) (y := 1#u64) (by scalar_tac))
          rw [hle, bind_ok]
          have hr1 : rm1.val = rm.val - 1 := by scalar_tac
          have e3 : rm1.val = m := by omega
          have hinv : FdEE G Top σ va pt W (dTabA (L.mem s (peAF tb (idxME va sh k))),
              core.num.U64.wrapping_sub sh 9#u64, 511#u64, rm1) :=
            ⟨9, by decide, rfl, ⟨.pt (specPtr (peAF (dTabA (L.mem s (peAF tb (idxME va sh k))))
              (idxA va (core.num.U64.wrapping_sub sh 9#u64)))), sh.val - 9⟩,
              by dsimp only; rw [e3]; exact hw, by dsimp only; rw [h9],
              Or.inl ⟨dTabA (L.mem s (peAF tb (idxME va sh k))), idxA va (core.num.U64.wrapping_sub sh 9#u64), hGn,
                idxA_lt _ _, rfl, rfl⟩⟩
          have hmeas : rm1.val < rm.val := by omega
          exact (WP.spec_ok _).2 ⟨hinv, hmeas⟩
      · rw [if_neg (fun h => hc (of_decide_eq_true h))]
        rw [if_neg hc] at hw
        exact (WP.spec_ok _).2 hw.symm
    · have h0 : rm.val = 0 := by scalar_tac
      rw [h0] at hw
      exact (WP.spec_ok _).2 (by rw [← hw]; rfl)
  · exact hi

end walk

/-! ## Root tags -/

theorem tagNE (w : U64) (n : Nat) (c : U64) (hc : c.val = n) : (w &&& 3#u64) = c ↔ tagA w = n := by
  constructor
  · intro h
    have := congrArg UScalar.val h
    rw [and3_valA, hc] at this
    exact this
  · intro h
    apply UScalar.eq_of_val_eq
    rw [and3_valA, hc]
    exact h

/-- **A raw lookup's tag is the kind of the spec's root** (module docstring). -/
theorem rawKindE {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {a : Fl4SpecA64.Asid} {w : U64} (h : RawRelA Tb Lv X Y σ a (.Ok w)) :
    Fl4SpecA64.vspaceForAsid a σ = some (specPtr (untagA w)) ∧
      ((tagA w = 0 ∧ Fl4SpecA64.rootKindAt σ (specPtr (untagA w)) = .stage1) ∨
       (tagA w = 1 ∧ untagA w ∈ X ∧ Fl4SpecA64.rootKindAt σ (specPtr (untagA w)) = .stage2) ∨
       (tagA w = 2 ∧ untagA w ∈ Y ∧ Fl4SpecA64.rootKindAt σ (specPtr (untagA w)) = .high)) := by
  obtain ⟨hs, hw0, hk⟩ := h
  refine ⟨hs, ?_⟩
  rcases hk with h | ⟨h0, hT, -⟩ | ⟨h1, hx⟩ | ⟨h2, hy⟩
  · exact absurd h hw0
  · obtain ⟨t, hkt, -⟩ := R.pt _ hT
    exact Or.inl ⟨h0, rootKind_ptA hkt⟩
  · obtain ⟨es, hes⟩ := hX _ hx
    exact Or.inr (Or.inl ⟨h1, hx, rootKind_s2A hes⟩)
  · obtain ⟨l1, hl, -⟩ := R.high _ hy
    exact Or.inr (Or.inr ⟨h2, hy, rootKind_highA hl⟩)

theorem untagE (w : U64) : (w &&& ~~~(3#u64 : U64)) = untagA w := by
  unfold untagA
  rw [show (~~~(3#u64 : U64)) = 18446744073709551612#u64 by decide]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 2000000 in
/-- **`ept::find` against `findExtRoot .stage2`** (module docstring). -/
theorem ept_findE {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit} {s : S}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536) :
    ept.find st s asid ⦃ r => (∀ w, r = .Ok w → w ∈ X ∧
        extRootResX σ .stage2 (BitVec.ofNat 16 asid.val) = .ok (specPtr w)) ∧
      (∀ e, r = .Err e → extRootResX σ .stage2 (BitVec.ofNat 16 asid.val) = .error .invalidRoot) ⦄ := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  unfold ept.find
  rw [hr, bind_ok]
  rcases r with w | e
  · obtain ⟨hs, hk⟩ := rawKindE R hX hrel
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs2]
    split
    · rename_i h1
      have h1' : ¬ tagA w = 1 := fun e => by
        have := (tagNE w 1 1#u64 rfl).2 e
        rw [this] at h1
        simp at h1
      refine (WP.spec_ok _).2 ⟨fun _ e => (by cases e), fun _ _ => extRootResX_errX hs ?_⟩
      rcases hk with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      · rw [h]; decide
      · exact absurd h h1'
      · rw [h]; decide
    · rename_i h1
      have h1' : (w &&& 3#u64) = 1#u64 := by apply UScalar.eq_of_val_eq; simpa using h1
      have ht := (tagNE w 1 1#u64 rfl).1 h1'
      rcases hk with ⟨h, -⟩ | ⟨-, hx, hk2⟩ | ⟨h, -⟩
      · rw [h] at ht; cases ht
      · refine (WP.spec_ok _).2 ⟨fun w' e => ?_, fun _ e => by cases e⟩
        cases e
        rw [untagE]
        exact ⟨hx, extRootResX_okX hs hk2⟩
      · rw [h] at ht; cases ht
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨fun _ e => (by cases e), fun _ _ => ?_⟩
    have hn : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hrel
    simp only [extRootResX, hn]

end


end

end Fl4ProofsA64.P3

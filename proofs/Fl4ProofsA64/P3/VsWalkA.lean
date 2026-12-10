/-
P3 (aarch64, A64-P3 VS gen 2, gen 3): **the 4-level Stage-1 page-table walk refinement** — FL4's `lookup_pt_slot`
(`vspace.rs` 120–130) against l4v's `pt_walk` / `pt_lookup_slot` (`ArchVSpaceAcc_A`, ported as `ptWalk` /
`ptLookupSlot` in `Fl4SpecA64/KHeap`), under `VsRelA`, through the pointer shift `specPtr` (`PtrA`). The twin of
x86's `lookup_pt_slot_rel` (`P3/VsPt`; x86 walks one function per level, l4v AArch64 one recursive walk).

**Levels.** FL4's loop counter `level` (3 at the root, 0 at the last level) is l4v's `vm_level` (`max_pt_level =
3`), `lvA`; the shift is `12 + 9 level` (l4v `pt_bits_left`, `ptBitsLeft_lvA`); FL4's table depth `Lv p` is
`3 - level`, so l4v's `level_type` is the relation's `ptTyA (Lv p)` (`levelType_lvA`).

* **Words and pointers**: `entry_addr_eqA` (FL4's `entry_addr` is `peAF t (idxA v sh)`, `idxA` the 9-bit index),
  `is_table_eqA` (above the last level, `e & 3 = 3`), `table_of_eqA` (`dTabA`), **`slotOffA`** (l4v's
  `pt_slot_offset` at the shifted table is the shift of FL4's slot), **`pptrFromPte_tabA`** (l4v's `pptr_from_pte`
  of the related `PageTablePTE` is the shift of FL4's `table_of`; needs the field `(dAddrA w).val < 2^44` of
  `PteRelA`);
* **`ptesOf_atA`**: l4v's `ptes_of` at the shifted slot of a related table of the right type is the entry
  `VsRelA.pt` relates (`is_aligned`, `table_base`, `table_index` computed on `specPtr`);
* **`ptWalkN_succA`**: one step of l4v's walk;
* **`lookup_pt_slot_loopA`** (invariant `LkWA`: the slot is FL4's slot of a table of `Tb` at depth `3 - level`, and
  l4v's walk from that table at `level` is the whole walk `W`) and **`lookup_pt_slotA`**: from a Stage-1 root of
  `Tb` (depth 0), FL4's slot `lu.slot` and shift `lu.shift = 12 + 9 l` are l4v's: `pt_walk max_pt_level 0` stops
  at level `l` in the table `specPtr p` whose word `lu.slot` is, and **`pt_lookup_slot (specPtr root) vaddr =
  Some (l, specPtr lu.slot)`**.

**Gen 3**: the tables' page alignment is `VsRelA`'s field `al` (the gen 2 hypothesis `hal` is gone), and
**`pt_lookup_from_level`** (l4v `pt_lookup_from_level`, ported `ptLookupFromLevel`, the walk of `unmap_page_table` to
the slot naming a given table) against FL4's `unmap_page_table` loop (`vspace.rs` 495–508):
* l4v's exception monad at one state: `lfA_bind_one`, `lfA_run_bind_ok` / `_err`, `lfA_run_returnOk_bind`,
  `lfA_run_getsThe_bind`; **`ptLookupFromLevelN_zeroA`** (level 0 throws `InvalidRoot`) and
  **`ptLookupFromLevelN_succA`** (one step: not a table, `InvalidRoot`; a table naming the target, the slot; else one
  level down);
* **`unmap_page_table_loopA`** (invariant `LfWA`: FL4's `(table, shift, level)`, `level` the depth, against l4v's
  lookup from `specPtr table` at level `3 - level`, which is the whole lookup `W`; post `LfPostA`: FL4's `None` is l4v's
  `InvalidRoot`, FL4's `Some slot` a slot of a table of `Tb` at level `l > 0` whose descriptor's `table_of` is the
  target, and l4v returns `(specPtr slot, l)`) and **`pt_lookup_from_levelA`** (from a Stage-1 root: l4v's
  `pt_lookup_from_level max_pt_level (specPtr root) vaddr (specPtr pt)`, deterministic, no failure). The loop lemma
  is stated from any depth of a `Tb` table; FL4's high-window start (shift 30 from the window's level-1 table, not
  a `Tb` table: an `ArmHighVSpace` object) is not covered.

Hypotheses: `VsRelA` only. No named premise. No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.VsFindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "wm" => core.num.U64.wrapping_mul

/-! ## Levels -/

theorem vmLevelCount_eqA : Fl4SpecA64.vmLevelCount = 5 := rfl

/-- **l4v's level of FL4's loop counter** (module docstring). -/
def lvA (l : Nat) : Fl4SpecA64.VmLevel := ⟨min l 3, by rw [vmLevelCount_eqA]; omega⟩

theorem lvA_val {l : Nat} (h : l ≤ 3) : (lvA l).val = l := by
  show min l 3 = l; omega

theorem maxPtLevel_valA : Fl4SpecA64.maxPtLevel.val = 3 := rfl

theorem maxPtLevel_eqA : Fl4SpecA64.maxPtLevel = lvA 3 := Fin.ext (by rw [maxPtLevel_valA, lvA_val le_rfl])

theorem lvA_pred {l : Nat} (h0 : 0 < l) (h3 : l ≤ 3) : lvA l - 1 = lvA (l - 1) := by
  interval_cases l <;> first | rfl | decide

theorem lvA_pos {l : Nat} (h0 : 0 < l) (h3 : l ≤ 3) : (0 : Fl4SpecA64.VmLevel) < lvA l := by
  rw [Fin.lt_def, lvA_val h3]; exact h0

theorem ptTB9 (t : Fl4SpecA64.PtType) : Fl4SpecA64.ptTranslationBits t = 9 := by
  unfold Fl4SpecA64.ptTranslationBits
  rw [if_neg (show ¬ (t = .vsRootPtT ∧ Fl4SpecA64.config_ARM_PA_SIZE_BITS_40 = true) from fun h => by
    have h2 := h.2; unfold Fl4SpecA64.config_ARM_PA_SIZE_BITS_40 at h2; cases h2)]

theorem ptBits12 (t : Fl4SpecA64.PtType) : Fl4SpecA64.ptBits t = 12 := by
  unfold Fl4SpecA64.ptBits Fl4SpecA64.tableSize
  rw [ptTB9]; rfl

theorem pteBits3 : Fl4SpecA64.pteBits = 3 := rfl

theorem levelType_lvA {l : Nat} (h : l ≤ 3) : Fl4SpecA64.levelType (lvA l) = ptTyA (3 - l) := by
  unfold Fl4SpecA64.levelType ptTyA
  by_cases e : l = 3
  · subst e
    rw [if_pos maxPtLevel_eqA.symm, if_pos (show 3 - 3 = 0 from rfl)]
  · rw [if_neg (show ¬ (lvA l = Fl4SpecA64.maxPtLevel) from fun h' => e (by
        have h2 := congrArg Fin.val h'; rw [lvA_val h, maxPtLevel_valA] at h2; exact h2)),
      if_neg (show ¬ (3 - l = 0) by omega)]

theorem ptBitsLeft_lvA {l : Nat} (h : l ≤ 3) : Fl4SpecA64.ptBitsLeft (lvA l) = 12 + 9 * l := by
  unfold Fl4SpecA64.ptBitsLeft
  have h4 : Fl4SpecA64.asidPoolLevel.val = 4 := rfl
  rw [if_neg (show ¬ (lvA l = Fl4SpecA64.asidPoolLevel) from fun h' => by
    have h2 := congrArg Fin.val h'; rw [lvA_val h, h4] at h2; omega), ptTB9, lvA_val h]
  unfold Fl4SpecA64.pageBits
  omega

/-! ## FL4's words -/

/-- The 9-bit index of `v` at shift `sh` (FL4's `(vaddr >> shift) & 511`). -/
def idxA (v sh : U64) : U64 := ⟨BitVec.ofNat 64 (v.val / 2 ^ sh.val % 512)⟩

theorem idxA_val (v sh : U64) : (idxA v sh).val = v.val / 2 ^ sh.val % 512 := by
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := Nat.mod_lt (v.val / 2 ^ sh.val) (by decide : 512 > 0)
  omega

theorem idxA_lt (v sh : U64) : (idxA v sh).val < 512 := by
  rw [idxA_val]; exact Nat.mod_lt _ (by decide)

/-- **`entry_addr`** (module docstring). -/
theorem entry_addr_eqA (t v sh : U64) (hs : sh.val < 64) :
    vspace.entry_addr t v sh = ok (peAF t (idxA v sh)) := by
  unfold vspace.entry_addr
  simp only [lift, bind_ok]
  have e63 : (sh &&& 63#u64) = sh :=
    UScalar.eq_of_val_eq (by rw [and_maskA sh 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  rw [e63]
  obtain ⟨i, ei, vi⟩ := shrA v sh (2 ^ sh.val) hs rfl
  rw [ei]
  simp only [bind_ok]
  have e : (i &&& 511#u64) = idxA v sh := UScalar.eq_of_val_eq (by rw [and_maskA i 9 _ rfl, vi, idxA_val]; rfl)
  rw [e]; rfl

/-- **`is_table` above the last level** (module docstring). -/
theorem is_table_eqA (e sh : U64) (h : 12 < sh.val) :
    vspace.is_table e sh = ok (decide ((e &&& 3#u64) = 3#u64)) := by
  unfold vspace.is_table
  rw [if_pos (by scalar_tac)]
  rw [eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, eq_of_spec_fd P0.Consts.vspace.D_TABLE_OR_PAGE.spec]
  simp only [lift, bind_ok]
  have e3 : (1#u64 ||| 2#u64) = 3#u64 := by decide
  rw [e3]

theorem pptrBase_litA : layout.PPTR_BASE = 18446603336221196288#u64 := by unfold layout.PPTR_BASE; rfl

/-- **`table_of`** is `dTabA`. -/
theorem table_of_eqA (e : U64) : vspace.table_of e = ok (dTabA e) := by
  unfold vspace.table_of layout.pptr
  simp only [lift, bind_ok]
  unfold vspace.ADDR_MASK layout.PPTR_BASE dTabA dAddrA
  rfl

/-! ## Descriptor bits -/

theorem dBitA_eq (w : U64) (k : Nat) : dBitA w k = decide (w.val / 2 ^ k % 2 = 1) := by
  unfold dBitA
  rw [BitVec.getLsbD, ← Nat.zero_add k, ← Nat.testBit_div_two_pow, Nat.testBit_zero, Nat.zero_add]
  rfl

/-- A table / page tag (`e & 3 = 3`) is the two low bits. -/
theorem and3_bitsA (e : U64) : (e &&& 3#u64) = 3#u64 ↔ dBitA e 0 = true ∧ dBitA e 1 = true := by
  rw [dBitA_eq, dBitA_eq]
  simp only [decide_eq_true_eq, Nat.pow_zero, Nat.pow_one, Nat.div_one]
  have h3 : (3#u64 : U64).val = 3 := rfl
  constructor
  · intro h
    have := congrArg UScalar.val h
    rw [and3_valA, h3] at this
    omega
  · rintro ⟨h0, h1⟩
    apply UScalar.eq_of_val_eq
    rw [and3_valA, h3]
    omega

theorem dAddrA_mod (w : U64) : (dAddrA w).val % 4096 = 0 := by
  unfold dAddrA
  rw [UScalar.val_and, show (4096 : Nat) = 2 ^ 12 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, Nat.land_assoc]
  show w.val &&& (281474976706560 &&& (2 ^ 12 - 1)) = 0
  rw [show (281474976706560 &&& (2 ^ 12 - 1) : Nat) = 0 by decide, Nat.and_zero]

theorem paddrFromPpn_ppnA (w : U64) (h : (dAddrA w).val < 2 ^ 44) :
    Fl4SpecA64.paddrFromPpn (ppnA w) = (dAddrA w).bv := by
  apply BitVec.eq_of_toNat_eq
  unfold Fl4SpecA64.paddrFromPpn ppnA
  rw [BitVec.toNat_shiftLeft]
  show (BitVec.setWidth 64 (BitVec.ofNat 32 ((dAddrA w).val / 4096))).toNat <<< Fl4SpecA64.pageBits % 2 ^ 64 =
    (dAddrA w).bv.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hm := dAddrA_mod w
  have e : (dAddrA w).bv.toNat = (dAddrA w).val := rfl
  rw [e]
  unfold Fl4SpecA64.pageBits
  generalize (dAddrA w).val = d at h hm ⊢
  simp only [Nat.reducePow] at h ⊢
  omega

/-- **l4v's `pptr_from_pte` of a related table descriptor** (module docstring). -/
theorem pptrFromPte_tabA (w : U64) (h : (dAddrA w).val < 2 ^ 44) :
    Fl4SpecA64.pptrFromPte (.pageTablePTE (ppnA w)) = specPtr (dTabA w) := by
  unfold Fl4SpecA64.pptrFromPte Fl4SpecA64.pteBaseAddr
  rw [if_pos (show (Fl4SpecA64.PTE.pageTablePTE (ppnA w)).isPageTablePTE = true from rfl)]
  show Fl4SpecA64.ptrFromPAddr (Fl4SpecA64.paddrFromPpn (ppnA w)) = _
  rw [paddrFromPpn_ppnA w h, ptrFromPAddr_wa, pptrBase_litA]
  rfl

/-! ## l4v's slot offsets and reads -/

theorem mask9_toNatA : (Fl4SpecA64.mask 9 : BitVec 64).toNat = 511 := by unfold Fl4SpecA64.mask; decide
theorem mask12_toNatA : (Fl4SpecA64.mask 12 : BitVec 64).toNat = 4095 := by unfold Fl4SpecA64.mask; decide
theorem notMask12_toNatA : (~~~(Fl4SpecA64.mask 12 : BitVec 64)).toNat = 18446744073709547520 := by
  unfold Fl4SpecA64.mask; decide

/-- **`pt_slot_offset` at the shifted table** (module docstring). -/
theorem slotOffA (v p sh : U64) {l : Nat} (hl : l ≤ 3) (hsh : sh.val = 12 + 9 * l) :
    Fl4SpecA64.ptSlotOffset (lvA l) (specPtr p) v.bv = specPtr (peAF p (idxA v sh)) := by
  unfold Fl4SpecA64.ptSlotOffset peAF
  rw [specPtr_wa]
  apply congrArg (specPtr p + ·)
  apply BitVec.eq_of_toNat_eq
  unfold Fl4SpecA64.ptIndex
  rw [ptBitsLeft_lvA hl, ptTB9, pteBits3, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    mask9_toNatA]
  show _ = (wm (idxA v sh) 8#u64).val
  rw [wm8_valA (idxA_lt v sh), idxA_val, hsh, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have e : v.bv.toNat = v.val := rfl
  rw [e]
  generalize v.val / 2 ^ (12 + 9 * l) = x
  simp only [Nat.reducePow]
  omega

theorem slot_toNatA {p i : U64} (hp : p.val % 4096 = 0) (hi : i.val < 512) :
    (specPtr (peAF p i)).toNat = (specPtr p).toNat + 8 * i.val ∧ (specPtr p).toNat % 4096 = 0 := by
  have h1 := specPtr_mod p (n := 12) (by omega)
  have hlt := (specPtr p).isLt
  unfold peAF
  rw [specPtr_wa, BitVec.toNat_add]
  have e : (wm i 8#u64).bv.toNat = 8 * i.val := wm8_valA hi
  rw [e]
  simp only [Nat.reducePow] at h1 hlt ⊢
  constructor <;> omega

theorem ptsOf_eqA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {t : Fl4SpecA64.PT}
    (hk : σ.kheap p = some (.archObj (.pageTable t))) : Fl4SpecA64.ptsOf σ p = some t := by
  unfold Fl4SpecA64.ptsOf Fl4SpecA64.aobjsOf Fl4Spec.optMap
  rw [hk] <;> rfl

theorem rbindA {ρ α β : Type} (x : Fl4Spec.Lookup ρ α) (f : α → Fl4Spec.Lookup ρ β) (r : ρ) :
    (x >>= f) r = Option.bind (x r) (fun a => f a r) := rfl

/-- **The geometry of a shifted slot** (gen 3): l4v's `is_aligned`, `table_base` and `table_index` at the shifted
slot `i` of a page-aligned table `p`. -/
theorem slot_geomA {p i : U64} (ptT : Fl4SpecA64.PtType) (hp : p.val % 4096 = 0) (hi : i.val < 512) :
    Fl4SpecA64.isAligned (specPtr (peAF p i)) Fl4SpecA64.pteBits ∧
      Fl4SpecA64.tableBase ptT (specPtr (peAF p i)) = specPtr p ∧
      Fl4SpecA64.tableIndex ptT (specPtr (peAF p i)) = i.bv := by
  obtain ⟨e, hm⟩ := slot_toNatA hp hi
  have hsl := (specPtr (peAF p i)).isLt
  have hal : Fl4SpecA64.isAligned (specPtr (peAF p i)) Fl4SpecA64.pteBits := by
    unfold Fl4SpecA64.isAligned
    rw [pteBits3, e]
    exact Nat.dvd_of_mod_eq_zero (by simp only [Nat.reducePow]; omega)
  have hb : Fl4SpecA64.tableBase ptT (specPtr (peAF p i)) = specPtr p := by
    apply BitVec.eq_of_toNat_eq
    show ((specPtr (peAF p i)) &&& ~~~(Fl4SpecA64.mask (Fl4SpecA64.ptBits ptT))).toNat = _
    rw [ptBits12, BitVec.toNat_and, notMask12_toNatA, e,
      show (18446744073709547520 : Nat) = 2 ^ 64 - 1 - (2 ^ 12 - 1) from rfl,
      nat_and_hiA _ 12 (by rw [← e]; exact hsl) (by omega)]
    simp only [Nat.reducePow]
    omega
  have hx : Fl4SpecA64.tableIndex ptT (specPtr (peAF p i)) = i.bv := by
    apply BitVec.eq_of_toNat_eq
    show ((specPtr (peAF p i) &&& Fl4SpecA64.mask (Fl4SpecA64.ptBits ptT)) >>> Fl4SpecA64.pteBits).toNat = i.val
    rw [ptBits12, pteBits3, BitVec.toNat_ushiftRight, BitVec.toNat_and, mask12_toNatA, e,
      Nat.shiftRight_eq_div_pow, show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.reducePow]
    omega
  exact ⟨hal, hb, hx⟩

/-- **l4v's `ptes_of` at a related table's shifted slot** (module docstring). -/
theorem ptesOf_atA {σ : Fl4SpecA64.State Unit} {p i : U64} {t : Fl4SpecA64.PT} {ptT : Fl4SpecA64.PtType}
    (hk : σ.kheap (specPtr p) = some (.archObj (.pageTable t))) (ht : Fl4SpecA64.ptType t = ptT)
    (hp : p.val % 4096 = 0) (hi : i.val < 512) :
    Fl4SpecA64.ptesOf σ ptT (specPtr (peAF p i)) = some (Fl4SpecA64.ptApply t i.bv) := by
  obtain ⟨hal, hb, hx⟩ := slot_geomA ptT hp hi
  have hpt := ptsOf_eqA hk
  show Fl4SpecA64.levelPteOf ptT (specPtr (peAF p i)) (Fl4SpecA64.ptsOf σ) = _
  unfold Fl4SpecA64.levelPteOf Fl4Spec.Lookup.oassert
  simp only [rbindA, if_pos hal, hb, hx, Fl4SpecA64.oapply, hpt, Option.bind, if_pos ht,
    Fl4Spec.Lookup.oreturn]

/-! ## l4v's walk -/

/-- **One step of l4v's walk** (module docstring). -/
theorem ptWalkN_succA (n : Nat) (ℓ : Fl4SpecA64.VmLevel) (P v : Fl4SpecA64.Word) (ptes : Fl4SpecA64.PtesOf)
    (pte : Fl4SpecA64.PTE) (hl : (0 : Fl4SpecA64.VmLevel) < ℓ)
    (he : ptes (Fl4SpecA64.levelType ℓ) (Fl4SpecA64.ptSlotOffset ℓ P v) = some pte) :
    Fl4SpecA64.ptWalkN (n + 1) ℓ 0 P v ptes =
      if pte.isPageTablePTE then Fl4SpecA64.ptWalkN n (ℓ - 1) 0 (Fl4SpecA64.pptrFromPte pte) v ptes
      else some (ℓ, P) := by
  simp only [Fl4SpecA64.ptWalkN]
  rw [if_pos hl]
  simp only [rbindA, Fl4SpecA64.oapply2, he, Option.bind]
  by_cases hc : pte.isPageTablePTE = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-! ## l4v's exception monad at one state -/

section ndrun
open Fl4Spec
variable {σ ε α β : Type}

theorem lfA_bind_one {m : NonDet σ α} {s s' : σ} {a : α} (h : m s = ({(a, s')}, False)) (f : α → NonDet σ β) :
    (m >>= f) s = f a s' := by
  show ({r | ∃ x ∈ (m s).1, r ∈ (f x.1 x.2).1}, (m s).2 ∨ ∃ x ∈ (m s).1, (f x.1 x.2).2) = _
  simp only [h, Set.mem_singleton_iff, exists_eq_left, false_or]
  ext <;> simp

theorem lfA_run_bind_ok {m : NonDetE σ ε α} {s : σ} {a : α} (h : m.run s = ({(.ok a, s)}, False))
    (f : α → NonDetE σ ε β) : (m >>= f).run s = (f a).run s := by
  rw [ExceptT.run_bind, lfA_bind_one h]

theorem lfA_run_bind_err {m : NonDetE σ ε α} {s : σ} {e : ε} (h : m.run s = ({(.error e, s)}, False))
    (f : α → NonDetE σ ε β) : (m >>= f).run s = ({(.error e, s)}, False) := by
  rw [ExceptT.run_bind, lfA_bind_one h]; rfl

theorem lfA_run_returnOk_bind {s : σ} (a : α) (f : α → NonDetE σ ε β) :
    (NonDetE.returnOk a >>= f).run s = (f a).run s :=
  lfA_run_bind_ok (m := NonDetE.returnOk a) (s := s) (a := a) rfl f

theorem lfA_run_getsThe_bind {f : σ → Option α} {s : σ} {a : α} (h : f s = some a) (g : α → NonDetE σ ε β) :
    (NonDetE.liftE (NonDet.getsThe f) >>= g).run s = (g a).run s := by
  refine lfA_run_bind_ok ?_ g
  unfold NonDetE.liftE
  rw [ExceptT.run_lift]
  show (NonDet.getsThe f >>= _) s = _
  rw [lfA_bind_one (show NonDet.getsThe f s = ({(a, s)}, False) by
    show NonDet.assertOpt (f s) s = _; rw [h]; rfl)]
  rfl

end ndrun

/-! ## l4v's `pt_lookup_from_level` -/

/-- **`pt_lookup_from_level` at level 0** throws `InvalidRoot` (both fuel arms start with `unlessE (0 < level)`). -/
theorem ptLookupFromLevelN_zeroA (n : Nat) (P v T : Fl4SpecA64.Word) (σ : Fl4SpecA64.State Unit) :
    (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) n (lvA 0) P v T).run σ = ({(.error .invalidRoot, σ)}, False) := by
  have h0 : ¬ ((0 : Fl4SpecA64.VmLevel) < lvA 0) := by rw [Fin.lt_def, lvA_val (by omega)]; exact Nat.lt_irrefl 0
  have hu : (Fl4Spec.NonDetE.unlessE ((0 : Fl4SpecA64.VmLevel) < lvA 0)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.LookupFailure.invalidRoot) :
        Fl4SpecA64.LFMonad Unit Unit).run σ = ({(.error .invalidRoot, σ)}, False) := by
    unfold Fl4Spec.NonDetE.unlessE; rw [if_neg h0]; rfl
  cases n with
  | zero => simp only [Fl4SpecA64.ptLookupFromLevelN]; exact lfA_run_bind_err hu _
  | succ n => simp only [Fl4SpecA64.ptLookupFromLevelN]; exact lfA_run_bind_err hu _

/-- **One step of l4v's `pt_lookup_from_level`** (module docstring): above level 0, the entry at the slot decides: not
a table, `InvalidRoot`; a table naming the target, the slot and level; else the walk goes one level down. -/
theorem ptLookupFromLevelN_succA (n : Nat) (ℓ : Fl4SpecA64.VmLevel) (P v T : Fl4SpecA64.Word)
    (σ : Fl4SpecA64.State Unit) (pte : Fl4SpecA64.PTE) (hl : (0 : Fl4SpecA64.VmLevel) < ℓ)
    (he : Fl4SpecA64.ptesOf σ (Fl4SpecA64.levelType ℓ) (Fl4SpecA64.ptSlotOffset ℓ P v) = some pte) :
    (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) (n + 1) ℓ P v T).run σ =
      if pte.isPageTablePTE then
        (if Fl4SpecA64.pptrFromPte pte = T then ({(.ok (Fl4SpecA64.ptSlotOffset ℓ P v, ℓ), σ)}, False)
        else (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) n (ℓ - 1) (Fl4SpecA64.pptrFromPte pte) v T).run σ)
      else ({(.error .invalidRoot, σ)}, False) := by
  simp only [Fl4SpecA64.ptLookupFromLevelN]
  have hu : (Fl4Spec.NonDetE.unlessE ((0 : Fl4SpecA64.VmLevel) < ℓ)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.LookupFailure.invalidRoot) :
        Fl4SpecA64.LFMonad Unit Unit).run σ = ({(.ok (), σ)}, False) := by
    unfold Fl4Spec.NonDetE.unlessE; rw [if_pos hl]; rfl
  rw [lfA_run_bind_ok hu]
  try beta_reduce
  rw [lfA_run_returnOk_bind]
  try beta_reduce
  rw [lfA_run_getsThe_bind (f := fun s : Fl4SpecA64.State Unit =>
    Fl4SpecA64.ptesOf s (Fl4SpecA64.levelType ℓ) (Fl4SpecA64.ptSlotOffset ℓ P v)) he]
  by_cases hc : pte.isPageTablePTE = true
  · have hu' : (Fl4Spec.NonDetE.unlessE (pte.isPageTablePTE = true)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.LookupFailure.invalidRoot) :
          Fl4SpecA64.LFMonad Unit Unit).run σ = ({(.ok (), σ)}, False) := by
      unfold Fl4Spec.NonDetE.unlessE; rw [if_pos hc]; rfl
    rw [lfA_run_bind_ok hu']
    try beta_reduce
    rw [lfA_run_returnOk_bind, if_pos hc]
    try beta_reduce
    by_cases ht : Fl4SpecA64.pptrFromPte pte = T
    · rw [if_pos ht, if_pos ht]; rfl
    · rw [if_neg ht, if_neg ht]
  · have hu' : (Fl4Spec.NonDetE.unlessE (pte.isPageTablePTE = true)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.LookupFailure.invalidRoot) :
          Fl4SpecA64.LFMonad Unit Unit).run σ = ({(.error .invalidRoot, σ)}, False) := by
      unfold Fl4Spec.NonDetE.unlessE; rw [if_neg hc]; rfl
    rw [lfA_run_bind_err hu', if_neg hc]

/-! ## The walk refinement -/

/-- **The loop invariant** (module docstring): FL4's loop state `(shift, slot, level)`. -/
def LkWA (Pp Tb Y : Set U64) (Lv : U64 → Nat) (mem : U64 → U64) (ksb : U64) (σ : Fl4SpecA64.State Unit) (v : U64)
    (W : Option (Fl4SpecA64.VmLevel × Fl4SpecA64.ObjRef)) (x : U64 × U64 × U64) : Prop :=
  x.2.2.val ≤ 3 ∧ x.1.val = 12 + 9 * x.2.2.val ∧ ∃ p ∈ Tb, VsReachA Pp Tb Y mem ksb p ∧
    Lv p + x.2.2.val = 3 ∧ x.2.1 = peAF p (idxA v x.1) ∧
    Fl4SpecA64.ptWalkN x.2.2.val (lvA x.2.2.val) 0 (specPtr p) v.bv (Fl4SpecA64.ptesOf σ) = W

/-- **Where the loop stops** (module docstring). -/
def LkPostA (Pp Tb Y : Set U64) (Lv : U64 → Nat) (mem : U64 → U64) (ksb : U64) (v : U64)
    (W : Option (Fl4SpecA64.VmLevel × Fl4SpecA64.ObjRef)) (r : U64 × U64) : Prop :=
  ∃ p ∈ Tb, ∃ l, l ≤ 3 ∧ r.1.val = 12 + 9 * l ∧ Lv p + l = 3 ∧ r.2 = peAF p (idxA v r.1) ∧
    W = some (lvA l, specPtr p) ∧ VsReachA Pp Tb Y mem ksb p

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

private theorem vsReachA_step_tbA {mem : U64 → U64} {ksb : U64}
    (hR : VsRelA Pp Tb Lv X Y mem ksb σ) {p i : U64} (hp : p ∈ Tb) (hlv : Lv p < 3) (hi : i.val < 512)
    (hreach : VsReachA Pp Tb Y mem ksb p) (ht3 : (mem (peAF p i) &&& 3#u64) = 3#u64) :
    VsReachA Pp Tb Y mem ksb (dTabA (mem (peAF p i))) := by
  obtain ⟨tag, sh0, htag, hpath⟩ := hreach
  have hsh0 : sh0 = 39 - 9 * Lv p := by
    rcases (hR.path_props hpath).2 with ⟨-, -, hsh0⟩ | ⟨-, -, y, hy, -, hq⟩
    · exact hsh0
    · exact absurd (hq ▸ hp) (hR.ytb y hy)
  exact ⟨tag, sh0 - 9, htag, .child hpath (Or.inl hp) (by omega) hi ht3⟩

set_option maxHeartbeats 4000000 in
/-- **The loop against l4v's walk** (module docstring). -/
theorem lookup_pt_slot_loopA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (vaddr : U64) (W : Option (Fl4SpecA64.VmLevel × Fl4SpecA64.ObjRef))
    (shift slot level : U64) (hi : LkWA Pp Tb Y Lv (L.mem s) (L.ksb s) σ vaddr W (shift, slot, level)) :
    vspace.lookup_pt_slot_loop st s vaddr shift slot level ⦃ r =>
      LkPostA Pp Tb Y Lv (L.mem s) (L.ksb s) vaddr W r ⦄ := by
  unfold vspace.lookup_pt_slot_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val) (inv := LkWA Pp Tb Y Lv (L.mem s) (L.ksb s) σ vaddr W)
  · rintro ⟨sh, sl, lv⟩ ⟨hl3, hsh, p, hp, hreach, hlv, e, hw⟩
    simp only at hl3 hsh hlv e hw
    subst e
    dsimp only
    unfold vspace.lookup_pt_slot_loop.body
    split
    · rename_i hpos
      have hpos' : 0 < lv.val := by simpa using hpos
      rw [L.read_eq, bind_ok, is_table_eqA _ _ (by omega), bind_ok]
      obtain ⟨t, hk, hty, hrel⟩ := hR.pt p hp
      have hidx := idxA_lt vaddr sh
      have hpre := hrel hreach _ hidx
      have hread := ptesOf_atA hk (ptT := Fl4SpecA64.levelType (lvA lv.val))
        (by rw [hty, levelType_lvA hl3]; congr 1; omega) (hR.al_mod hp) hidx
      rw [← slotOffA vaddr p sh hl3 hsh] at hread
      obtain ⟨m, hm⟩ : ∃ m, lv.val = m + 1 := ⟨lv.val - 1, by omega⟩
      rw [hm] at hw hread
      generalize hpe : Fl4SpecA64.ptApply t (idxA vaddr sh).bv = pte at hpre hread
      rw [ptWalkN_succA m (lvA (m + 1)) _ _ _ pte (lvA_pos (by omega) (by omega)) hread] at hw
      generalize hew : L.mem s (peAF p (idxA vaddr sh)) = w at hpre ⊢
      by_cases ht3 : (w &&& 3#u64) = 3#u64
      · rw [if_pos (by simp [ht3])]
        obtain ⟨hb0, hb1⟩ := (and3_bitsA w).1 ht3
        cases pte with
        | invalidPTE => exact absurd (hpre.symm.trans hb0) Bool.false_ne_true
        | pagePTE pa sm pat prt =>
          exfalso
          obtain ⟨-, -, -, hk3, -⟩ := hpre
          have := hk3.1 hb1
          omega
        | pageTablePTE ppn =>
          obtain ⟨-, -, -, h44, hppn, hT, hL⟩ := hpre
          subst hppn
          have hreach' : VsReachA Pp Tb Y (L.mem s) (L.ksb s) (dTabA w) := by
            rw [← hew] at ht3 ⊢
            exact vsReachA_step_tbA hR hp (by omega) hidx hreach ht3
          rw [if_pos (show (Fl4SpecA64.PTE.pageTablePTE (ppnA w)).isPageTablePTE = true from rfl),
            lvA_pred (by omega) (by omega), Nat.add_sub_cancel, pptrFromPte_tabA w h44] at hw
          step as ⟨lv1, hlv1⟩
          have h9 : (core.num.U64.wrapping_sub sh 9#u64).val = sh.val - 9 := by
            simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
          simp only [lift, bind_ok, table_of_eqA]
          rw [entry_addr_eqA _ _ _ (by rw [h9]; omega)]
          simp only [bind_ok]
          refine (WP.spec_ok _).2 ⟨⟨?_, ?_, _, hT, hreach', ?_, rfl, ?_⟩, ?_⟩
          · simp only; omega
          · simp only; rw [h9]; omega
          · simp only; rw [hL]; omega
          · simp only
            rw [show lv1.val = m by omega]
            exact hw
          · show lv1.val < lv.val
            omega
      · rw [if_neg (by simp [ht3])]
        have hnt : pte.isPageTablePTE = false := by
          cases pte with
          | pageTablePTE ppn =>
            exact absurd ((and3_bitsA w).2 ⟨hpre.2.1, hpre.2.2.1⟩) ht3
          | _ => rfl
        simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hw
        refine (WP.spec_ok _).2 ⟨p, hp, lv.val, hl3, hsh, hlv, rfl, ?_, hreach⟩
        rw [hm]
        exact hw.symm
    · rename_i hz
      have h0 : lv.val = 0 := by scalar_tac
      rw [h0] at hw hlv hsh
      refine (WP.spec_ok _).2 ⟨p, hp, 0, by omega, hsh, hlv, rfl, ?_, hreach⟩
      exact hw.symm.trans rfl
  · exact hi

set_option maxHeartbeats 2000000 in
/-- **`lookup_pt_slot` against l4v's `pt_walk` / `pt_lookup_slot`** (module docstring). -/
theorem lookup_pt_slotA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    {root : U64} (hr : root ∈ Tb) (h0 : Lv root = 0)
    (hreach : VsReachA Pp Tb Y (L.mem s) (L.ksb s) root) (vaddr : U64) :
    vspace.lookup_pt_slot st s root vaddr ⦃ lu => ∃ p ∈ Tb, ∃ l, l ≤ 3 ∧ lu.shift.val = 12 + 9 * l ∧
      Lv p + l = 3 ∧ lu.slot = peAF p (idxA vaddr lu.shift) ∧
      Fl4SpecA64.ptWalk Fl4SpecA64.maxPtLevel 0 (specPtr root) vaddr.bv (Fl4SpecA64.ptesOf σ) =
        some (lvA l, specPtr p) ∧
      Fl4SpecA64.ptLookupSlot (specPtr root) vaddr.bv (Fl4SpecA64.ptesOf σ) = some (lvA l, specPtr lu.slot) ∧
      VsReachA Pp Tb Y (L.mem s) (L.ksb s) p ⦄ := by
  unfold vspace.lookup_pt_slot
  rw [entry_addr_eqA _ _ _ (by simp)]
  simp only [bind_ok]
  refine WP.spec_bind (lookup_pt_slot_loopA hR vaddr
    (Fl4SpecA64.ptWalk Fl4SpecA64.maxPtLevel 0 (specPtr root) vaddr.bv (Fl4SpecA64.ptesOf σ)) vspace.TOP_LEVEL_SHIFT
    (peAF root (idxA vaddr vspace.TOP_LEVEL_SHIFT)) 3#u64
    ⟨by simp, by simp, root, hr, hreach, by rw [h0]; rfl, rfl, by
      unfold Fl4SpecA64.ptWalk; rw [maxPtLevel_eqA]; rfl⟩) ?_
  rintro ⟨sh, sl⟩ ⟨p, hp, l, hl, hsh, hlv, e, hW, hreachP⟩
  refine (WP.spec_ok _).2 ⟨p, hp, l, hl, hsh, hlv, e, hW, ?_, hreachP⟩
  show Fl4SpecA64.ptLookupSlot (specPtr root) vaddr.bv (Fl4SpecA64.ptesOf σ) = some (lvA l, specPtr sl)
  unfold Fl4SpecA64.ptLookupSlot Fl4SpecA64.ptLookupSlotFromLevel
  have e' : sl = peAF p (idxA vaddr sh) := e
  simp only [rbindA, hW, Option.bind, Fl4Spec.Lookup.oreturn]
  show some (lvA l, Fl4SpecA64.ptSlotOffset (lvA l) (specPtr p) vaddr.bv) = _
  rw [slotOffA vaddr p sh hl hsh, e']

end


/-! ## `pt_lookup_from_level` -/

/-- The value of l4v's `pt_lookup_from_level` at one state (deterministic, no failure). -/
abbrev LfResA := Set (Except Fl4SpecA64.LookupFailure (Fl4SpecA64.Word × Fl4SpecA64.VmLevel) ×
  Fl4SpecA64.State Unit) × Prop

/-- **The loop invariant of `unmap_page_table`'s walk** (module docstring): FL4's loop state `(table, shift,
level)`, `level` FL4's depth (0 at a root), against l4v's `pt_lookup_from_level` from `table` at level
`3 - level`, which is the whole lookup `W`. -/
def LfWA (Pp Tb Y : Set U64) (Lv : U64 → Nat) (mem : U64 → U64) (ksb : U64) (σ : Fl4SpecA64.State Unit)
    (v pt : U64) (W : LfResA) (x : U64 × U64 × U64) : Prop :=
  x.2.2.val ≤ 3 ∧ x.2.1.val = 39 - 9 * x.2.2.val ∧ x.1 ∈ Tb ∧ VsReachA Pp Tb Y mem ksb x.1 ∧
    Lv x.1 = x.2.2.val ∧
    (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) (3 - x.2.2.val) (lvA (3 - x.2.2.val)) (specPtr x.1) v.bv
      (specPtr pt)).run σ = W

/-- **Where `unmap_page_table`'s walk stops** (module docstring): `none` is l4v's `InvalidRoot`; `some slot` is a slot
of a table of `Tb` at l4v's level `l > 0` whose descriptor names `pt`, and l4v's result is its shifted pointer and
`l`. -/
def LfPostA (Pp Tb Y : Set U64) (Lv : U64 → Nat) (mem : U64 → U64) (ksb : U64) (σ : Fl4SpecA64.State Unit)
    (v pt : U64) (W : LfResA) : Option U64 → Prop
  | none => W = ({(.error .invalidRoot, σ)}, False)
  | some slot => ∃ p ∈ Tb, ∃ l, 0 < l ∧ l ≤ 3 ∧ Lv p + l = 3 ∧ (∃ sh : U64, sh.val = 12 + 9 * l ∧
      slot = peAF p (idxA v sh)) ∧ dTabA (mem slot) = pt ∧ W = ({(.ok (specPtr slot, lvA l), σ)}, False) ∧
      VsReachA Pp Tb Y mem ksb p ∧ (mem slot &&& 3#u64) = 3#u64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

set_option maxHeartbeats 4000000 in
/-- **`unmap_page_table`'s walk against l4v's `pt_lookup_from_level`** (module docstring). -/
theorem unmap_page_table_loopA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (vaddr pt : U64)
    (W : LfResA) (table shift level : U64) (hi : LfWA Pp Tb Y Lv (L.mem s) (L.ksb s) σ vaddr pt W (table, shift, level)) :
    vspace.unmap_page_table_loop st s vaddr pt table shift level ⦃ r =>
      LfPostA Pp Tb Y Lv (L.mem s) (L.ksb s) σ vaddr pt W r ⦄ := by
  unfold vspace.unmap_page_table_loop
  apply loop.spec_decr_nat (measure := fun x => 3 - x.2.2.val) (inv := LfWA Pp Tb Y Lv (L.mem s) (L.ksb s) σ vaddr pt W)
  · rintro ⟨tb, sh, lv⟩ ⟨hl3, hsh, htb, hreach, hlv, hw⟩
    simp only at hl3 hsh htb hlv hw
    dsimp only
    unfold vspace.unmap_page_table_loop.body
    split
    · rename_i hlt
      have hlt' : lv.val < 3 := by scalar_tac
      rw [entry_addr_eqA _ _ _ (by omega), bind_ok, L.read_eq, bind_ok, is_table_eqA _ _ (by omega), bind_ok]
      obtain ⟨m, hm⟩ : ∃ m, 3 - lv.val = m + 1 := ⟨2 - lv.val, by omega⟩
      have hsh' : sh.val = 12 + 9 * (m + 1) := by omega
      obtain ⟨t, hk, hty, hrel⟩ := hR.pt tb htb
      have hidx := idxA_lt vaddr sh
      have hpre := hrel hreach _ hidx
      have hread := ptesOf_atA hk (ptT := Fl4SpecA64.levelType (lvA (m + 1)))
        (by rw [hty, levelType_lvA (by omega)]; congr 1; omega) (hR.al_mod htb) hidx
      have hso := slotOffA vaddr tb sh (l := m + 1) (by omega) hsh'
      rw [← hso] at hread
      rw [hm] at hw
      generalize hpe : Fl4SpecA64.ptApply t (idxA vaddr sh).bv = pte at hpre hread
      rw [ptLookupFromLevelN_succA m (lvA (m + 1)) _ _ _ σ pte (lvA_pos (by omega) (by omega)) hread, hso] at hw
      generalize hew : L.mem s (peAF tb (idxA vaddr sh)) = w at hpre ⊢
      by_cases ht3 : (w &&& 3#u64) = 3#u64
      · rw [if_pos (by simp [ht3])]
        obtain ⟨hb0, hb1⟩ := (and3_bitsA w).1 ht3
        cases pte with
        | invalidPTE => exact absurd (hpre.symm.trans hb0) Bool.false_ne_true
        | pagePTE pa sm pat prt =>
          exfalso
          obtain ⟨-, -, -, hk3, -⟩ := hpre
          have := hk3.1 hb1
          omega
        | pageTablePTE ppn =>
          obtain ⟨-, -, -, h44, hppn, hT, hL⟩ := hpre
          subst hppn
          rw [if_pos (show (Fl4SpecA64.PTE.pageTablePTE (ppnA w)).isPageTablePTE = true from rfl),
            pptrFromPte_tabA w h44] at hw
          rw [table_of_eqA, bind_ok]
          by_cases hq : dTabA w = pt
          · rw [if_pos hq]
            rw [if_pos (show specPtr (dTabA w) = specPtr pt by rw [hq])] at hw
            refine (WP.spec_ok _).2 ⟨tb, htb, m + 1, by omega, by omega, by omega, ⟨sh, hsh', rfl⟩, ?_, hw.symm, hreach, ?_⟩
            · rw [hew]; exact hq
            · rw [hew]; exact ht3
          · rw [if_neg hq]
            have hreach' : VsReachA Pp Tb Y (L.mem s) (L.ksb s) (dTabA w) := by
              rw [← hew] at ht3 ⊢
              exact vsReachA_step_tbA hR htb (by omega) hidx hreach ht3
            rw [if_neg (show ¬ specPtr (dTabA w) = specPtr pt from fun e => hq (specPtr_inj e)), lvA_pred (by omega) (by omega), Nat.add_sub_cancel] at hw
            simp only [lift, bind_ok]
            step as ⟨lv1, hlv1⟩
            have h9 : (core.num.U64.wrapping_sub sh 9#u64).val = sh.val - 9 := by
              simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
            first
              | refine (WP.spec_ok _).2 ⟨⟨?_, ?_, hT, hreach', ?_, ?_⟩, ?_⟩
              | refine ⟨⟨?_, ?_, hT, hreach', ?_, ?_⟩, ?_⟩
            · (try simp only); omega
            · (try simp only); rw [h9]; omega
            · (try simp only); rw [hL]; omega
            · (try simp only)
              rw [show 3 - lv1.val = m by omega]
              exact hw
            · show 3 - lv1.val < 3 - lv.val
              omega
      · rw [if_neg (by simp [ht3])]
        have hnt : pte.isPageTablePTE = false := by
          cases pte with
          | pageTablePTE ppn =>
            exact absurd ((and3_bitsA w).2 ⟨hpre.2.1, hpre.2.2.1⟩) ht3
          | _ => rfl
        simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hw
        exact (WP.spec_ok _).2 hw.symm
    · rename_i hge
      have h3 : lv.val = 3 := by scalar_tac
      rw [h3] at hw
      exact (WP.spec_ok _).2 (hw.symm.trans (ptLookupFromLevelN_zeroA _ _ _ _ σ))
  · exact hi

set_option maxHeartbeats 2000000 in
/-- **`pt_lookup_from_level` from a Stage-1 root** (module docstring): FL4's `unmap_page_table` walk from a root of
`Tb` (shift `TOP_LEVEL_SHIFT`, depth 0) against l4v's `pt_lookup_from_level max_pt_level (specPtr root) vaddr
(specPtr pt)`, the call in l4v's `unmap_page_table`. -/
theorem pt_lookup_from_levelA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {root : U64}
    (hr : root ∈ Tb) (h0 : Lv root = 0) (hreach : VsReachA Pp Tb Y (L.mem s) (L.ksb s) root) (vaddr pt : U64) :
    vspace.unmap_page_table_loop st s vaddr pt root vspace.TOP_LEVEL_SHIFT 0#u64 ⦃ r =>
      LfPostA Pp Tb Y Lv (L.mem s) (L.ksb s) σ vaddr pt
        ((Fl4SpecA64.ptLookupFromLevel (Z := Unit) Fl4SpecA64.maxPtLevel (specPtr root) vaddr.bv
          (specPtr pt)).run σ) r ⦄ :=
  unmap_page_table_loopA hR vaddr pt _ root _ _ ⟨by simp, by simp, hr, hreach, by rw [h0]; rfl, by
    unfold Fl4SpecA64.ptLookupFromLevel; rw [maxPtLevel_eqA]; rfl⟩

end

end

end Fl4ProofsA64.P3

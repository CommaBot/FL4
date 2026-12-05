/-
P3 (aarch64, A64-P3 VS gen 3, gen 4): **Stage-1 leaf helpers on `VsRelA`** — l4v's `store_pte` (`ArchVSpaceAcc_A`, ported
as `storePte` in `Fl4SpecA64/KHeap`) against FL4's descriptor write, and l4v's `lookup_frame` (`ArchDecode_A`,
`lookupFrame` in `Fl4SpecA64/Decode`) against the descriptor at the slot FL4's `lookup_pt_slot` finds
(`VsWalkA`). The twins of x86's `store_pte` / `lookup_frame` steps of `P3/VsPt`.

* **Table updates**: `ptUpd_typeA` (l4v's `pt_upd` keeps the table type), **`ptApply_updA`** (`pt_apply` after
  `pt_upd` at in-range indices);
* **`storePte_runA`**: at the shifted slot `i` of a related page-aligned table `p` of type `ptT`, l4v's `store_pte`
  succeeds deterministically (its two asserts hold) and leaves `ptSetA σ (specPtr p) (pt_upd t i pte)`: the table
  updated, nothing else;
* **`VsRelA.of_storePteA`** (the frame of the store, both sides): `VsRelA` holds again after FL4's memory changes
  the slot's word to `w` and l4v stores `pte`, when `w` and `pte` are related at the table's depth (`PteRelA`) and
  the slot is no ASID-table word (gen 4: `hA`, `¬ AsW ksb slot`; `VsRelA.slot_offA` shows it is no pool or window
  word from the fields `pal` / `yal` / `ytb`, page alignment and the object kinds). Other tables' words differ from the slot by page alignment
  (`VsRelA.al`, `peAF_injA`); the pools, other tables and windows are other spec objects because their kinds differ
  (`ASIDPool` / `HighVSpace` vs `PageTable`) or by `specPtr`'s injectivity;
* **`write_storePteA`**: FL4's `Store::write` of the slot (A64 P1's `LawfulStore.mem_wr`) against l4v's `store_pte
  (level_type …)`, and **`write_clearPteA`**, the zero write of `unmap_page` / `unmap_page_table` against
  `store_pte … InvalidPTE`;
* **`lookupFrameA`**: from the slot `lookup_pt_slotA` returns, l4v's `lookup_frame` of the shifted root is `Some
  (vmsize_of_level l, page_base)` exactly when FL4's descriptor there is a page or block descriptor (valid, bit 1
  iff the last level, below the root), else `None`.

**Gen 4 (ruling 14:37Z)**: the gen 3 hypotheses `hD` (slot off the ASID-table / pool / window words) and `hal`
(footprint alignment) are narrowed to the ASID-table / kernel-state boundary: `hA : ¬ AsW ksb slot` and `hK :
Aligned ksb` (`VsRelA.foot_alignedA`: the footprint is aligned with no bound on the objects, `4096 ∣ 2^64`;
`waWin_valA`: a window's level-1 table `y + 4096` does not wrap).

Hypotheses (not premises): `hA` (A64 P1's `HeapOK`: tables are off the kernel-state block), `hK` (the kernel-state
base is aligned). No named premise. No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.VsWalkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-! ## Table updates -/

theorem ptUpd_typeA (t : Fl4SpecA64.PT) (x : Fl4SpecA64.Word) (pte : Fl4SpecA64.PTE) :
    Fl4SpecA64.ptType (Fl4SpecA64.ptUpd t x pte) = Fl4SpecA64.ptType t := by
  cases t <;> rfl

theorem setWidth_injA {n : Nat} (hn : 9 ≤ n) {i j : U64} (hi : i.val < 512) (hj : j.val < 512)
    (h : i.bv.setWidth n = j.bv.setWidth n) : i = j := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h2
  have hp : 512 ≤ 2 ^ n := le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) hn)
  have ei : i.bv.toNat = i.val := rfl
  have ej : j.bv.toNat = j.val := rfl
  rw [ei, ej, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact UScalar.eq_of_val_eq h2

theorem vsIndexLen_geA : 9 ≤ Fl4SpecA64.vsIndexLen := by
  show 9 ≤ Fl4SpecA64.vsIndexBits
  unfold Fl4SpecA64.vsIndexBits
  split <;> omega

/-- **`pt_apply` after `pt_upd`** (module docstring). -/
theorem ptApply_updA (t : Fl4SpecA64.PT) {i j : U64} (hi : i.val < 512) (hj : j.val < 512)
    (pte : Fl4SpecA64.PTE) :
    Fl4SpecA64.ptApply (Fl4SpecA64.ptUpd t i.bv pte) j.bv = if j = i then pte else Fl4SpecA64.ptApply t j.bv := by
  by_cases h : j = i
  · subst h
    rw [if_pos rfl]
    cases t <;> simp [Fl4SpecA64.ptUpd, Fl4SpecA64.ptApply]
  · rw [if_neg h]
    cases t with
    | vsRootPT vs => exact Function.update_of_ne (fun e => h (setWidth_injA vsIndexLen_geA hj hi e)) _ _
    | normalPT npt => exact Function.update_of_ne (fun e => h (setWidth_injA (n := 9) le_rfl hj hi e)) _ _

/-! ## l4v's `store_pte` -/

section nd
open Fl4Spec
variable {σ α β : Type}

theorem lfA_assert {P : Prop} (h : P) (s : σ) : NonDet.assert P s = ({((), s)}, False) := by
  show ({x | P ∧ x = ((), s)}, ¬P) = _
  refine Prod.ext ?_ (propext ⟨fun hn => absurd h hn, False.elim⟩)
  ext x
  simp [h]

theorem lfA_pure_bind (a : α) (f : α → NonDet σ β) (s : σ) : (pure a >>= f) s = f a s :=
  lfA_bind_one (m := pure a) (s := s) (s' := s) (a := a) rfl f

end nd

/-- **The spec state after `set_pt q t'`** (module docstring). -/
def ptSetA (σ : Fl4SpecA64.State Unit) (q : Fl4SpecA64.ObjRef) (t' : Fl4SpecA64.PT) : Fl4SpecA64.State Unit :=
  { σ with kheap := Function.update σ.kheap q (some (.archObj (.pageTable t'))) }

theorem ptSetA_kheap (σ : Fl4SpecA64.State Unit) (q : Fl4SpecA64.ObjRef) (t' : Fl4SpecA64.PT)
    (r : Fl4SpecA64.ObjRef) :
    (ptSetA σ q t').kheap r = if r = q then some (.archObj (.pageTable t')) else σ.kheap r := by
  unfold ptSetA
  simp only [Function.update_apply]

theorem getPt_runA {σ : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {t : Fl4SpecA64.PT}
    (hk : σ.kheap q = some (.archObj (.pageTable t))) : Fl4SpecA64.getPt (Z := Unit) q σ = ({(t, σ)}, False) := by
  show (Fl4Spec.NonDet.gets (Fl4SpecA64.ptsOf (Z := Unit)) >>= fun m => Fl4Spec.NonDet.assertOpt (m q)) σ = _
  rw [lfA_bind_one (s' := σ) (a := Fl4SpecA64.ptsOf σ) rfl]
  show Fl4Spec.NonDet.assertOpt (Fl4SpecA64.ptsOf σ q) σ = _
  rw [ptsOf_eqA hk]
  rfl

theorem getObject_runA {σ : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {o : Fl4SpecA64.KernelObject}
    (hk : σ.kheap q = some o) : Fl4SpecA64.getObject (Z := Unit) q σ = ({(o, σ)}, False) := by
  show Fl4Spec.NonDet.assertOpt (σ.kheap q) σ = _
  rw [hk]
  rfl

/-- **l4v's `store_pte` at a related slot** (module docstring). -/
theorem storePte_runA {σ : Fl4SpecA64.State Unit} {p i : U64} {t : Fl4SpecA64.PT} {ptT : Fl4SpecA64.PtType}
    (hk : σ.kheap (specPtr p) = some (.archObj (.pageTable t))) (ht : Fl4SpecA64.ptType t = ptT)
    (hp : p.val % 4096 = 0) (hi : i.val < 512) (pte : Fl4SpecA64.PTE) :
    Fl4SpecA64.storePte (Z := Unit) ptT (specPtr (peAF p i)) pte σ =
      ({((), ptSetA σ (specPtr p) (Fl4SpecA64.ptUpd t i.bv pte))}, False) := by
  obtain ⟨hal, hb, hx⟩ := slot_geomA ptT hp hi
  have hty : Fl4SpecA64.aType (.archObj (.pageTable t)) =
      Fl4SpecA64.aType (.archObj (.pageTable (Fl4SpecA64.ptUpd t i.bv pte))) := by
    show Fl4SpecA64.AType.aArch (.aPageTable (Fl4SpecA64.ptType t)) =
      .aArch (.aPageTable (Fl4SpecA64.ptType (Fl4SpecA64.ptUpd t i.bv pte)))
    rw [ptUpd_typeA]
  unfold Fl4SpecA64.storePte
  rw [lfA_bind_one (lfA_assert hal σ)]
  try beta_reduce
  rw [lfA_pure_bind]
  try beta_reduce
  rw [hb, hx, lfA_bind_one (getPt_runA hk)]
  try beta_reduce
  rw [lfA_bind_one (lfA_assert ht σ)]
  try beta_reduce
  unfold Fl4SpecA64.setPt
  rw [lfA_bind_one (getPt_runA hk)]
  try beta_reduce
  unfold Fl4SpecA64.setObject
  rw [lfA_bind_one (getObject_runA hk)]
  try beta_reduce
  rw [lfA_bind_one (lfA_assert hty σ)]
  try beta_reduce
  rw [lfA_bind_one (show (Fl4Spec.NonDet.get : Fl4Spec.NonDet (Fl4SpecA64.State Unit) _) σ = ({(σ, σ)}, False)
    from rfl)]
  rfl

/-! ## The store's frame -/

/-- Words of page-aligned tables are distinct unless table and index are. -/
theorem peAF_injA {p q i j : U64} (hp : p.val % 4096 = 0) (hq : q.val % 4096 = 0) (hi : i.val < 512)
    (hj : j.val < 512) (h : peAF p i = peAF q j) : p = q ∧ i = j := by
  have bp : p.val < 2 ^ 64 := p.bv.isLt
  have bq : q.val < 2 ^ 64 := q.bv.isLt
  have e := congrArg UScalar.val h
  rw [peAF_valA (by omega) hi, peAF_valA (by omega) hj] at e
  exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩

section frame
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {ksb : U64} {σ : Fl4SpecA64.State Unit}

/-- An ASID-table word is an `AsW` word of A64 P1's `VsR` vocabulary. -/
theorem atAF_asWA {kb hi : U64} (hh : hi.val < 128) : AsW kb (atAF kb hi) := by
  refine ⟨core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul hi 8#u64), ?_, ?_, ?_, rfl⟩ <;>
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits] <;>
    omega

/-- **A table's word is no other footprint word** (gen 4) unless it is an ASID-table word: a pool word would make
the pool and the table one object (page alignment, `peAF_injA`) of two kinds; a window word would put the window's
level-1 table in `Tb` (`VsRelA.ytb`). -/
theorem VsRelA.slot_offA {mem : U64 → U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {p i : U64} (hp : p ∈ Tb)
    (hi : i.val < 512) (hA : ¬ AsW ksb (peAF p i)) : ∀ b, VsFootA Pp ∅ Y ksb b → b ≠ peAF p i := by
  intro b h e
  cases h with
  | asid hi' hh => exact hA (e ▸ atAF_asWA hh)
  | pool q lo hq hl =>
    have hqp := (peAF_injA (Nat.mod_eq_zero_of_dvd (R.pal q hq)) (R.al_mod hp) hl hi e).1
    obtain ⟨f, hkq, -⟩ := R.pool q hq
    obtain ⟨t, hkp, -⟩ := R.pt p hp
    rw [hqp, hkp] at hkq
    cases hkq
  | pt q j hq hj => simp at hq
  | high y j hy hj =>
    have hyp := (peAF_injA (waWin_modA (R.yal y hy)) (R.al_mod hp) hj hi e).1
    exact R.ytb y hy (hyp ▸ hp)

/-- **`VsRelA` across a descriptor store** (module docstring). -/
theorem VsRelA.of_storePteA {mem mem' : U64 → U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {p i w : U64}
    {t : Fl4SpecA64.PT} {pte : Fl4SpecA64.PTE} (hp : p ∈ Tb) (hi : i.val < 512)
    (hk : σ.kheap (specPtr p) = some (.archObj (.pageTable t))) (hw : PteRelA Tb Lv (Lv p) w pte)
    (hA : ¬ AsW ksb (peAF p i))
    (hm : ∀ b, VsFootA Pp Tb Y ksb b → b ≠ peAF p i → mem' b = mem b) (hm' : mem' (peAF p i) = w)
    (hch : ∀ ppn, pte = .pageTablePTE ppn → dTabA w ≠ p ∧
      ∀ j : U64, j.val < 512 → dBitA (mem (peAF (dTabA w) j)) 0 = false ∧
        ∀ t0, σ.kheap (specPtr (dTabA w)) = some (.archObj (.pageTable t0)) →
          Fl4SpecA64.ptApply t0 j.bv = .invalidPTE) :
    VsRelA Pp Tb Lv X Y mem' ksb (ptSetA σ (specPtr p) (Fl4SpecA64.ptUpd t i.bv pte)) := by
  have hActP : ∀ {q}, ActivePoolA mem' ksb q → ActivePoolA mem ksb q := by
    rintro q ⟨hqne, hi', hh, htab⟩
    rw [hm _ (.asid hi' hh) (R.slot_offA hp hi hA _ (.asid hi' hh))] at htab
    exact ⟨hqne, hi', hh, htab⟩
  have hActR : ∀ {asid raw}, ActiveAsidRootA mem' ksb Pp asid raw → ActiveAsidRootA mem ksb Pp asid raw := by
    rintro asid raw ⟨hi', lo, hh, hl, ha', pool, hpool, hpne, htab, hword, hrne⟩
    rw [hm _ (.asid hi' hh) (R.slot_offA hp hi hA _ (.asid hi' hh))] at htab
    rw [hm _ (.pool pool lo hpool hl) (R.slot_offA hp hi hA _ (.pool pool lo hpool hl))] at hword
    exact ⟨hi', lo, hh, hl, ha', pool, hpool, hpne, htab, hword, hrne⟩
  have hActH : ∀ {y}, ActiveHighRootA mem' ksb Pp y → ActiveHighRootA mem ksb Pp y := by
    rintro y ⟨asid, raw, ha, htag, hy⟩
    exact ⟨asid, raw, hActR ha, htag, hy⟩
  have hPathBack : ∀ {tag sh q}, VsPathA Pp Tb Y mem' ksb tag sh q →
      VsPathA Pp Tb Y mem ksb tag sh q ∨ (∃ ppn, pte = .pageTablePTE ppn ∧ q = dTabA w) := by
    intro tag sh q hpth
    induction hpth with
    | native ha htag htb => exact Or.inl (.native (hActR ha) htag htb)
    | high ha htag hy => exact Or.inl (.high (hActR ha) htag hy)
    | @child tag tb j sh _ htY h12 hj h3' ih =>
      rcases ih with hpar | ⟨ppn, hpte, rfl⟩
      · by_cases heq : peAF tb j = peAF p i
        · rcases htY with htb | ⟨y, hy, rfl⟩
          · obtain ⟨rfl, rfl⟩ := peAF_injA (R.al_mod htb) (R.al_mod hp) hj hi heq
            rw [hm'] at h3' ⊢
            obtain ⟨hb0, hb1⟩ := (and3_bitsA w).1 h3'
            have hsh : sh = 39 - 9 * Lv tb := by
              rcases (R.path_props hpar).2 with ⟨-, -, hsh⟩ | ⟨-, -, y, hy, -, hq⟩
              · exact hsh
              · exact absurd (hq ▸ htb) (R.ytb y hy)
            cases pte with
            | invalidPTE => exact absurd (hw.symm.trans hb0) Bool.false_ne_true
            | pageTablePTE ppn => exact Or.inr ⟨ppn, rfl, rfl⟩
            | pagePTE _ _ _ _ =>
              obtain ⟨-, -, -, hiff, -⟩ := hw
              have := hiff.1 hb1; omega
          · exact absurd heq (R.slot_offA hp hi hA _ (.high y j hy hj))
        · have hmemEq : mem' (peAF tb j) = mem (peAF tb j) := by
            rcases htY with htb | ⟨y, hy, rfl⟩
            · exact hm _ (.pt tb j htb hj) heq
            · exact hm _ (.high y j hy hj) heq
          rw [hmemEq] at h3' ⊢
          exact Or.inl (.child hpar htY h12 hj h3')
      · subst hpte
        obtain ⟨hdne, hinv⟩ := hch ppn rfl
        have hdTb : dTabA w ∈ Tb := hw.2.2.2.2.2.1
        have heqN : peAF (dTabA w) j ≠ peAF p i :=
          fun e => hdne (peAF_injA (R.al_mod hdTb) (R.al_mod hp) hj hi e).1
        rw [hm _ (.pt (dTabA w) j hdTb hj) heqN] at h3'
        obtain ⟨hb0, -⟩ := (and3_bitsA _).1 h3'
        exact absurd ((hinv j hj).1.symm.trans hb0) Bool.false_ne_true
  refine
    { table := fun hi' hh => by rw [hm _ (.asid hi' hh) (R.slot_offA hp hi hA _ (.asid hi' hh))]; exact R.table hi' hh
      tmem := fun hi' hh h0 => by
        rw [hm _ (.asid hi' hh) (R.slot_offA hp hi hA _ (.asid hi' hh))] at h0 ⊢; exact R.tmem hi' hh h0
      pool := fun q hq => by
        obtain ⟨f, hkq, hf⟩ := R.pool q hq
        have hne : specPtr q ≠ specPtr p := fun e => by rw [e, hk] at hkq; cases hkq
        refine ⟨f, ?_, fun ha lo hl => ?_⟩
        · rw [ptSetA_kheap, if_neg hne]; exact hkq
        · rw [hm _ (.pool q lo hq hl) (R.slot_offA hp hi hA _ (.pool q lo hq hl))]; exact hf (hActP ha) lo hl
      kind := fun q hq ha lo hl => by
        rw [hm _ (.pool q lo hq hl) (R.slot_offA hp hi hA _ (.pool q lo hq hl))]
        exact R.kind q hq (hActP ha) lo hl
      asid0 := fun h0 => by
        rw [hm _ (.asid 0#u64 (by decide)) (R.slot_offA hp hi hA _ (.asid 0#u64 (by decide)))] at h0 ⊢
        have hq := R.tmem 0#u64 (by decide) h0
        rw [hm _ (.pool _ 0#u64 hq (by decide)) (R.slot_offA hp hi hA _ (.pool _ 0#u64 hq (by decide)))]
        exact R.asid0 h0
      pt := fun q hq => by
        obtain ⟨t0, hk0, ht0, he0⟩ := R.pt q hq
        by_cases hqp : q = p
        · subst hqp
          rw [hk] at hk0
          cases hk0
          refine ⟨Fl4SpecA64.ptUpd t i.bv pte, ?_, ?_, fun hr' j hj => ?_⟩
          · rw [ptSetA_kheap, if_pos rfl]
          · rw [ptUpd_typeA]; exact ht0
          · rw [ptApply_updA t hi hj]
            by_cases hji : j = i
            · subst hji; rw [if_pos rfl, hm']; exact hw
            · rw [if_neg hji, hm _ (.pt q j hq hj) (fun e => hji (peAF_injA (R.al_mod hq) (R.al_mod hq) hj hi e).2)]
              obtain ⟨tag, sh, htag, hpth⟩ := hr'
              rcases hPathBack hpth with hpar | ⟨ppn, hpte, hdw⟩
              · exact he0 ⟨tag, sh, htag, hpar⟩ j hj
              · exact absurd hdw.symm (hch ppn hpte).1
        · refine ⟨t0, ?_, ht0, fun hr' j hj => ?_⟩
          · rw [ptSetA_kheap, if_neg (fun e => hqp (specPtr_inj e))]; exact hk0
          · rw [hm _ (.pt q j hq hj) (fun e => hqp (peAF_injA (R.al_mod hq) (R.al_mod hp) hj hi e).1)]
            obtain ⟨tag, sh, htag, hpth⟩ := hr'
            rcases hPathBack hpth with hpar | ⟨ppn, hpte, rfl⟩
            · exact he0 ⟨tag, sh, htag, hpar⟩ j hj
            · obtain ⟨-, hinv⟩ := hch ppn hpte
              rw [(hinv j hj).2 t0 hk0]
              exact (hinv j hj).1
      high := fun y hy => by
        obtain ⟨l1, hky, he⟩ := R.high y hy
        have hne : specPtr y ≠ specPtr p := fun e => by rw [e, hk] at hky; cases hky
        refine ⟨l1, ?_, fun ha j hj => ?_⟩
        · rw [ptSetA_kheap, if_neg hne]; exact hky
        · rw [hm _ (.high y j hy hj) (R.slot_offA hp hi hA _ (.high y j hy hj))]; exact he (hActH ha) j hj
      lv := R.lv
      al := R.al
      pal := R.pal
      yal := R.yal
      ytb := R.ytb }

end frame

/-! ## FL4's write against `store_pte` -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

/-- **A descriptor write against `store_pte`** (module docstring). -/
theorem write_storePteA {s : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {p i w : U64}
    {pte : Fl4SpecA64.PTE} (hp : p ∈ Tb) (hi : i.val < 512) (hw : PteRelA Tb Lv (Lv p) w pte)
    (hA : ¬ AsW (L.ksb s) (peAF p i)) (hK : Aligned (L.ksb s))
    (hch : ∀ ppn, pte = .pageTablePTE ppn → dTabA w ≠ p ∧
      ∀ j : U64, j.val < 512 → dBitA (L.mem s (peAF (dTabA w) j)) 0 = false ∧
        ∀ t0, σ.kheap (specPtr (dTabA w)) = some (.archObj (.pageTable t0)) →
          Fl4SpecA64.ptApply t0 j.bv = .invalidPTE) :
    st.write s (peAF p i) w = ok (L.wr s (peAF p i) w) ∧ ∃ σ',
      Fl4SpecA64.storePte (Z := Unit) (ptTyA (Lv p)) (specPtr (peAF p i)) pte σ = ({((), σ')}, False) ∧
      VsRelA Pp Tb Lv X Y (L.mem (L.wr s (peAF p i) w)) (L.ksb (L.wr s (peAF p i) w)) σ' ∧
      ∀ q, q ≠ specPtr p → σ'.kheap q = σ.kheap q := by
  obtain ⟨t, hk, ht, -⟩ := R.pt p hp
  have hsa := peAF_alignedA (R.al_mod hp) hi
  refine ⟨L.write_eq _ _ _, _, storePte_runA hk ht (R.al_mod hp) hi pte, ?_,
    fun q hq => by rw [ptSetA_kheap, if_neg hq]⟩
  rw [L.ksb_wr]
  exact R.of_storePteA hp hi hk hw hA
    (fun b hb hne => by rw [L.mem_wr _ _ _ _ hsa (R.foot_alignedA hK b hb), if_neg (Ne.symm hne)])
    (by rw [L.mem_wr _ _ _ _ hsa hsa, if_pos rfl]) hch

/-- **The zero write of `unmap_page` / `unmap_page_table`** against `store_pte … InvalidPTE` (module docstring). -/
theorem write_clearPteA {s : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {p i : U64} (hp : p ∈ Tb)
    (hi : i.val < 512) (hA : ¬ AsW (L.ksb s) (peAF p i)) (hK : Aligned (L.ksb s)) :
    st.write s (peAF p i) 0#u64 = ok (L.wr s (peAF p i) 0#u64) ∧ ∃ σ',
      Fl4SpecA64.storePte (Z := Unit) (ptTyA (Lv p)) (specPtr (peAF p i)) .invalidPTE σ = ({((), σ')}, False) ∧
      VsRelA Pp Tb Lv X Y (L.mem (L.wr s (peAF p i) 0#u64)) (L.ksb (L.wr s (peAF p i) 0#u64)) σ' ∧
      ∀ q, q ≠ specPtr p → σ'.kheap q = σ.kheap q :=
  write_storePteA R hp hi (pteRelA_zero_inv Tb Lv (Lv p)) hA hK (fun _ h => by cases h)

end

/-! ## l4v's `lookup_frame` -/

theorem pteBaseAddr_pageA (a : Fl4SpecA64.Paddr) (sm : Bool) (at' : Fl4SpecA64.VMAttributes)
    (r : Fl4SpecA64.VMRights) : Fl4SpecA64.pteBaseAddr (.pagePTE a sm at' r) = a := rfl

theorem lvA_le2 {l : Nat} (hl : l ≤ 3) : lvA l ≤ 2 ↔ l ≤ 2 := by
  rw [Fin.le_def, lvA_val hl]
  exact Iff.rfl

/-- **`lookup_frame` from FL4's slot** (module docstring): the hypotheses are `lookup_pt_slotA`'s post. -/
theorem lookupFrameA {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64}
    {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {root v slot p sh : U64} {l : Nat}
    (hp : p ∈ Tb) (hreach : VsReachA Pp Tb Y mem ksb p) (hl : l ≤ 3) (hsh : sh.val = 12 + 9 * l)
    (hlv : Lv p + l = 3) (hs : slot = peAF p (idxA v sh))
    (hL : Fl4SpecA64.ptLookupSlot (specPtr root) v.bv (Fl4SpecA64.ptesOf σ) = some (lvA l, specPtr slot)) :
    Fl4SpecA64.lookupFrame (specPtr root) v.bv (Fl4SpecA64.ptesOf σ) =
      if dBitA (mem slot) 0 = true ∧ (dBitA (mem slot) 1 = true ↔ Lv p = 3) ∧ 0 < Lv p then
        some (Fl4SpecA64.vmsizeOfLevel (lvA l), pageBaseA (mem slot) (Lv p))
      else none := by
  obtain ⟨t, hk, hty, hrel⟩ := R.pt p hp
  have hidx := idxA_lt v sh
  have hread := ptesOf_atA hk (ptT := Fl4SpecA64.levelType (lvA l))
    (by rw [hty, levelType_lvA hl]; congr 1; omega) (R.al_mod hp) hidx
  have hpre := hrel hreach _ hidx
  rw [← hs] at hread hpre
  generalize Fl4SpecA64.ptApply t (idxA v sh).bv = pte at hpre hread
  have key : Fl4SpecA64.lookupFrame (specPtr root) v.bv (Fl4SpecA64.ptesOf σ) =
      if pte.isPagePTE = true then
        (if lvA l ≤ 2 then some (Fl4SpecA64.vmsizeOfLevel (lvA l), Fl4SpecA64.pteBaseAddr pte) else none)
      else none := by
    unfold Fl4SpecA64.lookupFrame
    simp only [rbindA, hL, Option.bind, Fl4SpecA64.oapply2, hread]
    by_cases h1 : pte.isPagePTE = true <;> by_cases h2 : lvA l ≤ 2 <;>
      simp [h1, h2, rbindA, Fl4Spec.Lookup.oassert, Fl4Spec.Lookup.oreturn, Fl4Spec.Lookup.ofail]
  rw [key]
  generalize mem slot = w at hpre ⊢
  cases pte with
  | invalidPTE =>
    have h0 : dBitA w 0 = false := hpre
    simp [Fl4SpecA64.PTE.isPagePTE, h0]
  | pageTablePTE ppn =>
    obtain ⟨hk3, -, hb1, -⟩ := hpre
    rw [if_neg (show ¬ (Fl4SpecA64.PTE.pageTablePTE ppn).isPagePTE = true from Bool.false_ne_true),
      if_neg (fun h => by have := h.2.1.1 hb1; omega)]
  | pagePTE a sm at' rt =>
    obtain ⟨hk0, hk3, hb0, hb1, -, ha, -⟩ := hpre
    rw [if_pos (show (Fl4SpecA64.PTE.pagePTE a sm at' rt).isPagePTE = true from rfl),
      if_pos ((lvA_le2 hl).2 (by omega)), if_pos ⟨hb0, hb1, hk0⟩, pteBaseAddr_pageA, ha]

end

end Fl4ProofsA64.P3

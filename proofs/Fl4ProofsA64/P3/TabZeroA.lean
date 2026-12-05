/-
P3 (aarch64, A64-P3 S3 gen 25, ruling 22:14Z item 2): **the table zeroing of `ARMPageTableUnmap`** — FL4's
`zero(ptr, 4096)` after `unmap_page_table` (`vspace.rs` `decode_page_table`) against the spec's
`mapMx (storePte t · InvalidPTE)` over the table's slots in `performExtVSpace (.tableUnmap …)` (`Ext/Stage2`), which
pins gen 24's existential slot list `zs`. The x86 counterpart is `P3/VsPtUnmap`'s `clearPt_eq` / `slots_eq`.

* **`slotsA`**: the spec's slot list `uptoEnumStep p (p + 2^pteBits) (p + mask (ptBits normalPtT))` of the table at
  `specPtr p` is the 512 words `specPtr (peAF p j)`, `j < 512`, in order.
* (`P3/ExtVsPerfA`'s `perform_tabUnmapZA` / `perform_tabUnmapXA` state the spec run over that list.)
* **`wrsA`**: FL4's 512 zero writes, one per word; `mem_wrsA`, and **`zr_wrsA`**: on aligned words FL4's `zero(p,
  4096)` is those writes.
* **`zeroStepsA`**: the zeroing one word at a time, the spec's `storePte` and FL4's write together, each step by the
  Ext unmaps' slot writes (`writeS2E` for a Stage-2 table, `writeHiE` for a Stage-1 table below a window, both
  `P3/ExtVsUnmapA`): the spec run has the single outcome `ptSetA σ (specPtr p) (ptClrA t js)` (never fails), and
  `VsRelA` / `ExtVsRelA` hold after.
* **`zero_relA`**: for a table `p` of `Z.T2`, or of the Stage-1 tables below the root (depth ≥ 1): the spec's
  zeroing over `slotsA`'s list is the single outcome `ptSetA σ (specPtr p) t'` with every entry of `t'` invalid (a
  normal table), FL4's `zero(p, 4096)` leaves every word of `p` zero, and both VSpace relations hold after.
* **`JAtZAX.of_zeroA`**: `JAtZAX` across the zeroing, through `P3/FinVsXA`'s `JAtZAX.of_extPageA` (`TabOffA` /
  `ExtTabOffA` keep the page off the rest of the relation).

No named premise. Decode-site hypotheses: `TabOffA`, `ExtTabOffA` (read by `JAtZAX.of_zeroA`). Lemma hypotheses as
the Ext unmaps (`hK`, `hT : OffAsE`) and the table's membership `hp`. No existing statement changed.
-/
import Fl4ProofsA64.P3.FinVsXA
import Fl4ProofsA64.P3.ExtVsPerfA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec

noncomputable section

/-! ## The slot list -/

/-- The index `j` as an FL4 word. -/
def ujA (j : Nat) : U64 := ⟨BitVec.ofNat 64 j⟩

theorem ujA_val {j : Nat} (hj : j < 512) : (ujA j).val = j := by
  show (BitVec.ofNat 64 j).toNat = j
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem ujA_eq {i : U64} (hi : i.val < 512) : ujA i.val = i := UScalar.eq_of_val_eq (ujA_val hi)

theorem slotBvA {x : BitVec 64} (hq : x.toNat % 4096 = 0) :
    ¬ (x + 4095#64 < x) ∧ x + 4095#64 - x = 4095#64 ∧ x + 8#64 - x = 8#64 := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

theorem uptoEnum511A : Fl4SpecA64.uptoEnum (0 : BitVec 64) 511#64 = (List.range 512).map (BitVec.ofNat 64) := by
  unfold Fl4SpecA64.uptoEnum
  rw [show (0 : BitVec 64).toNat = 0 from rfl, show (511#64 : BitVec 64).toNat = 511 from rfl, List.range_eq_range']

theorem slotEltA {p : U64} (hp : p.val % 4096 = 0) {j : Nat} (hj : j < 512) :
    specPtr p + BitVec.ofNat 64 j * 8#64 = specPtr (peAF p (ujA j)) := by
  obtain ⟨e, hq⟩ := slot_toNatA hp (i := ujA j) (by rw [ujA_val hj]; exact hj)
  have hlt := (specPtr p).isLt
  apply BitVec.eq_of_toNat_eq
  rw [e, ujA_val hj, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod] at hlt ⊢
  omega

theorem slotConstA : ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits) = 8#64 ∧
    (Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT) : Fl4SpecA64.Word) = 4095#64 ∧
    (4095#64 : BitVec 64) / 8#64 = 511#64 := ⟨by decide, by decide, by decide⟩

/-- **The spec's slot list of a table** (module docstring; x86 `slots_eq`). -/
theorem slotsA {p : U64} (hp : p.val % 4096 = 0) :
    Fl4SpecA64.uptoEnumStep (specPtr p) (specPtr p + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
        (specPtr p + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT)) =
      (List.range 512).map fun j => specPtr (peAF p (ujA j)) := by
  obtain ⟨h1, h2, h3⟩ := slotBvA (slot_toNatA hp (i := 0#u64) (by decide)).2
  obtain ⟨e1, e2, e3⟩ := slotConstA
  unfold Fl4SpecA64.uptoEnumStep
  rw [e1, e2, if_neg h1, h2, h3, e3, uptoEnum511A, List.map_map]
  exact List.map_congr_left fun j hj => slotEltA hp (List.mem_range.1 hj)


/-! ## The cleared table -/

/-- The table `t` with the entries `js` cleared, in order. -/
def ptClrA (t : Fl4SpecA64.PT) : List Nat → Fl4SpecA64.PT
  | [] => t
  | j :: js => ptClrA (Fl4SpecA64.ptUpd t (ujA j).bv .invalidPTE) js

theorem ptClr_typeA : ∀ (js : List Nat) (t : Fl4SpecA64.PT), Fl4SpecA64.ptType (ptClrA t js) = Fl4SpecA64.ptType t
  | [], _ => rfl
  | j :: js, t => by rw [ptClrA, ptClr_typeA js, ptUpd_typeA]

theorem ptClr_applyA {i : U64} (hi : i.val < 512) : ∀ (js : List Nat), (∀ j ∈ js, j < 512) →
    ∀ t : Fl4SpecA64.PT, Fl4SpecA64.ptApply (ptClrA t js) i.bv =
      if i.val ∈ js then .invalidPTE else Fl4SpecA64.ptApply t i.bv
  | [], _, t => by simp only [ptClrA, List.not_mem_nil, if_false]
  | j :: js, hjs, t => by
    have hj : j < 512 := hjs j (List.mem_cons.2 (Or.inl rfl))
    rw [ptClrA, ptClr_applyA hi js (fun j' h => hjs j' (List.mem_cons.2 (Or.inr h))),
      ptApply_updA t (by rw [ujA_val hj]; exact hj) hi]
    by_cases h1 : i.val ∈ js
    · rw [if_pos h1, if_pos (List.mem_cons.2 (Or.inr h1))]
    · rw [if_neg h1]
      by_cases h2 : i = ujA j
      · rw [if_pos h2, if_pos (List.mem_cons.2 (Or.inl (by rw [h2, ujA_val hj])))]
      · rw [if_neg h2, if_neg]
        intro h
        rcases List.mem_cons.1 h with e | e
        · exact h2 (UScalar.eq_of_val_eq (by rw [ujA_val hj]; exact e))
        · exact h1 e

theorem ptSetA_selfA {σ : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {t : Fl4SpecA64.PT}
    (hk : σ.kheap q = some (.archObj (.pageTable t))) : ptSetA σ q t = σ := by
  have : Function.update σ.kheap q (some (.archObj (.pageTable t))) = σ.kheap := by
    rw [Function.update_eq_self_iff]; exact hk.symm
  unfold ptSetA; rw [this]

theorem ptSetA_twiceA (σ : Fl4SpecA64.State Unit) (q : Fl4SpecA64.ObjRef) (t1 t2 : Fl4SpecA64.PT) :
    ptSetA (ptSetA σ q t1) q t2 = ptSetA σ q t2 := by
  unfold ptSetA; simp only [Function.update_idem]

/-! ## FL4's zeroing as 512 writes -/

/-- The zero writes at the words `js` of the page `p`, in order. -/
def wrsA {S : Type} (wr : S → U64 → U64 → S) (s : S) (p : U64) : List Nat → S
  | [] => s
  | j :: js => wrsA wr (wr s (peAF p (ujA j)) 0#u64) p js

section store
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem ksb_wrsA (p : U64) : ∀ (js : List Nat) (s : S), L.ksb (wrsA L.wr s p js) = L.ksb s
  | [], _ => rfl
  | _ :: js, s => by rw [wrsA, ksb_wrsA p js, L.ksb_wr]

theorem cpu_wrsA (p : U64) : ∀ (js : List Nat) (s : S), L.cpu (wrsA L.wr s p js) = L.cpu s
  | [], _ => rfl
  | _ :: js, s => by rw [wrsA, cpu_wrsA p js, L.cpu_wr]

theorem mem_wrsA {p : U64} (hp : p.val % 4096 = 0) {b : U64} (hb : Aligned b) :
    ∀ (js : List Nat), (∀ j ∈ js, j < 512) → ∀ s : S,
      L.mem (wrsA L.wr s p js) b = if ∃ j ∈ js, peAF p (ujA j) = b then 0#u64 else L.mem s b
  | [], _, s => by simp only [wrsA, List.not_mem_nil, false_and, exists_false, if_false]
  | j :: js, hjs, s => by
    have hj : j < 512 := hjs j (List.mem_cons.2 (Or.inl rfl))
    rw [wrsA, mem_wrsA hp hb js (fun j' h => hjs j' (List.mem_cons.2 (Or.inr h))),
      L.mem_wr _ _ _ _ (peAF_alignedA hp (by rw [ujA_val hj]; exact hj)) hb]
    by_cases h1 : ∃ j' ∈ js, peAF p (ujA j') = b
    · obtain ⟨j', hj', e⟩ := h1
      rw [if_pos ⟨j', hj', e⟩, if_pos ⟨j', List.mem_cons.2 (Or.inr hj'), e⟩]
    · rw [if_neg h1]
      by_cases h2 : peAF p (ujA j) = b
      · rw [if_pos h2, if_pos ⟨j, List.mem_cons.2 (Or.inl rfl), h2⟩]
      · rw [if_neg h2, if_neg]
        rintro ⟨j', hj', e⟩
        rcases List.mem_cons.1 hj' with rfl | h
        · exact h2 e
        · exact h1 ⟨j', h, e⟩

/-- **On aligned words, FL4's `zero(p, 4096)` is the 512 zero writes** (module docstring). -/
theorem zr_wrsA {p : U64} (hp : p.val % 4096 = 0) (s : S) {b : U64} (hb : Aligned b) :
    L.mem (L.zr s p 4096#u64) b = L.mem (wrsA L.wr s p (List.range 512)) b := by
  have hpl : p.val < 2 ^ 64 := p.bv.isLt
  have hb8 : b.val % 8 = 0 := hb
  have h4 : (4096#u64 : U64).val = 4096 := rfl
  have hfit : p.val + 4096 ≤ 2 ^ 64 := by simp only [Nat.reducePow] at hpl ⊢; omega
  rw [L.mem_zr s p 4096#u64 b (show p.val % 8 = 0 by omega) (by simp) (by rw [h4]; exact hfit) hb,
    mem_wrsA hp hb _ (fun j h => List.mem_range.1 h), h4]
  by_cases hc : p.val ≤ b.val ∧ b.val < p.val + 4096
  · rw [if_pos hc, if_pos]
    refine ⟨(b.val - p.val) / 8, List.mem_range.2 (by omega), UScalar.eq_of_val_eq ?_⟩
    rw [peAF_valA hfit (by rw [ujA_val (by omega)]; omega), ujA_val (by omega)]
    omega
  · rw [if_neg hc, if_neg]
    rintro ⟨j, hj, rfl⟩
    have hj' := List.mem_range.1 hj
    rw [peAF_valA hfit (by rw [ujA_val hj']; exact hj'), ujA_val hj'] at hc
    omega

/-! ## The zeroing, step by step -/

variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat}

/-- **The zeroing one word at a time** (module docstring), given the single slot write `hwr`. -/
theorem zeroStepsA {p : U64} (hp : p.val % 4096 = 0) (kb : U64)
    (hwr : ∀ (s : S) (σ : Fl4SpecA64.State Unit) (i : U64), i.val < 512 → L.ksb s = kb →
      VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ → ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ →
      VsRelA Pp Tb Lv X Y (L.mem (L.wr s (peAF p i) 0#u64)) (L.ksb (L.wr s (peAF p i) 0#u64))
          (extSlotWriteX σ (.pt (specPtr (peAF p i))) .invalidPTE) ∧
        ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s (peAF p i) 0#u64))
          (extSlotWriteX σ (.pt (specPtr (peAF p i))) .invalidPTE)) :
    ∀ js : List Nat, (∀ j ∈ js, j < 512) → ∀ (s : S) (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.PT),
      L.ksb s = kb → σ.kheap (specPtr p) = some (.archObj (.pageTable t)) → Fl4SpecA64.ptType t = .normalPtT →
      VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ → ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ →
      NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) .normalPtT sl .invalidPTE)
          (js.map fun j => specPtr (peAF p (ujA j))) σ = ({((), ptSetA σ (specPtr p) (ptClrA t js))}, False) ∧
        VsRelA Pp Tb Lv X Y (L.mem (wrsA L.wr s p js)) (L.ksb (wrsA L.wr s p js)) (ptSetA σ (specPtr p) (ptClrA t js)) ∧
        ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (wrsA L.wr s p js)) (ptSetA σ (specPtr p) (ptClrA t js))
  | [], _, s, σ, t, _, hk, _, R, E => by
    simp only [ptClrA, wrsA, List.map_nil, ptSetA_selfA hk]
    exact ⟨rfl, R, E⟩
  | j :: js, hjs, s, σ, t, hks, hk, ht, R, E => by
    have hj : j < 512 := hjs j (List.mem_cons.2 (Or.inl rfl))
    have hi : (ujA j).val < 512 := by rw [ujA_val hj]; exact hj
    have hst := storePte_runA hk ht hp hi .invalidPTE
    obtain ⟨R1, E1⟩ := hwr s σ (ujA j) hi hks R E
    rw [extPtSetE hk hp hi] at R1 E1
    obtain ⟨hrun, R2, E2⟩ := zeroStepsA hp kb hwr js (fun j' h => hjs j' (List.mem_cons.2 (Or.inr h)))
      (L.wr s (peAF p (ujA j)) 0#u64) _ (Fl4SpecA64.ptUpd t (ujA j).bv .invalidPTE)
      (by rw [L.ksb_wr]; exact hks) (by rw [ptSetA_kheap, if_pos rfl]) (by rw [ptUpd_typeA]; exact ht) R1 E1
    rw [ptSetA_twiceA] at hrun R2 E2
    refine ⟨?_, R2, E2⟩
    rw [List.map_cons, mapMx_cons_oneA (g := fun sl => Fl4SpecA64.storePte (Z := Unit) .normalPtT sl .invalidPTE) hst]
    exact hrun

/-- **The table zeroing** (module docstring): the spec's run over `slotsA`'s list, FL4's `zero(p, 4096)`, both
VSpace relations after. -/
theorem zero_relA {s : S} {σ : Fl4SpecA64.State Unit} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) (hK : Aligned (L.ksb s)) (hT : OffAsE Pp Tb X Y T2 (L.ksb s))
    {p : U64} (hp : (p ∈ Tb ∧ 1 ≤ Lv p) ∨ p ∈ T2) :
    ∃ t', Fl4SpecA64.ptType t' = .normalPtT ∧ (∀ i : U64, i.val < 512 → Fl4SpecA64.ptApply t' i.bv = .invalidPTE) ∧
      NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) .normalPtT sl .invalidPTE)
          (Fl4SpecA64.uptoEnumStep (specPtr p) (specPtr p + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
            (specPtr p + Fl4SpecA64.mask (Fl4SpecA64.ptBits .normalPtT))) σ =
        ({((), ptSetA σ (specPtr p) t')}, False) ∧
      (∀ i : U64, i.val < 512 → L.mem (L.zr s p 4096#u64) (peAF p i) = 0#u64) ∧
      VsRelA Pp Tb Lv X Y (L.mem (L.zr s p 4096#u64)) (L.ksb (L.zr s p 4096#u64)) (ptSetA σ (specPtr p) t') ∧
      ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.zr s p 4096#u64)) (ptSetA σ (specPtr p) t') := by
  have hp4 : p.val % 4096 = 0 := by
    rcases hp with ⟨h, -⟩ | h
    · exact R.al_mod h
    · exact Nat.mod_eq_zero_of_dvd (E.tal p h)
  obtain ⟨t, hk, ht⟩ : ∃ t, σ.kheap (specPtr p) = some (.archObj (.pageTable t)) ∧
      Fl4SpecA64.ptType t = .normalPtT := by
    rcases hp with ⟨h, h1⟩ | h
    · obtain ⟨t, hk, ht, -⟩ := R.pt p h
      refine ⟨t, hk, ?_⟩
      rw [ht]; unfold ptTyA; rw [if_neg (by omega)]
    · obtain ⟨t, hk, ht, -⟩ := E.s2pt p h
      exact ⟨t, hk, ht⟩
  have hwr : ∀ (s' : S) (σ' : Fl4SpecA64.State Unit) (i : U64), i.val < 512 → L.ksb s' = L.ksb s →
      VsRelA Pp Tb Lv X Y (L.mem s') (L.ksb s') σ' → ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s') σ' →
      VsRelA Pp Tb Lv X Y (L.mem (L.wr s' (peAF p i) 0#u64)) (L.ksb (L.wr s' (peAF p i) 0#u64))
          (extSlotWriteX σ' (.pt (specPtr (peAF p i))) .invalidPTE) ∧
        ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem (L.wr s' (peAF p i) 0#u64))
          (extSlotWriteX σ' (.pt (specPtr (peAF p i))) .invalidPTE) := by
    intro s' σ' i hi hks R' E'
    have hK' : Aligned (L.ksb s') := by rw [hks]; exact hK
    have hT' : OffAsE Pp Tb X Y T2 (L.ksb s') := by rw [hks]; exact hT
    rcases hp with ⟨h, h1⟩ | h
    · exact writeHiE R' E' hK' hT' (sh := 39 - 9 * Lv p) (Or.inl ⟨p, i, ⟨h, h1, rfl⟩, hi, rfl, rfl⟩)
    · exact writeS2E R' E' hK' hT' (sh := Sh2 p) (Or.inl ⟨p, i, ⟨h, rfl⟩, hi, rfl, rfl⟩)
  obtain ⟨hrun, R2, E2⟩ := zeroStepsA hp4 (L.ksb s) hwr (List.range 512) (fun j h => List.mem_range.1 h) s σ t rfl
    hk ht R E
  have hks : L.ksb (L.zr s p 4096#u64) = L.ksb (wrsA L.wr s p (List.range 512)) := by
    rw [L.ksb_zr, ksb_wrsA]
  have hK2 : Aligned (L.ksb (wrsA L.wr s p (List.range 512))) := by rw [ksb_wrsA]; exact hK
  refine ⟨ptClrA t (List.range 512), by rw [ptClr_typeA]; exact ht, fun i hi => ?_, by rw [slotsA hp4]; exact hrun,
    fun i hi => ?_, ?_, ?_⟩
  · rw [ptClr_applyA hi _ (fun j h => List.mem_range.1 h), if_pos (List.mem_range.2 hi)]
  · rw [zr_wrsA hp4 s (peAF_alignedA hp4 hi), mem_wrsA hp4 (peAF_alignedA hp4 hi) _ (fun j h => List.mem_range.1 h),
      if_pos ⟨i.val, List.mem_range.2 hi, by rw [ujA_eq hi]⟩]
  · rw [hks]
    exact R2.of_mem fun b hb => zr_wrsA hp4 s (R2.foot_alignedA hK2 b hb)
  · exact E2.of_mem fun b hb => zr_wrsA hp4 s (E2.foot_alignedE R2.yal b hb)

end store

/-! ## `JAtZAX` across the zeroing -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

theorem ExtTabOffA.of_ksA {s' : S} (T : ExtTabOffA (L := L) Z m s) (hks : L.ksb s' = L.ksb s)
    (hcpu : L.cpu s' = L.cpu s) : ExtTabOffA (L := L) Z m s' :=
  ⟨fun q hq i hi h => T.mem q hq i hi (FootA.of_ksA hks.symm hcpu.symm h), T.obj⟩

/-- **`JAtZAX` across the table zeroing** (module docstring). -/
theorem JAtZAX.of_zeroA (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s) {p : U64}
    (hp : p ∈ Z.S1 ∨ p ∈ Z.T2) (hp4 : p.val % 4096 = 0) {t' : Fl4SpecA64.PT}
    (VR : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem (L.zr s p 4096#u64)) (L.ksb (L.zr s p 4096#u64))
      (ptSetA σ (specPtr p) t'))
    (ER : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem (L.zr s p 4096#u64)) (ptSetA σ (specPtr p) t')) :
    JAtZAX (L := L) AR Z (L.zr s p 4096#u64) a (ptSetA σ (specPtr p) t') m := by
  refine J.of_extPageA (q := p) (p0 := p) (kh := Function.update σ.kheap (specPtr p) (some (.archObj (.pageTable t'))))
    hfa hTO hEO ?_ (L.ksb_zr _ _ _) (L.cpu_zr _ _ _) (fun w hw hn => ?_) ?_
    (fun q hq => Function.update_of_ne hq _ _) (fun j hj _ => Or.inr ?_) VR ER
  · rcases hp with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl h)
  · rw [zr_wrsA hp4 s hw, mem_wrsA hp4 hw _ (fun j h => List.mem_range.1 h), if_neg]
    rintro ⟨j, hj, e⟩
    exact hn (ujA j) (by rw [ujA_val (List.mem_range.1 hj)]; exact List.mem_range.1 hj) e.symm
  · rcases hp with h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · have e : L.mem (L.zr s p 4096#u64) (peAF p j) = 0#u64 := by
      rw [zr_wrsA hp4 s (peAF_alignedA hp4 hj), mem_wrsA hp4 (peAF_alignedA hp4 hj) _ (fun j h => List.mem_range.1 h),
        if_pos ⟨j.val, List.mem_range.2 hj, by rw [ujA_eq hj]⟩]
    rw [e]; decide

end

end

end Fl4ProofsA64.P3

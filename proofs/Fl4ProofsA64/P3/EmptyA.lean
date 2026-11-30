/-
P3 (aarch64, A64-P3 S3 gen 4, step 2): **the first joint CSpace leaf: FL4's `cdt::empty_slot` refines l4v
`empty_slot`** (IpcCancel_A, nondeterministic spec, `Z = Unit`) at a CNode slot of the typed heap with no cleanup
cap — the twin of x86's `P3/EmptyRefine` (`empty_slot_refines`), with the pieces it rests on.

* **Slot indices** (x86 `SetCap`'s `blVal` / `blVal_lt` / `ofBl_eq` / `idx_inj`, `CapRel`'s `ofBl_step` /
  `ofBl_foldl_toNat`): `blvA` (a bit list's value), `ofBlA_eq` (`ofBl idx = ofNat (blvA idx)` below 64 bits),
  `blvA_inj`.
* **Slots by value** (x86 `IsSlotAt` / `slotOf_inj`, `MdbInsert.cslotAddr_inj`): `SlotVA th y q j` (slot `j` of the
  object at `q`), `SlotVA.inj` (from `PlaceA`), `cn_slotV` / `tcb_slotV` / `IsSlotA.v`, **`cslotAddrA_inj`**,
  `AbsSlotA.isSlot`, `slotW_isSlot`.
* **The spec's outcomes** (x86 `Lookup.getCap_cnode`, `SetCap.setCap_cnode`, `InsertSpec.doExtendedOp_unit` /
  `emptySlot_eq`, as memberships): `getCap_cnode_memA`, `setCap_cnode_memA`, `doExtendedOp_memA`, `emptySlotCdtStateA`,
  `emptySlot_memA`.
* **`StateRelA.setCn`** (x86 `StateRel.update_cnode_slot`): `StateRelA` after a CNode slot gets a related cap and
  every other slot of `th` keeps its cap. **`CdtRelA.removeA`** (x86 `MdbRemove.CdtRel.remove`): the spec's CDT
  after `empty_slot` (the slot's children get its parent, `Mdb.removePar`) against A64 P1's tree after it.
* FL4 side (A64 P1's `cdt.empty_slot.mdbFLG`, `.rvb`, `.tree`, with the ghosts named): `emptySlot_arNullA`
  (a null cleanup keeps the arch state), **`emptySlot_treeGA`** (`TreeA` at `remG x G` / `Mdb.removePar x par`,
  the other slots' caps and bit 48 kept, the slot's `NEXT` word zero).
* **`empty_slot_refinesA`** (x86 `empty_slot_refines`): from `StateRelA`, `CdtRelA`, `PlaceA` and A64 P1's MDB facts
  at a slot set `OS` covering `th`'s slots (null outside them), FL4's `empty_slot` of a non-null CNode slot with a
  `Null` cleanup keeps the arch state and ends in a state related (`StateRelA`, `CdtRelA` at the ghost
  `remGA G x`) to an outcome of the spec's `empty_slot slot NullCap`, with A64 P1's `TreeA` / `RngOneA64` / `KindA`
  at the new ghost. The spec side keeps `SInvXA` (`SInvXA.emptySlot`, `P3/SpecFrA`). Gen 5 (in place, ruling 11:09Z
  item 3): its post also states that the spec step is slot-only (`SpecSlotA`, from `SpecSlotA.setCn`) and that every
  slot ends null or with its old cap — what `JAtZAX.of_slotWrites` needs (`P3/SlotJA`'s `empty_slot_jA`).

Not here (sized in the handoff): TCB slots and a non-null cleanup (`post_cap_deletion` of an IRQ handler). The
non-CSpace part of `JAtZAX` across the step is gen 5's `P3/SlotJA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P1.MdbTreeU
import Fl4ProofsA64.P1.MdbTreeF
import Fl4ProofsA64.P1.MdbRstZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Slot indices -/

/-- The value of a bit list, most significant first (x86 `blVal 0`). -/
def blvA : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 2 ^ l.length else 0) + blvA l

theorem blvA_lt : ∀ l : List Bool, blvA l < 2 ^ l.length
  | [] => by simp [blvA]
  | b :: l => by
    have := blvA_lt l
    simp only [blvA, List.length_cons, pow_succ]
    split <;> omega

theorem blvA_inj : ∀ {l l' : List Bool}, l.length = l'.length → blvA l = blvA l' → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | b :: l, b' :: l', hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have h1 := blvA_lt l
    have h2 := blvA_lt l'
    simp only [blvA, hl] at h
    rw [hl] at h1
    have hb : b = b' := by cases b <;> cases b' <;> first | rfl | (simp at h; omega)
    subst hb
    have e : blvA l = blvA l' := by cases b <;> simp at h <;> omega
    rw [blvA_inj hl e]

theorem ofBl_stepA (acc : BitVec 64) (b : Bool) :
    ((acc <<< 1) ||| (if b then 1 else 0)) = acc + acc + (if b then 1 else 0) := by
  have h0 : acc <<< 1 &&& (if b then (1 : BitVec 64) else 0) = 0#64 := by
    ext i hi
    cases b <;> simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft] <;> interval_cases i <;> simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h0, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  rw [show BitVec.twoPow 64 1 = 2#64 from rfl, BitVec.mul_two]

theorem ofBl_foldA : ∀ (l : List Bool) (acc : BitVec 64), acc.toNat * 2 ^ l.length + blvA l < 2 ^ 64 →
    (l.foldl (fun (acc : BitVec 64) b => (acc <<< 1) ||| (if b then (1 : BitVec 64) else 0)) acc).toNat =
      acc.toNat * 2 ^ l.length + blvA l
  | [], acc, _ => by simp [blvA]
  | b :: l, acc, h => by
    simp only [List.foldl_cons]
    have hp : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
    have e2 : acc.toNat * 2 ^ (b :: l).length + blvA (b :: l) =
        (2 * acc.toNat + (if b then 1 else 0)) * 2 ^ l.length + blvA l := by
      simp only [blvA, List.length_cons, pow_succ]; cases b <;> simp <;> ring
    rw [e2] at h ⊢
    have hlt : 2 * acc.toNat + (if b then 1 else 0) < 2 ^ 64 := by
      have : (2 * acc.toNat + (if b then 1 else 0)) * 1 ≤ (2 * acc.toNat + (if b then 1 else 0)) * 2 ^ l.length :=
        Nat.mul_le_mul_left _ hp
      omega
    have e : (acc <<< 1 ||| (if b then (1 : BitVec 64) else 0)).toNat = 2 * acc.toNat + (if b then 1 else 0) := by
      rw [ofBl_stepA, BitVec.toNat_add, BitVec.toNat_add]
      have hc : (if b then (1 : BitVec 64) else 0).toNat = (if b then 1 else 0) := by cases b <;> rfl
      rw [hc, Nat.mod_eq_of_lt (by omega : acc.toNat + acc.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ofBl_foldA l _ (by rw [e]; exact h), e]

/-- **`ofBl` below 64 bits is the list's value** (x86 `ofBl_eq`). -/
theorem ofBlA_eq {l : List Bool} (hl : l.length ≤ 64) :
    (ofBl l : BitVec 64) = BitVec.ofNat 64 (blvA l) := by
  have h1 := blvA_lt l
  have h2 : 2 ^ l.length ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold ofBl
  exact (ofBl_foldA l 0 (by simp; omega)).trans (by simp)

/-! ## Slots by value -/

/-- **Slot `j` of the object at `q`** of `th`, by value (x86 `IsSlotAt` / `slotOf`). -/
def SlotVA (th : TypedHeapA) (y q : U64) (j : Nat) : Prop :=
  ∃ k, th q = some k ∧ 32 * (j + 1) ≤ k.size ∧ y.val = q.val + 32 * j

/-- Two slots at one address are the same slot of the same object (x86 `slotOf_inj`). -/
theorem SlotVA.inj {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {y q q' : U64} {j j' : Nat}
    (h : SlotVA th y q j) (h' : SlotVA th y q' j') : q = q' ∧ j = j' := by
  obtain ⟨k, hk, hs, hv⟩ := h
  obtain ⟨k', hk', hs', hv'⟩ := h'
  by_cases e : q = q'
  · subst e; exact ⟨rfl, by omega⟩
  · exfalso
    rcases hP.apart q q' k k' hk hk' e with h1 | h1 <;> omega

/-- A slot address by value. -/
theorem slotAddrA_valN {p : U64} {j : Nat} (h : p.val + 32 * j < 2 ^ 64) :
    (slotAddrA p.bv (BitVec.ofNat 64 j)).val = p.val + 32 * j := by
  show (p.bv + BitVec.ofNat 64 j * 32#64).toNat = _
  have e : p.bv.toNat = p.val := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, e]
  have hj : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  rw [hj]
  omega

theorem slotVA_of {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {p : U64} {k : ObjKindA} (hp : th p = some k)
    {j : Nat} (hj : 32 * (j + 1) ≤ k.size) : SlotVA th (slotAddrA p.bv (BitVec.ofNat 64 j)) p j :=
  ⟨k, hp, hj, slotAddrA_valN (by have := hP.fit p k hp; omega)⟩

theorem cnode_size (r : Nat) : (ObjKindA.cnode r).size = 32 * 2 ^ r := by
  show 2 ^ (r + 5) = _; rw [pow_add]; ring

/-- A CNode of `th` has radix below 60. -/
theorem cnode_r {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {p : U64} {r : Nat} (hp : th p = some (.cnode r)) :
    r < 60 := by
  have h := hP.fit p _ hp
  rw [cnode_size] at h
  by_contra hr
  have : 2 ^ 60 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (2 : Nat) ^ 64 = 16 * 2 ^ 60 := by norm_num
  omega

/-- **A CNode slot named by an index** is slot `blvA idx` (x86 `slotAddr_ofBl`). -/
theorem cn_slotV {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {p : U64} {r : Nat} (hp : th p = some (.cnode r))
    {idx : List Bool} (hl : idx.length = r) :
    slotAddrA p.bv (ofBl idx) = slotAddrA p.bv (BitVec.ofNat 64 (blvA idx)) ∧ blvA idx < 2 ^ r ∧
      SlotVA th (slotAddrA p.bv (ofBl idx)) p (blvA idx) := by
  have hr := cnode_r hP hp
  have e : slotAddrA p.bv (ofBl idx) = slotAddrA p.bv (BitVec.ofNat 64 (blvA idx)) := by
    rw [ofBlA_eq (by omega)]
  have hb : blvA idx < 2 ^ r := hl ▸ blvA_lt idx
  refine ⟨e, hb, ?_⟩
  rw [e]
  exact slotVA_of hP hp (by rw [cnode_size]; omega)

theorem tcb_slotV {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {t : U64} (ht : th t = some .tcb) {i : Nat}
    (hi : i < tcbSlotsA) : SlotVA th (slotAddrA t.bv (BitVec.ofNat 64 i)) t i :=
  slotVA_of hP ht (by show 32 * (i + 1) ≤ 4096; unfold tcbSlotsA at hi; omega)

/-- Every slot of `th` is a slot by value. -/
theorem IsSlotA.v {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {y : U64} (h : IsSlotA th y) :
    ∃ q j, SlotVA th y q j := by
  obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := h
  · exact ⟨p, i, slotVA_of hP hr (by rw [cnode_size]; omega)⟩
  · exact ⟨p, i, tcb_slotV hP ht hi⟩

/-- An abstract slot of `th` is a slot by value: a CNode's at `blvA idx`, a TCB's at its index. -/
theorem AbsSlotA.v {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {sl : CslotPtr} (h : AbsSlotA th sl) :
    ∃ p, sl.1 = p.bv ∧ ((th p = some (.cnode sl.2.length) ∧ SlotVA th (cslotAddrA sl) p (blvA sl.2)) ∨
      (th p = some .tcb ∧ ∃ i < tcbSlotsA, sl.2 = tcbCnodeIndex i ∧ SlotVA th (cslotAddrA sl) p i)) := by
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := h
  · refine ⟨p, e1, Or.inl ⟨hc, ?_⟩⟩
    unfold cslotAddrA; rw [e1]; exact (cn_slotV hP hc rfl).2.2
  · refine ⟨p, e1, Or.inr ⟨ht, i, hi, e2, ?_⟩⟩
    unfold cslotAddrA; rw [e1, e2, ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]
    exact tcb_slotV hP ht hi

/-- **Abstract slots of `th` at one address are equal** (x86 `cslotAddr_inj`). -/
theorem cslotAddrA_inj {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {sl sl' : CslotPtr} (h : AbsSlotA th sl)
    (h' : AbsSlotA th sl') (he : cslotAddrA sl = cslotAddrA sl') : sl = sl' := by
  obtain ⟨a, idx⟩ := sl
  obtain ⟨a', idx'⟩ := sl'
  obtain ⟨p, e1, hv⟩ := AbsSlotA.v hP h
  obtain ⟨q, e1', hv'⟩ := AbsSlotA.v hP h'
  try simp only at e1 e1' hv hv'
  rw [he] at hv
  rcases hv with ⟨hc, hv⟩ | ⟨ht, i, hi, e2, hv⟩ <;> rcases hv' with ⟨hc', hv'⟩ | ⟨ht', i', hi', e2', hv'⟩
  · obtain ⟨rfl, ej⟩ := hv.inj hP hv'
    rw [hc] at hc'
    have hl : idx.length = idx'.length := by injection hc' with h1; injection h1
    rw [e1, e1', blvA_inj hl ej]
  · obtain ⟨rfl, -⟩ := hv.inj hP hv'
    rw [hc] at ht'; cases ht'
  · obtain ⟨rfl, -⟩ := hv.inj hP hv'
    rw [ht] at hc'; cases hc'
  · obtain ⟨rfl, ej⟩ := hv.inj hP hv'
    rw [e1, e1', e2, e2', ej]

/-- An abstract slot's address is a slot of `th`. -/
theorem AbsSlotA.isSlot {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {sl : CslotPtr} (h : AbsSlotA th sl) :
    IsSlotA th (cslotAddrA sl) := by
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := h
  · obtain ⟨e, hb, -⟩ := cn_slotV hP hc rfl
    exact ⟨p, Or.inl ⟨_, hc, _, hb, by unfold cslotAddrA; rw [e1, e]⟩⟩
  · refine ⟨p, Or.inr ⟨ht, i, hi, ?_⟩⟩
    unfold cslotAddrA; rw [e1, e2, ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]

/-- A slot the relation reads is a slot of `th`. -/
theorem slotW_isSlot {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {y : U64} (h : SlotWA th y) : IsSlotA th y := by
  rcases h with h | ⟨p, r, hp, idx, hl, rfl⟩
  · exact h
  · obtain ⟨e, hb, -⟩ := cn_slotV hP hp hl
    exact ⟨p, Or.inl ⟨r, hp, _, hb, e⟩⟩

/-! ## The spec's outcomes -/

theorem assertOpt_some_memA {α : Type} {o : Option α} {a : α} (h : o = some a) (σ : State Unit) :
    (a, σ) ∈ ((NonDet.assertOpt o : NonDet (State Unit) α) σ).1 := by
  rw [h]; rfl

/-- `get_cap` of a CNode slot (x86 `getCap_cnode`). -/
theorem getCap_cnode_memA {σ : State Unit} {p : ObjRef} {r : Nat} {cs : CnodeContents} {idx : List Bool} {c : Cap}
    (hk : σ.kheap p = some (.cnode r cs)) (hwf : wellFormedCnodeN r cs) (hc : cs idx = some c) :
    (c, σ) ∈ (getCap (Z := Unit) (p, idx) σ).1 := by
  unfold getCap
  refine mem_bindA.2 ⟨(.cnode r cs, σ), assertOpt_some_memA hk σ, ?_⟩
  try dsimp only
  first
    | exact mem_bindA.2 ⟨((), σ), ⟨hwf, rfl⟩, mem_bindA.2 ⟨(cs, σ), rfl, assertOpt_some_memA hc σ⟩⟩
    | exact mem_bindA.2 ⟨(cs, σ), mem_bindA.2 ⟨((), σ), ⟨hwf, rfl⟩, rfl⟩, assertOpt_some_memA hc σ⟩

theorem wf_updA {r : Nat} {cs : CnodeContents} {idx : List Bool} (a : Cap) (hwf : wellFormedCnodeN r cs)
    (hl : idx.length = r) : wellFormedCnodeN r (Function.update cs idx (some a)) := by
  unfold wellFormedCnodeN at hwf ⊢
  rw [dom_updA (by rw [hwf]; exact hl)]; exact hwf

/-- `set_cap` of a CNode slot (x86 `setCap_cnode`). -/
theorem setCap_cnode_memA {σ : State Unit} {p : ObjRef} {r : Nat} {cs : CnodeContents} {idx : List Bool} (a : Cap)
    (hk : σ.kheap p = some (.cnode r cs)) (hwf : wellFormedCnodeN r cs) (hl : idx.length = r) :
    ((), { σ with kheap := Function.update σ.kheap p (some (.cnode r (Function.update cs idx (some a)))) }) ∈
      (setCap (Z := Unit) a (p, idx) σ).1 := by
  have hd : idx ∈ dom cs := by rw [hwf]; exact hl
  have hty : aType (.cnode r cs) = aType (.cnode r (Function.update cs idx (some a))) := by
    simp only [aType, hwf, wf_updA a hwf hl, ↓reduceIte]
  unfold setCap
  refine mem_bindA.2 ⟨(.cnode r cs, σ), assertOpt_some_memA hk σ, ?_⟩
  simp only [hd, hwf, and_self, ↓reduceIte]
  refine mem_bindA.2 ⟨(_, σ), rfl, ?_⟩
  unfold setObject
  refine mem_bindA.2 ⟨(.cnode r cs, σ), assertOpt_some_memA hk σ, ?_⟩
  exact mem_bindA.2 ⟨((), σ), ⟨hty, rfl⟩, mem_bindA.2 ⟨(σ, σ), rfl, rfl⟩⟩

/-- `do_extended_op` at `Z = Unit` keeps the state (x86 `doExtendedOp_unit`). -/
theorem doExtendedOp_memA (eop : DetExtMonad Unit) (σ : State Unit) :
    ((), σ) ∈ (doExtendedOp (Z := Unit) eop σ).1 :=
  mem_bindA.2 ⟨(σ, σ), rfl, mem_bindA.2 ⟨(((), σ), σ), ⟨rfl, rfl⟩, rfl⟩⟩

/-- The state after `empty_slot`'s CDT and original-flag updates, before its `set_cap` (x86 `emptySlotCdtState`). -/
def emptySlotCdtStateA (σ : State Unit) (slot : CslotPtr) : State Unit :=
  { σ with
    cdt := Function.update (fun p => if σ.cdt p = some slot then σ.cdt slot else σ.cdt p) slot none,
    isOriginalCap := Function.update σ.isOriginalCap slot false }

/-- **An outcome of `empty_slot slot NullCap`** of a non-null slot (x86 `emptySlot_eq`). -/
theorem emptySlot_memA {σ σ2 : State Unit} {slot : CslotPtr} {c : Cap} (hg : (c, σ) ∈ (getCap (Z := Unit) slot σ).1)
    (hcn : c ≠ .nullCap) (h2 : ((), σ2) ∈ (setCap (Z := Unit) .nullCap slot (emptySlotCdtStateA σ slot)).1) :
    ((), σ2) ∈ (emptySlot (Z := Unit) slot .nullCap σ).1 := by
  unfold emptySlot
  refine mem_bindA.2 ⟨(c, σ), hg, ?_⟩
  dsimp only
  rw [if_neg hcn]
  refine mem_bindA.2 ⟨(σ.cdt slot, σ), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ.cdt, σ), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ.cdt slot, σ), rfl, ?_⟩
  refine mem_bindA.2 ⟨((), _), mem_bindA.2 ⟨(σ, σ), rfl, rfl⟩, ?_⟩
  refine mem_bindA.2 ⟨((), _), doExtendedOp_memA _ _, ?_⟩
  refine mem_bindA.2 ⟨((), emptySlotCdtStateA σ slot), mem_bindA.2 ⟨(_, _), rfl, rfl⟩, ?_⟩
  exact mem_bindA.2 ⟨((), σ2), h2, rfl⟩

/-! ## The relations after a CNode slot's update -/

theorem CapRelA.ne_null {c : capability.Cap} {a : Cap} (h : CapRelA c a) (hc : c ≠ .Null) : a ≠ .nullCap := by
  obtain ⟨hw, rfl⟩ := h
  cases c <;> simp_all [absCapA, CapWfA]

theorem bv_ne {p q : U64} (h : p ≠ q) : p.bv ≠ q.bv := fun e => h (UScalar.eq_of_val_eq (congrArg BitVec.toNat e))

/-- (gen 5) **A CNode's contents replaced is a slot-only spec step** (`SpecSlotA`). -/
theorem SpecSlotA.setCn {σ σ' : State Unit} {p : ObjRef} {r : Nat} {cs cs' : CnodeContents}
    (hk : σ.kheap p = some (.cnode r cs)) (hk' : σ'.kheap = Function.update σ.kheap p (some (.cnode r cs')))
    (hg : SpecGlobA σ σ') : SpecSlotA σ σ' := by
  refine ⟨hg, fun q => ?_⟩
  rw [hk']
  by_cases e : q = p
  · subst e; exact Or.inr ⟨r, cs, cs', hk, by simp⟩
  · exact Or.inl (Function.update_of_ne e _ _)

/-- **`StateRelA` after a CNode slot gets a related cap** and every other slot of `th` keeps its cap (x86
`StateRel.update_cnode_slot`). -/
theorem StateRelA.setCn {th : TypedHeapA} {kb : U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    (hR : StateRelA th mem σ) (hP : PlaceA th kb) {p : U64} {r : Nat} (hp : th p = some (.cnode r))
    {cs : CnodeContents} (hk : σ.kheap p.bv = some (.cnode r cs)) {idx : List Bool} (hl : idx.length = r) {a : Cap}
    (hca : CapRelA (capAtA mem' (cslotAddrA (p.bv, idx))) a)
    (hcap : ∀ y, IsSlotA th y → y ≠ cslotAddrA (p.bv, idx) → capAtA mem' y = capAtA mem y)
    (hk' : σ'.kheap = Function.update σ.kheap p.bv (some (.cnode r (Function.update cs idx (some a))))) :
    StateRelA th mem' σ' := by
  have hx := (cn_slotV hP hp hl).2.2
  have ne : ∀ y q j, SlotVA th y q j → ¬ (q = p ∧ j = blvA idx) → y ≠ cslotAddrA (p.bv, idx) := by
    rintro y q j hy hn rfl
    exact hn (hy.inj hP hx)
  refine ⟨fun q r' hq => ?_, fun t ht => ?_⟩
  · obtain ⟨cs', hk1, hwf, hs⟩ := hR.cnode q r' hq
    by_cases e : q = p
    · subst e
      rw [hp] at hq
      obtain rfl : r = r' := by injection hq with h1; injection h1
      rw [hk] at hk1
      obtain rfl : cs = cs' := by injection hk1 with h1; injection h1
      refine ⟨Function.update cs idx (some a), by rw [hk']; simp, wf_updA a hwf hl, fun idx' hl' => ?_⟩
      by_cases ei : idx' = idx
      · subst ei; exact ⟨a, by simp, hca⟩
      · rw [Function.update_of_ne ei]
        obtain ⟨-, -, hv⟩ := cn_slotV hP hp hl'
        have hy := ne _ _ _ hv (fun ⟨_, h2⟩ => ei (blvA_inj (by rw [hl, hl']) h2))
        unfold SlotRelA; rw [hcap _ (slotW_isSlot hP (Or.inr ⟨q, _, hp, idx', hl', rfl⟩)) hy]
        exact hs idx' hl'
    · refine ⟨cs', by rw [hk', Function.update_of_ne (bv_ne e)]; exact hk1, hwf, fun idx' hl' => ?_⟩
      obtain ⟨-, -, hv⟩ := cn_slotV hP hq hl'
      have hy := ne _ _ _ hv (fun ⟨h1, _⟩ => e h1)
      unfold SlotRelA; rw [hcap _ (slotW_isSlot hP (Or.inr ⟨q, _, hq, idx', hl', rfl⟩)) hy]
      exact hs idx' hl'
  · obtain ⟨x, hk1, hs⟩ := hR.tcb t ht
    have e : t ≠ p := by rintro rfl; rw [hp] at ht; cases ht
    refine ⟨x, by rw [hk', Function.update_of_ne (bv_ne e)]; exact hk1, fun i hi => ?_⟩
    have hy := ne _ _ _ (tcb_slotV hP ht hi) (fun ⟨h1, _⟩ => e h1)
    unfold SlotRelA; rw [hcap _ ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩ hy]
    exact hs i hi

section cdt
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- (gen 7) No slot is its own `cdt` parent (the ghost tree's `Mdb.not_desc_self`). -/
theorem CdtRelA.noSelf {th : TypedHeapA} {s : S} {σ : State Unit} {G : MdbGhostA} (hC : CdtRelA st th s σ G)
    {sl : CslotPtr} (hsl : AbsSlotA th sl) : σ.cdt sl ≠ some sl := by
  intro h
  have e := hC.cdt sl hsl
  rw [h] at e
  have hp : G.par (cslotAddrA sl) = some (cslotAddrA sl) := by rw [← e]; rfl
  have T := hC.tree.tree
  obtain ⟨ch, hch, hx⟩ := List.mem_flatten.1 (T.par_mem _ _ hp).1
  exact Fl4Proofs.P3.Mdb.not_desc_self (T.seg ch hch) ((List.nodup_flatten.1 T.nodup).1 ch hch) hx
    (Relation.TransGen.single hp)

/-- **The spec's CDT after `empty_slot`** against the ghost tree with the slot removed (x86 `CdtRel.remove`). -/
theorem CdtRelA.removeA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {s s' : S} {σ σ' : State Unit}
    {G : MdbGhostA} (hC : CdtRelA st th s σ G) {chains' : List (List U64)} {xs : CslotPtr} (hxs : AbsSlotA th xs)
    (htr : TreeA st {a | IsSlotA th a} chains' (Fl4Proofs.P3.Mdb.removePar (cslotAddrA xs) G.par) s')
    (hcdt : σ'.cdt = Function.update (fun p => if σ.cdt p = some xs then σ.cdt xs else σ.cdt p) xs none)
    (hio : σ'.isOriginalCap = Function.update σ.isOriginalCap xs false)
    (hrev : ∀ sl, AbsSlotA th sl →
      revA (L.mem s') (cslotAddrA sl) = if sl = xs then false else revA (L.mem s) (cslotAddrA sl)) :
    CdtRelA st th s' σ' ⟨chains', Fl4Proofs.P3.Mdb.removePar (cslotAddrA xs) G.par⟩ := by
  have hiff : ∀ sl, AbsSlotA th sl → (σ.cdt sl = some xs ↔ G.par (cslotAddrA sl) = some (cslotAddrA xs)) := by
    intro sl hsl
    rw [← hC.cdt sl hsl]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      obtain ⟨q, hq, hqa⟩ := Option.map_eq_some_iff.1 h
      rw [hq, cslotAddrA_inj hP (hC.cdt_slot sl q hq).2 hxs hqa]
  refine CdtRelA.mkA htr (fun sl hsl => ?_) (fun sl q hq => ?_) (fun sl hsl => ?_) (fun a b hab => ?_)
    (fun sl q hq => ?_)
  · show Option.map cslotAddrA (σ'.cdt sl) = Fl4Proofs.P3.Mdb.removePar _ G.par (cslotAddrA sl)
    rw [hcdt]
    by_cases h1 : sl = xs
    · rw [h1]; simp [Fl4Proofs.P3.Mdb.removePar]
    · have hne : cslotAddrA sl ≠ cslotAddrA xs := fun e => h1 (cslotAddrA_inj hP hsl hxs e)
      simp only [Function.update_of_ne h1, Fl4Proofs.P3.Mdb.removePar, hne, ↓reduceIte]
      by_cases h2 : σ.cdt sl = some xs
      · rw [if_pos h2, if_pos ((hiff sl hsl).1 h2), hC.cdt xs hxs]
      · rw [if_neg h2, if_neg (fun h => h2 ((hiff sl hsl).2 h)), hC.cdt sl hsl]
  · rw [hcdt] at hq
    by_cases h1 : sl = xs
    · rw [h1] at hq; simp at hq
    · rw [Function.update_of_ne h1] at hq
      by_cases h2 : σ.cdt sl = some xs
      · rw [if_pos h2] at hq
        exact ⟨(hC.cdt_slot _ _ h2).1, (hC.cdt_slot _ _ hq).2⟩
      · rw [if_neg h2] at hq; exact hC.cdt_slot _ _ hq
  · rw [hio, hrev _ hsl]
    by_cases h1 : sl = xs
    · rw [h1]; simp
    · rw [Function.update_of_ne h1, if_neg h1]; exact hC.orig sl hsl
  · change Fl4Proofs.P3.Mdb.removePar _ G.par a = some b at hab
    unfold Fl4Proofs.P3.Mdb.removePar at hab
    by_cases hax : a = cslotAddrA xs
    · simp [hax] at hab
    · rw [if_neg hax] at hab
      by_cases hp : G.par a = some (cslotAddrA xs)
      · exact hC.par_slot a _ hp
      · rw [if_neg hp] at hab; exact hC.par_slot a b hab
  · -- (gen 7) every parent is original: `xs`'s children take `xs`'s parent, which is not `xs`
    rw [hcdt] at hq
    rw [hio]
    by_cases h1 : sl = xs
    · rw [h1] at hq; simp at hq
    · rw [Function.update_of_ne h1] at hq
      by_cases h2 : σ.cdt sl = some xs
      · rw [if_pos h2] at hq
        have hqx : q ≠ xs := by rintro rfl; exact hC.noSelf hxs hq
        rw [Function.update_of_ne hqx]; exact hC.po _ _ hq
      · rw [if_neg h2] at hq
        have hqx : q ≠ xs := fun e => h2 (e ▸ hq)
        rw [Function.update_of_ne hqx]; exact hC.po _ _ hq

end cdt

/-! ## FL4's `empty_slot` with a null cleanup -/

section fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A `Null` cleanup keeps the arch state. -/
theorem emptySlot_arNullA {A : Type} (ar : machine.Arch A) (s : S) (a : A) (x : U64) :
    cdt.empty_slot st ar s a x .Null ⦃ r => r.2 = a ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.empty_slot
  rw [capA_eq, bind_ok]
  by_cases hn : capA st s x = .Null
  · rw [hn, is_null_t, bind_ok, if_pos rfl]; exact (WP.spec_ok _).2 rfl
  rw [is_null_f hn, bind_ok, if_neg (by simp), slot_prev_eq, bind_ok, next_eq, bind_ok]
  refine WP.spec_bind (P0.obj.Slot.first_badged.p0 st x s hS) fun fb _ => ?_
  simp only [obj.Slot.is_null, bind_ok]
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun s1 _ => ?_
  · split
    · exact (WP.spec_ok _).2 trivial
    · exact P0.obj.Slot.set_next.p0 st _ _ _ hS
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun s2 _ => ?_
  · split
    · exact (WP.spec_ok _).2 trivial
    · refine WP.spec_bind (P0.obj.Slot.set_prev.p0 st _ _ _ hS) fun s3 _ => ?_
      refine WP.spec_bind (P0.obj.Slot.first_badged.p0 st _ _ hS) fun nfb _ => ?_
      split <;> exact P0.obj.Slot.set_first_badged.p0 st _ _ _ hS
  refine WP.spec_bind (P0.obj.Slot.clear.p0 st x s2 hS) fun s3 _ => ?_
  rw [pcd_null]; exact (WP.spec_ok _).2 rfl

/-- **`empty_slot` of a non-null `OS` slot with a `Null` cleanup, the ghosts named** (A64 P1's `cdt.empty_slot.tree`
with `remG x G` / `Mdb.removePar x par`, `.mdbFLG`'s caps, `.rvb`'s bit 48, and the slot's `NEXT` word zero). -/
theorem emptySlot_treeGA {A : Type} {ar : machine.Arch A} {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {s : S}
    {G : List (List U64)} {par : U64 → Option U64} (hT : TreeA st OS G par s) (hRO : RngOneA64 st G s)
    (hK : KindA st OS s) (a : A) {x : U64} (hx : x ∈ OS) (hn : capA st s x ≠ .Null) :
    cdt.empty_slot st ar s a x .Null ⦃ r => TreeA st OS (remG x G) (Fl4Proofs.P3.Mdb.removePar x par) r.1 ∧
      RngOneA64 st (remG x G) r.1 ∧ KindA st OS r.1 ∧ (∀ y ∈ OS, y ≠ x → capA st r.1 y = capA st s y) ∧
      capA st r.1 x = .Null ∧ L.mem r.1 (wa x 24#u64) = 0#u64 ∧
      (∀ y ∈ OS, y ≠ x → L.mem r.1 (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB) ∧ r.2 = a ⦄ := by
  have hpcd : ∀ (s1 : S) (a1 : A), L.ksb s1 = L.ksb s →
      objects.post_cap_deletion st ar s1 a1 .Null ⦃ r => WritesIn st s1 r.1 (fun _ => False) ⦄ :=
    fun s1 a1 _ => by rw [pcd_null]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have F := hT.lk.lkF hO.nz
  have hxG : x ∈ G.flatten := (hT.lk.members x).2 ⟨hx, hn⟩
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (W7.R.ST.cdt.empty_slot.mdbFLG hO hO.nz hT.lk hRO hK hx (fun _ e => e.elim) hpcd)
    (W7.R.ST.cdt.empty_slot.rvb hO hx (fun _ e => e.elim) hpcd (fun _ h => inOS _ (F.pvm _ hxG h))
      (fun _ h => inOS _ (F.nxm _ hxG h)))) (emptySlot_arNullA ar s a x)) ?_
  rintro r ⟨⟨⟨⟨G', -, hG2, hM', hRO', hK', hcr, -, hx0, hsk⟩, -, -⟩, hrv⟩, har⟩
  obtain rfl := hG2 hn
  refine ⟨⟨hM', by rw [remG_eq]; exact hT.tree.remove (hT.noself x), hT.ut.rem hT.parIn (hT.noself x) hx0 hcr⟩,
    hRO', hK', hcr, hx0, ?_, hrv, har⟩
  rcases hsk with hs | ⟨-, h24⟩
  · exact absurd (show capA st s x = .Null by rw [← hx0]; unfold capA; rw [hs.1, hs.2.1]) hn
  · exact h24

end fl4

/-! ## The joint leaf -/

/-- The ghost after emptying the slot at `x` (x86 `remG`): `x` erased from the chains (A64 P1's `remG`), its
children given its parent. -/
def remGA (G : MdbGhostA) (x : U64) : MdbGhostA := ⟨remG x G.chains, Fl4Proofs.P3.Mdb.removePar x G.par⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **FL4's `cdt::empty_slot` refines l4v `empty_slot`** at a non-null CNode slot with no cleanup (module docstring;
x86 `empty_slot_refines`). -/
theorem empty_slot_refinesA {A : Type} {ar : machine.Arch A} {T Ω Sg OS : Set U64} {th : TypedHeapA} {kb : U64}
    (s : S) (a : A) (σ : State Unit) (G : MdbGhostA) (hR : StateRelA th (L.mem s) σ) (hC : CdtRelA st th s σ G)
    (hP : PlaceA th kb) (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G.chains G.par s) (hRO : RngOneA64 st G.chains s)
    (hK : KindA st OS s) (hsub : ∀ y, IsSlotA th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s y = .Null)
    {p : U64} {r : Nat} (hp : th p = some (.cnode r)) {idx : List Bool} (hl : idx.length = r)
    (hcn : capAtA (L.mem s) (cslotAddrA (p.bv, idx)) ≠ .Null) :
    cdt.empty_slot st ar s a (cslotAddrA (p.bv, idx)) .Null ⦃ q => q.2 = a ∧
      ∃ σ', ((), σ') ∈ (emptySlot (Z := Unit) (p.bv, idx) .nullCap σ).1 ∧ StateRelA th (L.mem q.1) σ' ∧
        CdtRelA st th q.1 σ' (remGA G (cslotAddrA (p.bv, idx))) ∧
        TreeA st OS (remGA G (cslotAddrA (p.bv, idx))).chains (remGA G (cslotAddrA (p.bv, idx))).par q.1 ∧
        RngOneA64 st (remGA G (cslotAddrA (p.bv, idx))).chains q.1 ∧ KindA st OS q.1 ∧ SpecSlotA σ σ' ∧
        ∀ y, IsSlotA th y → capAtA (L.mem q.1) y = .Null ∨ capAtA (L.mem q.1) y = capAtA (L.mem s) y ⦄ := by
  have hxs : AbsSlotA th (p.bv, idx) := ⟨p, rfl, Or.inl (by rw [hl]; exact hp)⟩
  have hxS : IsSlotA th (cslotAddrA (p.bv, idx)) := hxs.isSlot hP
  obtain ⟨cs, hk, hwf, hs⟩ := hR.cnode p r hp
  obtain ⟨ac, hac, hca⟩ := hs idx hl
  have hacn : ac ≠ .nullCap := hca.ne_null hcn
  refine WP.spec_mono (emptySlot_treeGA hO hT hRO hK a (hsub _ hxS) hcn) ?_
  rintro q ⟨hT', hRO', hK', hcr, hx0, hx24, hrv, har⟩
  have hcap : ∀ y, IsSlotA th y → y ≠ cslotAddrA (p.bv, idx) → capAtA (L.mem q.1) y = capAtA (L.mem s) y :=
    fun y hy hne => hcr y (hsub y hy) hne
  have hnull : CapRelA (capAtA (L.mem q.1) (cslotAddrA (p.bv, idx))) .nullCap := by
    show CapRelA (capA st q.1 _) _
    rw [hx0]; exact CapRelA.null
  refine ⟨har, _, emptySlot_memA (getCap_cnode_memA hk hwf hac) hacn
    (setCap_cnode_memA (σ := emptySlotCdtStateA σ (p.bv, idx)) .nullCap hk hwf hl),
    StateRelA.setCn hR hP hp hk hl hnull hcap rfl, CdtRelA.removeA hP hC hxs ?_ rfl rfl ?_, hT', hRO', hK',
    SpecSlotA.setCn hk rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun y hy => ?_⟩
  · refine hT'.sub (fun y hy => hsub y hy) fun y hy hn => ?_
    rw [hcr y hy (fun e => hn (e ▸ hxS))]; exact hnul y hy hn
  · intro sl hsl
    by_cases e : sl = (p.bv, idx)
    · subst e; rw [if_pos rfl]; unfold revA; rw [hx24]; rfl
    · rw [if_neg e]
      have hne : cslotAddrA sl ≠ cslotAddrA (p.bv, idx) := fun h => e (cslotAddrA_inj hP hsl hxs h)
      have h1 := hrv _ (hsub _ (hsl.isSlot hP)) hne
      simp only [RVB] at h1
      unfold revA; rw [h1]
  · by_cases e : y = cslotAddrA (p.bv, idx)
    · exact Or.inl (by rw [e]; exact hx0)
    · exact Or.inr (hcap y hy e)

end

end

end Fl4ProofsA64.P3

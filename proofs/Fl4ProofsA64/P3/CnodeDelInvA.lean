/-
P3 (AArch64, A64-P3 CNode wave 1): **the deletion's invariant and measure** (x86 `P3/DelInv`, `CnDelInv`).

* **`ZOKA th p zt n`**: a well-formed zombie, over a TCB (type 65, at most 7 slots) or over a CNode of radix `zt`
  (at most `2 ^ zt` slots). **`DelInvA`**: every zombie of a typed slot is well formed.
* **`DStateA`**: the related states of the deletion loops: `FinStA` (`P3/CnodeFinalA`, with its named premises),
  the CDT relation, A64 P1's tree over `OS`, `NullLk` (an empty slot has clear links), `DelInvA` and the caps' validity (`CapValidA`). x86's other two
  `DelInv` fields are A64 P1's: no two zombies cover one object (`ZombiesFinal`, **`DStateA.zu`**) and `NullLk`.
* The zombie's first slot (**`homeSlA`**), the agreement of `cap_removable` / `cap_cyclic_zombie` with the spec, and
  the spec's `assertE (first_cslot_of cap ≠ slot)` for a non-cyclic zombie (**`homeSl_neA`**).
* **The measure** `psiDA` (linked slots, plus those not holding a zombie in its own first slot), its monotonicity
  lemmas, and **`muFuelA`**: it is below `WALK_FUEL = u64::MAX` (every linked slot is a distinct 32-byte slot).

Named premises: none new (those of `DStateA.toFinStA`).
-/
import Fl4ProofsA64.P3.CnodeFinalA
import Fl4ProofsA64.P1.MdbNull

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## The invariant -/

/-- **A well-formed zombie** (module docstring; x86 `ZOK`). -/
def ZOKA (th : TypedHeapA) (p zt n : U64) : Prop :=
  (zt.val = 65 ∧ th p = some .tcb ∧ n.val ≤ tcbSlotsA) ∨
  (zt.val ≤ 64 ∧ th p = some (.cnode zt.val) ∧ n.val ≤ 2 ^ zt.val)

/-- Every typed slot's zombie is well formed (x86 `DelInv.zwf`). -/
def DelInvA (st : machine.Store S) [L : LawfulStore st] (th : TypedHeapA) (s : S) : Prop :=
  ∀ y, IsSlotA th y → ∀ p zt n, capA st s y = .Zombie p zt n → ZOKA th p zt n

/-- **The deletion's related states** (module docstring; x86 `DState`). -/
structure DStateA (st : machine.Store S) [L : LawfulStore st] (th : TypedHeapA) (OS : Set U64) (s : S)
    (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) : Prop extends FinStA st th OS G.chains s σ where
  cdt : CdtRelA st th s σ G
  tree : TreeA st OS G.chains G.par s
  nl : NullLk st OS s
  zw : DelInvA st th s
  /-- Every cap of `OS` is valid (a CNode / thread cap names its object; part of `JAtZAX.capObj`). -/
  cv : ∀ y ∈ OS, CapValidA th (capA st s y)

variable {th : TypedHeapA} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}

/-- No two zombies cover one object (x86 `DelInv.zu`; A64 P1's `ZombiesFinal`). -/
theorem DStateA.zu (D : DStateA st th OS s σ G) {y y' : U64} (hy : y ∈ OS) (hy' : y' ∈ OS) (hne : y ≠ y')
    {p zt n p' zt' n' : U64} (h : capA st s y = .Zombie p zt n) (h' : capA st s y' = .Zombie p' zt' n') : p ≠ p' := by
  intro e
  refine D.zf y hy p zt n h y' hy' (Ne.symm hne) (by rw [h']; exact RngKeyA.zombie _ _ _) ?_
  rw [h', ptrA_zombie, e]

/-- An empty slot has clear links (x86 `DelInv.nc`; A64 P1's `NullLk`). -/
theorem DStateA.nc (D : DStateA st th OS s σ G) {y : U64} (hy : y ∈ OS) (h : capA st s y = .Null) :
    L.mem s (wa y 16#u64) = 0#u64 ∧ NxA st s y = 0#u64 := D.nl y hy h

theorem DStateA.mem_slot (D : DStateA st th OS s σ G) {sl : CslotPtr} (h : AbsSlotA th sl) : cslotAddrA sl ∈ OS :=
  D.sub _ (h.isSlot D.place)

/-- A non-null cap of `OS` sits in a typed slot. -/
theorem DStateA.isSlot_of (D : DStateA st th OS s σ G) {y : U64} (hy : y ∈ OS) (h : capA st s y ≠ .Null) :
    IsSlotA th y := by
  by_contra hn
  exact h (D.nul y hy hn)

/-! ## A zombie's first slot -/

/-- The spec's first slot of a zombie. -/
abbrev homeSlA (p zt : U64) : CslotPtr := (specPtr p, List.replicate (zombieCteBits (zombieBitsA zt)) false)

theorem replicate_bitsOfA (k : Nat) : List.replicate k false = bitsOfA 0 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bitsOfA, List.replicate_succ, ih]

theorem zombieCteBits_leA {zt : U64} (h : zt.val ≤ 64 ∨ zt.val = 65) : zombieCteBits (zombieBitsA zt) ≤ 64 := by
  unfold zombieBitsA zombieCteBits
  split_ifs with h65
  · show (3 : Nat) ≤ 64
    decide
  · show zt.val ≤ 64
    omega

theorem home_addrA (p : U64) {zt : U64} (h : zt.val ≤ 64 ∨ zt.val = 65) : cslotAddrA (homeSlA p zt) = p := by
  show slotAddrA (specPtr p) (ofBl (List.replicate (zombieCteBits (zombieBitsA zt)) false)) = p
  rw [replicate_bitsOfA, ofBl_bitsOfA 0 _ (zombieCteBits_leA h), Nat.zero_mod, slotAddrA_sp]
  show (⟨p.bv + BitVec.ofNat 64 0 * 32#64⟩ : U64) = p
  simp

theorem ZOKA.kind {p zt n : U64} (h : ZOKA th p zt n) : zt.val ≤ 64 ∨ zt.val = 65 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

theorem ZOKA.addr {p zt n : U64} (h : ZOKA th p zt n) : cslotAddrA (homeSlA p zt) = p := home_addrA p h.kind

theorem ZOKA.absSlot {p zt n : U64} (h : ZOKA th p zt n) : AbsSlotA th (homeSlA p zt) := by
  rcases h with ⟨h65, ht, -⟩ | ⟨h64, hc, -⟩
  · refine ⟨p, rfl, Or.inr ⟨ht, 0, by decide, ?_⟩⟩
    show List.replicate (zombieCteBits (zombieBitsA zt)) false = _
    have : zombieBitsA zt = none := by simp [zombieBitsA, h65]
    rw [this]; decide
  · refine ⟨p, rfl, Or.inl ?_⟩
    have : zombieBitsA zt = some zt.val := by
      unfold zombieBitsA; rw [if_neg (by omega)]
    show th p = some (.cnode (List.replicate (zombieCteBits (zombieBitsA zt)) false).length)
    rw [this]; simpa [zombieCteBits] using hc

theorem firstCslot_zombieA (p zt n : U64) : firstCslotOf (absCapA (.Zombie p zt n)) = homeSlA p zt := rfl

/-- The zombie's first slot is `sl` iff FL4's base is `sl`'s address. -/
theorem home_iffA {kb : U64} (hP : PlaceA th kb) {p zt n : U64} (h : ZOKA th p zt n) {sl : CslotPtr}
    (hs : AbsSlotA th sl) : homeSlA p zt = sl ↔ p = cslotAddrA sl := by
  constructor
  · intro e; rw [← e, h.addr]
  · intro e
    exact cslotAddrA_inj hP h.absSlot hs (h.addr.trans e)

/-- **The spec's `assertE`**: a zombie that is not cyclic does not start at its own slot. -/
theorem homeSl_neA {kb : U64} (hP : PlaceA th kb) {p zt n : U64} (h : ZOKA th p zt n) {sl : CslotPtr}
    (hs : AbsSlotA th sl) (hne : p ≠ cslotAddrA sl) : firstCslotOf (absCapA (.Zombie p zt n)) ≠ sl := by
  rw [firstCslot_zombieA]
  exact fun e => hne ((home_iffA hP h hs).1 e)

/-! ## `cap_removable` and `cap_cyclic_zombie` -/

theorem cap_removable_zombieA {kb : U64} (hP : PlaceA th kb) {p zt n : U64} (h : ZOKA th p zt n) {sl : CslotPtr}
    (hs : AbsSlotA th sl) :
    ∃ b, cdt.cap_removable (.Zombie p zt n) (cslotAddrA sl) = ok b ∧
      (b = true ↔ capRemoveable (absCapA (.Zombie p zt n)) sl) := by
  have hr : capRemoveable (absCapA (.Zombie p zt n)) sl ↔ n.val = 0 ∨ (n.val = 1 ∧ p = cslotAddrA sl) := by
    show (n.val = 0 ∨ (n.val = 1 ∧ homeSlA p zt = sl)) ↔ _
    rw [home_iffA hP h hs]
  have e0 : n = 0#u64 ↔ n.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  have e1 : n = 1#u64 ↔ n.val = 1 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  simp only [cdt.cap_removable]
  by_cases h0 : n = 0#u64
  · rw [if_pos h0]
    exact ⟨true, rfl, by rw [hr]; simp [e0.1 h0]⟩
  rw [if_neg h0]
  by_cases h1 : n = 1#u64
  · rw [if_pos h1]
    refine ⟨decide (cslotAddrA sl = p), by simp [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, eq_comm], ?_⟩
    rw [hr, decide_eq_true_iff]
    simp [e1.1 h1, eq_comm]
  · rw [if_neg h1]
    refine ⟨false, rfl, ?_⟩
    rw [hr]
    simp [mt e0.2 h0, mt e1.2 h1]

theorem cap_cyclic_zombieA {kb : U64} (hP : PlaceA th kb) {p zt n : U64} (h : ZOKA th p zt n) {sl : CslotPtr}
    (hs : AbsSlotA th sl) :
    cdt.cap_cyclic_zombie (.Zombie p zt n) (cslotAddrA sl) = ok (decide (p = cslotAddrA sl)) ∧
      (capCyclicZombie (absCapA (.Zombie p zt n)) sl ↔ p = cslotAddrA sl) :=
  ⟨rfl, home_iffA hP h hs⟩

/-! ## The measure -/

/-- The slot `y` holds a zombie at home (in the zombie's first slot). -/
def HomeZA (st : machine.Store S) [L : LawfulStore st] (s : S) (y : U64) : Prop := ∃ zt n, capA st s y = .Zombie y zt n

open Classical in
/-- The linked slots. -/
def nnSA (G : MdbGhostA) : Finset U64 := G.chains.flatten.toFinset

open Classical in
/-- The linked slots not holding a zombie at home. -/
def mzSA (st : machine.Store S) [L : LawfulStore st] (s : S) (G : MdbGhostA) : Finset U64 :=
  (nnSA G).filter (fun y => ¬ HomeZA st s y)

/-- **The measure of the deletion** (x86 `psiD`). -/
def psiDA (st : machine.Store S) [L : LawfulStore st] (s : S) (G : MdbGhostA) : Nat :=
  (nnSA G).card + (mzSA st s G).card

theorem mem_nnSA (hM : MdbLk st OS G.chains s) (y : U64) : y ∈ nnSA G ↔ y ∈ OS ∧ capA st s y ≠ .Null := by
  classical
  unfold nnSA; rw [List.mem_toFinset, hM.members y]

theorem nnSA_card (hM : MdbLk st OS G.chains s) : (nnSA G).card = G.chains.flatten.length := by
  classical
  exact List.toFinset_card_of_nodup hM.nodup

theorem mem_mzSA (hM : MdbLk st OS G.chains s) (y : U64) :
    y ∈ mzSA st s G ↔ y ∈ OS ∧ capA st s y ≠ .Null ∧ ¬ HomeZA st s y := by
  classical
  unfold mzSA; rw [Finset.mem_filter, mem_nnSA hM, and_assoc]

section mono
variable {s' : S} {G' : MdbGhostA}

/-- The measure does not grow when no slot becomes linked and no home zombie leaves home. -/
theorem psiDA_le (hM : MdbLk st OS G.chains s) (hM' : MdbLk st OS G'.chains s')
    (hnn : ∀ y ∈ OS, capA st s' y ≠ .Null → capA st s y ≠ .Null)
    (hmz : ∀ y ∈ OS, capA st s' y ≠ .Null → ¬ HomeZA st s' y → ¬ HomeZA st s y) :
    psiDA st s' G' ≤ psiDA st s G := by
  unfold psiDA
  have h1 : nnSA G' ⊆ nnSA G := fun y hy => by
    rw [mem_nnSA hM'] at hy; rw [mem_nnSA hM]; exact ⟨hy.1, hnn y hy.1 hy.2⟩
  have h2 : mzSA st s' G' ⊆ mzSA st s G := fun y hy => by
    rw [mem_mzSA hM'] at hy; rw [mem_mzSA hM]; exact ⟨hy.1, hnn y hy.1 hy.2.1, hmz y hy.1 hy.2.1 hy.2.2⟩
  exact Nat.add_le_add (Finset.card_le_card h1) (Finset.card_le_card h2)

/-- Strictly smaller, when a slot leaves `mzSA`. -/
theorem psiDA_lt (hM : MdbLk st OS G.chains s) (hM' : MdbLk st OS G'.chains s')
    (hnn : ∀ y ∈ OS, capA st s' y ≠ .Null → capA st s y ≠ .Null)
    (hmz : ∀ y ∈ OS, capA st s' y ≠ .Null → ¬ HomeZA st s' y → ¬ HomeZA st s y)
    {z : U64} (hz : z ∈ mzSA st s G) (hz' : z ∉ mzSA st s' G') : psiDA st s' G' < psiDA st s G := by
  unfold psiDA
  have h1 : nnSA G' ⊆ nnSA G := fun y hy => by
    rw [mem_nnSA hM'] at hy; rw [mem_nnSA hM]; exact ⟨hy.1, hnn y hy.1 hy.2⟩
  have h2 : mzSA st s' G' ⊂ mzSA st s G := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun e => hz' (e ▸ hz)⟩
    rw [mem_mzSA hM'] at hy; rw [mem_mzSA hM]; exact ⟨hy.1, hnn y hy.1 hy.2.1, hmz y hy.1 hy.2.1 hy.2.2⟩
  have := Finset.card_lt_card h2
  have := Finset.card_le_card h1
  omega

/-- Strictly smaller, when a slot becomes empty. -/
theorem psiDA_lt_nn (hM : MdbLk st OS G.chains s) (hM' : MdbLk st OS G'.chains s')
    (hnn : ∀ y ∈ OS, capA st s' y ≠ .Null → capA st s y ≠ .Null)
    (hmz : ∀ y ∈ OS, capA st s' y ≠ .Null → ¬ HomeZA st s' y → ¬ HomeZA st s y)
    {z : U64} (hz : z ∈ nnSA G) (hz' : z ∉ nnSA G') : psiDA st s' G' < psiDA st s G := by
  unfold psiDA
  have h1 : nnSA G' ⊂ nnSA G := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun e => hz' (e ▸ hz)⟩
    rw [mem_nnSA hM'] at hy; rw [mem_nnSA hM]; exact ⟨hy.1, hnn y hy.1 hy.2⟩
  have h2 : mzSA st s' G' ⊆ mzSA st s G := fun y hy => by
    rw [mem_mzSA hM'] at hy; rw [mem_mzSA hM]; exact ⟨hy.1, hnn y hy.1 hy.2.1, hmz y hy.1 hy.2.1 hy.2.2⟩
  have := Finset.card_lt_card h1
  have := Finset.card_le_card h2
  omega

end mono

theorem psiDA_bound (hM : MdbLk st OS G.chains s) : psiDA st s G ≤ 2 * G.chains.flatten.length := by
  classical
  unfold psiDA
  have : mzSA st s G ⊆ nnSA G := Finset.filter_subset _ _
  have := Finset.card_le_card this
  rw [nnSA_card hM] at *
  omega

/-- A typed slot's address is a multiple of 32. -/
theorem isSlotA_al32 {kb y : U64} (hP : PlaceA th kb) (h : IsSlotA th y) : y.val % 32 = 0 := by
  have key : ∀ (p : U64) (k : ObjKindA) (i : Nat), th p = some k → 32 ∣ k.size → i * 32 + 32 ≤ k.size →
      (slotAddrA (specPtr p) (BitVec.ofNat 64 i)).val % 32 = 0 := by
    intro p k i hp hd hi
    have ha := hP.align p k hp
    have hf := hP.fit p k hp
    have hp32 : p.val % 32 = 0 := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero ha))
    have hlt : p.val + i * 32 < 2 ^ 64 := by omega
    have e : (slotAddrA (specPtr p) (BitVec.ofNat 64 i)).val = p.val + i * 32 := by
      rw [slotAddrA_sp]
      show (p.bv + BitVec.ofNat 64 i * 32#64).toNat = _
      have hp' : p.bv.toNat = p.val := rfl
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hp']
      have h32 : (32#64).toNat = 32 := rfl
      rw [h32, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i * 32 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hlt]
    rw [e]; omega
  obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := h
  · have e : (ObjKindA.cnode r).size = 2 ^ r * 32 := by
      show 2 ^ (r + 5) = _
      rw [pow_add]; norm_num
    refine key p _ i hr (e ▸ Dvd.intro_left _ rfl) ?_
    rw [e]; omega
  · refine key p _ i ht (by decide) ?_
    show i * 32 + 32 ≤ 4096
    unfold tcbSlotsA at hi; omega

/-- **The measure is below `WALK_FUEL`** (module docstring). -/
theorem muFuelA (D : DStateA st th OS s σ G) : psiDA st s G < 2 ^ 64 - 1 := by
  classical
  have h1 := psiDA_bound D.lk
  have h2 : (nnSA G).card ≤ (Finset.range (2 ^ 59)).card := by
    refine Finset.card_le_card_of_injOn (fun y => y.val / 32) (fun y _ => ?_) (fun y hy y' hy' e => ?_)
    · have : y.val < 2 ^ 64 := by have := y.hBounds; simpa using this
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    · have al : ∀ z ∈ nnSA G, z.val % 32 = 0 := fun z hz => by
        rw [mem_nnSA D.lk] at hz
        exact isSlotA_al32 D.place (D.isSlot_of hz.1 hz.2)
      have a := al y hy
      have a' := al y' hy'
      simp only at e
      exact UScalar.eq_of_val_eq (by omega)
  rw [Finset.card_range, nnSA_card D.lk] at h2
  omega

end

end

end Fl4ProofsA64.P3

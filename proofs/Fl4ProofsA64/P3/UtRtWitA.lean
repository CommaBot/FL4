/-
P3 (aarch64, A64-P3 Untyped W5): **`StateRelA` and `CapValidA` at the typed heap after a Retype** (lead 01:35Z).

* `utRt_stateRelA`: after `retype_region` (`utRetStA`) and FL4's object creation, the CSpace relation holds at
  `utRtThA`, before any cap is written: old CNodes and TCBs keep their spec object and slot words; a new CNode is the
  empty CNode over zeroed words; a new TCB is `default_tcb` over zeroed slot words.
* `utRt_capValid_growA`: caps valid before stay valid. `utRt_capValid_newA`: every new object's cap is valid, for
  every type (VSpace types have no `CapValidA` clause).
* `utRt_isSlot_growA`: old slots remain slots.

The other object kinds (endpoint, notification, reply, SC, frame, VCPU) are `other` entries with no `StateRelA`
clause; their own relations are other record fields. The cap writes that follow (`set_cap` on the untyped,
`create_cap` into the destinations) and `CdtRelA` are not composed here.

Case hypotheses: the zero words are `CrtE.zero` (CNode window) and `DbgX` (a new TCB's first 224 bytes). No named
premise.
-/
import Fl4ProofsA64.P3.UtRtThA
import Fl4ProofsA64.P3.UtRtSpecA
import Fl4ProofsA64.P3.UtObjA
import Fl4ProofsA64.P3.EmptyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

open Fl4SpecA64 Fl4Spec

section
variable {th : TypedHeapA} {dev : Bool} {nt us aligned : U64} {len : Nat}

/-- Old slots remain slots. -/
theorem utRt_isSlot_growA (hfree : ∀ p, UtNewA dev nt us aligned len p → th p = none) {y : U64}
    (h : IsSlotA th y) : IsSlotA (utRtThA th dev nt us aligned len) y := by
  obtain ⟨p, h⟩ := h
  refine ⟨p, ?_⟩
  rcases h with ⟨r, hp, rest⟩ | ⟨hp, rest⟩
  · exact Or.inl ⟨r, utRtTh_growA hfree hp, rest⟩
  · exact Or.inr ⟨utRtTh_growA hfree hp, rest⟩

/-- Caps valid before stay valid. -/
theorem utRt_capValid_growA (hfree : ∀ p, UtNewA dev nt us aligned len p → th p = none) {c : capability.Cap}
    (h : CapValidA th c) : CapValidA (utRtThA th dev nt us aligned len) c := by
  cases c
  case CNode p r g gb =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨utRtTh_growA hfree h1, h2⟩
  case Thread p => exact utRtTh_growA hfree h
  all_goals exact h

/-- Every new object's cap is valid. `hram`: CNodes and TCBs are RAM objects; `hr`: no radix-0 CNode (the decode's
checks). -/
theorem utRt_capValid_newA (hn : nt.val < 15) (hram : nt.val = 1 ∨ nt.val = 4 → dev = false)
    (hr : nt.val = 4 → us.val ≠ 0) {j : Nat} (hj : j < len) :
    CapValidA (utRtThA th dev nt us aligned len)
      (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) := by
  have new : nt.val = 1 ∨ nt.val = 4 →
      utRtThA th dev nt us aligned len (bjA aligned (zA nt.val us) j) = some (utKindA nt us) := fun h =>
    utRtTh_newA ⟨hram h, by omega, by omega, j, hj, rfl⟩
  generalize hb : bjA aligned (zA nt.val us) j = b at new ⊢
  by_cases h1 : nt.val = 1
  · have e := new (Or.inl h1)
    simp only [utKindA, h1, ite_eq_left] at e
    rw [h1]
    simpa [newCapA, CapValidA] using e
  by_cases h4 : nt.val = 4
  · have e := new (Or.inr h4)
    simp only [utKindA, h4] at e
    rw [h4]
    simp only [newCapA]
    exact ⟨by simpa using e, hr h4⟩
  generalize nt.val = n at hn h1 h4 ⊢
  interval_cases n <;> first
    | omega
    | (simp [newCapA, CapValidA])

/-- A new CNode's slot word offsets are inside its window. -/
private theorem ut_slot_valA {b : U64} {idx : List Bool} {r : Nat} (hl : idx.length = r) (hr : r ≤ 47)
    (hfit : b.val + 2 ^ (r + 5) ≤ 2 ^ 64) :
    (slotAddrA (specPtr b) (ofBl idx)).val = b.val + 32 * blvA idx ∧ 32 * blvA idx + 32 ≤ 2 ^ (r + 5) := by
  have hlt := blvA_lt idx
  rw [hl] at hlt
  have h32 : 2 ^ (r + 5) = 32 * 2 ^ r := by rw [pow_add]; omega
  have hle : 32 * blvA idx + 32 ≤ 2 ^ (r + 5) := by omega
  refine ⟨?_, hle⟩
  rw [slotAddrA_sp, ofBlA_eq (by omega)]
  show (b.bv + BitVec.ofNat 64 (blvA idx) * 32#64).toNat = _
  have h64 : 2 ^ (r + 5) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hv : b.bv.toNat = b.val := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hv,
    show (32#64 : BitVec 64).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (show blvA idx < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show blvA idx * 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The CSpace relation at the new typed heap**, after `retype_region` and the object creation. -/
theorem utRt_stateRelA {t : ApiObjectType} (htt : objTypeOfA nt.val = some t) (hus : us.val < 64)
    {mem mem' : U64 → U64} {σ : State Unit} (h : StateRelA th mem σ) {ksb : U64} (P : PlaceA th ksb)
    (hfree : ∀ j, j < len → th (bjA aligned (zA nt.val us) j) = none)
    (hbj : ∀ j, j < len → (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hal : aligned.val % 8 = 0) (hc47 : nt.val = 4 → us.val ≤ 47)
    (hkeep : ∀ y, IsSlotA th y → mem' y = mem y ∧ mem' (wa y 8#u64) = mem (wa y 8#u64))
    (hzC : nt.val = 4 → dev = false → ∀ w : U64, Aligned w → aligned.val ≤ w.val →
      w.val < aligned.val + len * 2 ^ (zA nt.val us).val → mem' w = 0#u64)
    (hzT : nt.val = 1 → dev = false → ∀ j, j < len → ∀ K : U64, K.val < 224 → K.val % 8 = 0 →
      mem' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64) :
    StateRelA (utRtThA th dev nt us aligned len) mem'
      (utRetStA t dev us.val (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) len us.val t) σ) := by
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  -- old objects are at no new address
  have oldH : ∀ p k, th p = some k →
      (utRetStA t dev us.val (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) len us.val t) σ).kheap (specPtr p) =
        σ.kheap (specPtr p) := by
    intro p k hp
    rw [utRetSt_kheapA, ite_eq_right]
    rw [utRet_addrs_memA htt hus]
    rintro ⟨j, hj, e⟩
    rw [ut_specPtr_injA e, hfree j hj] at hp
    cases hp
  have newH : ∀ j, j < len →
      (utRetStA t dev us.val (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) len us.val t) σ).kheap
        (specPtr (bjA aligned (zA nt.val us) j)) = some (defaultObject t dev us.val σ.curDomain) := by
    intro j hj
    rw [utRetSt_kheapA, ite_eq_left ((utRet_addrs_memA htt hus).2 ⟨j, hj, rfl⟩)]
  -- an old slot relation is kept
  have slot : ∀ y, IsSlotA th y → ∀ oc, SlotRelA mem y oc → SlotRelA mem' y oc := by
    intro y hy oc ⟨ac, e, hr⟩
    obtain ⟨k0, k8⟩ := hkeep y hy
    refine ⟨ac, e, ?_⟩
    have : capAtA mem' y = capAtA mem y := by unfold capAtA; rw [k0, k8]
    rw [this]; exact hr
  refine ⟨fun p r hp => ?_, fun q hq => ?_⟩
  · rcases utRtTh_splitA hp with ⟨-, old⟩ | ⟨⟨hd, h0, -, j, hj, rfl⟩, hk⟩
    · obtain ⟨cs, hk, hwf, hs⟩ := h.cnode p r old
      refine ⟨cs, (oldH p _ old).trans hk, hwf, fun idx hl => slot _ ?_ _ (hs idx hl)⟩
      refine ⟨p, Or.inl ⟨r, old, blvA idx, hl ▸ blvA_lt idx, ?_⟩⟩
      have hr64 : idx.length ≤ 64 := by
        have h1 := P.fit p _ old
        simp only [ObjKindA.size] at h1
        have h2 : 2 ^ (r + 5) ≤ 2 ^ 64 := by omega
        have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2
        omega
      rw [ofBlA_eq hr64]
    · unfold utKindA at hk
      split_ifs at hk with h1 h4
      cases hk
      have ht : t = .capTableObject := (objTypeOfA_some htt us.val).2.2.2.2.1.2 h4
      have h47 := hc47 h4
      obtain ⟨hv, hfit⟩ := hbj j hj
      have ez : (zA nt.val us).val = us.val + 5 := by
        rw [zA_valA nt us hn hus]; simp [zOfA, h4, Nat.add_comm]
      have hz : ∀ idx : List Bool, idx.length = us.val →
          mem' (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (ofBl idx)) = 0#u64 ∧
          mem' (wa (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (ofBl idx)) 8#u64) = 0#u64 := by
        intro idx hl
        obtain ⟨sv, sle⟩ := ut_slot_valA (b := bjA aligned (zA nt.val us) j) hl h47
          (by rw [hv, ← ez]; exact hfit)
        have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ len * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at h1'
        rw [← ez] at sle
        have h8 : (wa (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (ofBl idx)) 8#u64).val =
            (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (ofBl idx)).val + 8 := by
          rw [wa_val]
          have : (8#u64 : U64).val = 8 := by simp
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have h32 : 2 ^ (zA nt.val us).val % 32 = 0 := by
          rw [ez, pow_add]; omega
        have hal8 : (bjA aligned (zA nt.val us) j).val % 8 = 0 := by
          have : j * 2 ^ (zA nt.val us).val % 8 = 0 := by
            have : 8 ∣ 2 ^ (zA nt.val us).val := Nat.dvd_of_mod_eq_zero (by omega)
            exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left this _)
          omega
        constructor
        · exact hzC h4 hd _ (by show _ % 8 = 0; omega) (by omega) (by omega)
        · exact hzC h4 hd _ (by show _ % 8 = 0; omega) (by omega) (by omega)
      obtain ⟨hwf, hs⟩ := ut_cnodeSlotsA mem' (bjA aligned (zA nt.val us) j) us.val hz
      refine ⟨emptyCnode us.val, ?_, hwf, hs⟩
      rw [newH j hj, ht]; rfl
  · rcases utRtTh_splitA hq with ⟨-, old⟩ | ⟨⟨hd, h0, -, j, hj, rfl⟩, hk⟩
    · obtain ⟨x, hk, hs⟩ := h.tcb q old
      exact ⟨x, (oldH q _ old).trans hk, fun i hi => slot _ ⟨q, Or.inr ⟨old, i, hi, rfl⟩⟩ _ (hs i hi)⟩
    · have h1 : nt.val = 1 := by
        unfold utKindA at hk
        split_ifs at hk with h1 h4
        exact h1
      have ht : t = .tcbObject := by
        rw [h1] at htt
        simpa [objTypeOfA] using htt.symm
      refine ⟨defaultTcb σ.curDomain, by rw [newH j hj, ht]; rfl, fun i hi => ?_⟩
      have hi7 : i < 7 := hi
      obtain ⟨hv, hfit⟩ := hbj j hj
      have ez : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
      have e12 : 2 ^ (zA nt.val us).val = 4096 := by rw [ez]; norm_num
      have K : ∀ o : Nat, o < 224 → o % 8 = 0 → mem' (wa (bjA aligned (zA nt.val us) j)
          ⟨BitVec.ofNat 64 o⟩) = 0#u64 := by
        intro o ho h8
        have ev : (⟨BitVec.ofNat 64 o⟩ : U64).val = o := by
          show (BitVec.ofNat 64 o).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hzT h1 hd j hj _ (by rw [ev]; exact ho) (by rw [ev]; exact h8)
      have ea : ∀ o : Nat, (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i) =
          wa (bjA aligned (zA nt.val us) j) ⟨BitVec.ofNat 64 (32 * i)⟩) ∧
          (wa (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i)) 8#u64 =
            wa (bjA aligned (zA nt.val us) j) ⟨BitVec.ofNat 64 (32 * i + 8)⟩) := by
        intro _
        have base : slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i) =
            wa (bjA aligned (zA nt.val us) j) ⟨BitVec.ofNat 64 (32 * i)⟩ := by
          rw [slotAddrA_sp]
          apply UScalar.eq_of_val_eq
          rw [wa_val]
          show ((bjA aligned (zA nt.val us) j).bv + BitVec.ofNat 64 i * 32#64).toNat =
            ((bjA aligned (zA nt.val us) j).val + (BitVec.ofNat 64 (32 * i)).toNat) % 2 ^ 64
          have hb : (bjA aligned (zA nt.val us) j).bv.toNat = (bjA aligned (zA nt.val us) j).val := rfl
          rw [BitVec.toNat_add, BitVec.toNat_mul, hb]
          have e1 : (BitVec.ofNat 64 i).toNat = i := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have e2 : (BitVec.ofNat 64 (32 * i)).toNat = 32 * i := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have e3 : (32#64 : BitVec 64).toNat = 32 := rfl
          rw [e1, e2, e3, Nat.mod_eq_of_lt (show i * 32 < 2 ^ 64 by omega), Nat.mul_comm i 32]
        refine ⟨base, ?_⟩
        rw [base]
        apply UScalar.eq_of_val_eq
        have ev : ∀ o : Nat, o < 4096 → (wa (bjA aligned (zA nt.val us) j) ⟨BitVec.ofNat 64 o⟩).val =
            (bjA aligned (zA nt.val us) j).val + o := by
          intro o ho
          have e1 : (⟨BitVec.ofNat 64 o⟩ : U64).val = o := by
            show (BitVec.ofNat 64 o).toNat = _
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [wa_val, e1]
          exact Nat.mod_eq_of_lt (by omega)
        rw [wa_val, ev _ (by omega), ev _ (by omega)]
        have : (8#u64 : U64).val = 8 := by simp
        rw [this]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have z0 : mem' (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i)) = 0#u64 := by
        rw [(ea 0).1]; exact K _ (by omega) (by omega)
      have z8 : mem' (wa (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i)) 8#u64) =
          0#u64 := by rw [(ea 0).2]; exact K _ (by omega) (by omega)
      refine ⟨.nullCap, ?_, ?_⟩
      · interval_cases i <;> rfl
      · rw [ut_capAt_zeroA mem' _ z0 z8]; exact CapRelA.null

end

end

end Fl4ProofsA64.P3

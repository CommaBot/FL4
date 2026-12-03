/-
P3 (aarch64, A64-P3 Untyped W1a): **spec-side facts of the untyped decode** (`Fl4SpecA64.Decode`,
`Ext/TcbSize`, `Ext/UntypedVirt`; x86 `P3/UntypedSpec`, spec half).

* **`objTypeOfA` / `zOfA`**: FL4's object type numbers 0..14 (`fl4_abi::consts::object`) as the spec's types, and
  the size in bits FL4's `object_size` gives, which is `fl4ObjBitsApi` (`objTypeOfA_some`).
* **`fl4DataToObjType_runA`**, **`mapMEx_ensureEmpty_runA`**, **`constOnFailure_runA`**: the decode's pieces with one,
  state-preserving outcome.
* **`alignUp_shiftA`**: `align_up` commutes with the pointer shift `pptrShiftA = 2^47 + 2^39` up to size 39
  (contract finding F2; J4 `UtBlk39A` supplies the bound).

No named premise. New definitions and lemmas only.
-/
import Fl4ProofsA64.P3.LookupA
import Fl4ProofsA64.P3.CnodeSpecA

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## Object types -/

/-- FL4's object type number as the spec's type. -/
def objTypeOfA (n : Nat) : Option ApiObjectType :=
  if n = 0 then some .untyped else if n = 1 then some .tcbObject
  else if n = 2 then some .endpointObject else if n = 3 then some .notificationObject
  else if n = 4 then some .capTableObject else if n = 5 then some .schedContextObject
  else if n = 6 then some .replyObject
  else if n = 13 then some (.archObject (.ext .stage2VSpaceObj))
  else if n = 14 then some (.archObject (.ext .highVSpaceObj))
  else (archDataToObjType (n - 7)).map .archObject

/-- The size in bits of an object of type number `n` and user size `us`. -/
def zOfA (n us : Nat) : Nat :=
  if n = 0 ∨ n = 5 then us else if n = 1 then 12 else if n = 2 then 4 else if n = 3 then 6
  else if n = 4 then 5 + us else if n = 6 then 5 else if n = 7 then 30 else if n = 10 then 21
  else if n = 13 ∨ n = 14 then 13 else 12

theorem objTypeOfA_none (n : Nat) : objTypeOfA n = none ↔ 15 ≤ n := by
  constructor
  · intro h
    by_contra hn
    unfold objTypeOfA archDataToObjType at h
    interval_cases n <;> simp at h
  · intro h
    unfold objTypeOfA archDataToObjType
    simp only [show ¬ n = 0 by omega, show ¬ n = 1 by omega, show ¬ n = 2 by omega, show ¬ n = 3 by omega,
      show ¬ n = 4 by omega, show ¬ n = 5 by omega, show ¬ n = 6 by omega, show ¬ n = 13 by omega,
      show ¬ n = 14 by omega, show ¬ n - 7 = 0 by omega, show ¬ n - 7 = 1 by omega, show ¬ n - 7 = 2 by omega,
      show ¬ n - 7 = 3 by omega, show ¬ n - 7 = 4 by omega, show ¬ n - 7 = 5 by omega, ↓reduceIte,
      Option.map_none]

/-- The facts the decode reads about a type. -/
theorem objTypeOfA_some {n : Nat} {t : ApiObjectType} (h : objTypeOfA n = some t) (us : Nat) :
    n < 15 ∧ fl4ObjBitsApi t us = zOfA n us ∧ (isFrameType t = true ↔ n = 7 ∨ n = 9 ∨ n = 10) ∧
      (t = .untyped ↔ n = 0) ∧ (t = .capTableObject ↔ n = 4) ∧ (t = .schedContextObject ↔ n = 5) := by
  have hn : n < 15 := by
    by_contra hc; have := (objTypeOfA_none n).2 (by omega); rw [this] at h; cases h
  refine ⟨hn, ?_⟩
  unfold objTypeOfA archDataToObjType at h
  interval_cases n <;> simp at h <;> subst h <;>
    simp [fl4ObjBitsApi, fl4TcbBits, objBitsApi, zOfA, objBits, archKobjSize, defaultArchObject,
      ExtAObjectType.defaultObject, ExtArchObj.objSize, extObjBits, pageBitsForSize, tableSize, ptTranslationBits, config_ARM_PA_SIZE_BITS_40,
      pteBits, wordSizeBits, pageBits, vcpuBits, isFrameType, archIsFrameType, slotBits,
      endpointBits, ntfnBits, replyBits]; (try omega)

section
variable {Z : Type} [StateExt Z]

set_option linter.unusedSectionVars false in
/-- `data_to_obj_type` with FL4's types: one outcome, the state kept. -/
theorem fl4DataToObjType_runA (x : Data) (σ : State Z) :
    (fl4DataToObjType (Z := Z) x).run σ =
      ({(match objTypeOfA x.toNat with | some t => .ok t | none => .error (.invalidArgument 0), σ)}, False) := by
  unfold fl4DataToObjType dataToObjType objTypeOfA
  simp only [ExtAObjectType.num, NonDetE.returnOk, ndE_pure_bindA, dataToNat, unat]
  by_cases h13 : x.toNat = 13
  · simp [h13]
  by_cases h14 : x.toNat = 14
  · simp [h14]
  simp only [h13, h14, ↓reduceIte]
  split_ifs <;> try rfl
  cases h : archDataToObjType (x.toNat - 7) <;> rfl

/-! ## The window and the reset flag -/

set_option linter.unusedSectionVars false in
/-- `mapME_x ensure_empty` over slots whose caps are known. -/
theorem mapMEx_ensureEmpty_runA (σ : State Z) (caps : CslotPtr → Cap) :
    ∀ (slots : List CslotPtr), (∀ sl ∈ slots, getCap (Z := Z) sl σ = ({(caps sl, σ)}, False)) →
    (NonDetE.mapMEx (ensureEmpty (Z := Z)) slots).run σ =
      ({(if ∀ sl ∈ slots, caps sl = .nullCap then .ok () else .error .deleteFirst, σ)}, False)
  | [], _ => by simp [NonDetE.mapMEx]
  | sl :: rest, h => by
    unfold NonDetE.mapMEx
    have h1 : (ensureEmpty (Z := Z) sl).run σ =
        ({(if caps sl = .nullCap then .ok () else .error .deleteFirst, σ)}, False) := by
      unfold ensureEmpty
      rw [run_bind_okA (run_liftEA (h sl (by simp)))]
      by_cases hn : caps sl = .nullCap
      · simp only [NonDetE.whenE, hn, ne_eq, not_true_eq_false, ↓reduceIte]; rfl
      · simp only [NonDetE.whenE, hn, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
    by_cases hn : caps sl = .nullCap
    · rw [ite_eq_left hn] at h1
      rw [run_bind_okA h1, mapMEx_ensureEmpty_runA σ caps rest (fun x hx => h x (by simp [hx]))]
      simp [hn]
    · rw [ite_eq_right hn] at h1
      rw [run_bind_errorA h1]
      simp [hn]

set_option linter.unusedSectionVars false in
theorem ensureNoChildren_run_utA (σ : State Z) (sl : CslotPtr) :
    (ensureNoChildren (Z := Z) sl).run σ =
      ({(if ∃ c, σ.cdt c = some sl then .error .revokeFirst else .ok (), σ)}, False) := by
  unfold ensureNoChildren NonDetE.whenE
  rw [run_bind_okA (run_liftEA (m := NonDet.gets _) rfl)]
  by_cases h : ∃ c, σ.cdt c = some sl
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- The decode's reset flag: whether the untyped has no children. -/
theorem constOnFailure_runA (σ : State Z) (sl : CslotPtr) :
    constOnFailure (Z := Z) false (do ensureNoChildren sl; NonDetE.returnOk true : SEMonad Z Bool) σ =
      ({(decide (¬ ∃ x, σ.cdt x = some sl), σ)}, False) := by
  unfold constOnFailure NonDetE.catch
  have h := ensureNoChildren_run_utA σ sl
  by_cases hx : ∃ x, σ.cdt x = some sl
  · rw [ite_eq_left hx] at h
    have e : (do ensureNoChildren sl; NonDetE.returnOk true : SEMonad Z Bool).run σ =
        ({(.error .revokeFirst, σ)}, False) := run_bind_errorA h _
    refine (nd_bind_singleA' e _).trans ?_
    simp [hx]; rfl
  · rw [ite_eq_right hx] at h
    have e : (do ensureNoChildren sl; NonDetE.returnOk true : SEMonad Z Bool).run σ =
        ({(.ok true, σ)}, False) := by rw [run_bind_okA h]; rfl
    refine (nd_bind_singleA' e _).trans ?_
    simp [hx]; rfl

end

/-! ## Alignment across the pointer shift -/

theorem and_lowmaskA (x : BitVec 64) (z : Nat) (hz : z < 64) :
    (x &&& (BitVec.ofNat 64 (2 ^ z) - 1)).toNat = x.toNat % 2 ^ z := by
  have hp : 2 ^ z < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hz
  have h1 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  have hm : (BitVec.ofNat 64 (2 ^ z) - 1 : BitVec 64).toNat = 2 ^ z - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    show (2 ^ 64 - 1 + 2 ^ z) % 2 ^ 64 = 2 ^ z - 1
    omega
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem and_not_eq_subA (x m : BitVec 64) : x &&& ~~~m = x - (x &&& m) := by
  have h : (x &&& ~~~m) + (x &&& m) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases x[i] <;> cases m[i] <;> rfl
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases x[i] <;> cases m[i] <;> rfl
  exact (BitVec.eq_sub_iff_add_eq).2 h

theorem bv_add_sub_swapA (a b c : BitVec 64) : a + b - c = a - c + b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem bv_add_swapA (a b c : BitVec 64) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b, ← BitVec.add_assoc]

/-- Rounding down to `2^z` commutes with adding a multiple of `2^z`. -/
theorem and_not_add_shiftA (y S : BitVec 64) (z : Nat) (hz : z < 64) (hS : S.toNat % 2 ^ z = 0) :
    (y + S) &&& ~~~(BitVec.ofNat 64 (2 ^ z) - 1) = (y &&& ~~~(BitVec.ofNat 64 (2 ^ z) - 1)) + S := by
  have hm : (y + S) &&& (BitVec.ofNat 64 (2 ^ z) - 1) = y &&& (BitVec.ofNat 64 (2 ^ z) - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hd : 2 ^ z ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (Nat.le_of_lt hz)
    rw [and_lowmaskA _ z hz, and_lowmaskA _ z hz, BitVec.toNat_add, Nat.mod_mod_of_dvd _ hd, Nat.add_mod, hS,
      Nat.add_zero, Nat.mod_mod]
  rw [and_not_eq_subA, and_not_eq_subA y, hm]
  exact bv_add_sub_swapA _ _ _

/-- **`align_up` commutes with the pointer shift up to size 39** (F2). -/
theorem alignUp_shiftA (x : BitVec 64) (z : Nat) (hz : z ≤ 39) :
    Fl4SpecA64.alignUp (x + pptrShiftA) z = Fl4SpecA64.alignUp x z + pptrShiftA := by
  unfold Fl4SpecA64.alignUp
  have hS : pptrShiftA.toNat % 2 ^ z = 0 := by
    have h39 : 2 ^ 39 ∣ pptrShiftA.toNat := by rw [pptrShiftA_eq]; decide
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hz) h39)
  rw [show x + pptrShiftA + BitVec.ofNat 64 (2 ^ z) - 1 = (x + BitVec.ofNat 64 (2 ^ z) - 1) + pptrShiftA by
    rw [bv_add_swapA x, bv_add_sub_swapA]]
  exact and_not_add_shiftA _ _ z (by omega) hS

end

end Fl4ProofsA64.P3

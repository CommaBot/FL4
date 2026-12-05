/-
P3 (aarch64, A64-P3 Untyped W1b): **`untyped::decode` against `fl4DecodeUntypedInvocationVirt`**
(`crates/fl4-core/src/untyped.rs`; x86 `P3/UntypedDecode`).

* **`retype_size_casesA`**, **`retype_dest_*A`**, **`ensure_empty_slots_eqA`**, **`align_up_eqA`**: FL4's helpers in
  closed form.
* **`window_empty_runA`**: the spec's `ensure_empty` over the retype window, against FL4's slots.
* **`ut_labelA`**: `hlbl` holds at the label word `fl4DecodeInvocation` passes (`specLabelWord (fl4LabelOf lbl)`).
* **`UtCtxA`**: what the decode has established when it calls `retype`.
* **`untyped_decode_refinesA`**, in continuation form: an error leaves both states unchanged with the related spec
  error; otherwise the spec decodes an invocation and the hypothesis `Q` speaks of `set_thread_state Restart` followed
  by `untyped::retype`.

Premises: `A64FrameMasks` [P] (no shared frames, so `UntypedRetypeShared` is `IllegalOperation`), the virtualization
agreement [P] (`hvirt`), `retypeFanOutLimit = 256` [P] (`hfan`), `size_bits ≤ 39` [J] (`hsb`, from J4 `UtBlk39A`).
`hfi` (the free index is within the block) is A64 P1's `UtRV.utv` at the entry. The rest are decode-site facts, as `decInv_asidControl_all_jA` reads them. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.UtSpecA
import Fl4ProofsA64.P3.VsTopPtA
import Fl4ProofsA64.P3.NoChildA
import Fl4ProofsA64.P3.CnodeCopyA
import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P1.MdbSysZ
import Fl4ProofsA64.P1.MdbTreeL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Pure helpers -/

theorem zA_valA (nt us : U64) (hn : nt.val < 15) (hus : us.val < 64) : (zA nt.val us).val = zOfA nt.val us.val := by
  have h4 : (wa us 5#u64).val = 5 + us.val := by
    rw [wa_valP]
    have : (5#u64 : U64).val = 5 := rfl
    omega
  unfold zA zOfA
  generalize nt.val = n at hn ⊢
  interval_cases n <;> simp [h4]

/-- `retype_size` in closed form. -/
theorem retype_size_casesA (nt us : U64) :
    untyped.retype_size nt us = ok (
      if 15 ≤ nt.val then .Err (.Sys (.InvalidArgument 0#u64))
      else if 64 ≤ us.val ∨ 47 < zOfA nt.val us.val then .Err (.Sys (.RangeError 0#u64 47#u64))
      else if nt.val = 4 ∧ us.val = 0 then .Err (.Sys (.InvalidArgument 1#u64))
      else if nt.val = 0 ∧ us.val < 4 then .Err (.Sys (.InvalidArgument 1#u64))
      else if nt.val = 5 ∧ us.val < 7 then .Err (.Sys (.InvalidArgument 1#u64))
      else .Ok (zA nt.val us)) := by
  have hC : (fl4_abi.consts.object.Count).val = 15 := by simp [fl4_abi.consts.object.Count]
  unfold untyped.retype_size
  by_cases h15 : 15 ≤ nt.val
  · have : nt >= fl4_abi.consts.object.Count := by
      show (fl4_abi.consts.object.Count).val ≤ nt.val
      omega
    rw [ite_eq_left this, ite_eq_left h15]; rfl
  have hge : ¬ nt >= fl4_abi.consts.object.Count := by
    show ¬ (fl4_abi.consts.object.Count).val ≤ nt.val
    omega
  have hn : nt.val < 15 := by omega
  rw [ite_eq_right hge, ite_eq_right h15, object_size_eqA nt us hn, bind_ok]
  dsimp only
  have hM : fl4_abi.consts.bits.MAX_UNTYPED = 47#u64 := by simp [fl4_abi.consts.bits.MAX_UNTYPED]
  by_cases hu : 64 ≤ us.val
  · have : us >= 64#u64 := by scalar_tac
    rw [ite_eq_left this, ite_eq_left (Or.inl hu), hM]; rfl
  have hu' : ¬ us >= 64#u64 := by scalar_tac
  have hz := zA_valA nt us hn (by omega)
  rw [ite_eq_right hu']
  by_cases hz47 : 47 < zOfA nt.val us.val
  · have : zA nt.val us > fl4_abi.consts.bits.MAX_UNTYPED := by rw [hM]; scalar_tac
    rw [ite_eq_left this, ite_eq_left (Or.inr hz47), hM]; rfl
  have hz' : ¬ zA nt.val us > fl4_abi.consts.bits.MAX_UNTYPED := by rw [hM]; scalar_tac
  rw [ite_eq_right hz', ite_eq_right (not_or.2 ⟨hu, hz47⟩)]
  have eC : nt = fl4_abi.consts.object.CapTable ↔ nt.val = 4 := by
    rw [u64_eq_iffA]; simp [fl4_abi.consts.object.CapTable]
  have eU : nt = fl4_abi.consts.object.Untyped ↔ nt.val = 0 := by
    rw [u64_eq_iffA]; simp [fl4_abi.consts.object.Untyped]
  have eS : nt = fl4_abi.consts.object.SchedContext ↔ nt.val = 5 := by
    rw [u64_eq_iffA]; simp [fl4_abi.consts.object.SchedContext]
  have u0 : us = 0#u64 ↔ us.val = 0 := by rw [u64_eq_iffA]; simp
  have u4 : us < fl4_abi.consts.bits.MIN_UNTYPED ↔ us.val < 4 := by
    show us.val < (fl4_abi.consts.bits.MIN_UNTYPED).val ↔ _
    simp [fl4_abi.consts.bits.MIN_UNTYPED]
  have u7 : us < fl4_abi.consts.bits.MIN_SCHED_CONTEXT ↔ us.val < 7 := by
    show us.val < (fl4_abi.consts.bits.MIN_SCHED_CONTEXT).val ↔ _
    simp [fl4_abi.consts.bits.MIN_SCHED_CONTEXT]
  simp only [eC, eU, eS, u0, u4, u7, error.invalid_arg]
  by_cases c4 : nt.val = 4
  · have c0 : ¬ nt.val = 0 := by omega
    have c5 : ¬ nt.val = 5 := by omega
    by_cases hus0 : us.val = 0
    · simp [c4, hus0]
    · simp [c4, hus0]
  by_cases c0 : nt.val = 0
  · have c5 : ¬ nt.val = 5 := by omega
    by_cases hus4 : us.val < 4
    · simp [c0, hus4]
    · simp [c0, hus4]
  by_cases c5 : nt.val = 5
  · by_cases hus7 : us.val < 7
    · simp [c5, hus7]
    · simp [c5, hus7]
  simp [c4, c0, c5]

theorem align_up_eqA (v z : U64) (hz : z.val < 64) :
    untyped.align_up v z = ok ⟨Fl4SpecA64.alignUp v.bv z.val⟩ := by
  obtain ⟨i1, e1, hi1⟩ := spec_exists_dut (shl1_val hz)
  have h63 : (z &&& 63#u64).val = z.val := by
    have : (z &&& 63#u64).val = z.val % 64 := by simp; exact Nat.and_two_pow_sub_one_eq_mod z.val 6
    omega
  have e1' : i1.bv = BitVec.ofNat 64 (2 ^ z.val) := by
    apply BitVec.eq_of_toNat_eq
    show i1.val = _
    rw [hi1]
    have : 2 ^ z.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hz
    exact (Nat.mod_eq_of_lt this).symm
  unfold untyped.align_up
  simp only [lift, bind_ok]
  rw [e1, bind_ok]
  congr 1
  rw [UScalar.eq_equiv_bv_eq]
  simp only [UScalar.bv_and, UScalar.bv_not, core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_sub_bv_eq, e1',
    Fl4SpecA64.alignUp]
  congr 1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- `retype_dest`'s range checks on a CNode of radix `r` (below 64). -/
def destResA (ptr : U64) (r : Nat) (off win : U64) : core.result.Result U64 error.Exc :=
  if off.val > 2 ^ r - 1 then .Err (.Sys (.RangeError 0#u64 ⟨BitVec.ofNat 64 (2 ^ r - 1)⟩))
  else if win.val < 1 ∨ win.val > 256 then .Err (.Sys (.RangeError 1#u64 256#u64))
  else if win.val > 2 ^ r - off.val then .Err (.Sys (.RangeError 1#u64 ⟨BitVec.ofNat 64 (2 ^ r - off.val)⟩))
  else .Ok ptr

/-- `retype_dest` after reading the node cap. -/
def tailOfA (dep off win : U64) : capability.Cap → core.result.Result U64 error.Exc
  | .CNode ptr r _ _ => destResA ptr r.val off win
  | _ => .Err (.Sys (.FailedLookup false (.MissingCapability dep)))

theorem u64_ofNat_eqA (x : U64) (n : Nat) (h : x.val = n) : x = ⟨BitVec.ofNat 64 n⟩ := by
  apply UScalar.eq_of_val_eq
  have : x.val < 2 ^ 64 := by have := x.hBounds; simpa [U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits] using this
  show x.val = (BitVec.ofNat 64 n).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem cnode_tailA (dep off win : U64) (c : capability.Cap) (hc : CapWfA c) :
    (do
      let o ← untyped.cnode_of c
      match o with
      | none =>
        ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup
          false (error.LookupFault.MissingCapability dep))))
      | some x =>
        let (dest, radix) := x
        let i ← lift (radix &&& 63#u64)
        let node_size ← 1#u64 <<< i
        let i1 ← lift (core.num.U64.wrapping_sub node_size 1#u64)
        if off > i1
        then
          let i2 ← lift (core.num.U64.wrapping_sub node_size 1#u64)
          error.range Std.U64 0#u64 i2
        else
          if win < 1#u64
          then error.range Std.U64 1#u64 untyped.RETYPE_FAN_OUT_LIMIT
          else
            if win > untyped.RETYPE_FAN_OUT_LIMIT
            then error.range Std.U64 1#u64 untyped.RETYPE_FAN_OUT_LIMIT
            else
              let i2 ← lift (core.num.U64.wrapping_sub node_size off)
              if win > i2
              then
                let i3 ← lift (core.num.U64.wrapping_sub node_size off)
                error.range Std.U64 1#u64 i3
              else ok (core.result.Result.Ok dest) : Result (core.result.Result U64 error.Exc)) =
      ok (tailOfA dep off win c) := by
  cases c <;> try (simp only [untyped.cnode_of, bind_ok]; rfl)
  case CNode ptr r gs g =>
  have hr : r.val < 64 := hc.1
  have h63 : (r &&& 63#u64).val = r.val := by
    have : (r &&& 63#u64).val = r.val % 64 := by simp; exact Nat.and_two_pow_sub_one_eq_mod r.val 6
    omega
  simp only [untyped.cnode_of, lift, bind_ok, uncurry_apply_pair]
  have hp : 2 ^ r.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hr
  have hp1 : 1 ≤ 2 ^ r.val := Nat.one_le_two_pow
  obtain ⟨ns, ens, hns⟩ := spec_exists_dut (shl1_val (x := r) hr)
  rw [ens, bind_ok]
  have hs1 : (core.num.U64.wrapping_sub ns 1#u64).val = 2 ^ r.val - 1 := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits, hns]; omega
  have hso : off.val ≤ 2 ^ r.val → (core.num.U64.wrapping_sub ns off).val = 2 ^ r.val - off.val := by
    intro h
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits, hns]; omega
  simp only [tailOfA, destResA, untyped.RETYPE_FAN_OUT_LIMIT, error.range]
  by_cases c1 : off.val > 2 ^ r.val - 1
  · have : off > core.num.U64.wrapping_sub ns 1#u64 := by scalar_tac
    simp only [this, ↓reduceIte, c1]
    rw [← u64_ofNat_eqA _ _ hs1]
  have : ¬ off > core.num.U64.wrapping_sub ns 1#u64 := by scalar_tac
  simp only [this, ↓reduceIte, c1]
  have hso' := hso (by omega)
  by_cases c2 : win.val < 1
  · have : win < 1#u64 := by scalar_tac
    simp [this, c2]
  have : ¬ win < 1#u64 := by scalar_tac
  simp only [this, ↓reduceIte, c2, false_or]
  by_cases c3 : win.val > 256
  · have : win > 256#u64 := by scalar_tac
    simp [this, c3]
  have : ¬ win > 256#u64 := by scalar_tac
  simp only [this, ↓reduceIte, c3]
  by_cases c4 : win.val > 2 ^ r.val - off.val
  · have : win > core.num.U64.wrapping_sub ns off := by scalar_tac
    simp only [this, ↓reduceIte, c4]
    rw [← u64_ofNat_eqA _ _ hso']
  have : ¬ win > core.num.U64.wrapping_sub ns off := by scalar_tac
  simp only [this, ↓reduceIte, c4]

/-! ## The label -/

set_option maxRecDepth 8000 in
theorem labNA_retypeA : ∀ n, n < 74 →
    (labNA n = .spec (.genInvocationLabel .untypedRetype) ↔ n = 1) := by
  decide

theorem genInvocationType_retype_utA (l : Fl4SpecA64.Fl4Label) :
    Fl4SpecA64.genInvocationType (Fl4SpecA64.specLabelWord l) = .untypedRetype ↔
      l = .spec (.genInvocationLabel .untypedRetype) := by
  cases l with
  | spec y =>
    have e : Fl4SpecA64.invocationType (Fl4SpecA64.specLabelWord (.spec y)) = y := invocationType_fromEnumA y
    unfold Fl4SpecA64.genInvocationType
    rw [e]
    cases y with
    | genInvocationLabel g => simp
    | archInvocationLabel x => simp
  | ext x =>
    have h0 : Fl4SpecA64.specLabelWord (.ext x) =
        BitVec.ofNat 64 (Fl4SpecA64.InvocationLabel.genInvocationLabel .invalidInvocation).fromEnum := by
      show (0 : Fl4SpecA64.Data) = _; decide
    unfold Fl4SpecA64.genInvocationType
    rw [h0, invocationType_fromEnumA]
    simp

/-- **The decode's label hypothesis** at the word `fl4DecodeInvocation` passes on. -/
theorem ut_labelA (lbl : U64) :
    Fl4SpecA64.genInvocationType (Fl4SpecA64.specLabelWord (Fl4SpecA64.fl4LabelOf lbl.bv)) = .untypedRetype ↔
      lbl = fl4_abi.label.UntypedRetype := by
  rw [genInvocationType_retype_utA, fl4LabelOf_bvA, u64_eq_iffA,
    Fl4ProofsA64.P0.Consts.fl4_abi.label.UntypedRetype.val_eq]
  by_cases h : lbl.val < 74
  · exact labNA_retypeA _ h
  · rw [labNA_geA (by omega)]
    constructor
    · intro e; cases e
    · intro e; omega

/-! ## The window -/

/-- The slots of a retype window, as the spec lists them. -/
def windowSlotsA (dest : U64) (r off win : Nat) : List Fl4SpecA64.CslotPtr :=
  (List.range' off win).map fun i => (specPtr dest, Fl4SpecA64.natToCref r i)

theorem natToCref_utA (r n : Nat) (hr : r ≤ 64) : Fl4SpecA64.natToCref r n = bitsOfA (n % 2 ^ 64) r := by
  unfold Fl4SpecA64.natToCref Fl4SpecA64.wordBits
  rw [toBl_dropA _ r hr, BitVec.toNat_ofNat]

theorem natToCref_length_utA (r n : Nat) (hr : r ≤ 64) : (Fl4SpecA64.natToCref r n).length = r := by
  rw [natToCref_utA r n hr]; simp

/-- Slot `i` of a CNode of radix `r` is at FL4's `Slot::index`. -/
theorem cslotAddr_windowA (dest : U64) (r : Nat) (hr : r ≤ 64) (i : Nat) (hi : i < 2 ^ r) :
    cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r i) = slotAddrA (specPtr dest) (BitVec.ofNat 64 i) := by
  have h64 : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) hr)
  have hof : Fl4SpecA64.ofBl (Fl4SpecA64.natToCref r i) = BitVec.ofNat 64 i := by
    rw [natToCref_utA r i hr, ofBl_bitsOfA _ r hr, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hi]
  unfold cslotAddrA; dsimp only; rw [hof]

/-- A related cap is null exactly when the spec's is. -/
theorem capRel_null_utA {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : CapRelA c a) :
    c = .Null ↔ a = .nullCap := by
  obtain ⟨hwf, he⟩ := h
  rcases CapEqA.eq_or_pt he with h | ⟨p', asid', va', h⟩
  · rw [h]; exact (absA_null_iff hwf).symm
  · constructor
    · rintro rfl
      have : Fl4SpecA64.Cap.nullCap = a := he
      exact this.symm
    · intro hn; rw [hn] at h; cases h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `retype_dest`, depth 0: the checks on the root cap. -/
theorem retype_dest_zeroA (s : S) (x0 idx off win : U64) (hw : CapWfA (capA st s x0)) :
    untyped.retype_dest st s x0 idx 0#u64 off win = ok (tailOfA 0#u64 off win (capA st s x0)) := by
  unfold untyped.retype_dest
  simp only [↓reduceIte, capA_eq, bind_ok]
  exact cnode_tailA _ _ _ _ hw

/-- `retype_dest`, depth not 0, the lookup finds slot `v`. -/
theorem retype_dest_okA (s : S) (x0 idx dep off win : U64) (h0 : dep ≠ 0#u64) (v : U64)
    (hl : cspace.lookup_target_slot st s (capA st s x0) idx dep = ok (.Ok v)) (hw : CapWfA (capA st s v)) :
    untyped.retype_dest st s x0 idx dep off win = ok (tailOfA dep off win (capA st s v)) := by
  unfold untyped.retype_dest
  simp only [h0, ↓reduceIte, capA_eq, hl, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact cnode_tailA _ _ _ _ hw

/-- `retype_dest`, depth not 0, the lookup fails with `e`. -/
theorem retype_dest_errA (s : S) (x0 idx dep off win : U64) (h0 : dep ≠ 0#u64) (e : error.Exc)
    (hl : cspace.lookup_target_slot st s (capA st s x0) idx dep = ok (.Err e)) :
    untyped.retype_dest st s x0 idx dep off win = ok (.Err e) := by
  unfold untyped.retype_dest
  simp only [h0, ↓reduceIte, capA_eq, hl, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

/-- `ensure_empty_slots cnode from to`: `Ok` iff every slot of the range is null, else `DeleteFirst`. -/
theorem ensure_empty_slots_eqA (s : S) (cnode fr tp : U64) (hle : fr.val ≤ tp.val) :
    untyped.ensure_empty_slots st s cnode fr tp = ok
      (if ∀ i : Nat, fr.val ≤ i → i < tp.val → capA st s (slotAddrA (specPtr cnode) (BitVec.ofNat 64 i)) = .Null
       then .Ok () else .Err (.Sys .DeleteFirst)) := by
  unfold untyped.ensure_empty_slots untyped.ensure_empty_slots_loop
  let P : Nat → Prop := fun i => ∀ j : Nat, fr.val ≤ j → j < i →
    capA st s (slotAddrA (specPtr cnode) (BitVec.ofNat 64 j)) = .Null
  let rv : Nat → core.result.Result Unit error.Exc := fun i => if P i then .Ok () else .Err (.Sys .DeleteFirst)
  have goal : loop (fun x => untyped.ensure_empty_slots_loop.body st s cnode tp x.1 x.2)
      ((core.result.Result.Ok () : core.result.Result Unit error.Exc), fr) ⦃ r => r = rv tp.val ⦄ := by
    refine loop.spec_decr_nat (measure := fun x => tp.val - x.2.val)
      (inv := fun x => fr.val ≤ x.2.val ∧ x.2.val ≤ tp.val ∧ x.1 = rv x.2.val) _ _ _ ?_ ?_
    · rintro ⟨r, i⟩ ⟨h1, h2, hr⟩
      unfold untyped.ensure_empty_slots_loop.body
      simp only at h1 h2 hr ⊢
      by_cases hit : i < tp
      · rw [ite_eq_left hit]
        have hit' : i.val < tp.val := hit
        by_cases hP : P i.val
        · have hro : r = .Ok () := by rw [hr]; simp [rv, hP]
          subst hro
          simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte]
          obtain ⟨x, ex, hx⟩ := spec_exists_dut (slot_index_specA cnode i)
          rw [ex, bind_ok]
          have hiv : i.bv = BitVec.ofNat 64 i.val := by simp
          rw [hiv] at hx
          unfold cdt.ensure_empty_slot
          rw [capA_eq, bind_ok]
          obtain ⟨i1, hi1, hv⟩ := spec_exists_dut (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
          have hi1v : i1.val = i.val + 1 := by simpa using hv
          have hPs : P i1.val ↔ capA st s x = .Null := by
            rw [hi1v, hx]
            constructor
            · intro h; exact h i.val h1 (by omega)
            · intro h j hj1 hj2
              by_cases hj : j = i.val
              · rw [hj]; exact h
              · exact hP j hj1 (by omega)
          by_cases hn : capA st s x = .Null
          · rw [hn, cap_is_null_nullA]
            simp only [bind_ok, ↓reduceIte, hi1, WP.spec_ok]
            exact ⟨⟨by omega, by omega, (ite_eq_left (hPs.2 hn)).symm⟩, by omega⟩
          · rw [cap_is_null_neA hn]
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hi1, WP.spec_ok]
            exact ⟨⟨by omega, by omega, (ite_eq_right (fun h => hn (hPs.1 h))).symm⟩, by omega⟩
        · have hre : r = .Err (.Sys .DeleteFirst) := by rw [hr]; simp [rv, hP]
          subst hre
          simp only [core.result.Result.is_ok, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
          exact (ite_eq_right (fun h => hP (fun j a b => h j a (by omega)))).symm
      · rw [ite_eq_right hit, WP.spec_ok]
        have : i.val = tp.val := by have : ¬ i.val < tp.val := hit; omega
        rw [hr, this]
    · exact ⟨le_refl _, hle, (ite_eq_left (fun j h1 h2 => absurd h2 (Nat.not_lt.2 h1))).symm⟩
  obtain ⟨r, er, hr⟩ := spec_exists_dut goal
  exact er.trans (by rw [hr])

/-- The spec's `ensure_empty` over a retype window, against FL4's slots. -/
theorem window_empty_runA (th : TypedHeapA) (s : S) (σ : Fl4SpecA64.State Unit) (hR : StateRelA th (L.mem s) σ)
    (ptr : U64) (r : Nat) (hr : r < 64) (hth : th ptr = some (.cnode r)) (off win : Nat) (hw : off + win ≤ 2 ^ r) :
    (NonDetE.mapMEx (Fl4SpecA64.ensureEmpty (Z := Unit)) (windowSlotsA ptr r off win)).run σ =
      ({(if ∀ i : Nat, off ≤ i → i < off + win → capA st s (slotAddrA (specPtr ptr) (BitVec.ofNat 64 i)) = .Null
          then .ok () else .error .deleteFirst, σ)}, False) := by
  let capsOf : Fl4SpecA64.CslotPtr → Fl4SpecA64.Cap := fun sl =>
    if h : ∃ a, Fl4SpecA64.getCap (Z := Unit) sl σ = ({(a, σ)}, False) then h.choose else .nullCap
  have key : ∀ i, off ≤ i → i < off + win →
      CapRelA (capA st s (slotAddrA (specPtr ptr) (BitVec.ofNat 64 i)))
        (capsOf (specPtr ptr, Fl4SpecA64.natToCref r i)) ∧
      Fl4SpecA64.getCap (Z := Unit) (specPtr ptr, Fl4SpecA64.natToCref r i) σ =
        ({(capsOf (specPtr ptr, Fl4SpecA64.natToCref r i), σ)}, False) := by
    intro i h1 h2
    obtain ⟨c, hc, hg⟩ := hR.slot_capA (sl := (specPtr ptr, Fl4SpecA64.natToCref r i)) (p := ptr) rfl
      (by rw [natToCref_length_utA _ _ (by omega)]; exact hth)
    have hex : ∃ a, Fl4SpecA64.getCap (Z := Unit) (specPtr ptr, Fl4SpecA64.natToCref r i) σ = ({(a, σ)}, False) :=
      ⟨c, hg⟩
    have hcs : capsOf (specPtr ptr, Fl4SpecA64.natToCref r i) = c := by
      simp only [capsOf, dite_eq_left hex]
      have h := hex.choose_spec.symm.trans hg
      simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff] at h
      exact h.1.1
    rw [hcs]
    refine ⟨?_, hg⟩
    rw [← cslotAddr_windowA ptr r (by omega) i (by omega)]; exact hc
  have hiff : (∀ sl ∈ windowSlotsA ptr r off win, capsOf sl = .nullCap) ↔
      (∀ i : Nat, off ≤ i → i < off + win → capA st s (slotAddrA (specPtr ptr) (BitVec.ofNat 64 i)) = .Null) := by
    simp only [windowSlotsA, List.mem_map, List.mem_range'_1, forall_exists_index, and_imp]
    constructor
    · intro h i h1 h2
      exact (capRel_null_utA (key i h1 h2).1).2 (h _ i h1 h2 rfl)
    · rintro h _ i h1 h2 rfl
      exact (capRel_null_utA (key i h1 h2).1).1 (h i h1 h2)
  rw [mapMEx_ensureEmpty_runA σ capsOf]
  · by_cases hb : ∀ i : Nat, off ≤ i → i < off + win →
        capA st s (slotAddrA (specPtr ptr) (BitVec.ofNat 64 i)) = .Null
    · rw [ite_eq_left hb, ite_eq_left (hiff.2 hb)]
    · rw [ite_eq_right hb, ite_eq_right (fun h => hb (hiff.1 h))]
  · simp only [windowSlotsA, List.mem_map, List.mem_range'_1, forall_exists_index, and_imp]
    rintro _ i h1 h2 rfl
    exact (key i h1 h2).2

end

/-! ## The decode -/

/-- After `decode`, either FL4 returned the spec's error with nothing changed, or the spec decodes an invocation and
`Q` relates it to FL4's result. -/
def UPostA {S A : Type} (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.SEMonad Unit Fl4SpecA64.UntypedInvocation)
    (s : S) (a : A) (Q : Fl4SpecA64.UntypedInvocation → core.result.Result Unit error.Exc × S × A → Prop)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e e', res = (.Err e, s, a) ∧ m.run σ = ({(.error e', σ)}, False) ∧ SysErrRelA e e') ∨
  (∃ inv, m.run σ = ({(.ok inv, σ)}, False) ∧ Q inv res)

theorem UPostA.congr {S A : Type} {σ : Fl4SpecA64.State Unit}
    {m m' : Fl4SpecA64.SEMonad Unit Fl4SpecA64.UntypedInvocation} (h : m.run σ = m'.run σ) {s : S} {a : A} {Q}
    {prog : Result (core.result.Result Unit error.Exc × S × A)}
    (hp : prog ⦃ res => UPostA σ m' s a Q res ⦄) : prog ⦃ res => UPostA σ m s a Q res ⦄ := by
  refine WP.spec_mono hp ?_
  rintro res (⟨e, e', h1, h2, h3⟩ | ⟨inv, h2, h3⟩)
  · exact Or.inl ⟨e, e', h1, h.trans h2, h3⟩
  · exact Or.inr ⟨inv, h.trans h2, h3⟩

theorem UPostA.err {S A : Type} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.SEMonad Unit Fl4SpecA64.UntypedInvocation} {s : S} {a : A} {Q} {e : error.Exc}
    {e' : Fl4SpecA64.SyscallError} (h : m.run σ = ({(.error e', σ)}, False)) (he : SysErrRelA e e') :
    (ok ((.Err e, s, a) : core.result.Result Unit error.Exc × S × A)) ⦃ res => UPostA σ m s a Q res ⦄ :=
  (WP.spec_ok _).2 (Or.inl ⟨e, e', rfl, h, he⟩)

/-- What `decode` has established when it calls `retype`: type `nt`, size `us`, destination CNode `dest` of radix
`r`, window `off`..`off + win`, `reset`, and the free index `fiv` it starts from. -/
structure UtCtxA {S : Type} (st : machine.Store S) [L : LawfulStore st] (th : TypedHeapA) (s : S)
    (σ : Fl4SpecA64.State Unit) (sl : Fl4SpecA64.CslotPtr) (p sb fi : U64) (dev : Bool)
    (nt us dest off win : U64) (t : Fl4SpecA64.ApiObjectType) (r : Nat) (reset : Bool) (fiv : U64) : Prop where
  ty : objTypeOfA nt.val = some t
  size : us.val < 64 ∧ zOfA nt.val us.val ≤ 47 ∧ ¬ (nt.val = 4 ∧ us.val = 0) ∧ ¬ (nt.val = 0 ∧ us.val < 4) ∧
    ¬ (nt.val = 5 ∧ us.val < 7)
  /-- The destination CNode, of radix `r`, named by a CNode cap held in a slot of `th`. -/
  cnode : th dest = some (.cnode r) ∧ r < 64 ∧ r ≠ 0 ∧
    ∃ y rr gs g, IsSlotA th y ∧ capA st s y = .CNode dest rr gs g
  window : 1 ≤ win.val ∧ win.val ≤ 256 ∧ off.val + win.val ≤ 2 ^ r
  empty : ∀ i : Nat, off.val ≤ i → i < off.val + win.val →
    capA st s (slotAddrA (specPtr dest) (BitVec.ofNat 64 i)) = .Null
  resetEq : reset = decide (¬ ∃ x, σ.cdt x = some sl)
  fidx : fiv = if reset then 0#u64 else fi
  sizeBits : sb.val ≤ 39
  /-- The object size does not exceed the block's. -/
  zle : zOfA nt.val us.val ≤ sb.val
  memory : win.val ≤ ((1#64 <<< sb.val : BitVec 64) - fiv.bv).toNat >>> zOfA nt.val us.val
  device : dev = true → Fl4SpecA64.isFrameType t = true ∨ t = .untyped
  /-- Virtualization is present for the types that need it. -/
  virt : (nt.val = 12 ∨ nt.val = 13) → fl4A64Virt = true

/-- The common tail of FL4's decode after its virtualization check (the extracted code repeats it per branch). -/
def utTailA {S : Type} {A : Type} (st : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (slot : obj.Slot)
    (cap : capability.Cap) (s1 : obj.Slot) (ct new_type user_size node_index node_depth node_offset
    node_window : U64) : Result ((core.result.Result Unit error.Exc) × S × A) := do
  let r ← untyped.retype_size new_type user_size
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← untyped.retype_dest st s s1 node_index node_depth node_offset node_window
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← lift (core.num.U64.wrapping_add node_offset node_window)
      let r2 ← untyped.ensure_empty_slots st s val1 node_offset i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let o ← untyped.as_untyped cap
        match o with
        | none => let r3 ← error.illegal Unit
                  ok (r3, s, a)
        | some u =>
          let r3 ← cdt.ensure_no_children st s slot
          let (free_index, reset) ←
            match r3 with
            | core.result.Result.Ok _ => ok (0#u64, true)
            | core.result.Result.Err _ => ok (u.free_index, false)
          let free_ref ← lift (core.num.U64.wrapping_add u.ptr free_index)
          let i1 ← lift (u.size_bits &&& 63#u64)
          let i2 ← 1#u64 <<< i1
          let free_bytes ← lift (core.num.U64.wrapping_sub i2 free_index)
          let i3 ← lift (val &&& 63#u64)
          let i4 ← free_bytes >>> i3
          if i4 < node_window
          then
            ok (core.result.Result.Err (error.Exc.Sys (error.SysError.NotEnoughMemory free_bytes)), s, a)
          else
            if val >= 64#u64
            then
              ok (core.result.Result.Err (error.Exc.Sys (error.SysError.NotEnoughMemory free_bytes)), s, a)
            else
              if u.is_device
              then
                let b1 ← objects.is_frame_type new_type
                if b1
                then
                  let aligned ← untyped.align_up free_ref val
                  let s2 ← sched.set_thread_state st s ct sched.TS_RESTART
                  untyped.retype st ar s2 a slot reset aligned new_type user_size val1 node_offset node_window
                    u.is_device
                else
                  if new_type != fl4_abi.consts.object.Untyped
                  then
                    let r4 ← error.invalid_arg Unit 1#u64
                    ok (r4, s, a)
                  else
                    let aligned ← untyped.align_up free_ref val
                    let s2 ← sched.set_thread_state st s ct sched.TS_RESTART
                    untyped.retype st ar s2 a slot reset aligned new_type user_size val1 node_offset node_window
                      u.is_device
              else
                let aligned ← untyped.align_up free_ref val
                let s2 ← sched.set_thread_state st s ct sched.TS_RESTART
                untyped.retype st ar s2 a slot reset aligned new_type user_size val1 node_offset node_window
                  u.is_device
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.Exc) residual
        ok (r3, s, a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame error.Exc) residual
      ok (r2, s, a)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame error.Exc) residual
    ok (r1, s, a)

theorem is_frame_type_eqA (nt : U64) :
    objects.is_frame_type nt = ok (decide (nt.val = 7 ∨ nt.val = 9 ∨ nt.val = 10)) := by
  have h9 : (fl4_abi.consts.object.ArmSmallPage).val = 9 := by simp [fl4_abi.consts.object.ArmSmallPage]
  have h10 : (fl4_abi.consts.object.ArmLargePage).val = 10 := by simp [fl4_abi.consts.object.ArmLargePage]
  have h7 : (fl4_abi.consts.object.ArmHugePage).val = 7 := by simp [fl4_abi.consts.object.ArmHugePage]
  unfold objects.is_frame_type
  simp only [u64_eq_iffA, h9, h10, h7]
  split_ifs <;> simp_all

/-- Simplify FL4's `?` on an error. -/
macro "ut_break" : tactic => `(tactic| simp only [↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
  core.convert.FromSame.from, bind_tc_ok])

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 4000000 in
/-- **FL4's `untyped::decode` refines FL4's untyped decode** (`fl4DecodeUntypedInvocationVirt`), in continuation
form (module docstring). -/
theorem untyped_decode_refinesA {A : Type} (ar : machine.Arch A) (th : TypedHeapA) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) {T Ω Sg OS : Set U64}
    (hR : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hP : PlaceA th (L.ksb s))
    (hO : OSOK T Ω Sg OS) (hTr : TreeA st OS G.chains G.par s) (hC : CdtRelA st th s σ G)
    (hsub : ∀ y, IsSlotA th y → y ∈ OS)
    (hfm : A64FrameMasks st s)
    (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ fl4A64Virt = false)
    (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (sl : Fl4SpecA64.CslotPtr) (hAs : AbsSlotA th sl) (hsO : cslotAddrA sl ∈ OS)
    (p sb fi : U64) (dev : Bool) (hcap : capA st s (cslotAddrA sl) = .Untyped p sb fi dev)
    (hrv : obj.Slot.revocable st (cslotAddrA sl) s = ok true) (hsb : sb.val ≤ 39) (hfi : fi.val ≤ 2 ^ sb.val)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraOKA th (L.mem s) ex exs)
    (Q : Fl4SpecA64.UntypedInvocation → core.result.Result Unit error.Exc × S × A → Prop)
    (hQ : ∀ (nt us dest off win : U64) (t : Fl4SpecA64.ApiObjectType) (r : Nat) (reset : Bool) (fiv : U64),
      args[0]? = some nt → UtCtxA st th s σ sl p sb fi dev nt us dest off win t r reset fiv →
      UtArgs st s ex (cslotAddrA sl) p sb fi dev reset
        ⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩ nt us dest off win →
      (do
        let s2 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        untyped.retype st ar s2 a (cslotAddrA sl) reset ⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩
          nt us dest off win dev) ⦃ res =>
        Q (.retype sl reset (specPtr p)
          (specPtr ⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩) t us.val
          (windowSlotsA dest r off.val win.val) dev) res ⦄) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi dev) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi dev)) (exs.map Prod.fst)) s a Q res ⦄ := by
  rw [show absCapA (.Untyped p sb fi dev) = .untypedCap dev (specPtr p) sb.val fi.val from rfl]
  have hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok (exAtA ex 0) := index_exAtA ex 0#usize (by simp)
  -- the spec's decode when the request is not refused for virtualization
  have other : ¬ fl4UntypedVirtRefused slbl (args.map UScalar.bv) (exs.map Prod.fst) →
      fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (.untypedCap dev (specPtr p) sb.val fi.val) (exs.map Prod.fst) =
      decodeUntypedInvocationWith (Z := Unit) fl4ObjBitsApi fl4DataToObjType slbl (args.map UScalar.bv) sl
        (.untypedCap dev (specPtr p) sb.val fi.val) (exs.map Prod.fst) :=
    fun h => fl4DecodeUntypedInvocationVirt_other h _ _
  unfold untyped.decode
  by_cases hl : lbl = fl4_abi.label.UntypedRetype
  swap
  · have hne : (lbl != fl4_abi.label.UntypedRetype) = true := by simpa using hl
    have hg : ¬ Fl4SpecA64.genInvocationType slbl = .untypedRetype := fun h => hl (hlbl.1 h)
    rw [other (fun h => hg h.2.1)]
    simp only [hne, ↓reduceIte, hfm.sharing, bind_ok, Bool.false_eq_true, ite_self, error.illegal]
    refine UPostA.err (e' := .illegalOperation) ?_ trivial
    unfold decodeUntypedInvocationWith
    simp only [NonDetE.unlessE, hg, ↓reduceIte]
    simp only [NonDetE.throwError, ndE_throw_bindA]; rfl
  have hne : (lbl != fl4_abi.label.UntypedRetype) = false := by simpa using hl
  have hg : Fl4SpecA64.genInvocationType slbl = .untypedRetype := hlbl.2 hl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : length < 6#u64
  · simp only [h6, ↓reduceIte, error.truncated, bind_ok]
    have h6s : (args.map UScalar.bv).length < 6 := by simp; scalar_tac
    rw [other (fun h => by have := h.2.2.1; omega)]
    refine UPostA.err (e' := .truncatedMessage) ?_ trivial
    unfold decodeUntypedInvocationWith
    simp only [NonDetE.unlessE, hg, ↓reduceIte, ndE_pure_bindA, NonDetE.whenE, h6s, NonDetE.throwError,
      ndE_throw_bindA]; rfl
  have h6' : ¬ (args.map UScalar.bv).length < 6 := by simp; scalar_tac
  simp only [h6, ↓reduceIte, hx0, bind_ok, obj.Slot.is_null]
  obtain ⟨hex3, hexS, hexN⟩ := hex
  cases exs with
  | nil =>
    have hz : exAtA ex 0 = 0#u64 := hexN 0 (by simp) (by omega)
    simp only [hz, decide_true, ↓reduceIte, error.truncated, bind_ok]
    rw [other (fun h => h.2.2.2.1 rfl)]
    refine UPostA.err (e' := .truncatedMessage) ?_ trivial
    unfold decodeUntypedInvocationWith
    simp only [NonDetE.unlessE, hg, ↓reduceIte, ndE_pure_bindA, NonDetE.whenE, h6', List.map_nil, List.length_nil,
      NonDetE.throwError, ndE_throw_bindA]; rfl
  | cons e0 erest =>
  obtain ⟨ps, hths, hy1, haddr, hrel0⟩ := hexS 0 (by simp)
  simp only [List.getElem_cons_zero] at hths hy1 haddr hrel0
  have hAx : AbsSlotA th e0.2 := ⟨ps, hy1, Or.inl hths⟩
  have hxS : IsSlotA th (exAtA ex 0) := haddr ▸ hAx.isSlot hP
  have hx0n : ¬ exAtA ex 0 = 0#u64 := hO.nz _ (hsub _ hxS)
  have hcv0 : CapValidA th (capA st s (exAtA ex 0)) := hV _ hxS
  have hrel0' : CapRelA (capA st s (exAtA ex 0)) e0.1 := hrel0
  simp only [hx0n, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨nt, us, idx, dep, off, win, rest, rfl⟩ : ∃ nt us idx dep off win rest,
      args = nt :: us :: idx :: dep :: off :: win :: rest := by
    match args, h6' with
    | nt :: us :: idx :: dep :: off :: win :: rest, _ => exact ⟨nt, us, idx, dep, off, win, rest, rfl⟩
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h => simp at h
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  simp only [hct, hargs 0#u64 nt (by simp), hargs 1#u64 us (by simp), hargs 2#u64 idx (by simp),
    hargs 3#u64 dep (by simp), hargs 4#u64 off (by simp), hargs 5#u64 win (by simp), bind_ok]
  have hV12 : (fl4_abi.consts.object.ArmVcpu).val = 12 := by simp [fl4_abi.consts.object.ArmVcpu]
  have hV13 : (fl4_abi.consts.object.ArmStage2VSpace).val = 13 := by
    simp [fl4_abi.consts.object.ArmStage2VSpace]
  have eV : nt = fl4_abi.consts.object.ArmVcpu ↔ nt.val = 12 := by rw [u64_eq_iffA, hV12]
  have eS2 : nt = fl4_abi.consts.object.ArmStage2VSpace ↔ nt.val = 13 := by rw [u64_eq_iffA, hV13]
  -- the virtualization check
  by_cases hgate : (nt.val = 12 ∨ nt.val = 13) ∧ vi = 0#u64
  · have href : fl4UntypedVirtRefused slbl ((nt :: us :: idx :: dep :: off :: win :: rest).map UScalar.bv)
        ((e0 :: erest).map Prod.fst) := by
      refine ⟨hvirt.1 hgate.2, hg, by omega, by simp, ?_⟩
      simpa [Fl4SpecA64.dataToNat, Fl4SpecA64.the] using hgate.1
    rw [fl4DecodeUntypedInvocationVirt_refused href]
    have hgoal : (ok ((core.result.Result.Err (error.Exc.Sys (error.SysError.InvalidArgument 0#u64)), s, a) :
          core.result.Result Unit error.Exc × S × A)) ⦃ res =>
        UPostA σ (Fl4Spec.NonDetE.throwError (.invalidArgument 0)) s a Q res ⦄ :=
      UPostA.err (e' := .invalidArgument 0) rfl (by simp [SysErrRelA])
    rcases hgate.1 with h | h
    · rw [ite_eq_left (eV.2 h), hvi, bind_ok, ite_eq_left hgate.2]
      simp only [error.invalid_arg, bind_ok]
      exact hgoal
    · have : ¬ nt = fl4_abi.consts.object.ArmVcpu := fun e => by have := eV.1 e; omega
      rw [ite_eq_right this, ite_eq_left (eS2.2 h), hvi, bind_ok, ite_eq_left hgate.2]
      simp only [error.invalid_arg, bind_ok]
      exact hgoal
  have hnref : ¬ fl4UntypedVirtRefused slbl ((nt :: us :: idx :: dep :: off :: win :: rest).map UScalar.bv)
      ((e0 :: erest).map Prod.fst) := by
    intro h
    refine hgate ⟨?_, hvirt.2 h.1⟩
    simpa [Fl4SpecA64.dataToNat, Fl4SpecA64.the] using h.2.2.2.2
  have hvt : (nt.val = 12 ∨ nt.val = 13) → fl4A64Virt = true := by
    intro h
    cases hb : fl4A64Virt with
    | true => rfl
    | false => exact absurd ⟨h, hvirt.2 hb⟩ hgate
  suffices htail : utTailA st ar s a (cslotAddrA sl) (.Untyped p sb fi dev) (exAtA ex 0) (L.curW s) nt us idx dep off
      win ⦃ res => UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl
        ((nt :: us :: idx :: dep :: off :: win :: rest).map UScalar.bv) sl
        (.untypedCap dev (specPtr p) sb.val fi.val) ((e0 :: erest).map Prod.fst)) s a Q res ⦄ by
    by_cases h12 : nt = fl4_abi.consts.object.ArmVcpu
    · have hv0 : ¬ vi = 0#u64 := fun h => hgate ⟨Or.inl (eV.1 h12), h⟩
      rw [ite_eq_left h12, hvi, bind_ok, ite_eq_right hv0]
      exact htail
    rw [ite_eq_right h12]
    by_cases h13 : nt = fl4_abi.consts.object.ArmStage2VSpace
    · have hv0 : ¬ vi = 0#u64 := fun h => hgate ⟨Or.inr (eS2.1 h13), h⟩
      rw [ite_eq_left h13, hvi, bind_ok, ite_eq_right hv0]
      exact htail
    rw [ite_eq_right h13]
    exact htail
  rw [other hnref]
  unfold utTailA
  -- the type and size checks
  unfold decodeUntypedInvocationWith
  have h6'' : ¬ (List.map UScalar.bv rest).length + 1 + 1 + 1 + 1 + 1 + 1 < 6 := by omega
  simp only [NonDetE.unlessE, hg, ↓reduceIte, ndE_pure_bindA, NonDetE.whenE, h6'', List.map_cons, List.length_cons,
    Nat.add_one_ne_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, Fl4SpecA64.the, NonDetE.returnOk,
    Fl4SpecA64.dataToNat, Fl4SpecA64.unat, UScalar.bv_toNat]
  have hd := fl4DataToObjType_runA (Z := Unit) nt.bv σ
  rw [retype_size_casesA, bind_ok]
  by_cases h15 : 15 ≤ nt.val
  · have hn : objTypeOfA nt.bv.toNat = none := (objTypeOfA_none _).2 (by simpa using h15)
    rw [hn] at hd
    rw [ite_eq_left h15]; ut_break
    exact UPostA.err (e' := .invalidArgument 0) (run_bind_errorA hd _) (by simp [SysErrRelA])
  obtain ⟨t, ht⟩ : ∃ t, objTypeOfA nt.val = some t := by
    cases h : objTypeOfA nt.val with
    | none => exact absurd ((objTypeOfA_none _).1 h) h15
    | some t => exact ⟨t, rfl⟩
  obtain ⟨hn15, hbits, hfr, hut, hct', hsc⟩ := objTypeOfA_some ht us.val
  rw [UScalar.bv_toNat, ht] at hd
  rw [ite_eq_right h15]
  refine UPostA.congr (run_bind_okA hd _) ?_
  simp only [hbits]
  by_cases hsA : 64 ≤ us.val ∨ 47 < zOfA nt.val us.val
  · rw [ite_eq_left hsA]; ut_break
    refine UPostA.err (e' := .rangeError 0 (BitVec.ofNat 64 47)) ?_ ⟨rfl, rfl⟩
    have : ¬ (us.val < Fl4SpecA64.wordBits ∧ zOfA nt.val us.val ≤ Fl4SpecA64.untypedMaxBits) := by
      simp only [Fl4SpecA64.wordBits, Fl4SpecA64.untypedMaxBits]; omega
    simp only [this, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  have hsA' : us.val < Fl4SpecA64.wordBits ∧ zOfA nt.val us.val ≤ Fl4SpecA64.untypedMaxBits := by
    simp only [Fl4SpecA64.wordBits, Fl4SpecA64.untypedMaxBits]; omega
  simp only [hsA', and_self, ↓reduceIte, ndE_pure_bindA]
  rw [ite_eq_right hsA]
  have hus : us.val < 64 := by omega
  have hz47 : zOfA nt.val us.val ≤ 47 := by omega
  by_cases hsB : nt.val = 4 ∧ us.val = 0
  · rw [ite_eq_left hsB]; ut_break
    refine UPostA.err (e' := .invalidArgument 1) ?_ (by simp [SysErrRelA])
    have : t = .capTableObject ∧ us.val = 0 := ⟨hct'.2 hsB.1, hsB.2⟩
    simp only [this, and_self, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  have hsB' : ¬ (t = .capTableObject ∧ us.val = 0) := fun h => hsB ⟨hct'.1 h.1, h.2⟩
  simp only [hsB', ↓reduceIte, ndE_pure_bindA]
  rw [ite_eq_right hsB]
  by_cases hsC : nt.val = 0 ∧ us.val < 4
  · rw [ite_eq_left hsC]; ut_break
    refine UPostA.err (e' := .invalidArgument 1) ?_ (by simp [SysErrRelA])
    have : t = .untyped ∧ us.val < Fl4SpecA64.untypedMinBits := ⟨hut.2 hsC.1, hsC.2⟩
    simp only [this, and_self, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  have hsC' : ¬ (t = .untyped ∧ us.val < Fl4SpecA64.untypedMinBits) := fun h => hsC ⟨hut.1 h.1, h.2⟩
  simp only [hsC', ↓reduceIte, ndE_pure_bindA]
  rw [ite_eq_right hsC]
  by_cases hsD : nt.val = 5 ∧ us.val < 7
  · rw [ite_eq_left hsD]; ut_break
    refine UPostA.err (e' := .invalidArgument 1) ?_ (by simp [SysErrRelA])
    have : t = .schedContextObject ∧ us.val < Fl4SpecA64.minSchedContextBits := ⟨hsc.2 hsD.1, hsD.2⟩
    simp only [this, and_self, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  have hsD' : ¬ (t = .schedContextObject ∧ us.val < Fl4SpecA64.minSchedContextBits) :=
    fun h => hsD ⟨hsc.1 h.1, h.2⟩
  simp only [hsD', ↓reduceIte, ndE_pure_bindA]
  rw [ite_eq_right hsD]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- the node cap
  have hwf0 : CapWfA (capA st s (exAtA ex 0)) := hrel0'.1
  have hnode : (∃ e e', untyped.retype_dest st s (exAtA ex 0) idx dep off win = ok (.Err e) ∧
      (if dep.val = 0 then pure e0.1 else do
          let nodeSlot ← Fl4SpecA64.lookupTargetSlot e0.1 (Fl4SpecA64.dataToCptr idx.bv) dep.val
          NonDetE.liftE (Fl4SpecA64.getCap nodeSlot) : Fl4SpecA64.SEMonad Unit Fl4SpecA64.Cap).run σ =
        ({(.error e', σ)}, False) ∧ SysErrRelA e e') ∨
      (∃ y, IsSlotA th y ∧ untyped.retype_dest st s (exAtA ex 0) idx dep off win =
          ok (tailOfA dep off win (capA st s y)) ∧
        ∃ nc', CapRelA (capA st s y) nc' ∧
        (if dep.val = 0 then pure e0.1 else do
          let nodeSlot ← Fl4SpecA64.lookupTargetSlot e0.1 (Fl4SpecA64.dataToCptr idx.bv) dep.val
          NonDetE.liftE (Fl4SpecA64.getCap nodeSlot) : Fl4SpecA64.SEMonad Unit Fl4SpecA64.Cap).run σ =
        ({(.ok nc', σ)}, False)) := by
    by_cases h0 : dep = 0#u64
    · subst h0
      refine Or.inr ⟨_, hxS, retype_dest_zeroA s _ idx off win hwf0, e0.1, hrel0', ?_⟩
      simp only [show (0#u64 : U64).val = 0 from rfl, ↓reduceIte]; rfl
    have h0' : dep.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
    simp only [h0', ↓reduceIte]
    obtain ⟨r, hr, e1, he1, hrel⟩ := spec_ex_fd
      (lookup_slot_for_cnode_op_refinesA th s σ hR hV false _ e0.1 hrel0' hcv0 idx dep)
    have hl' : cspace.lookup_target_slot st s (capA st s (exAtA ex 0)) idx dep = ok r := hr
    have hlt : (Fl4SpecA64.lookupTargetSlot (Z := Unit) e0.1 (Fl4SpecA64.dataToCptr idx.bv) dep.val).run σ =
        ({(e1, σ)}, False) := he1
    cases r with
    | Err e =>
      cases e1 with
      | ok _ => exact hrel.elim
      | error e' =>
        exact Or.inl ⟨e, e', retype_dest_errA s _ idx dep off win h0 e hl', run_bind_errorA hlt _, hrel⟩
    | Ok v =>
      cases e1 with
      | error _ => exact hrel.elim
      | ok sl' =>
        obtain ⟨rfl, pp, hpp1, hpp, -⟩ := hrel
        obtain ⟨c', hc', hg'⟩ := hR.slot_capA hpp1 hpp
        have hS' : IsSlotA th (cslotAddrA sl') := (show AbsSlotA th sl' from ⟨pp, hpp1, Or.inl hpp⟩).isSlot hP
        have hc'' : CapRelA (capA st s (cslotAddrA sl')) c' := hc'
        refine Or.inr ⟨_, hS', retype_dest_okA s _ idx dep off win h0 _ hl' hc''.1, c', hc'', ?_⟩
        rw [run_bind_okA hlt, run_liftEA hg']
  rcases hnode with ⟨e, e', hrd, hsn, hrel⟩ | ⟨y, hyS, hrd, nc', hcr, hsn⟩
  · rw [hrd]; ut_break
    exact UPostA.err (run_bind_errorA hsn _) hrel
  rw [hrd]
  refine UPostA.congr (run_bind_okA hsn _) ?_
  simp only [bind_ok]
  have hncv : CapValidA th (capA st s y) := hV y hyS
  by_cases hcn : ∃ ptr r gs g, capA st s y = .CNode ptr r gs g
  swap
  · have ht' : tailOfA dep off win (capA st s y) = .Err (.Sys (.FailedLookup false (.MissingCapability dep))) := by
      cases hc : capA st s y <;> first | rfl | exact absurd ⟨_, _, _, _, hc⟩ hcn
    have hi : Fl4SpecA64.isCnodeCap nc' = false := by
      rcases CapEqA.eq_or_pt hcr.2 with h | ⟨_, _, _, h⟩
      · rw [h]
        cases hc : capA st s y <;> first | rfl | exact absurd ⟨_, _, _, _, hc⟩ hcn
      · rw [h]; rfl
    rw [ht']; ut_break
    refine UPostA.err (e' := .failedLookup false (.missingCapability dep.val)) ?_ ⟨rfl, rfl⟩
    simp only [hi, Bool.false_eq_true, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  obtain ⟨ptr, r, gs, g, hcy⟩ := hcn
  have hnc' : nc' = .cnodeCap (specPtr ptr) r.val (bitsOfA g.val gs.val) := by
    have h := hcr.2
    rw [hcy] at h
    exact h.symm
  have hr64 : r.val < 64 := by have h := hcr.1; rw [hcy] at h; exact h.1
  obtain ⟨hthp, hr0⟩ : th ptr = some (.cnode r.val) ∧ r.val ≠ 0 := by rw [hcy] at hncv; exact hncv
  have hpow : 2 ^ r.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hr64
  have hpow1 : 1 ≤ 2 ^ r.val := Nat.one_le_two_pow
  rw [hnc', hcy]
  simp only [Fl4SpecA64.isCnodeCap, ↓reduceIte, Fl4SpecA64.bitsOf, Fl4SpecA64.objRefOf, tailOfA, destResA,
    hfan]
  by_cases e1 : off.val > 2 ^ r.val - 1
  · rw [ite_eq_left e1]; ut_break
    refine UPostA.err (e' := .rangeError 0 (BitVec.ofNat 64 (2 ^ r.val - 1))) ?_ ⟨rfl, rfl⟩
    simp only [e1, or_true, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  have e1' : ¬ (off.val < 0 ∨ off.val > 2 ^ r.val - 1) := by omega
  simp only [e1', ↓reduceIte, ndE_pure_bindA]; rw [ite_eq_right e1]
  have h256 : Fl4SpecA64.unat (256#64 : BitVec 64) = 256 := rfl
  by_cases e2 : win.val < 1 ∨ win.val > 256
  · rw [ite_eq_left e2]; ut_break
    refine UPostA.err (e' := .rangeError 1 256#64) ?_ ⟨rfl, rfl⟩
    simp only [h256, e2, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  simp only [h256, e2, ↓reduceIte, ndE_pure_bindA]
  by_cases e3 : win.val > 2 ^ r.val - off.val
  · rw [ite_eq_left e3]; ut_break
    refine UPostA.err (e' := .rangeError 1 (BitVec.ofNat 64 (2 ^ r.val - off.val))) ?_ ⟨rfl, rfl⟩
    simp only [e3, or_true, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  have e3' : ¬ (win.val < 1 ∨ win.val > 2 ^ r.val - off.val) := by omega
  simp only [e3', ↓reduceIte, ndE_pure_bindA]; rw [ite_eq_right e3]; simp only [bind_ok]
  -- the window is empty
  have hw1 : 1 ≤ win.val ∧ win.val ≤ 256 := by omega
  have hwin : off.val + win.val ≤ 2 ^ r.val := by omega
  have hsum : (core.num.U64.wrapping_add off win).val = off.val + win.val := by
    rw [wa_valP]; omega
  simp only [lift, bind_ok]
  simp only [ensure_empty_slots_eqA s ptr off _ (show off.val ≤ (core.num.U64.wrapping_add off win).val by omega),
    hsum, bind_ok]
  have hsl2 : List.map (fun cref => (specPtr ptr, cref)) (List.map (Fl4SpecA64.natToCref r.val)
      (List.range' off.val (off.val + win.val - off.val))) = windowSlotsA ptr r.val off.val win.val := by
    simp [windowSlotsA, List.map_map, Function.comp_def]
  simp only [hsl2]
  have hwe := window_empty_runA th s σ hR ptr r.val hr64 hthp off.val win.val hwin
  by_cases hemp : ∀ i : Nat, off.val ≤ i → i < off.val + win.val →
      capA st s (slotAddrA (specPtr ptr) (BitVec.ofNat 64 i)) = .Null
  swap
  · rw [ite_eq_right hemp] at hwe; rw [ite_eq_right hemp]; ut_break
    exact UPostA.err (e' := .deleteFirst) (run_bind_errorA hwe _) (by simp [SysErrRelA])
  rw [ite_eq_left hemp] at hwe; rw [ite_eq_left hemp]
  refine UPostA.congr (run_bind_okA hwe _) ?_
  simp only [bind_ok, untyped.as_untyped]
  -- reset: no children
  have hnc := noChildren_of_adjA hP hO hTr hC hAs hsO hcap hrv
  unfold NoChildrenRelA at hnc
  have hres := constOnFailure_runA (Z := Unit) σ sl
  simp only [NonDetE.returnOk] at hres
  refine UPostA.congr (run_bind_okA (run_liftEA hres) _) ?_
  rw [hnc]; simp only [bind_ok]
  obtain ⟨R, hR'⟩ : ∃ R : Bool, R = decide (¬ ∃ x, σ.cdt x = some sl) := ⟨_, rfl⟩
  rw [← hR']
  obtain ⟨fiv, hfiv⟩ : ∃ fiv : U64, fiv = if R then 0#u64 else fi := ⟨_, rfl⟩
  have hfr' : (match (if ∃ x, σ.cdt x = some sl then
          (core.result.Result.Err (error.Exc.Sys error.SysError.RevokeFirst) : core.result.Result Unit error.Exc)
        else core.result.Result.Ok ()) with
        | core.result.Result.Ok _ => (ok (0#u64, true) : Result (U64 × Bool))
        | core.result.Result.Err _ => ok (fi, false)) = ok (fiv, R) := by
    by_cases hch : ∃ x, σ.cdt x = some sl
    · rw [ite_eq_left hch]
      have : R = false := by rw [hR']; simp [hch]
      rw [hfiv, this]; rfl
    · rw [ite_eq_right hch]
      have : R = true := by rw [hR']; simp [hch]
      rw [hfiv, this]; rfl
  rw [hfr']
  simp only [bind_ok, uncurry_apply_pair]
  have hfivv : fiv.val = if R then 0 else fi.val := by rw [hfiv]; cases R <;> rfl
  have hspec_fi : (if R = true then 0 else Fl4SpecA64.freeIndexOf
      (Fl4SpecA64.Cap.untypedCap dev (specPtr p) sb.val fi.val)) = fiv.val := by
    rw [hfivv]; cases R <;> rfl
  have hfb : BitVec.ofNat 64 fiv.val = fiv.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt fiv.bv.isLt
  have hobj : Fl4SpecA64.objSize (.untypedCap dev (specPtr p) sb.val fi.val) = (1#64 <<< sb.val : BitVec 64) := by
    simp only [Fl4SpecA64.objSize]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]
  simp only [hspec_fi, hobj, Fl4SpecA64.getFreeRef, hfb]
  have hsb64 : sb.val < 64 := by omega
  have h63 : (sb &&& 63#u64).val = sb.val := by
    have : (sb &&& 63#u64).val = sb.val % 64 := by simp; exact Nat.and_two_pow_sub_one_eq_mod sb.val 6
    omega
  have hzv : (zA nt.val us).val = zOfA nt.val us.val := zA_valA nt us hn15 hus
  have hz63 : (zA nt.val us &&& 63#u64).val = zOfA nt.val us.val := by
    have : (zA nt.val us &&& 63#u64).val = (zA nt.val us).val % 64 := by
      simp; exact Nat.and_two_pow_sub_one_eq_mod _ 6
    omega
  obtain ⟨i2, ei2, hi2v⟩ := spec_exists_dut (shl1_val (x := sb) hsb64)
  have hp64 : 2 ^ sb.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsb64
  have hi2 : i2.bv = 1#64 <<< sb.val := by
    apply BitVec.eq_of_toNat_eq
    show i2.val = _
    rw [hi2v]; simp [Nat.shiftLeft_eq]; omega
  rw [ei2, bind_ok]
  have hFB : (core.num.U64.wrapping_sub i2 fiv).bv = 1#64 <<< sb.val - fiv.bv := by
    rw [core.num.U64.wrapping_sub_bv_eq]
    exact congrArg (fun x => x - fiv.bv) hi2
  have hshr : (core.num.U64.wrapping_sub i2 fiv >>> (zA nt.val us &&& 63#u64)) ⦃ w =>
      w.val = (1#64 <<< sb.val - fiv.bv).toNat >>> zOfA nt.val us.val ⦄ := by
    have hlt : (zA nt.val us &&& 63#u64).val < 64 := by omega
    step as ⟨w, hw, hwb⟩
    rw [hw, hz63, ← hFB]; rfl
  obtain ⟨i4, ei4, hi4⟩ := spec_exists_dut hshr
  rw [ei4, bind_ok]
  by_cases hm : i4 < win
  · rw [ite_eq_left hm]
    refine UPostA.err (e' := .notEnoughMemory (1#64 <<< sb.val - fiv.bv)) ?_
      (show (1#64 <<< sb.val - fiv.bv) = (core.num.U64.wrapping_sub i2 fiv).bv from hFB.symm)
    have : ((1#64 <<< sb.val - fiv.bv) >>> zOfA nt.val us.val).toNat < win.val := by
      simp only [BitVec.toNat_ushiftRight]; rw [← hi4]; exact hm
    simp only [this, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]; rfl
  rw [ite_eq_right hm]
  have hm' : ¬ ((1#64 <<< sb.val - fiv.bv) >>> zOfA nt.val us.val).toNat < win.val := by
    simp only [BitVec.toNat_ushiftRight]; rw [← hi4]; exact hm
  simp only [hm', ↓reduceIte, ndE_pure_bindA]
  have h64 : ¬ zA nt.val us >= 64#u64 := by
    intro h
    have : (64#u64 : U64).val ≤ (zA nt.val us).val := h
    simp at this; omega
  rw [ite_eq_right h64]
  have hmem : win.val ≤ ((1#64 <<< sb.val : BitVec 64) - fiv.bv).toNat >>> zOfA nt.val us.val := by
    rw [← hi4]; have : ¬ i4.val < win.val := hm; omega
  have hzle : zOfA nt.val us.val ≤ sb.val := by
    by_contra hc
    have hlt : ((1#64 <<< sb.val : BitVec 64) - fiv.bv).toNat < 2 ^ zOfA nt.val us.val := by
      refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega) (show sb.val + 1 ≤ zOfA nt.val us.val by omega))
      rw [← hFB]
      show (core.num.U64.wrapping_sub i2 fiv).val < 2 ^ (sb.val + 1)
      have hfle : fiv.val ≤ 2 ^ sb.val := by rw [hfivv]; split; exacts [Nat.zero_le _, hfi]
      have hw : (core.num.U64.wrapping_sub i2 fiv).val = 2 ^ sb.val - fiv.val := by
        simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits, hi2v]
        omega
      rw [hw, Nat.pow_succ]
      have : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
      omega
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at hmem
    omega
  have hal : untyped.align_up (core.num.U64.wrapping_add p fiv) (zA nt.val us) =
      ok ⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩ := by
    rw [align_up_eqA _ _ (by omega), hzv, core.num.U64.wrapping_add_bv_eq]
  have hspec_al : Fl4SpecA64.alignUp (specPtr p + fiv.bv) (zOfA nt.val us.val) =
      specPtr ⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩ := by
    rw [specPtr_def, specPtr_def,
      show p.bv + pptrShiftA + fiv.bv = (p.bv + fiv.bv) + pptrShiftA from bv_add_swapA _ _ _,
      alignUp_shiftA _ _ (by omega)]
  have hctx : (dev = true → Fl4SpecA64.isFrameType t = true ∨ t = .untyped) →
      UtCtxA st th s σ sl p sb fi dev nt us ptr off win t r.val R fiv :=
    fun hdev => ⟨ht, ⟨hus, hz47, hsB, hsC, hsD⟩, ⟨hthp, hr64, hr0, y, r, gs, g, hyS, hcy⟩,
      ⟨hw1.1, hw1.2, hwin⟩, hemp, hR', hfiv, hsb, hzle, hmem, hdev, hvt⟩
  have hsucc : (dev = true → Fl4SpecA64.isFrameType t = true ∨ t = .untyped) →
      (do
        let aligned ← untyped.align_up (core.num.U64.wrapping_add p fiv) (zA nt.val us)
        let s2 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        untyped.retype st ar s2 a (cslotAddrA sl) R aligned nt us ptr off win dev) ⦃ res =>
      UPostA σ (pure (Fl4SpecA64.UntypedInvocation.retype sl R (specPtr p)
        (Fl4SpecA64.alignUp (specPtr p + fiv.bv) (zOfA nt.val us.val)) t us.val
        (windowSlotsA ptr r.val off.val win.val) dev)) s a Q res ⦄ := by
    intro hdev
    -- what the decode has checked, in A64 P1's form
    have hU : UtArgs st s ex (cslotAddrA sl) p sb fi dev R
        ⟨Fl4SpecA64.alignUp (p.bv + fiv.bv) (zOfA nt.val us.val)⟩ nt us ptr off win := by
      have hxm : exAtA ex 0 ∈ ex.val := by
        have hl : ex.val.length = 3 := by simp
        unfold exAtA
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      refine ⟨exAtA ex 0, hxm, hx0n, idx, dep, zA nt us, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [retype_size_casesA, ite_eq_right h15, ite_eq_right hsA, ite_eq_right hsB, ite_eq_right hsC,
          ite_eq_right hsD]
      · rw [hrd, hcy]
        simp only [tailOfA, destResA, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
      · rw [ensure_empty_slots_eqA s ptr off _ (show off.val ≤ (core.num.U64.wrapping_add off win).val by omega),
          hsum, ite_eq_left hemp]
      · have hnc' : cdt.ensure_no_children st s (cslotAddrA sl) =
            ok (if ∃ x, σ.cdt x = some sl then .Err (.Sys .RevokeFirst) else .Ok ()) := hnc
        rw [hnc', hR']
        by_cases hch : ∃ x, σ.cdt x = some sl
        · rw [ite_eq_left hch]
          refine ⟨fun h => absurd hch (of_decide_eq_true h), fun ⟨v, hv⟩ => ?_⟩
          cases okinj hv
        · exact ⟨fun _ => ⟨(), by rw [ite_eq_right hch]⟩, fun _ => decide_eq_true hch⟩
      · rw [← hfiv]; exact hal
      · refine ⟨i2, i4, ?_, ?_, ?_⟩
        · exact ei2
        · rw [← hfiv]; exact ei4
        · exact Nat.le_of_not_lt (show ¬ i4.val < win.val from hm)
      · intro hd
        rcases hdev hd with h | h
        · exact Or.inl (by rw [is_frame_type_eqA, decide_eq_true (hfr.1 h)])
        · exact Or.inr (UScalar.eq_of_val_eq (by rw [hut.1 h]; simp [fl4_abi.consts.object.Untyped]))
    rw [hal, bind_ok, hspec_al]
    exact WP.spec_mono (hQ nt us ptr off win t r.val R fiv rfl (hctx hdev) hU)
      (fun res h => Or.inr ⟨_, rfl, h⟩)
  cases dev
  · rw [ite_eq_right (by simp)]
    refine UPostA.congr ?_ (hsucc (by simp))
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, ndE_pure_bindA]
  rw [ite_eq_left rfl, is_frame_type_eqA, bind_ok]
  by_cases hfrm : nt.val = 7 ∨ nt.val = 9 ∨ nt.val = 10
  · rw [ite_eq_left (by simpa using hfrm)]
    refine UPostA.congr ?_ (hsucc (fun _ => Or.inl (hfr.2 hfrm)))
    simp only [hfr.2 hfrm, not_true_eq_false, false_and, and_false, ↓reduceIte, ndE_pure_bindA]
  rw [ite_eq_right (by simpa using hfrm)]
  have hnf : ¬ Fl4SpecA64.isFrameType t = true := fun h => hfrm (hfr.1 h)
  have hU0 : (fl4_abi.consts.object.Untyped).val = 0 := by simp [fl4_abi.consts.object.Untyped]
  by_cases hu : nt.val = 0
  · have : (nt != fl4_abi.consts.object.Untyped) = false := by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hU0]; exact hu)
    rw [this, ite_eq_right (by simp)]
    refine UPostA.congr ?_ (hsucc (fun _ => Or.inr (hut.2 hu)))
    simp only [hut.2 hu, ne_eq, not_true_eq_false, and_false, ↓reduceIte, ndE_pure_bindA]
  have : (nt != fl4_abi.consts.object.Untyped) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h; exact hu (by rw [h]; exact hU0)
  rw [this, ite_eq_left rfl]
  simp only [error.invalid_arg, bind_ok]
  refine UPostA.err (e' := .invalidArgument 1) ?_ (by simp [SysErrRelA])
  have : ¬ t = .untyped := fun h => hu (hut.1 h)
  simp only [hnf, this, ne_eq, Bool.false_eq_true, not_false_eq_true, and_self, ↓reduceIte,
    NonDetE.throwError, ndE_throw_bindA]
  rfl

end

end

end Fl4ProofsA64.P3

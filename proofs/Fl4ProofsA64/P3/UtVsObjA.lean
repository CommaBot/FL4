/-
P3 (aarch64, A64-P3 Untyped W4 leaf): **a retyped `ArmHighVSpace` from FL4's words**. On a zeroed 8 KiB object,
`objects::create_object` returns the unmapped `HighVSpace` cap, writes only the level-0 page, leaves level-0 entry `i`
(`i < 511`) the kernel's TTBR1 entry `i` and entry 511 a table descriptor of the level-1 page at `base + 4096`; the
level-1 page stays zero, so it matches the all-invalid entries of the spec's new `highVSpace`.

Premises [P] (the backend's `kernel_ttbr1_entry` at the retype's state): it reads `k i` at `(0, i)` for `i < 511`
(`hK`), and `k i = 0` for `i < 256`, the kernel mapping nothing in the lower half of its TTBR1 table (`hK0`).
Hypotheses: both pages zero; `base` 4 KiB-aligned, in the kernel window, not wrapping. New lemmas only.
-/
import Fl4ProofsA64.P3.UtObjA
import Fl4ProofsA64.P3.VsRelA
import Fl4ProofsA64.P1.MdbVUC
import Fl4ProofsA64.P1.QueueDecUt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The level-0 table descriptor `init_high_vspace` writes for the level-1 table at `l1`. -/
def utHighDescA (l1 : U64) : U64 :=
  ((core.num.U64.wrapping_sub l1 layout.PPTR_BASE &&& vspace.ADDR_MASK) ||| 576460752303423488#u64 ||| 1#u64) ||| 2#u64

/-- The descriptor is valid, a table, and names `l1`, for an aligned `l1` in the kernel window. -/
theorem utHighDesc_relA (l1 : U64) (hk : 18446603336221196288 ≤ l1.val) (hal : l1.val % 4096 = 0) :
    dBitA (utHighDescA l1) 0 = true ∧ dBitA (utHighDescA l1) 1 = true ∧ dTabA (utHighDescA l1) = l1 := by
  have hbv : (utHighDescA l1).bv = ((((l1.bv - layout.PPTR_BASE.bv) &&& 281474976706560#64) |||
      576460752303423488#64) ||| 1#64) ||| 2#64 := by with_unfolding_all rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold dBitA
    rw [hbv]
    simp only [BitVec.getLsbD_or]
    rw [show (1#64).getLsbD 0 = true by decide]
    simp only [Bool.or_true, Bool.true_or]
  · unfold dBitA
    rw [hbv]
    simp only [BitVec.getLsbD_or]
    rw [show (2#64).getLsbD 1 = true by decide]
    simp only [Bool.or_true]
  · have hP : layout.PPTR_BASE.bv.toNat = 18446603336221196288 := by simp [layout.PPTR_BASE]
    have hl : l1.bv.toNat = l1.val := rfl
    have hlt : l1.val < 2 ^ 64 := l1.bv.isLt
    obtain ⟨x, hx⟩ : ∃ x : BitVec 64, x = l1.bv - layout.PPTR_BASE.bv := ⟨_, rfl⟩
    have hxn : x.toNat = l1.val - 18446603336221196288 := by
      rw [hx, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hP, hl]; exact hk), hP, hl]
    have hx48 : x.toNat < 2 ^ 48 := by omega
    have hx12 : x.toNat % 2 ^ 12 = 0 := by omega
    have hm : ∀ i < 64, (281474976706560#64).getLsbD i = (decide (12 ≤ i) && decide (i < 48)) := by decide
    have hxm : x &&& 281474976706560#64 = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, hm i hi]
      by_cases h12 : 12 ≤ i
      · by_cases h48 : i < 48
        · simp [h12, h48]
        · have : x.getLsbD i = false := by
            rw [BitVec.getLsbD]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx48 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [this]
      · have : x.getLsbD i = false := by
          rw [BitVec.getLsbD]
          have h := Nat.testBit_mod_two_pow x.toNat 12 i
          rw [hx12, Nat.zero_testBit] at h
          simpa [show i < 12 by omega] using h.symm
        simp [this]
    have hd : (dAddrA (utHighDescA l1)).bv = x := by
      show (utHighDescA l1).bv &&& 281474976706560#64 = x
      rw [hbv, ← hx, hxm, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
        hxm, show (576460752303423488#64) &&& 281474976706560#64 = 0#64 by decide,
        show (1#64) &&& 281474976706560#64 = 0#64 by decide, show (2#64) &&& 281474976706560#64 = 0#64 by decide]
      simp only [BitVec.or_zero]
    apply UScalar.eq_of_val_eq
    have : (dTabA (utHighDescA l1)).bv = l1.bv := by
      have hwa : ∀ p q : U64, (core.num.U64.wrapping_add p q).bv = p.bv + q.bv := by
        intro p q
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add]
        exact wa_valP p q
      unfold dTabA
      rw [hwa, hd, hx]
      with_unfolding_all exact BitVec.sub_add_cancel l1.bv layout.PPTR_BASE.bv
    exact congrArg BitVec.toNat this

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **A retyped `ArmHighVSpace`** (module docstring). -/
theorem ut_highVSpaceA (ar : machine.Arch A) (s : S) (a : A) (nt base us : U64) (dev : Bool) (k : U64 → U64)
    (hn : nt.val = 14) (hal : base.val % 4096 = 0) (hk : 18446603336221196288 ≤ base.val)
    (hf : base.val + 8192 ≤ 2 ^ 64)
    (hz : ∀ i : U64, i.val < 512 → L.mem s (peAF base i) = 0#u64)
    (hz1 : ∀ i : U64, i.val < 512 → L.mem s (peAF (wa base 4096#u64) i) = 0#u64)
    (hK : ∀ i : U64, i.val < 511 → ar.kernel_ttbr1_entry a 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) :
    objects.create_object st ar s a nt base us dev ⦃ r =>
      r.1 = .HighVSpace base false 0#u64 ∧ r.2.2 = a ∧ WritesIn st s r.2.1 (W7.R.ST.InWin base 4096) ∧
      (∀ i : U64, i.val < 511 → L.mem r.2.1 (peAF base i) = k i) ∧
      (∀ i : U64, i.val < 256 → L.mem r.2.1 (peAF base i) = 0#u64) ∧
      (dBitA (L.mem r.2.1 (peAF base 511#u64)) 0 = true ∧ dBitA (L.mem r.2.1 (peAF base 511#u64)) 1 = true ∧
        dTabA (L.mem r.2.1 (peAF base 511#u64)) = wa base 4096#u64) ∧
      (∀ i : U64, i.val < 512 → L.mem r.2.1 (peAF (wa base 4096#u64) i) = 0#u64) ∧
      (∀ (Tb : Set U64) (Lv : U64 → Nat) (i : U64), i.val < 512 →
        PteRelA Tb Lv 1 (L.mem r.2.1 (peAF (wa base 4096#u64) i)) .invalidPTE) ⦄ := by
  have hf0 : base.val + 4096 ≤ 2 ^ 64 := by omega
  have hal8 : base.val % 8 = 0 := by omega
  have hl1 : (wa base 4096#u64).val = base.val + 4096 := by
    rw [wa_valP]
    have : (4096#u64 : U64).val = 4096 := rfl
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  -- the level-0 and level-1 words
  have hv : ∀ i : U64, i.val < 512 → (peAF base i).val = base.val + 8 * i.val := fun i hi => peAF_valA hf0 hi
  have hv1 : ∀ i : U64, i.val < 512 → (peAF (wa base 4096#u64) i).val = base.val + 4096 + 8 * i.val := by
    intro i hi
    rw [peAF_valA (by rw [hl1]; omega) hi, hl1]
  have hrd : ∀ (s2 : S) (i j : U64) (v : U64), i.val < 512 → j.val < 512 →
      L.mem (L.wr s2 (peAF base i) v) (peAF base j) = if i.val = j.val then v else L.mem s2 (peAF base j) := by
    intro s2 i j v hi hj
    rw [L.mem_wr s2 _ v _ (by show _ % 8 = 0; rw [hv i hi]; omega) (by show _ % 8 = 0; rw [hv j hj]; omega)]
    have : peAF base i = peAF base j ↔ i.val = j.val := by
      constructor
      · intro e
        have := congrArg UScalar.val e
        rw [hv i hi, hv j hj] at this
        omega
      · intro e
        rw [UScalar.eq_of_val_eq e]
    simp only [this]
  have hW : ∀ (s2 : S) (i : U64) (v : U64), i.val < 512 → WritesIn st s s2 (W7.R.ST.InWin base 4096) →
      WritesIn st s (L.wr s2 (peAF base i) v) (W7.R.ST.InWin base 4096) := by
    intro s2 i v hi ⟨k1, k2, k3⟩
    refine ⟨by rw [L.ksb_wr, k1], by rw [L.cpu_wr, k2], fun b hb hnb => ?_⟩
    have hne : peAF base i ≠ b := fun e => hnb (by
      subst e
      unfold W7.R.ST.InWin
      rw [hv i hi]
      omega)
    rw [L.mem_wr s2 _ v b (by show _ % 8 = 0; rw [hv i hi]; omega) hb, ite_eq_right hne, k3 b hb hnb]
  have h511 : vspace.HIGH_L0_INDEX.val = 511 := by simp [vspace.HIGH_L0_INDEX]
  have hloop : vspace.init_high_vspace_loop st ar s a base 0#u64 ⦃ s' => WritesIn st s s' (W7.R.ST.InWin base 4096) ∧
      ∀ j : U64, j.val < 512 → L.mem s' (peAF base j) = if j.val < 511 then k j else 0#u64 ⦄ := by
    unfold vspace.init_high_vspace_loop
    refine loop.spec_decr_nat (measure := fun x => 511 - x.2.val)
      (inv := fun x => x.2.val ≤ 511 ∧ WritesIn st s x.1 (W7.R.ST.InWin base 4096) ∧
        ∀ j : U64, j.val < 512 → L.mem x.1 (peAF base j) = if j.val < x.2.val then k j else 0#u64) _ _ _ ?_
      ⟨by simp, WritesIn.refl _ _, fun j hj => by rw [hz j hj, ite_eq_right (by simp)]⟩
    rintro ⟨s2, i⟩ ⟨hi, hw, hm⟩
    simp only at hi hw hm ⊢
    unfold vspace.init_high_vspace_loop.body
    by_cases hit : i < vspace.HIGH_L0_INDEX
    · rw [ite_eq_left hit]
      have hit' : i.val < 511 := by have : i.val < vspace.HIGH_L0_INDEX.val := hit; omega
      rw [hK i hit', bind_ok]
      have hstep : ∃ s3, (if k i != 0#u64 then (do
            let i1 ← i * 8#u64
            let i2 ← lift (core.num.U64.wrapping_add base i1)
            st.write s2 i2 (k i))
          else ok s2) = ok s3 ∧ WritesIn st s s3 (W7.R.ST.InWin base 4096) ∧
          ∀ j : U64, j.val < 512 → L.mem s3 (peAF base j) = if j.val < i.val + 1 then k j else 0#u64 := by
        by_cases he : k i = 0#u64
        · refine ⟨s2, ite_eq_right (by simp [he]), hw, fun j hj => ?_⟩
          rw [hm j hj]
          by_cases hji : j.val = i.val
          · obtain rfl : j = i := UScalar.eq_of_val_eq hji
            rw [ite_eq_right (by omega), ite_eq_left (by omega), he]
          · by_cases h : j.val < i.val
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)]
        · obtain ⟨i1, h1e, h1v⟩ := spec_exists_dut (U64.mul_spec (x := i) (y := 8#u64) (by scalar_tac))
          have h1 : i1.val = i.val * 8 := by simpa using h1v
          have hadr : core.num.U64.wrapping_add base i1 = peAF base i := by
            apply UScalar.eq_of_val_eq
            rw [hv i (by omega), wa_valP, h1, Nat.mod_eq_of_lt (by omega)]
            omega
          refine ⟨L.wr s2 (peAF base i) (k i), ?_, hW _ _ _ (by omega) hw, fun j hj => ?_⟩
          · rw [ite_eq_left (by simp [he]), h1e, bind_ok]
            simp only [lift, bind_ok]
            rw [hadr, L.write_eq]
          · rw [hrd s2 i j (k i) (by omega) hj, hm j hj]
            by_cases hji : i.val = j.val
            · obtain rfl : i = j := UScalar.eq_of_val_eq hji
              rw [ite_eq_left rfl, ite_eq_left (by omega)]
            · rw [ite_eq_right hji]
              by_cases h : j.val < i.val
              · rw [ite_eq_left h, ite_eq_left (by omega)]
              · rw [ite_eq_right h, ite_eq_right (by omega)]
      obtain ⟨s3, e3, hw3, hm3⟩ := hstep
      obtain ⟨i5, h5e, h5v⟩ := spec_exists_dut (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      have h5 : i5.val = i.val + 1 := by simpa using h5v
      rw [e3, bind_ok, h5e, bind_ok, WP.spec_ok]
      refine ⟨⟨show i5.val ≤ 511 by omega, hw3, fun j hj => ?_⟩, show 511 - i5.val < 511 - i.val by omega⟩
      show L.mem s3 (peAF base j) = if j.val < i5.val then k j else 0#u64
      rw [h5]
      exact hm3 j hj
    · rw [ite_eq_right hit, WP.spec_ok]
      have : i.val = 511 := by have : ¬ i.val < vspace.HIGH_L0_INDEX.val := hit; omega
      exact ⟨hw, fun j hj => by rw [hm j hj, this]⟩
  obtain ⟨s1, e1, hw1, hm1⟩ := spec_exists_dut hloop
  obtain ⟨i, hie, hiv⟩ := spec_exists_dut (U64.mul_spec (x := vspace.HIGH_L0_INDEX) (y := 8#u64) (by
    rw [h511]; scalar_tac))
  have hi : i.val = 4088 := by have := hiv; simp only [h511] at this; simpa using this
  have h511v : (511#u64 : U64).val = 511 := rfl
  have hadr : core.num.U64.wrapping_add base i = peAF base 511#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hv _ (by omega), wa_valP, hi, h511v, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨dp, edp, hdp⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.vspace.D_PXN_TABLE.spec
  obtain ⟨dv, edv, hdv⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.vspace.D_VALID.spec
  obtain ⟨dt, edt, hdt⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.vspace.D_TABLE_OR_PAGE.spec
  have einit : vspace.init_high_vspace st ar s a base =
      ok (L.wr s1 (peAF base 511#u64) (utHighDescA (wa base 4096#u64)), a) := by
    unfold vspace.init_high_vspace
    simp only [lift, bind_ok]
    rw [e1, bind_ok, hie, bind_ok]
    simp only [layout.paddr, bind_ok]
    rw [edp, bind_ok, edv, bind_ok, edt, bind_ok, hadr, L.write_eq, bind_ok, hdp, hdv, hdt]
    rfl
  have ecr : objects.create_object st ar s a nt base us dev =
      ok (.HighVSpace base false 0#u64, L.wr s1 (peAF base 511#u64) (utHighDescA (wa base 4096#u64)), a) := by
    obtain rfl : nt = 14#u64 := UScalar.eq_of_val_eq (by simp [hn])
    unfold objects.create_object objects.create_arch_object
    simp (config := { decide := true }) only [fl4_abi.consts.object.Tcb, fl4_abi.consts.object.Endpoint,
      fl4_abi.consts.object.Notification, fl4_abi.consts.object.CapTable, fl4_abi.consts.object.Untyped,
      fl4_abi.consts.object.SchedContext, fl4_abi.consts.object.Reply, fl4_abi.consts.object.ArmPageTable,
      fl4_abi.consts.object.ArmVSpace, fl4_abi.consts.object.ArmVcpu, fl4_abi.consts.object.ArmStage2VSpace,
      fl4_abi.consts.object.ArmHighVSpace, ↓reduceIte]
    rw [einit]
    simp only [bind_ok, uncurry_apply_pair]
  rw [ecr, WP.spec_ok]
  have hw2 := hW s1 511#u64 (utHighDescA (wa base 4096#u64)) (by omega) hw1
  have hlo : ∀ j : U64, j.val < 511 →
      L.mem (L.wr s1 (peAF base 511#u64) (utHighDescA (wa base 4096#u64))) (peAF base j) = k j := by
    intro j hj
    rw [hrd s1 511#u64 j _ (by omega) (by omega), ite_eq_right (by omega), hm1 j (by omega), ite_eq_left hj]
  have htop : L.mem (L.wr s1 (peAF base 511#u64) (utHighDescA (wa base 4096#u64))) (peAF base 511#u64) =
      utHighDescA (wa base 4096#u64) := by
    rw [hrd s1 511#u64 511#u64 _ (by omega) (by omega), ite_eq_left rfl]
  have hhi : ∀ i : U64, i.val < 512 →
      L.mem (L.wr s1 (peAF base 511#u64) (utHighDescA (wa base 4096#u64))) (peAF (wa base 4096#u64) i) = 0#u64 := by
    intro j hj
    rw [hw2.2.2 _ (by show _ % 8 = 0; rw [hv1 j hj]; omega) (by unfold W7.R.ST.InWin; rw [hv1 j hj]; omega), hz1 j hj]
  refine ⟨rfl, rfl, hw2, hlo, fun j hj => by rw [hlo j (by omega), hK0 j hj], ?_, hhi, fun Tb Lv j hj => ?_⟩
  · rw [htop]
    exact utHighDesc_relA _ (by rw [hl1]; omega) (by rw [hl1]; omega)
  · rw [hhi j hj]
    exact pteRelA_zero_inv Tb Lv 1

end

end

end Fl4ProofsA64.P3

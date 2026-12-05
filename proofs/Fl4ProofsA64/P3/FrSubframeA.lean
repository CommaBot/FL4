/-
P3 (aarch64, A64-P3 S3 gen 40, Step 3b):
- **Label 55 (`ARMPageDeriveSubframe`)** on `ArchTopPostA`: `subframe_dest_refinesA`,
  `ensure_empty_run_refinesA`, `cap_insert_frame_stepA`, `insert_subframes_refinesA`, `derive_subframe_jA`.
- **Complete `Cap::Frame` top (`decInv_frame_all_jA`)** on `ArchTopPostA` covering every label
  (49 `ARMPageMap`, 50 `ARMPageUnmap`, 51–54 page cache flushes, 55 `ARMPageDeriveSubframe`,
  56 `ARMPageTestAndClearAccessed`, 57 `ARMPageGetAddress`, and illegal labels).

No named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.FrReplyA
import Fl4ProofsA64.P3.InsDisA
import Fl4ProofsA64.P3.CnodeCapsA
import Fl4ProofsA64.P3.CnodeCopyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Subframe cap arithmetic, well-formedness, and `sameRegionAs` -/

section subframe_arith

theorem canonical_iff_rangeA (p : U64) :
    CapRt.Canonical p ↔ p.val < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ p.val := by
  unfold CapRt.Canonical
  have hlo : (∀ j (hj : j < 64), 47 ≤ j → p.bv[j] = false) ↔ p.val < 2 ^ 47 := by
    constructor
    · intro h
      by_contra hge
      push_neg at hge
      have hne : p.val / 2 ^ 47 ≠ 0 := by omega
      have hlt : p.val / 2 ^ 47 < 2 ^ 17 := by
        have := p.hBounds; simp [U64.size] at this; omega
      have hex : ∃ k < 17, (p.val / 2 ^ 47).testBit k = true := by
        by_contra hall
        push_neg at hall
        have hz : p.val / 2 ^ 47 = 0 := by
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          by_cases hk : k < 17
          · exact Bool.eq_false_iff.2 (hall k hk)
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
        exact hne hz
      obtain ⟨k, hk, htb⟩ := hex
      have h1 := h (47 + k) (by omega) (by omega)
      rw [BitVec.getElem_eq_testBit_toNat] at h1
      change p.val.testBit (47 + k) = false at h1
      rw [Nat.add_comm, ← Nat.testBit_div_two_pow] at h1
      rw [htb] at h1; cases h1
    · intro hlt j hj h47
      rw [BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) h47))
  have hhi : (∀ j (hj : j < 64), 47 ≤ j → p.bv[j] = true) ↔ 2 ^ 64 - 2 ^ 47 ≤ p.val := by
    constructor
    · intro h
      have hdiv : p.val / 2 ^ 47 = 2 ^ 17 - 1 := by
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk : k < 17
        · rw [Nat.testBit_div_two_pow, Nat.add_comm]
          have h1 := h (47 + k) (by omega) (by omega)
          rw [BitVec.getElem_eq_testBit_toNat] at h1
          change p.val.testBit (47 + k) = true at h1
          rw [h1]
          have h2 : (2 ^ 17 - 1 : Nat).testBit k = true := by
            rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
          exact h2.symm
        · have hlt : p.val / 2 ^ 47 < 2 ^ 17 := by
            have := p.hBounds; simp [U64.size] at this; omega
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_two_pow_sub_one, decide_eq_false hk]
      omega
    · intro hge j hj h47
      rw [BitVec.getElem_eq_testBit_toNat]
      have hlt : p.val < 2 ^ 64 := by have := p.hBounds; simp [U64.size] at this; exact this
      have hdiv : p.val / 2 ^ 47 = 2 ^ 17 - 1 := by omega
      change p.val.testBit j = true
      have hj' : j = (j - 47) + 47 := by omega
      rw [hj', ← Nat.testBit_div_two_pow, hdiv, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
  exact or_congr hlo hhi

theorem canonical_wa_subframeA {fp k : U64} (hc : CapRt.Canonical fp) (hal : fp.val % 2 ^ 21 = 0)
    (hk : k.val < 2 ^ 21) : CapRt.Canonical (wa fp k) := by
  rw [canonical_iff_rangeA] at hc ⊢
  have hfp : fp.val < 2 ^ 64 := by have := fp.hBounds; simp [U64.size] at this; exact this
  have hwa : (wa fp k).val = fp.val + k.val := by
    rw [wa_valP]
    have : fp.val + k.val < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt this
  rw [hwa]
  rcases hc with h | h
  · left; omega
  · right; omega

private theorem bv_one_toNat : (1 : BitVec 64).toNat = 1 := by
  change (BitVec.ofNat 64 1).toNat = 1
  rw [BitVec.toNat_ofNat]

private theorem bv_shl_one_toNat (b : Nat) (hb : b < 64) : ((1 : BitVec 64) <<< b).toNat = 2 ^ b := by
  rw [BitVec.toNat_shiftLeft, bv_one_toNat, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hb)

private theorem bv_sub1_toNat (x : BitVec 64) :
    (x - 1).toNat = if x.toNat = 0 then 2 ^ 64 - 1 else x.toNat - 1 := by
  have hx := x.isLt
  rw [BitVec.toNat_sub, bv_one_toNat]
  by_cases h : x.toNat = 0
  · rw [if_pos h, h, Nat.add_zero]
    exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 64) (by omega))
  · rw [if_neg h]
    have h1 : 2 ^ 64 - 1 + x.toNat = (x.toNat - 1) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private theorem spNoOv_nat {N a : Nat} (ha : a < N) (hN : 2 ^ 21 ≤ N)
    (hle : a ≤ if (a + 2 ^ 21) % N = 0 then N - 1 else (a + 2 ^ 21) % N - 1) :
    a + 2 ^ 21 ≤ N := by
  by_cases h : a + 2 ^ 21 ≤ N
  · exact h
  · have hm : (a + 2 ^ 21) % N = a + 2 ^ 21 - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, if_neg (by omega)] at hle
    omega

theorem subframe_spNoOvA {fp k : U64} (hno : SpNoOvA fp 21) (hk : k.val + 4096 ≤ 2 ^ 21) :
    SpNoOvA (wa fp k) 12 := by
  unfold SpNoOvA at hno ⊢
  rw [specPtr_wa]
  have hle : (specPtr fp).toNat ≤ (specPtr fp + ((1 : BitVec 64) <<< 21) - 1).toNat := BitVec.le_def.1 hno
  rw [bv_sub1_toNat, BitVec.toNat_add, bv_shl_one_toNat 21 (by omega)] at hle
  have h0 : (specPtr fp).toNat + 2 ^ 21 ≤ 2 ^ 64 :=
    spNoOv_nat (specPtr fp).isLt (Nat.pow_le_pow_right (by omega) (by omega)) hle
  rw [BitVec.le_def, bv_sub1_toNat, BitVec.toNat_add, BitVec.toNat_add, bv_shl_one_toNat 12 (by omega)]
  have hkv : k.bv.toNat = k.val := rfl
  have h1 : (specPtr fp).toNat + k.val < 2 ^ 64 := by omega
  have hadd : (specPtr fp + k.bv).toNat = (specPtr fp).toNat + k.val := by
    rw [BitVec.toNat_add, hkv, Nat.mod_eq_of_lt h1]
  rw [hkv, Nat.mod_eq_of_lt h1, hadd]
  by_cases htop : (specPtr fp).toNat + k.val + 2 ^ 12 = 2 ^ 64
  · rw [htop, Nat.mod_self, if_pos rfl]; omega
  · have hlt : (specPtr fp).toNat + k.val + 2 ^ 12 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, if_neg (by omega)]; omega

theorem subframe_wfA {fp rt asid va k vm : U64} {mp e : Bool}
    (hwf : CapWfA (.Frame fp .Large rt false mp e asid va))
    (hvm : 1 ≤ vm.val ∧ vm.val ≤ 3) (hk : k.val + 4096 ≤ 2 ^ 21) :
    CapWfA (.Frame (wa fp k) .Small vm false false false 0#u64 0#u64) := by
  obtain ⟨-, -, -, hno⟩ := hwf
  refine ⟨hvm.1, hvm.2, ⟨by simp, fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩, subframe_spNoOvA hno hk⟩

theorem subframe_encWfA {fp k vm : U64} (hc : CapRt.Canonical fp) (hal : fp.val % 2 ^ 21 = 0)
    (hvm : 1 ≤ vm.val ∧ vm.val ≤ 3) (hk : k.val < 2 ^ 21) :
    CapRt.EncWf (.Frame (wa fp k) .Small vm false false false 0#u64 0#u64) := by
  refine ⟨canonical_wa_subframeA hc hal hk, by omega, by simp, ?_⟩
  rw [canonical_iff_rangeA]; left; simp

theorem subframe_srA {fp rt asid va k vm : U64} {mp e : Bool}
    (hwf : CapWfA (.Frame fp .Large rt false mp e asid va)) (hk : k.val + 4096 ≤ 2 ^ 21) :
    Fl4SpecA64.sameRegionAs
      (absCapA (.Frame fp .Large rt false mp e asid va))
      (absCapA (.Frame (wa fp k) .Small vm false false false 0#u64 0#u64)) := by
  obtain ⟨-, -, -, hno⟩ := hwf
  unfold SpNoOvA at hno
  have hle : (specPtr fp).toNat ≤ (specPtr fp + ((1 : BitVec 64) <<< 21) - 1).toNat := BitVec.le_def.1 hno
  rw [bv_sub1_toNat, BitVec.toNat_add, bv_shl_one_toNat 21 (by omega)] at hle
  have h0 : (specPtr fp).toNat + 2 ^ 21 ≤ 2 ^ 64 :=
    spNoOv_nat (specPtr fp).isLt (Nat.pow_le_pow_right (by omega) (by omega)) hle
  have hkv : k.bv.toNat = k.val := rfl
  have htopA : (specPtr fp + ((1 : BitVec 64) <<< 21) - 1).toNat = (specPtr fp).toNat + 2 ^ 21 - 1 := by
    rw [bv_sub1_toNat, BitVec.toNat_add, bv_shl_one_toNat 21 (by omega)]
    by_cases h : (specPtr fp).toNat + 2 ^ 21 = 2 ^ 64
    · rw [h, Nat.mod_self, if_pos rfl]
    · rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
  have htopB : (specPtr fp + k.bv + ((1 : BitVec 64) <<< 12) - 1).toNat = (specPtr fp).toNat + k.val + 2 ^ 12 - 1 := by
    have hadd : (specPtr fp + k.bv).toNat = (specPtr fp).toNat + k.val := by
      rw [BitVec.toNat_add, hkv, Nat.mod_eq_of_lt (by omega)]
    rw [bv_sub1_toNat, BitVec.toNat_add, hadd, bv_shl_one_toNat 12 (by omega)]
    by_cases h : (specPtr fp).toNat + k.val + 2 ^ 12 = 2 ^ 64
    · rw [h, Nat.mod_self, if_pos rfl]
    · rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]
  have hmain : specPtr fp ≤ specPtr fp + k.bv ∧
      specPtr fp + ((1 : BitVec 64) <<< 21) - 1 ≥ specPtr fp + k.bv + ((1 : BitVec 64) <<< 12) - 1 ∧
      specPtr fp + k.bv ≤ specPtr fp + k.bv + ((1 : BitVec 64) <<< 12) - 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [BitVec.le_def, BitVec.toNat_add, hkv, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ge_iff_le, BitVec.le_def]
      change (specPtr fp + k.bv + ((1 : BitVec 64) <<< 12) - 1).toNat ≤ (specPtr fp + ((1 : BitVec 64) <<< 21) - 1).toNat
      rw [htopA, htopB]; omega
    · rw [BitVec.le_def, htopB, BitVec.toNat_add, hkv, Nat.mod_eq_of_lt (by omega)]; omega
  cases e <;>
    simp only [absCapA, absFrameE, Bool.false_eq_true, ↓reduceIte, frameSizeOfA, Fl4SpecA64.sameRegionAs,
      Fl4SpecA64.archSameRegionAs, Fl4SpecA64.ExtArchCap.sameRegionWith, Fl4SpecA64.frameInRegion,
      Fl4SpecA64.ArchCap.isFrameCap, Fl4SpecA64.ArchCap.acapObj, Fl4SpecA64.ArchCap.acapFsize,
      Fl4SpecA64.pageBitsForSize, specPtr_wa] <;>
    exact ⟨trivial, hmain⟩

open Classical in
theorem subframe_derivA {fp rt asid va k vm : U64} {mp e : Bool}
    (hwf : CapWfA (.Frame fp .Large rt false mp e asid va)) (hk : k.val + 4096 ≤ 2 ^ 21) :
    Fl4SpecA64.shouldBeParentOf
      (absCapA (.Frame fp .Large rt false mp e asid va)) true
      (absCapA (.Frame (wa fp k) .Small vm false false false 0#u64 0#u64))
      (decide (Fl4SpecA64.isCapRevocable
        (absCapA (.Frame (wa fp k) .Small vm false false false 0#u64 0#u64))
        (absCapA (.Frame fp .Large rt false mp e asid va)))) :=
  derivA_of _ _ (subframe_srA hwf hk) (fun _ _ _ h => by rcases h with h | h <;> cases h)

theorem natToCref_eq_bitsOfA (r n : Nat) (hr : r ≤ 64) :
    Fl4SpecA64.natToCref r n = bitsOfA (n % 2 ^ 64) r := by
  unfold Fl4SpecA64.natToCref Fl4SpecA64.wordBits
  rw [toBl_dropA _ r hr, BitVec.toNat_ofNat]

theorem natToCref_lengthA (r n : Nat) (hr : r ≤ 64) :
    (Fl4SpecA64.natToCref r n).length = r := by
  rw [natToCref_eq_bitsOfA r n hr]; simp

theorem cslotAddr_natToCrefA (dest : U64) (r : Nat) (hr : 1 ≤ r ∧ r ≤ 58) (i : Nat) (hi : i < 2 ^ r) :
    cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r i) = wa dest ⟨BitVec.ofNat 64 (i * 32)⟩ := by
  have hi64 : i * 32 < 2 ^ 64 := by
    have h2 : 2 ^ r ≤ 2 ^ 58 := Nat.pow_le_pow_right (by omega) hr.2; omega
  have hof : Fl4SpecA64.ofBl (Fl4SpecA64.natToCref r i) = BitVec.ofNat 64 i := by
    rw [natToCref_eq_bitsOfA r i (by omega), ofBl_bitsOfA _ r (by omega),
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi]
  unfold cslotAddrA; dsimp only; rw [slotAddrA_sp, hof]
  apply UScalar.eq_of_val_eq
  rw [wa_valP]
  change (dest.bv + BitVec.ofNat 64 i * 32#64).toNat = (dest.val + (BitVec.ofNat 64 (i * 32)).toNat) % 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hdv : dest.bv.toNat = dest.val := rfl
  rw [hdv, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 32 < 2 ^ 64),
    Nat.mod_eq_of_lt hi64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]

theorem slotIndex_eqA (dest idx : U64) (h : idx.val < 2 ^ 58) :
    obj.Slot.index dest idx = ok (wa dest ⟨BitVec.ofNat 64 (idx.val * 32)⟩) := by
  unfold obj.Slot.index
  simp only [lift, bind_ok]
  congr 1; congr 1
  apply UScalar.eq_of_val_eq
  have h32 : layout.cte.SIZE = 32#u64 := by unfold layout.cte.SIZE; rfl
  rw [h32, core.num.U64.wrapping_mul_val_eq]
  have h32v : (32#u64 : U64).val = 32 := rfl
  have hbv : (⟨BitVec.ofNat 64 (idx.val * 32)⟩ : U64).val = (BitVec.ofNat 64 (idx.val * 32)).toNat := rfl
  rw [h32v, hbv, BitVec.toNat_ofNat]
  simp only [UScalar.size_UScalarTyU64, U64.size_def, U64.numBits, UScalarTy.U64_numBits_eq]

end subframe_arith

/-! ## `CarryA` and single-step `cap_insert` for a `.Frame` cap -/

section frame_ins
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem insA_chunkA {mem mem' : U64 → U64} {ss sd : U64}
    (hss_nf : ¬ NfKeyA (okeyA (capAtA mem ss)))
    (hsd_nf : ¬ NfKeyA (okeyA (capAtA mem' sd))) :
    ∀ (ch : List U64), ch.Nodup → sd ∉ ch →
      (∀ y ∈ ch, capAtA mem' y = capAtA mem y) →
      (∀ (i j k : Nat) y z y', ch[i]? = some y → ch[j]? = some z → ch[k]? = some y' →
        i < j → j < k → okeyA (capAtA mem y) = okeyA (capAtA mem y') → okeyA (capAtA mem y) ≠ none →
        NfKeyA (okeyA (capAtA mem y)) → okeyA (capAtA mem z) = okeyA (capAtA mem y)) →
      ∀ (i j k : Nat) y z y', (insA ss sd ch)[i]? = some y → (insA ss sd ch)[j]? = some z → (insA ss sd ch)[k]? = some y' →
        i < j → j < k → okeyA (capAtA mem' y) = okeyA (capAtA mem' y') → okeyA (capAtA mem' y) ≠ none →
        NfKeyA (okeyA (capAtA mem' y)) → okeyA (capAtA mem' z) = okeyA (capAtA mem' y) := by
  intro ch
  induction ch with
  | nil => intro _ _ _ _ i _ _ _ _ _ hi; simp [insA] at hi
  | cons x l ih =>
    intro hnd hsd heq hch i j k y z y' hi hj hk hij hjk hyy' hne hnf
    rw [List.nodup_cons] at hnd
    have hxl : x ≠ sd ∧ sd ∉ l := ⟨fun e => hsd (e ▸ List.mem_cons_self), fun h => hsd (List.mem_cons_of_mem x h)⟩
    have heq_x : capAtA mem' x = capAtA mem x := heq x List.mem_cons_self
    have heq_l : ∀ y ∈ l, capAtA mem' y = capAtA mem y := fun y hy => heq y (List.mem_cons_of_mem x hy)
    have hch_l : ∀ i j k y z y', l[i]? = some y → l[j]? = some z → l[k]? = some y' →
        i < j → j < k → okeyA (capAtA mem y) = okeyA (capAtA mem y') → okeyA (capAtA mem y) ≠ none →
        NfKeyA (okeyA (capAtA mem y)) → okeyA (capAtA mem z) = okeyA (capAtA mem y) :=
      fun i j k y z y' h1 h2 h3 h4 h5 => hch (i + 1) (j + 1) (k + 1) y z y' h1 h2 h3 (by omega) (by omega)
    unfold insA at hi hj hk
    by_cases hxs : x = ss
    · rw [if_pos hxs] at hi hj hk
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; rw [heq_x, hxs] at hnf; exact absurd hnf hss_nf
      | succ i =>
        cases i with
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; exact absurd hnf hsd_nf
        | succ i =>
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
          simp only [List.getElem?_cons_succ] at hi hj hk
          rw [heq_l y (List.mem_of_getElem? hi), heq_l y' (List.mem_of_getElem? hk)] at hyy'
          rw [heq_l y (List.mem_of_getElem? hi)] at hne hnf ⊢
          rw [heq_l z (List.mem_of_getElem? hj)]
          exact hch_l i j' k' y z y' hi hj hk (by omega) (by omega) hyy' hne hnf
    · rw [if_neg hxs] at hi hj hk
      cases i with
      | succ i =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [List.getElem?_cons_succ] at hi hj hk
        exact ih hnd.2 hxl.2 heq_l hch_l i j' k' y z y' hi hj hk (by omega) (by omega) hyy' hne hnf
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [List.getElem?_cons_succ] at hj hk
        by_cases hss : ss ∈ l
        swap
        · rw [insA_of_not_mem hss] at hj hk
          rw [heq_x, heq_l y' (List.mem_of_getElem? hk)] at hyy'
          rw [heq_x] at hne hnf ⊢
          rw [heq_l z (List.mem_of_getElem? hj)]
          exact hch 0 (j' + 1) (k' + 1) x z y' rfl hj hk (by omega) (by omega) hyy' hne hnf
        · have hins_split : ∀ (m : List U64), m.Nodup → ss ∈ m →
              ∃ p, m[p]? = some ss ∧ insA ss sd m = m.take (p + 1) ++ sd :: m.drop (p + 1) := by
            intro m
            induction m with
            | nil => intro _ h; cases h
            | cons a r ihr =>
              intro hnd' hm
              rw [List.nodup_cons] at hnd'
              unfold insA
              by_cases ha : a = ss
              · subst ha; rw [if_pos rfl]; exact ⟨0, rfl, rfl⟩
              · rw [if_neg ha]
                have hr : ss ∈ r := (List.mem_cons.1 hm).resolve_left (Ne.symm ha)
                obtain ⟨p, hp, heq'⟩ := ihr hnd'.2 hr
                exact ⟨p + 1, hp, by simp [heq']⟩
          obtain ⟨p, hp, hsp⟩ := hins_split l hnd.2 hss
          have hplt : p < l.length := (List.getElem?_eq_some_iff.1 hp).1
          have hget : ∀ t, (insA ss sd l)[t]? =
              if t ≤ p then l[t]? else if t = p + 1 then some sd else l[t - 1]? := by
            intro t
            rw [hsp]
            by_cases h1 : t ≤ p
            · rw [if_pos h1, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
            · rw [if_neg h1, List.getElem?_append_right (by simp; omega)]
              have hlen : (l.take (p + 1)).length = p + 1 := by simp; omega
              rw [hlen]
              by_cases h2 : t = p + 1
              · rw [if_pos h2, h2, Nat.sub_self]; rfl
              · rw [if_neg h2]
                obtain ⟨d, hd⟩ : ∃ d, t - (p + 1) = d + 1 := ⟨t - (p + 2), by omega⟩
                rw [hd, List.getElem?_cons_succ, List.getElem?_drop]
                congr 1; omega
          have hk_ne : k' ≠ p + 1 := by
            intro e; rw [e, hget, if_neg (by omega), if_pos rfl] at hk
            cases hk; rw [hyy'] at hnf; exact absurd hnf hsd_nf
          by_cases hk_lt : k' ≤ p
          · rw [hget j', if_pos (by omega)] at hj
            rw [hget k', if_pos hk_lt] at hk
            rw [heq_x, heq_l y' (List.mem_of_getElem? hk)] at hyy'
            rw [heq_x] at hne hnf ⊢
            rw [heq_l z (List.mem_of_getElem? hj)]
            exact hch 0 (j' + 1) (k' + 1) x z y' rfl hj hk (by omega) (by omega) hyy' hne hnf
          · rw [hget k', if_neg hk_lt, if_neg hk_ne] at hk
            rw [heq_x, heq_l y' (List.mem_of_getElem? hk)] at hyy'
            rw [heq_x] at hne hnf
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
            have hkm : (x :: l)[m + 1]? = some y' := by simpa using hk
            have hss_eq := hch 0 (p + 1) (m + 1) x ss y' rfl hp hkm
              (by omega) (by omega) hyy' hne hnf
            exact absurd (hss_eq ▸ hnf) hss_nf

theorem finMA_insFrameA {mem mem' : U64 → U64} {G : List (List U64)} {ss sd q vm : U64}
    (hF : FinMA mem G) (hnd : G.flatten.Nodup) (hdG : sd ∉ G.flatten)
    (heq : ∀ y ∈ G.flatten, capAtA mem' y = capAtA mem y)
    (hss_nf : ¬ NfKeyA (okeyA (capAtA mem ss)))
    (hsd : capAtA mem' sd = .Frame q .Small vm false false false 0#u64 0#u64)
    (hfr : ∀ w ∈ G.flatten, OvlA (absCapA (capAtA mem' sd)) (absCapA (capAtA mem w)) →
      isFrameA (capAtA mem w) = true ∧ ∃ ch ∈ G, ss ∈ ch ∧ w ∈ ch) :
    FinMA mem' (insG ss sd G) := by
  have hmem : ∀ y ∈ (insG ss sd G).flatten, y = sd ∨ y ∈ G.flatten := by
    intro y hy
    obtain ⟨ch', hch', hych'⟩ := List.mem_flatten.1 hy
    rw [insG, List.mem_map] at hch'
    obtain ⟨ch, hch, rfl⟩ := hch'
    by_cases hss : ss ∈ ch
    · have := (insA_perm (dest := sd) hss).mem_iff.1 hych'
      rcases List.mem_cons.1 this with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (List.mem_flatten.2 ⟨ch, hch, h⟩)
    · rw [insA_of_not_mem hss] at hych'
      exact Or.inr (List.mem_flatten.2 ⟨ch, hch, hych'⟩)
  have huniq : ∀ ch1 ∈ G, ∀ ch2 ∈ G, ∀ z, z ∈ ch1 → z ∈ ch2 → ch1 = ch2 := by
    have : ∀ L : List (List U64), L.flatten.Nodup → ∀ ch1 ∈ L, ∀ ch2 ∈ L, ∀ z, z ∈ ch1 → z ∈ ch2 → ch1 = ch2 := by
      intro L
      induction L with
      | nil => intro _ _ h; cases h
      | cons a l ih =>
        intro hn ch1 h1 ch2 h2 z hz1 hz2
        rw [List.flatten_cons, List.nodup_append] at hn
        rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
        · rfl
        · exact absurd rfl (hn.2.2 z hz1 z (List.mem_flatten.2 ⟨ch2, h2', hz2⟩))
        · exact absurd rfl (hn.2.2 z hz2 z (List.mem_flatten.2 ⟨ch1, h1', hz1⟩))
        · exact ih hn.2.1 ch1 h1' ch2 h2' z hz1 hz2
    exact this G hnd
  have hsd_in : ∀ ch ∈ G, sd ∈ insA ss sd ch → ss ∈ ch := by
    intro ch hch h
    by_contra hns
    rw [insA_of_not_mem hns] at h
    exact hdG (List.mem_flatten.2 ⟨ch, hch, h⟩)
  have hsd_nf : ¬ NfKeyA (okeyA (capAtA mem' sd)) := by
    rw [hsd]; intro h; exact h q .Small false rfl
  have hfr_sd : isFrameA (capAtA mem' sd) = true := by rw [hsd]; rfl
  have hzb_sd : isZbA (capAtA mem' sd) = false := by rw [hsd]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `conn`
    intro ch1' h1 ch2' h2 x hx y hy ho
    rw [insG, List.mem_map] at h1 h2
    obtain ⟨ch1, hch1, rfl⟩ := h1
    obtain ⟨ch2, hch2, rfl⟩ := h2
    congr 1
    by_cases hx' : x = sd
    · subst x
      have hs1 : ss ∈ ch1 := hsd_in ch1 hch1 hx
      by_cases hy' : y = sd
      · subst y
        exact huniq ch1 hch1 ch2 hch2 ss hs1 (hsd_in ch2 hch2 hy)
      · have hy2 : y ∈ ch2 := by
          by_cases h : ss ∈ ch2
          · exact (List.mem_cons.1 ((insA_perm (dest := sd) h).mem_iff.1 hy)).resolve_left hy'
          · rwa [insA_of_not_mem h] at hy
        rw [heq y (List.mem_flatten.2 ⟨ch2, hch2, hy2⟩)] at ho
        obtain ⟨-, ch, hch, hsc, hyc⟩ := hfr y (List.mem_flatten.2 ⟨ch2, hch2, hy2⟩) ho
        exact (huniq ch1 hch1 ch hch ss hs1 hsc).trans (huniq ch hch ch2 hch2 y hyc hy2)
    · have hx1 : x ∈ ch1 := by
        by_cases h : ss ∈ ch1
        · exact (List.mem_cons.1 ((insA_perm (dest := sd) h).mem_iff.1 hx)).resolve_left hx'
        · rwa [insA_of_not_mem h] at hx
      by_cases hy' : y = sd
      · subst y
        have hs2 : ss ∈ ch2 := hsd_in ch2 hch2 hy
        rw [heq x (List.mem_flatten.2 ⟨ch1, hch1, hx1⟩)] at ho
        obtain ⟨-, ch, hch, hsc, hxc⟩ := hfr x (List.mem_flatten.2 ⟨ch1, hch1, hx1⟩) ho.symm
        exact (huniq ch1 hch1 ch hch x hx1 hxc).trans (huniq ch hch ch2 hch2 ss hsc hs2)
      · have hy2 : y ∈ ch2 := by
          by_cases h : ss ∈ ch2
          · exact (List.mem_cons.1 ((insA_perm (dest := sd) h).mem_iff.1 hy)).resolve_left hy'
          · rwa [insA_of_not_mem h] at hy
        rw [heq x (List.mem_flatten.2 ⟨ch1, hch1, hx1⟩), heq y (List.mem_flatten.2 ⟨ch2, hch2, hy2⟩)] at ho
        exact hF.conn ch1 hch1 ch2 hch2 x hx1 y hy2 ho
  · -- `chunk`
    intro ch' hch' i j k y z y' hi hj hk hij hjk hyy' hne hnf
    rw [insG, List.mem_map] at hch'
    obtain ⟨ch, hch, rfl⟩ := hch'
    have hnd_ch : ch.Nodup := (List.nodup_flatten.1 hnd).1 ch hch
    have hsd_ch : sd ∉ ch := fun h => hdG (List.mem_flatten.2 ⟨ch, hch, h⟩)
    have heq_ch : ∀ w ∈ ch, capAtA mem' w = capAtA mem w := fun w hw => heq w (List.mem_flatten.2 ⟨ch, hch, hw⟩)
    exact insA_chunkA hss_nf hsd_nf ch hnd_ch hsd_ch heq_ch (hF.chunk ch hch) i j k y z y' hi hj hk hij hjk hyy' hne hnf
  · -- `key`
    intro x hx y hy hne ho hzx hzy hnf
    by_cases hx' : x = sd
    · subst x
      have hyG : y ∈ G.flatten := (hmem y hy).resolve_left hne.symm
      rw [heq y hyG] at ho hnf
      exact absurd ⟨hfr_sd, (hfr y hyG ho).1⟩ hnf
    · by_cases hy' : y = sd
      · subst y
        have hxG : x ∈ G.flatten := (hmem x hx).resolve_left hx'
        rw [heq x hxG] at ho hnf
        exact absurd ⟨(hfr x hxG ho.symm).1, hfr_sd⟩ hnf
      · have hxG : x ∈ G.flatten := (hmem x hx).resolve_left hx'
        have hyG : y ∈ G.flatten := (hmem y hy).resolve_left hy'
        rw [heq x hxG] at ho hzx hnf ⊢
        rw [heq y hyG] at ho hzy hnf ⊢
        exact hF.key x hxG y hyG hne ho hzx hzy hnf
  · -- `zfin`
    intro x hx y hy hne hzx ho
    have hx' : x ≠ sd := fun e => by rw [e, hzb_sd] at hzx; cases hzx
    have hxG : x ∈ G.flatten := (hmem x hx).resolve_left hx'
    by_cases hy' : y = sd
    · subst y
      rw [heq x hxG] at hzx ho
      have hfx := (hfr x hxG ho.symm).1
      cases hc : capAtA mem x <;> rw [hc] at hzx hfx <;> simp [isFrameA, isZbA] at hzx hfx
    · have hyG : y ∈ G.flatten := (hmem y hy).resolve_left hy'
      rw [heq x hxG] at hzx ho; rw [heq y hyG] at ho
      exact hF.zfin x hxG y hyG hne hzx ho

private theorem utInvA_insSubframeA {s1 s2 : S} {OS : Set U64} {par : U64 → Option U64}
    (hU : UtInvA st OS par s1) (hP : ParIn OS par) {src dest : U64}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdp : ∀ z, par z ≠ some dest) (hdn : par dest = none)
    (hk : ∀ y ∈ OS, y ≠ dest → capA st s2 y = capA st s1 y)
    {fp rt asid va k vm : U64} {mp e : Bool}
    (hcs : capA st s1 src = .Frame fp .Large rt false mp e asid va)
    (hcd : capA st s2 dest = .Frame (wa fp k) .Small vm false false false 0#u64 0#u64)
    (hfpAl : fp.val % 2 ^ 21 = 0) (hkB : k.val + 4096 ≤ 2 ^ 21) (bp : Bool) :
    UtInvA st OS (Function.update par dest (if bp then some src else par src)) s2 := by
  have hnp : (if bp then some src else par src) ≠ some dest := by cases bp <;> simp [hsd, hdp src]
  have hD : ∀ y x, Fl4Proofs.P3.Mdb.Desc (Function.update par dest (if bp then some src else par src)) y x ↔
      Fl4Proofs.P3.Mdb.Desc par y x ∨ (y = dest ∧ ((bp = true ∧ x = src) ∨ Fl4Proofs.P3.Mdb.Desc par src x)) := by
    intro y x; rw [Fl4Proofs.P3.Mdb.desc_update_iff hdp hdn hnp, npA_desc_iff]
  have ndD : ∀ x, ¬ Fl4Proofs.P3.Mdb.Desc par dest x := fun x => Fl4Proofs.P3.Mdb.not_desc_of_none hdn
  have nDd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y dest := fun y => Fl4Proofs.P3.Mdb.not_desc_of_no_child hdp
  have hfpFit : fp.val + 2 ^ 21 ≤ 2 ^ 64 := by have : fp.val < 2 ^ 64 := fp.hBounds; omega
  have hbaseS : baseA (capA st s1 src) = fp.val := by
    rw [hcs]; unfold baseA; rw [ptrA_of rfl]
  have htopS : topA (capA st s1 src) = fp.val + 2 ^ 21 - 1 := by
    rw [hcs]; unfold topA
    rw [ptrA_of rfl, sizeA_of (v := 21#u64) rfl]
    have hm : (mskA 21#u64).val = 2 ^ 21 - 1 := mskA_val (by decide)
    rw [wa_valP, hm]; exact Nat.mod_eq_of_lt (by omega)
  have hbaseD : baseA (capA st s2 dest) = fp.val + k.val := by
    rw [hcd]; unfold baseA; rw [ptrA_of rfl, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  have htopD : topA (capA st s2 dest) = fp.val + k.val + 4095 := by
    rw [hcd]; unfold topA
    rw [ptrA_of rfl, sizeA_of (v := 12#u64) rfl]
    have hm : (mskA 12#u64).val = 4095 := mskA_val (by decide)
    have hfk : (wa fp k).val = fp.val + k.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    rw [wa_valP, hfk, hm]; exact Nat.mod_eq_of_lt (by omega)
  have hphysS : physA (capA st s1 src) = true := by rw [hcs]; exact physA_of rfl
  have hphysD : physA (capA st s2 dest) = true := by rw [hcd]; exact physA_of rfl
  have hnuS : isUtA (capA st s1 src) = false := by rw [hcs]; rfl
  have hnuD : isUtA (capA st s2 dest) = false := by rw [hcd]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reg
    intro x hx hp
    by_cases hxd : x = dest
    · subst hxd; rw [hbaseD, htopD]; omega
    · rw [hk x hx hxd] at hp ⊢; exact hU.reg x hx hp
  · -- inc
    intro x hx p b i d hxu y hyd
    have hxd : x ≠ dest := fun he => by rw [he, hcd] at hxu; cases hxu
    rw [hk x hx hxd] at hxu
    have hxs : x ≠ src := fun he => by rw [he, hcs] at hxu; cases hxu
    rw [hD] at hyd
    rcases hyd with hy0 | ⟨rfl, ⟨-, he⟩ | hds⟩
    · have hyd' : y ≠ dest := fun he => ndD x (he ▸ hy0)
      have hyOS : y ∈ OS := (desc_in hP hy0).1
      rw [hk y hyOS hyd']; exact hU.inc x hx p b i d hxu y hy0
    · exact absurd he hxs
    · obtain ⟨-, hb, ht⟩ := hU.inc x hx p b i d hxu src hds
      rw [hbaseS] at hb; rw [htopS] at ht
      exact ⟨hphysD, by rw [hbaseD]; omega, by rw [htopD]; omega⟩
  · -- noov
    intro x hx p b i d hxu y hy hp
    have hxd : x ≠ dest := fun he => by rw [he, hcd] at hxu; cases hxu
    rw [hk x hx hxd] at hxu
    by_cases hyd : y = dest
    · subst hyd
      rcases hU.noov x hx p b i d hxu src hsrc hphysS with hdis | ⟨hu, -⟩
      · left; rcases hdis with h1 | h2
        · left; rw [htopS] at h1; rw [htopD]; omega
        · right; rw [hbaseS] at h2; rw [hbaseD]; omega
      · rw [hnuS] at hu; cases hu
    · rw [hk y hy hyd] at hp ⊢; rw [hk x hx hxd]
      exact hU.noov x hx p b i d hxu y hy hp
  · -- excl
    intro x hx y hy hxy p b i i' d d' h1 h2
    have hxd : x ≠ dest := fun he => by rw [he, hcd] at h1; cases h1
    have hyd : y ≠ dest := fun he => by rw [he, hcd] at h2; cases h2
    rw [hk x hx hxd] at h1; rw [hk y hy hyd] at h2
    exact hU.excl x hx y hy hxy p b i i' d d' h1 h2
  · -- fib
    intro x hx p b i d hxu
    have hxd : x ≠ dest := fun he => by rw [he, hcd] at hxu; cases hxu
    rw [hk x hx hxd] at hxu; exact hU.fib x hx p b i d hxu
  · -- drange
    intro x hx p b i d hxu y hy hyx hp hnd
    have hxd : x ≠ dest := fun he => by rw [he, hcd] at hxu; cases hxu
    rw [hk x hx hxd] at hxu
    have hxs : x ≠ src := fun he => by rw [he, hcs] at hxu; cases hxu
    by_cases hyd : y = dest
    · subst hyd
      have hndS : ¬ DisjA (capA st s1 src) (capA st s1 x) := fun hdis => hnd (by
        rw [hk x hx hxd]
        rcases hdis with h1 | h2
        · left; rw [htopS] at h1; rw [htopD]; omega
        · right; rw [hbaseS] at h2; rw [hbaseD]; omega)
      rcases hU.drange x hx p b i d hxu src hsrc hxs.symm hphysS hndS with h1 | h2
      · left; exact (hD y x).2 (Or.inr ⟨rfl, Or.inr h1⟩)
      · have := hU.anc src x h2 (by rw [hxu]; rfl)
        rw [hnuS] at this; cases this
    · rw [hk y hy hyd] at hp hnd; rw [hk x hx hxd] at hnd
      rcases hU.drange x hx p b i d hxu y hy hyx hp hnd with h1 | h2
      · left; exact (hD y x).2 (Or.inl h1)
      · right; exact (hD x y).2 (Or.inl h2)
  · -- anc
    intro x y hyd hu
    rw [hD] at hyd
    rcases hyd with hy0 | ⟨rfl, -⟩
    · have hyd' : y ≠ dest := fun he => ndD x (he ▸ hy0)
      have hxd' : x ≠ dest := fun he => nDd y (he ▸ hy0)
      have ⟨hyOS, hxOS⟩ := desc_in hP hy0
      rw [hk y hyOS hyd'] at hu; rw [hk x hxOS hxd']
      exact hU.anc x y hy0 hu
    · rw [hnuD] at hu; cases hu

private theorem insWC_tree_subframeA {T Ω Sg OS : Set U64} {G : List (List U64)} {par : U64 → Option U64}
    (hO : OSOK T Ω Sg OS) {s1 : S} (hT : TreeA st OS G par s1) {src dest : U64}
    {fp rt asid va k vm : U64} {mp e : Bool}
    (hsrc : src ∈ G.flatten) (hd : dest ∈ OS) (hd0 : capA st s1 dest = .Null)
    (hdc : obj.sext48 dest = ok dest)
    (hsc : capA st s1 src = .Frame fp .Large rt false mp e asid va)
    (hfpC : CapRt.Canonical fp) (hfpAl : fp.val % 2 ^ 21 = 0)
    (hvm : 1 ≤ vm.val ∧ vm.val ≤ 3) (hkB : k.val + 4096 ≤ 2 ^ 21) (bp : Bool)
    (hsib : bp = false → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y src) :
    cdt.insert_with_cap st s1
      (.Frame (wa fp k) .Small vm false false false 0#u64 0#u64) (capA st s1 src) src dest ⦃ s2 =>
      TreeA st OS (insG src dest G)
        (Function.update par dest (if bp then some src else par src)) s2 ⦄ := by
  set nc : capability.Cap := .Frame (wa fp k) .Small vm false false false 0#u64 0#u64
  have hM := hT.lk
  have h0 : ∀ y ∈ OS, y ≠ 0#u64 := hO.nz
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have F := hM.lkF h0
  have os := inOS src hsrc
  have hs0 : capA st s1 src ≠ .Null := ((hM.members src).1 hsrc).2
  have dG : dest ∉ G.flatten := fun hm => ((hM.members dest).1 hm).2 hd0
  have hsd : src ≠ dest := fun e' => dG (e' ▸ hsrc)
  have hNm : NxA st s1 src ≠ 0#u64 → NxA st s1 src ∈ G.flatten := F.nxm _ hsrc
  have hNd : NxA st s1 src ≠ dest := fun e' => by
    have h1 : NxA st s1 src ≠ 0#u64 := fun e0 => h0 dest hd (e' ▸ e0)
    exact dG (e' ▸ hNm h1)
  have hw : CapRt.EncWf nc := subframe_encWfA hfpC hfpAl hvm (by omega)
  have hnf0 : ¬ FullCondA (capA st s1 src) nc := by
    rw [hsc]; unfold FullCondA; simp [nc]
  refine WP.spec_mono (WP.spec_and
    (cdt.insert_with_cap.lr hO (LR.self s1) os hd hsd hdc rfl hs0 hw (fun h => inOS _ (hNm h)))
    (insWC_walkA hO os hd hsd rfl hw (fun h => inOS _ (hNm h)))) ?_
  rintro s2 ⟨⟨hL, ed, -, -, ek, -⟩, -, -, -, hnf⟩
  have hsrc_eq : capA st s2 src = capA st s1 src := hnf hnf0
  have hkAll : ∀ y ∈ OS, y ≠ dest → capA st s2 y = capA st s1 y := fun y hy hyd => by
    by_cases hys : y = src
    · subst hys; exact hsrc_eq
    · exact ek y hy hys hyd
  have hLk : MdbLk st OS (insG src dest G) s2 := by
    refine hM.ins h0 hsrc hd hd0 (by rw [ed]; intro h; dsimp only [nc] at h; cases h)
      (fun y hy hyd => by rw [hkAll y hy hyd]) ?_ ?_ ?_ (fun hN => ?_) (fun y hy h1 h2 => ?_) (fun y hy h1 h2 => ?_)
    · rw [(hL src os).2]; simp
    · rw [(hL dest hd).1]; simp [hNd.symm]
    · rw [(hL dest hd).2]; simp [hsd.symm]
    · rw [(hL _ (inOS _ (hNm hN))).1]; simp [hN]
    · rw [(hL y hy).2]; simp [h1, h2]
    · rw [(hL y hy).1]; simp [h1, h2]
  refine ⟨hLk, by rw [insG_eq]; exact hT.tree.insert hsrc dG (by cases bp; exacts [Or.inr ⟨rfl, hsib rfl⟩, Or.inl rfl]), ?_⟩
  refine utInvA_insSubframeA hT.ut hT.parIn os hd hsd (fun z e' => dG (hT.tree.par_mem z dest e').2) ?_ hkAll hsc ed hfpAl hkB bp
  cases e' : par dest with
  | none => rfl
  | some q => exact absurd (hT.tree.par_mem dest q e').1 dG

private theorem cap_insert_subframe_refinesA {T Ω Sg OS : Set U64} {th : TypedHeapA} {kb : U64}
    (s1 : S) (σ1 : Fl4SpecA64.State Unit) (G1 : MdbGhostA)
    (hR : StateRelA th (L.mem s1) σ1) (hC : CdtRelA st th s1 σ1 G1) (hP : PlaceA th kb)
    (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G1.chains G1.par s1) (hsub : ∀ y, IsSlotA th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s1 y = .Null)
    {ss sd : Fl4SpecA64.CslotPtr} (hAs : AbsSlotA th ss) (hAd : AbsSlotA th sd)
    {fp rt asid va k vm : U64} {mp e : Bool}
    (hsrc : capAtA (L.mem s1) (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va)
    (hdn : capAtA (L.mem s1) (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    (hfpC : CapRt.Canonical fp) (hfpAl : fp.val % 2 ^ 21 = 0)
    (hvm : 1 ≤ vm.val ∧ vm.val ≤ 3) (hkB : k.val + 4096 ≤ 2 ^ 21) :
    let nc := capability.Cap.Frame (wa fp k) .Small vm false false false 0#u64 0#u64
    let anc := absCapA nc
    cdt.insert st s1 nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s2 =>
      ∃ σ2, ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ1).1 ∧
        StateRelA th (L.mem s2) σ2 ∧
        CdtRelA st th s2 σ2 (insGA G1 (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ1 ss anc (absCapA (capA st s1 (cslotAddrA ss))))) ∧
        TreeA st OS (insG (cslotAddrA ss) (cslotAddrA sd) G1.chains)
          (insGA G1 (cslotAddrA ss) (cslotAddrA sd)
            (insBA σ1 ss anc (absCapA (capA st s1 (cslotAddrA ss))))).par s2 ∧
        SpecSlotA σ1 σ2 ∧
        ∀ y, IsSlotA th y → capAtA (L.mem s2) y = capAtA (L.mem s1) y ∨ capAtA (L.mem s2) y = nc ∨
          ∃ p b i d, capAtA (L.mem s2) y = .Untyped p b i d ⦄ := by
  intro nc anc
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have hsn : capAtA (L.mem s1) (cslotAddrA ss) ≠ .Null := by rw [hsrc]; intro h; cases h
  have hsG : cslotAddrA ss ∈ G1.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hsS, hsn⟩
  have hdG : cslotAddrA sd ∉ G1.chains.flatten := fun hm => ((hT.lk.members _).1 hm).2 hdn
  have hsd : cslotAddrA ss ≠ cslotAddrA sd := fun e' => hdG (e' ▸ hsG)
  have hne : ss ≠ sd := fun e' => hsd (by rw [e'])
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ G1.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  obtain ⟨asc, hgs, hsrel⟩ := hR.getAbsA hAs
  obtain ⟨adc, hgd, hdrel⟩ := hR.getAbsA hAd
  have hadc : adc = .nullCap := by have h := hdrel.2; rw [hdn] at h; exact h.symm
  subst hadc
  have hwf : CapWfA nc := subframe_wfA (by rw [← hsrc]; exact hsrel.1) hvm hkB
  have hw : CapRt.EncWf nc := subframe_encWfA hfpC hfpAl hvm (by omega)
  have hanc : CapEqA nc anc := CapEqA.of_abs rfl
  have hkSB : SameBadgeKindA nc (capA st s1 (cslotAddrA ss)) := by
    dsimp only [nc]; show SameBadgeKindA _ (capAtA (L.mem s1) (cslotAddrA ss)); rw [hsrc]; simp [SameBadgeKindA]
  have hsib : insBA σ1 ss anc (absCapA (capA st s1 (cslotAddrA ss))) = false →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc G1.par y (cslotAddrA ss) :=
    hsib_ofA hC hAs (by
      show Fl4SpecA64.shouldBeParentOf (absCapA (capAtA (L.mem s1) (cslotAddrA ss))) _ _ _
      rw [hsrc]; exact subframe_derivA (vm := vm) (by rw [← hsrc]; exact hsrel.1) hkB)
  classical
  have hasc : asc = absCapA (capA st s1 (cslotAddrA ss)) := by
    have h : CapEqA (capAtA (L.mem s1) (cslotAddrA ss)) asc := hsrel.2
    show asc = absCapA (capAtA (L.mem s1) (cslotAddrA ss))
    rw [hsrc] at h ⊢; exact h.symm
  have hisRev : Fl4SpecA64.isCapRevocable anc asc ↔
      Fl4SpecA64.isCapRevocable anc (absCapA (capA st s1 (cslotAddrA ss))) := by
    rw [hasc]
  have hsetUtEq : Fl4SpecA64.setUntypedCapAsFull (Z := Unit) asc anc ss σ1 =
      Fl4SpecA64.setUntypedCapAsFull (Z := Unit) (absCapA (capA st s1 (cslotAddrA ss))) anc ss σ1 := by
    rw [hasc]
  have hv : revFA nc (capA st s1 (cslotAddrA ss)) =
      decide (Fl4SpecA64.isCapRevocable anc (absCapA (capA st s1 (cslotAddrA ss)))) := by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact revFA_spec _ _ hkSB hwf
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (insWC_tree_subframeA hO hT hsG (hsub _ hdS) hdn hdc hsrc hfpC hfpAl hvm hkB
      (insBA σ1 ss anc (absCapA (capA st s1 (cslotAddrA ss)))) hsib)
    (cdt.insert_with_cap.lr hO (LR.self s1) (hsub _ hsS) (hsub _ hdS) hsd hdc rfl hsn hw
      (fun h => inOS _ (F.nxm _ hsG h))))
    (insWC_walkA hO (hsub _ hsS) (hsub _ hdS) hsd rfl hw (fun h => inOS _ (F.nxm _ hsG h)))) ?_
  rintro s2 ⟨⟨hT', -, ed, -, -, ek, -⟩, hb, hdb, -, hnf⟩
  have hnc_fc : ¬ FullCondA (capA st s1 (cslotAddrA ss)) nc := by
    show ¬ FullCondA (capAtA (L.mem s1) (cslotAddrA ss)) nc
    rw [hsrc]; unfold FullCondA; dsimp only [nc]; simp
  have hm1 : ∀ y, IsSlotA th y → y ≠ cslotAddrA ss →
      capAtA (mixA (L.mem s1) (L.mem s2) (cslotAddrA sd)) y = capAtA (L.mem s1) y := by
    intro y hy hys
    by_cases e' : y = cslotAddrA sd
    · rw [e']; exact capAt_mixA_self _ _ _
    · rw [capAt_mixA_other _ _ (slot_ne8 hP hdS hy e')]; exact ek y (hsub y hy) hys e'
  have hms : capAtA (mixA (L.mem s1) (L.mem s2) (cslotAddrA sd)) (cslotAddrA ss) =
      capA st s2 (cslotAddrA ss) := capAt_mixA_other _ _ (slot_ne8 hP hdS hsS hsd)
  have h1 : ((), σ1) ∈ (Fl4SpecA64.setUntypedCapAsFull (Z := Unit)
      (absCapA (capA st s1 (cslotAddrA ss))) anc ss σ1).1 := by
    unfold Fl4SpecA64.setUntypedCapAsFull
    rw [if_neg fun h => hnc_fc ((utCondA_iff _ _).1 h)]; exact rfl
  have hR1 : StateRelA th (mixA (L.mem s1) (L.mem s2) (cslotAddrA sd)) σ1 :=
    hR.congrA fun y hy => by
      have hy' := slotW_isSlot hP hy
      by_cases e' : y = cslotAddrA ss
      · rw [e', hms]; exact hnf hnc_fc
      · exact hm1 y hy' e'
  obtain ⟨o2, h2, hR2, hS2⟩ := StateRelA.setAbsA (mem' := L.mem s2) hR1 hP hAd (a := anc)
    (by show CapRelA (capA st s2 _) _; rw [ed]; exact ⟨hwf, hanc⟩)
    (fun y hy hyd => (capAt_mixA_other _ _ (slot_ne8 hP hdS hy hyd)).symm)
  have h1' : ((), σ1) ∈ (Fl4SpecA64.setUntypedCapAsFull (Z := Unit) asc anc ss σ1).1 := by
    rw [hsetUtEq]; exact h1
  have hinsEq : decide (Fl4SpecA64.isCapRevocable anc asc) =
      decide (Fl4SpecA64.isCapRevocable anc (absCapA (capA st s1 (cslotAddrA ss)))) :=
    decide_eq_decide.mpr hisRev
  have hsbEq : ∀ o r, Fl4SpecA64.shouldBeParentOf asc o anc r ↔
      Fl4SpecA64.shouldBeParentOf (absCapA (capA st s1 (cslotAddrA ss))) o anc r :=
    fun o r => by rw [hasc]
  have hmem := capInsert_memA hgs hgd h1' h2
  simp only [hinsEq, decide_eq_decide.mpr (hsbEq _ _)] at hmem
  refine ⟨_, hmem, hR2.of_kheap rfl,
    CdtRelA.insertA hP hC hAs hAd _ (decide (Fl4SpecA64.isCapRevocable anc
      (absCapA (capA st s1 (cslotAddrA ss))))) ?_ ?_ ?_ ?_ hne
      (fun h => by unfold insBA at h; exact (of_decide_eq_true h).1)
      (fun sl h => hdG (hC.tree.tree.par_mem _ _
        (by have e' := hC.cdt sl (hC.cdt_slot sl _ h).1; rw [h] at e'; rw [← e']; rfl)).2), hT',
    hS2.trans (SpecSlotA.insFin _ _ _ _ _),
    fun y hy => ?_⟩
  · refine hT'.sub (fun y hy => hsub y hy) fun y hy hn' => ?_
    have f1 : y ≠ cslotAddrA ss := fun e' => hn' (e' ▸ hsS)
    have f2 : y ≠ cslotAddrA sd := fun e' => hn' (e' ▸ hdS)
    rw [ek y hy f1 f2]; exact hnul y hy hn'
  · rfl
  · rfl
  · intro sl hsl
    by_cases e' : sl = sd
    · rw [if_pos e', e', ← hv]; exact revA_of_val hdb
    · rw [if_neg e']
      exact revA_of_keep (hb _ (hsub _ (hsl.isSlot hP)) (fun h => e' (cslotAddrA_inj hP hsl hAd h)))
  · by_cases f2 : y = cslotAddrA sd
    · exact Or.inr (Or.inl (by rw [f2]; exact ed))
    · by_cases f1 : y = cslotAddrA ss
      · exact Or.inl (by rw [f1]; exact hnf hnc_fc)
      · exact Or.inl (ek y (hsub y hy) f1 f2)

/-- Single `cdt.insert` step for a 4 KiB subframe cap: preserves `JAtZAX`, `TreeA`, `CarryA`, `ksb`, `cpu`,
`hnul`, and every slot cap off `cslotAddrA sd` (without rebuilding `JEntA`). -/
theorem cap_insert_frame_stepA
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {s1 : S} {σ1 : Fl4SpecA64.State Unit} {G1 : MdbGhostA}
    (hJ1 : JAtZAX (L := L) AR { Z with G := G1 } s1 a σ1 m)
    (hT1 : TreeA st OS G1.chains G1.par s1)
    (hks1 : L.ksb s1 = L.ksb s) (hcpu1 : L.cpu s1 = L.cpu s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null)
    {ss sd : Fl4SpecA64.CslotPtr} (hAs : AbsSlotA Z.th ss) (hAd : AbsSlotA Z.th sd)
    {fp rt asid va k vm : U64} {mp e : Bool}
    (hsrc : capAtA (L.mem s1) (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va)
    (hdn : capAtA (L.mem s1) (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    (hfpC : CapRt.Canonical fp) (hfpAl : fp.val % 2 ^ 21 = 0)
    (hvm : 1 ≤ vm.val ∧ vm.val ≤ 3) (hk : k.val + 4096 ≤ 2 ^ 21)
    (hfr : ∀ w ∈ G1.chains.flatten, OvlA (absCapA (.Frame (wa fp k) .Small vm false false false 0#u64 0#u64))
        (absCapA (capAtA (L.mem s1) w)) →
      isFrameA (capAtA (L.mem s1) w) = true ∧ ∃ ch ∈ G1.chains, cslotAddrA ss ∈ ch ∧ w ∈ ch) :
    let nc := capability.Cap.Frame (wa fp k) .Small vm false false false 0#u64 0#u64
    let anc := absCapA nc
    cdt.insert st s1 nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s2 =>
      ∃ σ2 G2,
        G2.chains = insG (cslotAddrA ss) (cslotAddrA sd) G1.chains ∧
        ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ1).1 ∧
        JAtZAX (L := L) AR { Z with G := G2 } s2 a σ2 m ∧
        TreeA st OS G2.chains G2.par s2 ∧
        L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s2 y = .Null) ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sd → capAtA (L.mem s2) y = capAtA (L.mem s1) y) ∧
        capAtA (L.mem s2) (cslotAddrA sd) = nc ∧
        (CarryA { Z with G := G1 } (L.mem s1) σ1 → CarryA { Z with G := G2 } (L.mem s2) σ2) ⦄ := by
  intro nc anc
  have hO := E.sys.ent.os
  have hP := hJ1.1.place
  have hsS : IsSlotA Z.th (cslotAddrA ss) := hAs.isSlot hP
  have hdS : IsSlotA Z.th (cslotAddrA sd) := hAd.isSlot hP
  have hsn : capAtA (L.mem s1) (cslotAddrA ss) ≠ .Null := by rw [hsrc]; intro h; cases h
  have hsG : cslotAddrA ss ∈ G1.chains.flatten := (hT1.lk.members _).2 ⟨hsub _ hsS, hsn⟩
  have hdG : cslotAddrA sd ∉ G1.chains.flatten := fun hm => ((hT1.lk.members _).1 hm).2 hdn
  have hsd : cslotAddrA ss ≠ cslotAddrA sd := fun e => hdG (e ▸ hsG)
  have F := hT1.lk.lkF hO.nz
  have inOS : ∀ y ∈ G1.chains.flatten, y ∈ OS := fun y hy => ((hT1.lk.members y).1 hy).1
  obtain ⟨_, -, hcr⟩ := hJ1.1.st.getAbsA hAs
  rw [hsrc] at hcr
  have hwf : CapWfA nc := subframe_wfA hcr.1 hvm hk
  have hw : CapRt.EncWf nc := subframe_encWfA hfpC hfpAl hvm (by omega)
  have hderiv := subframe_derivA (vm := vm) hcr.1 hk
  have hwr : cdt.insert st s1 nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s2 =>
      WritesIn st s1 s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
      (∀ y ∈ OS, y ≠ cslotAddrA sd → capA st s2 y = capA st s1 y) ∧
      capA st s2 (cslotAddrA sd) = nc ⦄ := by
    unfold cdt.insert
    rw [capA_eq, bind_ok]
    have hlr0 := cdt.insert_with_cap.lr (osokA hO) (LR.self s1) (hsub _ hsS) (hsub _ hdS) hsd hdc rfl hsn hw
      (fun h => inOS _ (F.nxm _ hsG h))
    have hlr := cdt.insert_with_cap.lrF (osokA hO) (LR.self s1) (hsub _ hsS) (hsub _ hdS) hsd hdc rfl hsn hw
      (fun h => inOS _ (F.nxm _ hsG h))
    have hwk := insWC_walkA (osokA hO) (hsub _ hsS) (hsub _ hdS) hsd rfl hw
      (fun h => inOS _ (F.nxm _ hsG h))
    have hnf0 : ¬ FullCondA (capA st s1 (cslotAddrA ss)) nc := by
      show ¬ FullCondA (capAtA (L.mem s1) (cslotAddrA ss)) nc
      rw [hsrc]; unfold FullCondA; simp [nc]
    refine WP.spec_mono (WP.spec_and (WP.spec_and hlr hlr0) hwk) ?_
    rintro s2 ⟨⟨h1, ⟨-, ed, -, -, ek, -⟩⟩, -, -, -, hnf⟩
    refine ⟨h1.1, fun y hy hne => ?_, ed⟩
    by_cases hys : y = cslotAddrA ss
    · subst hys; exact hnf hnf0
    · exact ek y hy hys hne
  have href := cap_insert_subframe_refinesA s1 σ1 G1 hJ1.1.st hJ1.1.cdt hP hO hT1 hsub hnul hAs hAd
    hsrc hdn hdc hfpC hfpAl hvm hk
  refine WP.spec_mono (WP.spec_and href hwr) fun s2 ⟨⟨σ2, hm, hst2, hcdt2, hT2, hSS2, hcs2⟩, hw2, hkeep, hsd2⟩ => ?_
  have hks2 : L.ksb s2 = L.ksb s := hw2.1.trans hks1
  have hcpu2 : L.cpu s2 = L.cpu s := hw2.2.1.trans hcpu1
  have hfnOff : ∀ b, FootNA (L := L) { Z with G := G1 } s1 b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b := by
    intro b hb
    have hb0 : FootNA (L := L) Z s b := by
      have hna := nodeAt_ksb hks1
      cases hb with
      | node c _ hc ho => simp only [hna] at ho; exact .node c _ hc ho
      | cur _ ho => simp only [hcpu1, hna] at ho; exact .cur _ ho
      | cur2 _ ho => simp only [hcpu1, hna] at ho; exact .cur2 _ ho
      | tcb y _ hy ho => exact .tcb y _ hy ho
      | tcb2 y _ hy ho => exact .tcb2 y _ hy ho
      | sc c hc => exact .sc c hc
      | sc2 c hc => exact .sc2 c hc
      | irq i hi => rw [hks1] at *; exact .irq i hi
      | glob _ ho => rw [hks1] at ho; exact .glob _ ho
      | vcpu v _ hv hw => exact .vcpu v _ hv hw
      | vs _ h => rw [hks1] at h; exact .vs _ h
      | ext _ h => exact .ext _ h
    exact footN_offA E b hb0
  have hal1 : ∀ b, FootNA (L := L) { Z with G := G1 } s1 b → Aligned b :=
    FootNA.aligned hJ1.1 (fun c hc o ho => by rw [nodeAt_ksb hks1]; exact bxi_nodes E.sys.ent.bxi c hc o ho)
      E.scAl E.ap.vcAl
  set G2 := insGA G1 (cslotAddrA ss) (cslotAddrA sd)
    (insBA σ1 ss (absCapA nc) (absCapA (capA st s1 (cslotAddrA ss))))
  have hJ2 : JAtZAX (L := L) AR { Z with G := G2 } s2 a σ2 m := by
    refine hJ1.of_slotWrites hw2 (fun b hw' hb => hfnOff b hb hw') hal1 G2 hSS2 hst2 hcdt2 (fun y hy => ?_)
      ⟨PtCapClosedA.of_ins (PtSrcA.nopt fun _ _ _ _ h => by simp [nc] at h) hcs2,
        RootClosedA.of_copy hcs2 (RootCopyA.of_no (th := Z.th) (mem := L.mem s1) (fun r h => by
          rcases h with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp [nc] at e)).1
          (RootCopyA.of_no (th := Z.th) (mem := L.mem s1) (fun r h => by
          rcases h with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp [nc] at e)).2⟩
    rcases hcs2 y hy with e | e | ⟨p, b, i, d, e⟩ <;> rw [e]
    · exact hJ1.capObj hy
    · exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
        fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun h => (by cases h)⟩
    · exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ _ h => (by cases h), trivial⟩
  refine ⟨σ2, G2, rfl, hm, hJ2, hT2, hks2, hcpu2, fun y hy hni => ?_, hkeep, hsd2, fun hC => ?_⟩
  · have hne : y ≠ cslotAddrA sd := fun e => hni (e ▸ hdS)
    rw [hkeep y hy hne]; exact hnul y hy hni
  · refine ⟨hC.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => ?_), ?_⟩
    · by_cases hne : y = cslotAddrA sd
      · exact Or.inr (fun _ _ _ h => by rw [hne] at h; change capA st s2 (cslotAddrA sd) = _ at h; rw [hsd2] at h; dsimp only [nc] at h; cases h)
      · exact Or.inl (hkeep y (hsub y hy) hne)
    · refine ⟨hC.2.kt.of_typesA (fun o r cs ho => ?_) (fun o t ho => ?_), ?_⟩
      · rcases hSS2.kh o with h | ⟨r', cs0, cs', h1, h2⟩ | ⟨x0, x', h1, h2, -⟩
        · exact ⟨cs, h ▸ ho⟩
        · rw [ho] at h2; cases h2; exact ⟨cs0, h1⟩
        · rw [ho] at h2; cases h2
      · rcases hSS2.kh o with h | ⟨r', cs0, cs', h1, h2⟩ | ⟨x0, x', h1, h2, -⟩
        · exact ⟨t, h ▸ ho⟩
        · rw [ho] at h2; cases h2
        · rw [ho] at h2; cases h2; exact ⟨x0, h1⟩
      · exact finMA_insFrameA hC.2.fm hT1.lk.nodup hdG
          (fun y hy => hkeep y ((hT1.lk.members y).1 hy).1 (fun e => hdG (e ▸ hy)))
          (by rw [hsrc]; intro h; exact h fp .Large false rfl) hsd2 (fun w hw ho => by
            change OvlA (absCapA (capA st s2 (cslotAddrA sd))) _ at ho
            rw [hsd2] at ho; exact hfr w hw ho)

end frame_ins

/-! ## `subframe_dest`, `ensure_empty_run`, `insert_subframes`, and Label 55 `derive_subframe_jA` -/

section subframe_top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private def subframeCnodeTailSpecA (ac : Fl4SpecA64.Cap) (node_depth node_offset count : U64) :
    Fl4SpecA64.SEMonad Unit (Fl4SpecA64.ObjRef × Nat) :=
  match ac with
  | .cnodeCap ptr bits _ =>
    let size := 2 ^ bits
    do
      Fl4Spec.NonDetE.whenE (size - 1 < node_offset.val) <|
        Fl4Spec.NonDetE.throwError (.rangeError 0 (BitVec.ofNat 64 (size - 1)))
      Fl4Spec.NonDetE.whenE (size - node_offset.val < count.val) <|
        Fl4Spec.NonDetE.throwError (.rangeError 1 (BitVec.ofNat 64 (size - node_offset.val)))
      Fl4Spec.NonDetE.returnOk (ptr, bits)
  | _ => Fl4Spec.NonDetE.throwError (.failedLookup false (.missingCapability node_depth.val))

private theorem whenE_falseD {σ ε : Type} {P : Prop} [Decidable P] {m : Fl4Spec.NonDetE σ ε Unit}
    (h : ¬ P) : Fl4Spec.NonDetE.whenE P m = pure () := if_neg h

private theorem run_pure_bindD {α β : Type} {x : α}
    {f : α → Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError β}
    {σ : Fl4SpecA64.State Unit} :
    ((pure x : Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError α) >>= f).run σ = (f x).run σ :=
  run_bind_okD (m := pure x) rfl f

private theorem run_throw_bindD {α β : Type} {e : Fl4SpecA64.SyscallError}
    {f : α → Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError β}
    {σ : Fl4SpecA64.State Unit} :
    ((Fl4Spec.NonDetE.throwError e : Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError α) >>= f).run σ =
      ({(.error e, σ)}, False) :=
  run_bind_errorD (m := Fl4Spec.NonDetE.throwError e) rfl f

private theorem nonDetE_bind_assocA {σ ε α β γ : Type}
    (m : Fl4Spec.NonDetE σ ε α) (f : α → Fl4Spec.NonDetE σ ε β) (g : β → Fl4Spec.NonDetE σ ε γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change ((m >>= f) >>= g).run s = (m >>= fun a => f a >>= g).run s
  simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk, Fl4Spec.NonDet.bind, Fl4Spec.NonDet.pure]
  apply Prod.ext
  · ext ⟨r, s'⟩; constructor
    · rintro ⟨⟨b, s1⟩, ⟨⟨a, s0⟩, ha, hb⟩, hg⟩
      cases a with
      | error e =>
        simp only [Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact ⟨(.error e, s1), ha, hg⟩
      | ok x => exact ⟨(.ok x, s0), ha, ⟨(b, s1), hb, hg⟩⟩
    · rintro ⟨⟨a, s0⟩, ha, hfg⟩
      cases a with
      | error e => exact ⟨(.error e, s0), ⟨(.error e, s0), ha, Set.mem_singleton _⟩, hfg⟩
      | ok x =>
        rcases hfg with ⟨⟨b, s1⟩, hb, hg⟩
        exact ⟨(b, s1), ⟨(.ok x, s0), ha, hb⟩, hg⟩
  · apply propext; constructor
    · rintro ((hm | ⟨⟨a, s0⟩, ha, hf⟩) | ⟨⟨b, s1⟩, ⟨⟨a, s0⟩, ha, hb⟩, hg⟩)
      · exact Or.inl hm
      · cases a with
        | error e => exact False.elim hf
        | ok x => exact Or.inr ⟨(.ok x, s0), ha, Or.inl hf⟩
      · cases a with
        | error e =>
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact False.elim hg
        | ok x => exact Or.inr ⟨(.ok x, s0), ha, Or.inr ⟨(b, s1), hb, hg⟩⟩
    · rintro (hm | ⟨⟨a, s0⟩, ha, hfg⟩)
      · exact Or.inl (Or.inl hm)
      · cases a with
        | error e => exact False.elim hfg
        | ok x =>
          rcases hfg with hf | ⟨⟨b, s1⟩, hb, hg⟩
          · exact Or.inl (Or.inr ⟨(.ok x, s0), ha, hf⟩)
          · exact Or.inr ⟨(b, s1), ⟨(.ok x, s0), ha, hb⟩, hg⟩

private theorem nonDetE_pure_bindA {α β : Type} (x : α)
    (f : α → Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError β) :
    (pure x >>= f) = f x := by
  funext s; exact run_pure_bindD (x := x) (f := f) (σ := s)

private theorem nonDetE_throw_bindA {α β : Type} (e : Fl4SpecA64.SyscallError)
    (f : α → Fl4Spec.NonDetE (Fl4SpecA64.State Unit) Fl4SpecA64.SyscallError β) :
    (Fl4Spec.NonDetE.throwError e >>= f) = Fl4Spec.NonDetE.throwError e := by
  funext s; exact run_throw_bindD (e := e) (f := f) (σ := s)

private theorem subframe_tail_assocA (ac0 : Fl4SpecA64.Cap) (a0 a1 a2 a3 a4 a5 : U64)
    (cte : Fl4SpecA64.CslotPtr) (fp rt : U64) (σ : Fl4SpecA64.State Unit) :
    (do
      let nc ← Fl4SpecA64.subframeNode (Z := Unit) ac0 a0.bv a1.bv
      match nc with
      | .cnodeCap ptr bits _ =>
        let size := 2 ^ bits
        Fl4Spec.NonDetE.whenE (size - 1 < Fl4SpecA64.unat a2.bv) <|
          Fl4Spec.NonDetE.throwError (.rangeError 0 (BitVec.ofNat 64 (size - 1)))
        Fl4Spec.NonDetE.whenE (size - Fl4SpecA64.unat a2.bv < Fl4SpecA64.unat a4.bv) <|
          Fl4Spec.NonDetE.throwError (.rangeError 1 (BitVec.ofNat 64 (size - Fl4SpecA64.unat a2.bv)))
        let dests := (List.range' (Fl4SpecA64.unat a2.bv) (Fl4SpecA64.unat a4.bv)).map fun i => (ptr, Fl4SpecA64.natToCref bits i)
        Fl4Spec.NonDetE.mapMEx (Fl4SpecA64.ensureEmpty (Z := Unit)) dests
        Fl4Spec.NonDetE.returnOk (Fl4SpecA64.Fl4SubframeInvocation.mk cte (specPtr fp + a3.bv)
          (Fl4SpecA64.maskVmRights (vmRightsOfA rt) (Fl4SpecA64.dataToRights a5.bv)) dests)
      | _ => Fl4Spec.NonDetE.throwError (.failedLookup false (.missingCapability (Fl4SpecA64.unat a1.bv)))).run σ =
    ((do
      let nc ← Fl4SpecA64.subframeNode (Z := Unit) ac0 a0.bv a1.bv
      subframeCnodeTailSpecA nc a1 a2 a4) >>= fun p => do
      let dests := (List.range' a2.val a4.val).map fun i => (p.1, Fl4SpecA64.natToCref p.2 i)
      Fl4Spec.NonDetE.mapMEx (Fl4SpecA64.ensureEmpty (Z := Unit)) dests
      Fl4Spec.NonDetE.returnOk (Fl4SpecA64.Fl4SubframeInvocation.mk cte (specPtr fp + a3.bv)
        (Fl4SpecA64.maskVmRights (vmRightsOfA rt) (Fl4SpecA64.dataToRights a5.bv)) dests)).run σ := by
  refine congrFun (congrArg ExceptT.run ?_) σ
  rw [nonDetE_bind_assocA]
  congr 1; funext nc
  cases nc with
  | cnodeCap ptr bits g =>
    dsimp only [subframeCnodeTailSpecA]
    rw [nonDetE_bind_assocA]
    congr 1; funext _
    rw [nonDetE_bind_assocA]
    congr 1; funext _
    dsimp only [Fl4Spec.NonDetE.returnOk]
    rw [nonDetE_pure_bindA]
    rfl
  | _ =>
    dsimp only [subframeCnodeTailSpecA]
    exact (nonDetE_throw_bindA _ _).symm

private theorem decodeDeriveSubframe_stepA {a0 a1 a2 a3 a4 a5 : U64} {rest : List U64}
    {cte : Fl4SpecA64.CslotPtr} {fp rt asid va : U64} {mp : Bool}
    {exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {ac0 : Fl4SpecA64.Cap}
    (hnotTrunc : ¬ (exs.length = 0 ∨ (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest)).length < 6))
    (hnotOff : ¬ (2 ^ 21 ≤ Fl4SpecA64.unat a3.bv ∨ Fl4SpecA64.unat a3.bv % 4096 ≠ 0))
    (hnotCnt : ¬ (Fl4SpecA64.unat a4.bv < 1 ∨ (2 ^ 21 - Fl4SpecA64.unat a3.bv) / 4096 < Fl4SpecA64.unat a4.bv))
    (hex0_eq : (Fl4SpecA64.the exs[0]?).1 = ac0) (σ : Fl4SpecA64.State Unit) :
    (Fl4SpecA64.decodeDeriveSubframe (Z := Unit)
      (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest)) cte
      (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA .Large) false (mapDataA mp asid va)) exs).run σ =
    ((do
      let nc ← Fl4SpecA64.subframeNode (Z := Unit) ac0 a0.bv a1.bv
      subframeCnodeTailSpecA nc a1 a2 a4) >>= fun p => do
      let dests := (List.range' a2.val a4.val).map fun i => (p.1, Fl4SpecA64.natToCref p.2 i)
      Fl4Spec.NonDetE.mapMEx (Fl4SpecA64.ensureEmpty (Z := Unit)) dests
      Fl4Spec.NonDetE.returnOk (Fl4SpecA64.Fl4SubframeInvocation.mk cte (specPtr fp + a3.bv)
        (Fl4SpecA64.maskVmRights (vmRightsOfA rt) (Fl4SpecA64.dataToRights a5.bv)) dests)).run σ := by
  unfold Fl4SpecA64.decodeDeriveSubframe
  rw [if_neg hnotTrunc]
  dsimp only [frameSizeOfA]
  have h0 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[0]? = a0.bv := rfl
  have h1 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[1]? = a1.bv := rfl
  have h2 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[2]? = a2.bv := rfl
  have h3 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[3]? = a3.bv := rfl
  have h4 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[4]? = a4.bv := rfl
  have h5 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[5]? = a5.bv := rfl
  rw [h0, h1, h2, h3, h4, h5, hex0_eq, whenE_falseD hnotOff, run_pure_bindD,
    whenE_falseD hnotCnt, run_pure_bindD]
  exact subframe_tail_assocA ac0 a0 a1 a2 a3 a4 a5 cte fp rt σ

private theorem subframe_cnode_tailA {kb : U64} {node_cap : capability.Cap} {ac : Fl4SpecA64.Cap}
    (hP : PlaceA Z.th kb)
    (hrel : CapRelA node_cap ac) (hcv : CapValidA Z.th node_cap)
    (node_depth node_offset count : U64) :
    (do
      let o ← vspace.cnode_of node_cap
      match o with
      | none => vspace.failed_lookup U64 (error.LookupFault.MissingCapability node_depth)
      | some x =>
        let (dest, radix) := x
        let i ← lift (radix &&& 63#u64)
        let node_size ← 1#u64 <<< i
        let i1 ← lift (core.num.U64.wrapping_sub node_size 1#u64)
        if node_offset > i1 then
          let i2 ← lift (core.num.U64.wrapping_sub node_size 1#u64)
          error.range U64 0#u64 i2
        else
          let i2 ← lift (core.num.U64.wrapping_sub node_size node_offset)
          if count > i2 then
            let i3 ← lift (core.num.U64.wrapping_sub node_size node_offset)
            error.range U64 1#u64 i3
          else ok (core.result.Result.Ok dest)) ⦃ res =>
      match res with
      | .Err e =>
        ∃ e', (subframeCnodeTailSpecA ac node_depth node_offset count).run σ = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
      | .Ok dest =>
        ∃ radix : U64,
          ac = .cnodeCap (specPtr dest) radix.val (match node_cap with | .CNode _ _ gs g => bitsOfA g.val gs.val | _ => []) ∧
          Z.th dest = some (.cnode radix.val) ∧
          1 ≤ radix.val ∧ radix.val ≤ 58 ∧
          node_offset.val < 2 ^ radix.val ∧
          count.val ≤ 2 ^ radix.val - node_offset.val ∧
          (subframeCnodeTailSpecA ac node_depth node_offset count).run σ =
            ({(.ok (specPtr dest, radix.val), σ)}, False) ⦄ := by
  obtain ⟨hwf, heq⟩ := hrel
  cases node_cap
  case CNode dest radix gs g =>
    subst heq
    obtain ⟨hth, hr0⟩ := hcv
    have hr1 : 1 ≤ radix.val := by omega
    have hfit : dest.val + 2 ^ (radix.val + 5) ≤ 2 ^ 64 := hP.fit dest (.cnode radix.val) hth
    have hnz : dest.val ≠ 0 := fun e => hP.nz dest (.cnode radix.val) hth (UScalar.eq_of_val_eq e)
    have hr58 : radix.val ≤ 58 := by
      by_contra h
      have h59 : 64 ≤ radix.val + 5 := by omega
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h59
      omega
    have hr64 : radix.val < 64 := by omega
    have hand : radix &&& 63#u64 = radix := by
      apply UScalar.eq_of_val_eq
      have := and_maskA radix 6 63#u64 rfl
      rw [this]; exact Nat.mod_eq_of_lt hr64
    have hshl : (1#u64 <<< radix) ⦃ ns => ns.val = 2 ^ radix.val ⦄ := by
      step as ⟨ns, hns⟩
      have hlt : 2 ^ radix.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hr64
      simpa [U64.size, Nat.mod_eq_of_lt hlt] using hns
    obtain ⟨ns, hnsOk, hnsVal⟩ := spec_ex_fd hshl
    have hpos : 1 ≤ 2 ^ radix.val := Nat.one_le_two_pow
    have hlt64 : 2 ^ radix.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hr64
    have hsub1 : (core.num.U64.wrapping_sub ns 1#u64).val = 2 ^ radix.val - 1 := by
      simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size_UScalarTyU64, U64.size_def, U64.numBits,
        UScalarTy.U64_numBits_eq, hnsVal]
      have : (1#u64 : U64).val = 1 := rfl
      rw [this]; omega
    simp only [vspace.cnode_of, bind_ok, lift]
    refine WP.spec_bind (Pₘ := fun node_size => node_size = ns)
      (by rw [hand, hnsOk]; exact (WP.spec_ok _).2 rfl) fun node_size hns' => ?_
    rw [hns']
    by_cases h1 : node_offset > core.num.U64.wrapping_sub ns 1#u64
    · rw [if_pos h1]
      simp only [error.range]
      have h1' : 2 ^ radix.val - 1 < node_offset.val := by
        have : (core.num.U64.wrapping_sub ns 1#u64).val < node_offset.val := h1
        omega
      refine (WP.spec_ok _).2 ⟨.rangeError 0 (BitVec.ofNat 64 (2 ^ radix.val - 1)), ?_, Or.inl ⟨rfl, ?_⟩⟩
      · simp only [subframeCnodeTailSpecA, absCapA, Fl4Spec.NonDetE.whenE, if_pos h1']
        exact run_throw_bindD
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]
        change (2 ^ radix.val - 1) % 2 ^ 64 = (core.num.U64.wrapping_sub ns 1#u64).val
        rw [hsub1, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h1]
      have h1' : ¬ (2 ^ radix.val - 1 < node_offset.val) := by
        intro hc; exact h1 (show (core.num.U64.wrapping_sub ns 1#u64).val < node_offset.val by omega)
      have hsub2 : (core.num.U64.wrapping_sub ns node_offset).val = 2 ^ radix.val - node_offset.val := by
        simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size_UScalarTyU64, U64.size_def, U64.numBits,
          UScalarTy.U64_numBits_eq, hnsVal]
        omega
      by_cases h2 : count > core.num.U64.wrapping_sub ns node_offset
      · rw [if_pos h2]
        simp only [error.range]
        have h2' : 2 ^ radix.val - node_offset.val < count.val := by
          have : (core.num.U64.wrapping_sub ns node_offset).val < count.val := h2
          omega
        refine (WP.spec_ok _).2 ⟨.rangeError 1 (BitVec.ofNat 64 (2 ^ radix.val - node_offset.val)), ?_, Or.inl ⟨rfl, ?_⟩⟩
        · simp only [subframeCnodeTailSpecA, absCapA, Fl4Spec.NonDetE.whenE, if_neg h1', if_pos h2']
          rw [run_pure_bindD]; exact run_throw_bindD
        · apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]
          change (2 ^ radix.val - node_offset.val) % 2 ^ 64 = (core.num.U64.wrapping_sub ns node_offset).val
          rw [hsub2, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg h2]
        have h2' : ¬ (2 ^ radix.val - node_offset.val < count.val) := by
          intro hc; exact h2 (show (core.num.U64.wrapping_sub ns node_offset).val < count.val by omega)
        refine (WP.spec_ok _).2 ⟨radix, rfl, hth, hr1, hr58, by omega, by omega, ?_⟩
        simp only [subframeCnodeTailSpecA, absCapA, Fl4Spec.NonDetE.whenE, if_neg h1', if_neg h2']
        rw [run_pure_bindD, run_pure_bindD]; rfl
  case PageTable p m asid va =>
    simp only [vspace.cnode_of, bind_ok, vspace.failed_lookup, WP.spec_ok]
    have hnc : ∀ ptr bits g, ac ≠ .cnodeCap ptr bits g := by
      intro ptr bits g h; rw [h] at heq; cases m
      · simp [CapEqA, absCapA] at heq
      · cases heq
    refine ⟨.failedLookup false (.missingCapability node_depth.val), ?_, Or.inl ⟨rfl, rfl⟩⟩
    cases ac <;> first | (exfalso; exact hnc _ _ _ rfl) | rfl
  all_goals
    subst heq
    simp only [vspace.cnode_of, bind_ok, vspace.failed_lookup, WP.spec_ok]
    exact ⟨.failedLookup false (.missingCapability node_depth.val), rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem subframe_dest_refinesA {kb : U64}
    (hR : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s)) (hP : PlaceA Z.th kb)
    {x0 : U64} {ac0 : Fl4SpecA64.Cap} (hx0s : IsSlotA Z.th x0) (hca0 : CapRelA (capAtA (L.mem s) x0) ac0)
    (node_index node_depth node_offset count : U64) :
    vspace.subframe_dest st s x0 node_index node_depth node_offset count ⦃ res =>
      match res with
      | .Err e =>
        ∃ e', (do
          let nc ← Fl4SpecA64.subframeNode (Z := Unit) ac0 node_index.bv node_depth.bv
          subframeCnodeTailSpecA nc node_depth node_offset count).run σ =
          ({(.error e', σ)}, False) ∧ VsErrRelA e e'
      | .Ok dest =>
        ∃ radix : U64,
          Z.th dest = some (.cnode radix.val) ∧
          1 ≤ radix.val ∧ radix.val ≤ 58 ∧
          node_offset.val < 2 ^ radix.val ∧
          count.val ≤ 2 ^ radix.val - node_offset.val ∧
          (do
            let nc ← Fl4SpecA64.subframeNode (Z := Unit) ac0 node_index.bv node_depth.bv
            subframeCnodeTailSpecA nc node_depth node_offset count).run σ =
            ({(.ok (specPtr dest, radix.val), σ)}, False) ⦄ := by
  unfold vspace.subframe_dest
  rw [capA_eq, bind_ok]
  by_cases hd0 : node_depth = 0#u64
  · rw [show (node_depth != 0#u64) = false by rw [hd0]; rfl, if_neg Bool.false_ne_true]
    have hsn : (Fl4SpecA64.subframeNode (Z := Unit) ac0 node_index.bv node_depth.bv).run σ =
        ({(.ok ac0, σ)}, False) := by
      unfold Fl4SpecA64.subframeNode
      rw [if_pos (by subst hd0; rfl)]; rfl
    refine WP.spec_mono (subframe_cnode_tailA (σ := σ) hP hca0 (hV x0 hx0s) node_depth node_offset count) fun res hr => ?_
    cases res with
    | Err e =>
      obtain ⟨e', he', hv⟩ := hr
      exact ⟨e', by rw [run_bind_okD hsn]; exact he', hv⟩
    | Ok dest =>
      obtain ⟨radix, -, hth, hr1, hr58, ho, hc, hok⟩ := hr
      exact ⟨radix, hth, hr1, hr58, ho, hc, by rw [run_bind_okD hsn]; exact hok⟩
  · have hne : (node_depth != 0#u64) = true := bne_iff_ne.2 hd0
    have hne' : node_depth.bv ≠ 0 := fun e => hd0 (UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat e))
    rw [if_pos hne]
    have hlt := lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV false (capAtA (L.mem s) x0) ac0 hca0
      (hV x0 hx0s) node_index node_depth
    obtain ⟨r1, hr1, e1, he1, hrel1⟩ := spec_ex_fd hlt
    rw [show cspace.lookup_target_slot st s (capA st s x0) node_index node_depth =
      cspace.lookup_slot_for_cnode_op st s false (capAtA (L.mem s) x0) node_index node_depth from rfl, hr1, bind_ok]
    have hls : (Fl4SpecA64.lookupTargetSlot (Z := Unit) ac0 (Fl4SpecA64.toBl node_index.bv) node_depth.val).run σ =
        ({(e1, σ)}, False) := he1
    cases r1 with
    | Err e =>
      cases e1 with
      | ok _ => exact hrel1.elim
      | error e' =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
          core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok]
        refine ⟨e', ?_, Or.inl hrel1⟩
        have hsn : (Fl4SpecA64.subframeNode (Z := Unit) ac0 node_index.bv node_depth.bv).run σ =
            ({(.error e', σ)}, False) := by
          unfold Fl4SpecA64.subframeNode
          rw [if_neg hne', show Fl4SpecA64.unat node_depth.bv = node_depth.val from rfl]
          exact run_bind_errorD hls _
        exact run_bind_errorD hsn _
    | Ok sl_addr =>
      cases e1 with
      | error _ => exact hrel1.elim
      | ok sl =>
        obtain ⟨rfl, ps, hps1, hps, -⟩ := hrel1
        obtain ⟨ac1, hca1, hgc1⟩ := hR.slot_capA hps1 hps
        have hsn : (Fl4SpecA64.subframeNode (Z := Unit) ac0 node_index.bv node_depth.bv).run σ =
            ({(.ok ac1, σ)}, False) := by
          unfold Fl4SpecA64.subframeNode
          rw [if_neg hne', show Fl4SpecA64.unat node_depth.bv = node_depth.val from rfl, run_bind_okD hls]
          exact liftE_runA hgc1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, capA_eq]
        have hAs : AbsSlotA Z.th sl := ⟨ps, hps1, Or.inl hps⟩
        have hIs : IsSlotA Z.th (cslotAddrA sl) := hAs.isSlot hP
        refine WP.spec_mono (subframe_cnode_tailA (σ := σ) hP hca1 (hV _ hIs) node_depth node_offset count) fun res hr => ?_
        cases res with
        | Err e =>
          obtain ⟨e', he', hv⟩ := hr
          exact ⟨e', by rw [run_bind_okD hsn]; exact he', hv⟩
        | Ok dest =>
          obtain ⟨radix, -, hth, hr1', hr58', ho, hc, hok⟩ := hr
          exact ⟨radix, hth, hr1', hr58', ho, hc, by rw [run_bind_okD hsn]; exact hok⟩

private theorem mapMEx_ensureEmpty_appendA {σ : Fl4SpecA64.State Unit}
    (xs ys : List Fl4SpecA64.CslotPtr)
    (hx : ∀ x ∈ xs, (Fl4SpecA64.ensureEmpty (Z := Unit) x).run σ = ({(.ok (), σ)}, False)) :
    (Fl4Spec.NonDetE.mapMEx (Fl4SpecA64.ensureEmpty (Z := Unit)) (xs ++ ys)).run σ =
      (Fl4Spec.NonDetE.mapMEx (Fl4SpecA64.ensureEmpty (Z := Unit)) ys).run σ := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, Fl4Spec.NonDetE.mapMEx]
    rw [run_bind_okD (hx a (List.mem_cons_self ..))]
    exact ih fun x h => hx x (List.mem_cons_of_mem _ h)

private theorem mapMx_appendA {α : Type} (f : α → Fl4SpecA64.SMonad Unit Unit)
    {σ0 σ1 σ2 : Fl4SpecA64.State Unit} (xs ys : List α)
    (h1 : ((), σ1) ∈ (Fl4Spec.NonDet.mapMx f xs σ0).1)
    (h2 : ((), σ2) ∈ (Fl4Spec.NonDet.mapMx f ys σ1).1) :
    ((), σ2) ∈ (Fl4Spec.NonDet.mapMx f (xs ++ ys) σ0).1 := by
  induction xs generalizing σ0 with
  | nil =>
    simp only [Fl4Spec.NonDet.mapMx, Fl4Spec.NonDet.pure, Set.mem_singleton_iff, Prod.mk.injEq, true_and] at h1
    subst h1; exact h2
  | cons a l ih =>
    simp only [List.cons_append, Fl4Spec.NonDet.mapMx, Fl4Spec.NonDet.bind] at h1 ⊢
    obtain ⟨⟨_, σm⟩, hm, hl⟩ := h1
    exact ⟨((), σm), hm, ih hl⟩

theorem ensure_empty_run_refinesA
    (hR : StateRelA Z.th (L.mem s) σ) (hP : PlaceA Z.th (L.ksb s))
    {dest : U64} {r : Nat} (hth : Z.th dest = some (.cnode r)) (hr : 1 ≤ r ∧ r ≤ 58)
    (first count : U64) (hfc : first.val + count.val ≤ 2 ^ r) :
    vspace.ensure_empty_run st s dest first count ⦃ res =>
      let ds := (List.range' first.val count.val).map fun j => (specPtr dest, Fl4SpecA64.natToCref r j)
      match res with
      | .Err e =>
        ∃ e', (Fl4Spec.NonDetE.mapMEx (Fl4SpecA64.ensureEmpty (Z := Unit)) ds).run σ =
          ({(.error e', σ)}, False) ∧ VsErrRelA e e'
      | .Ok () =>
        (Fl4Spec.NonDetE.mapMEx (Fl4SpecA64.ensureEmpty (Z := Unit)) ds).run σ = ({(.ok (), σ)}, False) ∧
        ∀ j < count.val, capAtA (L.mem s) (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null ⦄ := by
  unfold vspace.ensure_empty_run vspace.ensure_empty_run_loop
  have h2r58 : 2 ^ r ≤ 2 ^ 58 := Nat.pow_le_pow_right (by omega) hr.2
  apply loop.spec_decr_nat (measure := fun i => count.val - i.val)
    (inv := fun i => i.val ≤ count.val ∧
      (∀ j < i.val,
        (Fl4SpecA64.ensureEmpty (Z := Unit) (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))).run σ =
          ({(.ok (), σ)}, False)) ∧
      (∀ j < i.val, capAtA (L.mem s) (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null))
  · intro i ⟨hi, hok, hall⟩
    dsimp only
    unfold vspace.ensure_empty_run_loop.body
    by_cases hlt : i < count
    · rw [if_pos hlt]
      have hiLt : i.val < count.val := hlt
      have hsum : (wa first i).val = first.val + i.val := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have hsl : obj.Slot.index dest (wa first i) =
          ok (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + i.val))) := by
        rw [slotIndex_eqA dest (wa first i) (by omega), hsum, cslotAddr_natToCrefA dest r hr _ (by omega)]
      simp only [lift, bind_ok, hsl]
      have hcrLen : (Fl4SpecA64.natToCref r (first.val + i.val)).length = r := natToCref_lengthA r _ (by omega)
      obtain ⟨ad, hcad, hgd⟩ := hR.slot_capA (sl := (specPtr dest, Fl4SpecA64.natToCref r (first.val + i.val)))
        (p := dest) rfl (by simpa [hcrLen] using hth)
      have hee := ensureEmpty_runA (specPtr dest, Fl4SpecA64.natToCref r (first.val + i.val)) σ hgd
      unfold cdt.ensure_empty_slot
      rw [capA_eq, bind_ok]
      by_cases hdn : capAtA (L.mem s) (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + i.val))) = .Null
      · have hadn : ad = .nullCap := by have h := hcad.2; rw [hdn] at h; exact h.symm
        simp only [hadn, ↓reduceIte] at hee
        have hdn' : capA st s (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + i.val))) = .Null := hdn
        rw [hdn', cap_is_null_nullA]
        simp only [bind_ok, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch]
        have hinc : (i + 1#u64) ⦃ i1 => i1.val = i.val + 1 ⦄ := by step as ⟨i1, hi1⟩; omega
        obtain ⟨i1, hi1Ok, hi1Val⟩ := spec_ex_fd hinc
        rw [hi1Ok, bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, fun j hj => ?_, fun j hj => ?_⟩, by omega⟩
        · by_cases hj' : j < i.val
          · exact hok j hj'
          · have : j = i.val := by omega
            subst this; exact hee
        · by_cases hj' : j < i.val
          · exact hall j hj'
          · have : j = i.val := by omega
            subst this; exact hdn
      · have hdn' : capA st s (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + i.val))) ≠ .Null := hdn
        rw [cap_is_null_neA hdn']
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
          core.convert.FromSame.from, bind_tc_ok]
        have hne : ad ≠ .nullCap := hcad.ne_null hdn
        simp only [hne, ↓reduceIte] at hee
        refine (WP.spec_ok _).2 ⟨.deleteFirst, ?_, Or.inl trivial⟩
        have hsp : List.range' first.val count.val =
            List.range' first.val i.val ++ List.range' (first.val + i.val) (count.val - i.val) := by
          simpa [show first.val + 1 * i.val = first.val + i.val by omega,
            show i.val + (count.val - i.val) = count.val by omega] using
            (List.range'_append (s := first.val) (m := i.val) (n := count.val - i.val) (step := 1)).symm
        rw [hsp, List.map_append, mapMEx_ensureEmpty_appendA]
        · rw [show count.val - i.val = (count.val - i.val - 1) + 1 by omega, List.range'_succ, List.map_cons]
          unfold Fl4Spec.NonDetE.mapMEx
          exact run_bind_errorD hee _
        · intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
          rw [List.mem_range'] at hj
          obtain ⟨k, hk, rfl⟩ := hj
          simpa using hok k hk
    · rw [if_neg hlt, WP.spec_ok]
      have hieq : i.val = count.val := by
        have : ¬ (i.val < count.val) := hlt; omega
      rw [← hieq]
      refine ⟨?_, hall⟩
      have := mapMEx_ensureEmpty_appendA (σ := σ)
        ((List.range' first.val i.val).map fun j => (specPtr dest, Fl4SpecA64.natToCref r j)) [] (fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
          rw [List.mem_range'] at hj; obtain ⟨k, hk, rfl⟩ := hj; simpa using hok k hk)
      rw [List.append_nil] at this
      exact this
  · exact ⟨by change 0 ≤ count.val; omega, fun _ h => by change _ < 0 at h; omega, fun _ h => by change _ < 0 at h; omega⟩

theorem insert_subframes_refinesA
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    {ss : Fl4SpecA64.CslotPtr} (hAs : AbsSlotA Z.th ss)
    {dest : U64} {r : Nat} (hth : Z.th dest = some (.cnode r)) (hr : 1 ≤ r ∧ r ≤ 58)
    {fp rt asid va offset first count vm : U64} {mp e : Bool}
    (hfpC : CapRt.Canonical fp) (hfpAl : fp.val % 2 ^ 21 = 0)
    (hvm : 1 ≤ vm.val ∧ vm.val ≤ 3)
    (hoff : offset.val + count.val * 4096 ≤ 2 ^ 21)
    (hfc : first.val + count.val ≤ 2 ^ r)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    {s0 : S} {σ0 : Fl4SpecA64.State Unit}
    (hJ0 : JAtZAX (L := L) AR Z s0 a σ0 m)
    (hT0 : TreeA st OS Z.G.chains Z.G.par s0)
    (hks0 : L.ksb s0 = L.ksb s) (hcpu0 : L.cpu s0 = L.cpu s)
    (hnul0 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s0 y = .Null)
    (hsrc0 : capAtA (L.mem s0) (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va)
    (hall0 : ∀ j < count.val, capAtA (L.mem s0) (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null)
    (hfr0 : ∀ w ∈ Z.G.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
      OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s0) w)) →
      isFrameA (capAtA (L.mem s0) w) = true ∧ ∃ ch ∈ Z.G.chains, cslotAddrA ss ∈ ch ∧ w ∈ ch) :
    vspace.insert_subframes st s0 (cslotAddrA ss) dest first (wa fp offset) count vm ⦃ s2 =>
      let ds := (List.range' first.val count.val).map fun j => (specPtr dest, Fl4SpecA64.natToCref r j)
      let ps := (List.range' 0 count.val).zip ds
      ∃ σ2 G2,
        ((), σ2) ∈ (Fl4Spec.NonDet.mapMx (fun d : Nat × Fl4SpecA64.CslotPtr =>
          Fl4SpecA64.capInsert (Z := Unit) (.archObjectCap (.frameCap
            (specPtr fp + offset.bv + BitVec.ofNat 64 (d.1 * 4096)) (vmRightsOfA vm) .armSmallPage false none))
            ss d.2) ps σ0).1 ∧
        JAtZAX (L := L) AR { Z with G := G2 } s2 a σ2 m ∧
        TreeA st OS G2.chains G2.par s2 ∧
        (CarryA Z (L.mem s0) σ0 → CarryA { Z with G := G2 } (L.mem s2) σ2) ⦄ := by
  unfold vspace.insert_subframes vspace.insert_subframes_loop
  have h2r58 : 2 ^ r ≤ 2 ^ 58 := Nat.pow_le_pow_right (by omega) hr.2
  apply loop.spec_decr_nat (measure := fun p : S × U64 => count.val - p.2.val)
    (inv := fun p : S × U64 =>
      let (s1, i) := p
      i.val ≤ count.val ∧
      ∃ σ1 G1,
        ((), σ1) ∈ (Fl4Spec.NonDet.mapMx (fun d : Nat × Fl4SpecA64.CslotPtr =>
          Fl4SpecA64.capInsert (Z := Unit) (.archObjectCap (.frameCap
            (specPtr fp + offset.bv + BitVec.ofNat 64 (d.1 * 4096)) (vmRightsOfA vm) .armSmallPage false none))
            ss d.2) ((List.range' 0 i.val).zip ((List.range' first.val i.val).map fun j =>
              (specPtr dest, Fl4SpecA64.natToCref r j))) σ0).1 ∧
        JAtZAX (L := L) AR { Z with G := G1 } s1 a σ1 m ∧
        TreeA st OS G1.chains G1.par s1 ∧
        L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
        capAtA (L.mem s1) (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va ∧
        (∀ j, i.val ≤ j → j < count.val →
          capAtA (L.mem s1) (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null) ∧
        (∀ w ∈ G1.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
          OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s1) w)) →
          isFrameA (capAtA (L.mem s1) w) = true ∧ ∃ ch ∈ G1.chains, cslotAddrA ss ∈ ch ∧ w ∈ ch) ∧
        (CarryA Z (L.mem s0) σ0 → CarryA { Z with G := G1 } (L.mem s1) σ1))
  · rintro ⟨s1, i⟩ ⟨hi, σ1, G1, hm1, hJ1, hT1, hks1, hcpu1, hnul1, hsrc1, hall1, hfr1, hC1⟩
    dsimp only
    unfold vspace.insert_subframes_loop.body
    by_cases hlt : i < count
    · rw [if_pos hlt]
      have hiLt : i.val < count.val := hlt
      have hshl : (i <<< 12#i32) ⦃ i1 => i1.val = i.val * 4096 ⦄ := by
        step as ⟨i1, hi1⟩
        have hlt64 : i.val * 4096 < 2 ^ 64 := by omega
        simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq, Nat.shiftLeft_eq] at hi1
        rw [Nat.mod_eq_of_lt hlt64] at hi1
        exact hi1
      obtain ⟨i1, hi1Ok, hi1Val⟩ := spec_ex_fd hshl
      have hsum : (wa first i).val = first.val + i.val := by
        rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      have hki : (wa offset i1).val = offset.val + i.val * 4096 := by
        rw [wa_valP, hi1Val]; exact Nat.mod_eq_of_lt (by omega)
      have hwa_assoc : wa (wa fp offset) i1 = wa fp (wa offset i1) := by
        apply UScalar.eq_of_val_eq
        simp only [wa_valP, hi1Val]
        have : offset.val + i.val * 4096 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this]; omega
      have hsl : obj.Slot.index dest (wa first i) =
          ok (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + i.val))) := by
        rw [slotIndex_eqA dest (wa first i) (by omega), hsum, cslotAddr_natToCrefA dest r hr _ (by omega)]
      rw [hi1Ok, bind_ok]
      simp only [lift, bind_ok, hsl, hwa_assoc]
      set sd : Fl4SpecA64.CslotPtr := (specPtr dest, Fl4SpecA64.natToCref r (first.val + i.val))
      have hAd : AbsSlotA Z.th sd := ⟨dest, rfl, Or.inl (by rw [natToCref_lengthA r _ (by omega)]; exact hth)⟩
      have hdn : capAtA (L.mem s1) (cslotAddrA sd) = .Null := hall1 i.val le_rfl hiLt
      have hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd) := hcO _ (hsub _ (hAd.isSlot hJ1.1.place))
      have hqval : (wa fp (wa offset i1)).val = fp.val + (wa offset i1).val := by
        rw [wa_valP]
        have : fp.val + 2 ^ 21 ≤ 2 ^ 64 := by
          have : fp.val < 2 ^ 64 := fp.hBounds; omega
        exact Nat.mod_eq_of_lt (by omega)
      have hstep := cap_insert_frame_stepA E hJ1 hT1 hks1 hcpu1 hsub hnul1 hAs hAd hsrc1 hdn hdc hfpC hfpAl hvm
        (by omega) (fun w hw ho => hfr1 w hw (wa fp (wa offset i1)) vm (by omega) (by omega) ho)
      refine WP.spec_bind hstep fun s2 ⟨σ2, G2, hG2, hm2, hJ2, hT2, hks2, hcpu2, hnul2, hkeep2, hsd2, hC2⟩ => ?_
      have hinc : (i + 1#u64) ⦃ i4 => i4.val = i.val + 1 ⦄ := by step as ⟨i4, hi4⟩; omega
      obtain ⟨i4, hi4Ok, hi4Val⟩ := spec_ex_fd hinc
      rw [hi4Ok, bind_ok, WP.spec_ok]
      have hss_ne_sd : cslotAddrA ss ≠ cslotAddrA sd := fun e => by rw [e, hdn] at hsrc1; cases hsrc1
      have hsrc2 : capAtA (L.mem s2) (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va := by
        rw [hkeep2 _ (hsub _ (hAs.isSlot hJ1.1.place)) hss_ne_sd, hsrc1]
      have hall2 : ∀ j, i4.val ≤ j → j < count.val →
          capAtA (L.mem s2) (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = .Null := by
        intro j hj1 hj2
        set sd' : Fl4SpecA64.CslotPtr := (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))
        have hAd' : AbsSlotA Z.th sd' := ⟨dest, rfl, Or.inl (by rw [natToCref_lengthA r _ (by omega)]; exact hth)⟩
        have hne : cslotAddrA sd' ≠ cslotAddrA sd := fun e => by
          have h3 := cslotAddr_natToCrefA dest r hr (first.val + j) (by omega)
          have h4 := cslotAddr_natToCrefA dest r hr (first.val + i.val) (by omega)
          rw [h3, h4] at e
          have hbv : dest.bv + BitVec.ofNat 64 ((first.val + j) * 32) =
              dest.bv + BitVec.ofNat 64 ((first.val + i.val) * 32) := congrArg UScalar.bv e
          have h5 := congrArg BitVec.toNat (add_left_cancel hbv)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : (first.val + j) * 32 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (first.val + i.val) * 32 < 2 ^ 64)] at h5
          omega
        rw [hkeep2 _ (hsub _ (hAd'.isSlot hJ1.1.place)) hne]
        exact hall1 j (by omega) hj2
      have hfr2 : ∀ w ∈ G2.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
          OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s2) w)) →
          isFrameA (capAtA (L.mem s2) w) = true ∧ ∃ ch ∈ G2.chains, cslotAddrA ss ∈ ch ∧ w ∈ ch := by
        intro w hw q vm' hq1 hq2 ho
        rw [hG2] at hw ⊢
        have hsG : cslotAddrA ss ∈ G1.chains.flatten :=
          (hT1.lk.members _).2 ⟨hsub _ (hAs.isSlot hJ1.1.place), by
            show capAtA (L.mem s1) (cslotAddrA ss) ≠ .Null; rw [hsrc1]; intro h; cases h⟩
        have hsd_mem : w = cslotAddrA sd ∨ w ∈ G1.chains.flatten := by
          obtain ⟨ch', hch', hw'⟩ := List.mem_flatten.1 hw
          rw [insG, List.mem_map] at hch'
          obtain ⟨ch, hch, rfl⟩ := hch'
          by_cases hss : cslotAddrA ss ∈ ch
          · rcases List.mem_cons.1 ((insA_perm (dest := cslotAddrA sd) hss).mem_iff.1 hw') with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (List.mem_flatten.2 ⟨ch, hch, h⟩)
          · rw [insA_of_not_mem hss] at hw'
            exact Or.inr (List.mem_flatten.2 ⟨ch, hch, hw'⟩)
        rcases hsd_mem with rfl | hw1
        · obtain ⟨ch, hch, hsc⟩ := List.mem_flatten.1 hsG
          refine ⟨by rw [hsd2]; rfl, insA (cslotAddrA ss) (cslotAddrA sd) ch, List.mem_map.2 ⟨ch, hch, rfl⟩,
            (insA_perm (dest := cslotAddrA sd) hsc).mem_iff.2 (List.mem_cons_of_mem _ hsc),
            (insA_perm (dest := cslotAddrA sd) hsc).mem_iff.2 (List.mem_cons_self ..)⟩
        · have hwne : w ≠ cslotAddrA sd := fun e => ((hT1.lk.members _).1 (e ▸ hw1)).2 hdn
          rw [hkeep2 w ((hT1.lk.members w).1 hw1).1 hwne] at ho ⊢
          obtain ⟨hf, ch, hch, hsc, hwc⟩ := hfr1 w hw1 q vm' hq1 hq2 ho
          exact ⟨hf, insA (cslotAddrA ss) (cslotAddrA sd) ch, List.mem_map.2 ⟨ch, hch, rfl⟩,
            (insA_perm (dest := cslotAddrA sd) hsc).mem_iff.2 (List.mem_cons_of_mem _ hsc),
            (insA_perm (dest := cslotAddrA sd) hsc).mem_iff.2 (List.mem_cons_of_mem _ hwc)⟩
      have hanc : absCapA (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64) =
          .archObjectCap (.frameCap (specPtr fp + offset.bv + BitVec.ofNat 64 (i.val * 4096))
            (vmRightsOfA vm) .armSmallPage false none) := by
        simp only [absCapA, absFrameE, Bool.false_eq_true, ↓reduceIte, frameSizeOfA, mapDataA, specPtr_wa]
        have hptr : specPtr fp + (wa offset i1).bv = specPtr fp + offset.bv + BitVec.ofNat 64 (i.val * 4096) := by
          rw [add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have h1 : (wa offset i1).bv.toNat = offset.val + i.val * 4096 := hki
          have h2 : offset.bv.toNat = offset.val := rfl
          rw [h1, h2, Nat.mod_eq_of_lt (by omega : i.val * 4096 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : offset.val + i.val * 4096 < 2 ^ 64)]
        rw [hptr]
      rw [hanc] at hm2
      have hzip : ((List.range' 0 i4.val).zip ((List.range' first.val i4.val).map fun j =>
            (specPtr dest, Fl4SpecA64.natToCref r j))) =
          ((List.range' 0 i.val).zip ((List.range' first.val i.val).map fun j =>
            (specPtr dest, Fl4SpecA64.natToCref r j))) ++ [(i.val, sd)] := by
        have hr1 : List.range' 0 i4.val = List.range' 0 i.val ++ [i.val] := by
          rw [hi4Val, List.range'_concat]; simp
        have hr2 : List.range' first.val i4.val = List.range' first.val i.val ++ [first.val + i.val] := by
          rw [hi4Val, List.range'_concat]; simp
        rw [hr1, hr2, List.map_append, List.map_singleton, List.zip_append (by simp)]
        rfl
      refine ⟨⟨by dsimp only; omega, σ2, G2, ?_, hJ2, hT2, hks2, hcpu2, hnul2, hsrc2, hall2, hfr2, fun hC => hC2 (hC1 hC)⟩, by dsimp only; omega⟩
      rw [hzip]
      exact mapMx_appendA _ _ _ hm1 (by
        unfold Fl4Spec.NonDet.mapMx Fl4Spec.NonDet.bind
        exact ⟨((), σ2), hm2, Set.mem_singleton _⟩)
    · rw [if_neg hlt, WP.spec_ok]
      have hieq : i.val = count.val := by have : ¬ (i.val < count.val) := hlt; omega
      rw [hieq] at hm1
      exact ⟨σ1, G1, hm1, hJ1, hT1, hC1⟩
  · exact ⟨by change 0 ≤ count.val; omega, σ0, Z.G, Set.mem_singleton _, hJ0, hT0, hks0, hcpu0, hnul0, hsrc0,
      fun j _ hj => hall0 j hj, hfr0, id⟩

private theorem dec_deriveSubA (calling : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (cte : Fl4SpecA64.CslotPtr) (e : Bool) (p : Fl4SpecA64.ObjRef) (r : Fl4SpecA64.CapRights)
    (sz : Fl4SpecA64.VMPageSize) (dev : Bool) (md : Option (Fl4SpecA64.Asid × Fl4SpecA64.VSpaceRef))
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (.ext .armPageDeriveSubframe) args xSlot cte
        (absFrameE e p r sz dev md) exs).run σ =
      (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.deriveSubframe
        (Fl4SpecA64.decodeDeriveSubframe (Z := Unit) args cte (.frameCap p r sz dev md) exs)).run σ := by
  cases e <;> simp [absFrameE, Fl4SpecA64.fl4ArchDecodeInvocation]

/-- **Label 55 (`ARMPageDeriveSubframe`) on `ArchTopPostA`** (module docstring): both plain and Stage-2 frames,
covering all error paths and the CDT-extending `insert_subframes` success loop. -/
theorem derive_subframe_jA
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (hfp : sz = .Large → dev = false → fp.val % 2 ^ 21 = 0 ∧ CapRt.Canonical fp)
    (hfr : sz = .Large → dev = false →
      ∀ w ∈ Z.G.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
        OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s) w)) →
        isFrameA (capAtA (L.mem s) w) = true ∧ ∃ ch ∈ Z.G.chains, cslotAddrA cte ∈ ch ∧ w ∈ ch)
    (length buf : U64) (call : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst)) :
    (do
      let (r, s1) ← vspace.derive_subframe st s length (cslotAddrA cte) (.Frame fp sz rt dev mp e asid va) buf ex
      ok (r, s1, a)) ⦃ res =>
        ArchTopPostA (L := L) AR Z OS m call σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) call
          (.ext .armPageDeriveSubframe) (args.map UScalar.bv) xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  rw [dec_deriveSubA]
  refine WP.spec_bind
    (Pₘ := fun p => ArchTopPostA (L := L) AR Z OS m call σ
      ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.deriveSubframe
        (Fl4SpecA64.decodeDeriveSubframe (Z := Unit) (args.map UScalar.bv) cte
          (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs)).run σ)
      s a (p.1, p.2, a)) ?_ fun ⟨r, s1⟩ hp => (WP.spec_ok _).2 hp
  unfold vspace.derive_subframe
  rw [cur_thread_ok, bind_ok]
  -- 1. Extra cap 0
  have hex0 : vspace.extra ex 0#usize = ok (if x0 = 0#u64 then none else some x0) := by
    unfold vspace.extra obj.Slot.is_null
    simp only [show ¬(0#usize ≥ 3#usize) by decide, ↓reduceIte, hx0, bind_ok]
    by_cases h : x0 = 0#u64 <;> simp [h]
  rw [hex0, bind_ok]
  by_cases hx0z : x0 = 0#u64
  · rw [if_pos hx0z]; dsimp only
    simp only [error.truncated, bind_ok]
    have he0 : exs.length = 0 := by
      rcases hex with ⟨-, h⟩ | ⟨hne, -⟩
      · simpa using congrArg List.length h
      · exact absurd hx0z hne
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, run_liftME_errA ?_, Or.inl trivial⟩
    unfold Fl4SpecA64.decodeDeriveSubframe; rw [if_pos (Or.inl he0)]; rfl
  rw [if_neg hx0z]; dsimp only
  have ⟨hx0s, ac0, exs', hca0, hexs⟩ :
      IsSlotA Z.th x0 ∧ ∃ ac0 exs', CapRelA (capAtA (L.mem s) x0) ac0 ∧ exs.map Prod.fst = ac0 :: exs' := by
    rcases hex with ⟨h0, -⟩ | ⟨-, hs, ac0, exs', hc, he⟩
    · exact absurd h0 hx0z
    · exact ⟨hs, ac0, exs', hc, he⟩
  have hexLen : exs.length ≠ 0 := by
    intro h; have : (exs.map Prod.fst).length = 0 := by simp [h]
    rw [hexs] at this; simp at this
  -- 2. Length ≥ 6
  by_cases hl6 : length ≥ 6#u64
  swap
  · rw [if_neg hl6]
    simp only [error.truncated, bind_ok]
    have hlt6 : (args.map UScalar.bv).length < 6 := by
      simp only [List.length_map]; rw [← hlen]
      have : ¬ (6 ≤ length.val) := hl6; omega
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, run_liftME_errA ?_, Or.inl trivial⟩
    unfold Fl4SpecA64.decodeDeriveSubframe; rw [if_pos (Or.inr hlt6)]; rfl
  rw [if_pos hl6]
  have hge6 : 6 ≤ args.length := by rw [← hlen]; exact hl6
  have hnotTrunc : ¬ (exs.length = 0 ∨ (args.map UScalar.bv).length < 6) := by
    simp only [List.length_map]; omega
  -- 3. `large_ram_frame`
  cases sz with
  | Small | Huge =>
    simp only [vspace.large_ram_frame, bind_ok, error.illegal]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, run_liftME_errA ?_, Or.inl trivial⟩
    unfold Fl4SpecA64.decodeDeriveSubframe; rw [if_neg hnotTrunc]; rfl
  | Large =>
    cases dev with
    | true =>
      simp only [vspace.large_ram_frame, bind_ok, ↓reduceIte, error.illegal]
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, run_liftME_errA ?_, Or.inl trivial⟩
      unfold Fl4SpecA64.decodeDeriveSubframe; rw [if_neg hnotTrunc]; rfl
    | false =>
      simp only [vspace.large_ram_frame, bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hfpAl, hfpC⟩ := hfp rfl rfl
      obtain ⟨a0, a1, a2, a3, a4, a5, rest, rfl⟩ :
          ∃ a0 a1 a2 a3 a4 a5 rest, args = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest := by
        match args, hge6 with
        | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest, _ => exact ⟨a0, a1, a2, a3, a4, a5, rest, rfl⟩
      simp only [hargs 0#u64 a0 rfl, hargs 1#u64 a1 rfl, hargs 2#u64 a2 rfl, hargs 3#u64 a3 rfl,
        hargs 4#u64 a4 rfl, bind_ok]
      have hsh21 : (1#u64 <<< 21#i32) ⦃ w => w = 2097152#u64 ⦄ := by
        step as ⟨w, hw⟩; apply UScalar.eq_of_val_eq; simpa [U64.size, U64.numBits] using hw
      simp only [eq_of_spec_fd hsh21, bind_ok]
      change (if a3 ≥ 2097152#u64 then _ else _) ⦃ _ ⦄
      have harg0 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[0]? = a0.bv := rfl
      have harg1 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[1]? = a1.bv := rfl
      have harg2 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[2]? = a2.bv := rfl
      have harg3 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[3]? = a3.bv := rfl
      have harg4 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[4]? = a4.bv := rfl
      have harg5 : Fl4SpecA64.the (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest))[5]? = a5.bv := rfl
      have hex0_eq : (Fl4SpecA64.the exs[0]?).1 = ac0 := by
        cases exs with
        | nil => simp at hexLen
        | cons p ps =>
          simp only [List.map_cons, List.cons.injEq] at hexs
          simpa [Fl4SpecA64.the] using hexs.1
      -- 4. `offset >= 2^21` or `offset % 4096 ≠ 0`
      by_cases hoff1 : a3 ≥ 2097152#u64
      · rw [if_pos hoff1]
        simp only [error.invalid_arg, bind_ok]
        have hc : 2 ^ 21 ≤ Fl4SpecA64.unat a3.bv ∨ Fl4SpecA64.unat a3.bv % 4096 ≠ 0 :=
          Or.inl (by change 2 ^ 21 ≤ a3.val; have : 2097152 ≤ a3.val := hoff1; omega)
        refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 3, run_liftME_errA ?_, Or.inl rfl⟩
        unfold Fl4SpecA64.decodeDeriveSubframe; rw [if_neg hnotTrunc]
        simp only [absFrameE, frameSizeOfA, List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Fl4SpecA64.the, Fl4Spec.NonDetE.whenE, if_pos hc]
        exact run_throw_bindD
      rw [if_neg hoff1]
      have hmod4k : (a3 &&& 4095#u64).val = a3.val % 4096 := and_maskA a3 12 4095#u64 rfl
      simp only [lift, bind_ok]
      by_cases hoff2 : (a3 &&& 4095#u64) != 0#u64
      · rw [if_pos hoff2]
        simp only [error.invalid_arg, bind_ok]
        have hne : a3.val % 4096 ≠ 0 := by
          have := bne_iff_ne.1 hoff2
          intro hz; exact this (UScalar.eq_of_val_eq (by rw [hmod4k, hz]; rfl))
        have hc : 2 ^ 21 ≤ Fl4SpecA64.unat a3.bv ∨ Fl4SpecA64.unat a3.bv % 4096 ≠ 0 := Or.inr hne
        refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 3, run_liftME_errA ?_, Or.inl rfl⟩
        unfold Fl4SpecA64.decodeDeriveSubframe; rw [if_neg hnotTrunc]
        simp only [absFrameE, frameSizeOfA, List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Fl4SpecA64.the, Fl4Spec.NonDetE.whenE, if_pos hc]
        exact run_throw_bindD
      rw [if_neg hoff2]
      have hoffLt : a3.val < 2 ^ 21 := by
        have : ¬ (2097152 ≤ a3.val) := hoff1; omega
      have hoffMod : a3.val % 4096 = 0 := by
        have : (a3 &&& 4095#u64) = 0#u64 := by by_contra hne; exact hoff2 (bne_iff_ne.2 hne)
        rw [← hmod4k, this]; rfl
      have hnotOff : ¬ (2 ^ 21 ≤ Fl4SpecA64.unat a3.bv ∨ Fl4SpecA64.unat a3.bv % 4096 ≠ 0) := by
        change ¬ (2 ^ 21 ≤ a3.val ∨ a3.val % 4096 ≠ 0); omega
      -- 5. `max = (2^21 - offset) >>> 12`, `count < 1 ∨ count > max`
      have hsub21 : (2097152#u64 - a3) ⦃ w => w.val = 2 ^ 21 - a3.val ⦄ := by
        step as ⟨w, hw⟩; omega
      obtain ⟨i2, hi2Ok, hi2Val⟩ := spec_ex_fd hsub21
      have hmx : (i2 >>> 12#i32) ⦃ mx => mx.val = (2 ^ 21 - a3.val) / 4096 ⦄ := by
        step as ⟨mx, hmx⟩
        rw [hmx, hi2Val, Nat.shiftRight_eq_div_pow]
      obtain ⟨mx, hmxOk, hmxVal⟩ := spec_ex_fd hmx
      rw [hi2Ok, bind_ok, hmxOk, bind_ok]
      by_cases hc1 : a4 < 1#u64
      · rw [if_pos hc1]
        simp only [error.range, bind_ok]
        have hc : Fl4SpecA64.unat a4.bv < 1 ∨ (2 ^ 21 - Fl4SpecA64.unat a3.bv) / 4096 < Fl4SpecA64.unat a4.bv :=
          Or.inl (by change a4.val < 1; exact hc1)
        refine (WP.spec_ok _).2 ⟨rfl, rfl, .rangeError 1 (BitVec.ofNat 64 ((2 ^ 21 - a3.val) / 4096)), run_liftME_errA ?_, Or.inl ⟨rfl, ?_⟩⟩
        · unfold Fl4SpecA64.decodeDeriveSubframe; rw [if_neg hnotTrunc]
          simp only [absFrameE, frameSizeOfA, List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Fl4SpecA64.the, Fl4Spec.NonDetE.whenE, if_neg hnotOff, if_pos hc]
          rw [run_pure_bindD]; exact run_throw_bindD
        · apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]
          change ((2 ^ 21 - a3.val) / 4096) % 2 ^ 64 = mx.val
          rw [hmxVal, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg hc1]
      by_cases hc2 : a4 > mx
      · rw [if_pos hc2]
        simp only [error.range, bind_ok]
        have hc : Fl4SpecA64.unat a4.bv < 1 ∨ (2 ^ 21 - Fl4SpecA64.unat a3.bv) / 4096 < Fl4SpecA64.unat a4.bv :=
          Or.inr (by change (2 ^ 21 - a3.val) / 4096 < a4.val; have : mx.val < a4.val := hc2; omega)
        refine (WP.spec_ok _).2 ⟨rfl, rfl, .rangeError 1 (BitVec.ofNat 64 ((2 ^ 21 - a3.val) / 4096)), run_liftME_errA ?_, Or.inl ⟨rfl, ?_⟩⟩
        · unfold Fl4SpecA64.decodeDeriveSubframe; rw [if_neg hnotTrunc]
          simp only [absFrameE, frameSizeOfA, List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Fl4SpecA64.the, Fl4Spec.NonDetE.whenE, if_neg hnotOff, if_pos hc]
          rw [run_pure_bindD]; exact run_throw_bindD
        · apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]
          change ((2 ^ 21 - a3.val) / 4096) % 2 ^ 64 = mx.val
          rw [hmxVal, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg hc2]
      have hnotCnt : ¬ (Fl4SpecA64.unat a4.bv < 1 ∨ (2 ^ 21 - Fl4SpecA64.unat a3.bv) / 4096 < Fl4SpecA64.unat a4.bv) := by
        change ¬ (a4.val < 1 ∨ (2 ^ 21 - a3.val) / 4096 < a4.val)
        have h1 : ¬ (a4.val < 1) := hc1
        have h2 : ¬ (mx.val < a4.val) := hc2
        omega
      have hcntBound : a3.val + a4.val * 4096 ≤ 2 ^ 21 := by
        have h2 : ¬ (mx.val < a4.val) := hc2
        omega
      -- 6. `subframe_dest`
      have hsd := subframe_dest_refinesA E.j.1.st E.j.1.cv E.j.1.place hx0s hca0 a0 a1 a2 a4
      obtain ⟨rd, hrd, hsdRel⟩ := spec_ex_fd hsd
      rw [hrd, bind_ok]
      cases rd with
      | Err e =>
        obtain ⟨e', he', hv⟩ := hsdRel
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
          core.convert.FromSame.from, bind_ok, bind_tc_ok]
        refine (WP.spec_ok _).2 ⟨rfl, rfl, e', run_liftME_errA ?_, hv⟩
        rw [decodeDeriveSubframe_stepA hnotTrunc hnotOff hnotCnt hex0_eq]
        exact run_bind_errorD he' _
      | Ok dest =>
        obtain ⟨radix, hth, hr1, hr58, hoffR, hcntR, hsdOk⟩ := hsdRel
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        -- 7. `ensure_empty_run`
        have her := ensure_empty_run_refinesA E.j.1.st E.j.1.place hth ⟨hr1, hr58⟩ a2 a4 (by omega)
        obtain ⟨re, hre, herRel⟩ := spec_ex_fd her
        rw [hre, bind_ok]
        cases re with
        | Err e =>
          obtain ⟨e', he', hv⟩ := herRel
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          refine (WP.spec_ok _).2 ⟨rfl, rfl, e', run_liftME_errA ?_, hv⟩
          rw [decodeDeriveSubframe_stepA hnotTrunc hnotOff hnotCnt hex0_eq, run_bind_okD hsdOk]
          exact run_bind_errorD he' _
        | Ok u =>
          obtain ⟨herOk, hall0⟩ := herRel
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          -- 8. `mask`, `Rights.from_word`, `mask_vm_rights`, `set_thread_state TS_RESTART`
          rw [hargs 5#u64 a5 rfl, bind_ok, from_word_eqA, bind_ok]
          obtain ⟨_, -, hcr⟩ := E.j.1.st.getAbsA hab
          rw [hcap] at hcr
          obtain ⟨vm, hvmOk, hvm1, hvm3, hvmEq⟩ := vm_maskA rt ⟨hcr.1.1, hcr.1.2.1⟩ (rightsWA a5)
          rw [hvmOk, bind_ok]
          have hvmSpec : vmRightsOfA vm = Fl4SpecA64.maskVmRights (vmRightsOfA rt) (Fl4SpecA64.dataToRights a5.bv) := by
            rw [hvmEq, rightsW_specA]; rfl
          obtain ⟨Rp, Nt, extra, sp, hPpl⟩ := RS.pl
          obtain ⟨x, hk, hst, hset, E1, -, hOS1, -, -⟩ := E.restartA hPpl RS.sym RS.run RS.cur RS.vs RS.vc
          rw [hst, bind_ok]
          set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART
          set σ1 := stUpdA σ σ.curThread x .restart
          have hTr1 : TreeA st OS Z.G.chains Z.G.par s1 := treeA_of_mem hTr hOS1
          have hks1 : L.ksb s1 = L.ksb s := L.ksb_wr _ _ _
          have hcpu1 : L.cpu s1 = L.cpu s := L.cpu_wr _ _ _
          have hnul1 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := fun y hy hn => by
            have h' := hOS1 y hy; show capAtA (L.mem s1) y = .Null
            unfold capAtA; rw [h'.1, h'.2.1]; exact hnul y hy hn
          have hsrc1 : capAtA (L.mem s1) (cslotAddrA cte) = .Frame fp .Large rt false mp e asid va := by
            have h' := hOS1 _ (RS.sub _ (hab.isSlot E.j.1.place))
            unfold capAtA; rw [h'.1, h'.2.1]; exact hcap
          have hall1 : ∀ j < a4.val, capAtA (L.mem s1)
              (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref radix.val (a2.val + j))) = .Null := fun j hj => by
            have hAd : AbsSlotA Z.th (specPtr dest, Fl4SpecA64.natToCref radix.val (a2.val + j)) :=
              ⟨dest, rfl, Or.inl (by rw [natToCref_lengthA radix.val _ (by omega)]; exact hth)⟩
            have h' := hOS1 _ (RS.sub _ (hAd.isSlot E.j.1.place))
            unfold capAtA; rw [h'.1, h'.2.1]
            exact hall0 j hj
          have hfr1 : ∀ w ∈ Z.G.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
              OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s1) w)) →
              isFrameA (capAtA (L.mem s1) w) = true ∧ ∃ ch ∈ Z.G.chains, cslotAddrA cte ∈ ch ∧ w ∈ ch := by
            intro w hw q vm' hq1 hq2 ho
            have h' := hOS1 w ((hTr.lk.members w).1 hw).1
            have hcw : capAtA (L.mem s1) w = capAtA (L.mem s) w := by unfold capAtA; rw [h'.1, h'.2.1]
            rw [hcw] at ho ⊢
            exact hfr rfl rfl w hw q vm' hq1 hq2 ho
          -- 9. `insert_subframes`
          have hins := insert_subframes_refinesA E RS.sub hab hth ⟨hr1, hr58⟩ hfpC hfpAl ⟨hvm1, hvm3⟩
            hcntBound (by omega) hcO E1.j hTr1 hks1 hcpu1 hnul1 hsrc1 hall1 hfr1
          refine WP.spec_bind hins fun s2 ⟨σ2, G2, hm2, hJ2, hT2, hC2⟩ => ?_
          refine (WP.spec_ok _).2 ?_
          set dests := (List.range' a2.val a4.val).map fun j => (specPtr dest, Fl4SpecA64.natToCref radix.val j)
          set iv : Fl4SpecA64.Fl4SubframeInvocation := ⟨cte, specPtr fp + a3.bv, vmRightsOfA vm, dests⟩
          have hD : (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.deriveSubframe
              (Fl4SpecA64.decodeDeriveSubframe (Z := Unit)
                (List.map UScalar.bv (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest)) cte
                (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA .Large) false (mapDataA mp asid va)) exs)).run σ =
              ({(.ok (.deriveSubframe iv), σ)}, False) := by
            refine run_liftME_okA ?_
            rw [decodeDeriveSubframe_stepA hnotTrunc hnotOff hnotCnt hex0_eq,
              run_bind_okD hsdOk, run_bind_okD herOk, ← hvmSpec]
            rfl
          have hperf : (.ok ([] : List Fl4SpecA64.Data), σ2) ∈
              ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit) (.deriveSubframe iv)).run σ1).1 := by
            unfold Fl4SpecA64.fl4ArchPerformInvocation Fl4SpecA64.performDeriveSubframe
            dsimp only
            have hlenD : dests.length = a4.val := by simp [dests]
            have hrg : List.range dests.length = List.range' 0 a4.val := by
              rw [hlenD, List.range_eq_range']
            rw [hrg]
            exact mem_liftED ⟨((), σ2), by simpa [dests, iv] using hm2, Set.mem_singleton _⟩
          refine ⟨.deriveSubframe iv, okD_memA hD, σ1, hset, σ2, [], hperf, Or.inl ⟨{ Z with G := G2 }, hJ2, hT2, ?_⟩⟩
          intro hC
          have hty := TyKeepA.stUpdA hk .restart
          exact hC2 ⟨hC.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (by
              have h' := hOS1 y (RS.sub y hy); unfold capAtA; rw [h'.1, h'.2.1])),
            hC.2.of_keepA hty.1 hty.2 (fun y hy => by
              have h' := hOS1 y ((hTr.lk.members y).1 hy).1; unfold capAtA; rw [h'.1, h'.2.1]; exact CapFinEqA.refl _)⟩

end subframe_top

/-! ## Complete `Cap::Frame` top (`decInv_frame_all_jA`) on `ArchTopPostA` -/

section frame_all
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem decode_frame_subframeA (ar : machine.Arch A) (length : U64) (slot : obj.Slot)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageDeriveSubframe length slot
      (.Frame fp sz rt dev mp e asid va) call buf ex =
      (do
        let (r, s1) ← vspace.derive_subframe st s length slot (.Frame fp sz rt dev mp e asid va) buf ex
        ok (r, s1, a)) := by
  have hne : fl4_abi.label.ARMPageDeriveSubframe ≠ fl4_abi.label.ARMPageMap ∧
      fl4_abi.label.ARMPageDeriveSubframe ≠ fl4_abi.label.ARMPageUnmap ∧
      vspace.is_cache_label fl4_abi.label.ARMPageDeriveSubframe = ok false ∧
      fl4_abi.label.ARMPageDeriveSubframe ≠ fl4_abi.label.ARMPageGetAddress ∧
      fl4_abi.label.ARMPageDeriveSubframe ≠ fl4_abi.label.ARMPageTestAndClearAccessed := by
    refine ⟨by intro h; have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageMap] at this,
      by intro h; have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageUnmap] at this,
      by unfold vspace.is_cache_label; simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageClean_Data,
          fl4_abi.label.ARMPageInvalidate_Data, fl4_abi.label.ARMPageCleanInvalidate_Data,
          fl4_abi.label.ARMPageUnify_Instruction],
      by intro h; have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageGetAddress] at this,
      by intro h; have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageDeriveSubframe, fl4_abi.label.ARMPageTestAndClearAccessed] at this⟩
  unfold vspace.decode_frame vspace.as_frame
  simp only [cur_thread_ok, bind_ok, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2,
    Bool.false_eq_true, ↓reduceIte]

/-- **Complete `Cap::Frame` top at `syscall.decode_invocation` on `ArchTopPostA`**:
covers every label (49 `ARMPageMap`, 50 `ARMPageUnmap`, 51–54 page cache flushes, 55 `ARMPageDeriveSubframe`,
56 `ARMPageTestAndClearAccessed`, 57 `ARMPageGetAddress`, and all illegal labels). -/
theorem decInv_frame_all_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (lbl length buf : U64) (block call cd fpb : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hMap : lbl = fl4_abi.label.ARMPageMap → FrPlA sz fp mp asid)
    (hSub : lbl = fl4_abi.label.ARMPageDeriveSubframe → sz = .Large → dev = false →
      (fp.val % 2 ^ 21 = 0 ∧ CapRt.Canonical fp) ∧
      ∀ w ∈ Z.G.chains.flatten, ∀ (q vm' : U64), fp.val ≤ q.val → q.val < fp.val + 2 ^ 21 →
        OvlA (absCapA (.Frame q .Small vm' false false false 0#u64 0#u64)) (absCapA (capAtA (L.mem s) w)) →
        isFrameA (capAtA (L.mem s) w) = true ∧ ∃ ch ∈ Z.G.chains, cslotAddrA cte ∈ ch ∧ w ∈ ch) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.Frame fp sz rt dev mp e asid va) block call cd
        fpb buf ex ⦃ res => ArchTopPostA (L := L) AR Z OS m call σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) call
          (Fl4SpecA64.fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  by_cases h57 : lbl = fl4_abi.label.ARMPageGetAddress
  · subst h57
    rw [decInv_frameA]
    have hlab : Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMPageGetAddress.bv = Fl4SpecA64.archL .armPageGetAddress := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageGetAddress.val = 57 by simp [fl4_abi.label.ARMPageGetAddress]]; rfl
    rw [hlab]
    exact page_get_addr_jA E RS hvcR hTr cte fp rt asid va sz dev mp e length buf call ex args xSlot exs
  by_cases h56 : lbl = fl4_abi.label.ARMPageTestAndClearAccessed
  · subst h56
    rw [decInv_frameA, decode_frame_testClearA]
    have hlab : Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMPageTestAndClearAccessed.bv =
        .ext .armPageTestAndClearAccessed := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageTestAndClearAccessed.val = 56 by
        simp [fl4_abi.label.ARMPageTestAndClearAccessed]]; rfl
    rw [hlab]
    exact test_clear_accessed_jA K E RS hvcR hTO hEO hTr cte hab fp rt asid va sz dev mp e hcap call args xSlot exs
  by_cases h55 : lbl = fl4_abi.label.ARMPageDeriveSubframe
  · subst h55
    rw [decInv_frameA, decode_frame_subframeA]
    have hlab : Fl4SpecA64.fl4LabelOf fl4_abi.label.ARMPageDeriveSubframe.bv =
        .ext .armPageDeriveSubframe := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageDeriveSubframe.val = 55 by
        simp [fl4_abi.label.ARMPageDeriveSubframe]]; rfl
    rw [hlab]
    exact derive_subframe_jA E RS hTr hnul hcO cte hab fp rt asid va sz dev mp e hcap
      (fun h1 h2 => (hSub rfl h1 h2).1) (fun h1 h2 => (hSub rfl h1 h2).2)
      length buf call ex args hlen hargs x0 hx0 xSlot exs hex
  have hLbl : lbl.val ≤ 54 ∨ 57 < lbl.val := by
    have h55' : lbl.val ≠ 55 := fun h => h55 (UScalar.eq_of_val_eq (by rw [h]; simp [fl4_abi.label.ARMPageDeriveSubframe]))
    have h56' : lbl.val ≠ 56 := fun h => h56 (UScalar.eq_of_val_eq (by rw [h]; simp [fl4_abi.label.ARMPageTestAndClearAccessed]))
    have h57' : lbl.val ≠ 57 := fun h => h57 (UScalar.eq_of_val_eq (by rw [h]; simp [fl4_abi.label.ARMPageGetAddress]))
    omega
  exact WP.spec_mono (decInv_frame_jA K E RS hTO hEO hK hT hIpa hTr hnul cte hab hos fp rt asid va sz dev mp e hcap
      lbl length buf block call cd fpb call ex args hlen hargs x0 hx0 xSlot exs hex hLbl hMap)
    fun _ hr => ArchTopPostA.of_vsTopA hr

end frame_all

end

end Fl4ProofsA64.P3

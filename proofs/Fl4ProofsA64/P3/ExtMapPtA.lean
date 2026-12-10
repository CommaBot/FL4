/-
P3 (aarch64, A64-P3 S3 gen 40): **Stage-2 and `ArmHighVSpace` `ARMPageTableMap`** — FL4's
`ept::map_table` (`ept.rs` 174–197) and `vspace::map_high_page_table` (`vspace.rs` 1149–1164)
against `fl4ArchDecodeInvocation` at label 47 (`ARMPageTableMap`), `decodeS2PageTableMap`
(`Ext/Stage2`) and `decodeHighPageTableMap` (`Ext/ArmHighVSpace`), followed by
`set_thread_state Restart` and `performExtVSpace (.map …)`, with `VsTopPostA`.

* **48-bit `PageTable` VA normalization** (Architect 09:59Z ruling 1): `unpack48A_canonical`,
  `set_cap_pt_unpack48A` — `obj.Slot.set_cap` on `.PageTable p m asid va` (with `va < 2^48`)
  writes the exact same words as `.PageTable p m asid ⟨unpack48A va.bv⟩`, which is `CapRt.EncWf`
  and relates to `va.bv` via `CapEqA`.
* **Table-extension helpers**: `DescRelE.monoE`, `ExtVsRelA.addS2PtE`, `ExtVsRelA.addS1PtE`,
  `descRelE_s2tabA`.
* **Arms and combined top**: `s2_map_pt_jA`, `hi_map_pt_jA`, `pt_map_all_jA`, and
  `decInv_pt_all_jA` (all labels on `Cap::PageTable`, retiring `NoExtXA`).

Named premises: `ArchKeepsA` [P], `S2IpaE` [P] (standing). No new named premise.
-/
import Fl4ProofsA64.P3.ExtMapFrA
import Fl4ProofsA64.P3.VsHiMapVsuA
import Fl4ProofsA64.P3.VsWalkHiA
import Fl4ProofsA64.P3.VsS2ArmVsuA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## 48-bit `PageTable` VA encoding bridge -/

section ptEnc

theorem unpack48A_canonical {va : BitVec 64} (h48 : va.toNat < 2 ^ 48) :
    CapRt.Canonical (⟨unpack48A va⟩ : U64) := by
  unfold unpack48A CapRt.Canonical
  by_cases h : va &&& 0x800000000000#64 = 0#64
  · rw [if_pos h]
    left
    intro j hj hj47
    by_cases hj48 : 48 ≤ j
    · exact CapRt.high_bits_false h48 j hj hj48
    · have hjEq : j = 47 := by omega
      subst hjEq
      have h0 : (va &&& 0x800000000000#64)[47] = false := by rw [h]; simp
      simpa [BitVec.getElem_and] using h0
  · rw [if_neg h]
    right
    intro j hj hj47
    show (va ||| 0xffff000000000000#64)[j] = true
    simp only [BitVec.getElem_or]
    by_cases hj48 : 48 ≤ j
    · have hhi : (0xffff000000000000#64 : BitVec 64)[j] = true := by
        simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
        interval_cases j <;> decide
      rw [hhi, Bool.or_true]
    · have hjEq : j = 47 := by omega
      subst hjEq
      have hb47 : va[47] = true := by
        by_contra hne
        have hf : va[47] = false := Bool.eq_false_iff.mpr hne
        apply h
        apply BitVec.eq_of_getElem_eq
        intro i hi
        simp only [BitVec.getElem_and]
        by_cases hi47 : i = 47
        · subst hi47; simp [hf]
        · have hz : (0x800000000000#64 : BitVec 64)[i] = false := by
            have : (0x800000000000 : Nat) = 2 ^ 47 := by norm_num
            change (0x800000000000 : Nat).testBit i = false
            rw [this, Nat.testBit_two_pow]; simp [Ne.symm hi47]
          simp [hz]
      rw [hb47, Bool.true_or]

theorem set_cap_pt_unpack48A {S : Type} {st : machine.Store S} (sl : obj.Slot) (s : S)
    (p asid va : U64) (m : Bool) (h48 : va.val < 2 ^ 48) :
    obj.Slot.set_cap st sl s (.PageTable p m asid va) =
      obj.Slot.set_cap st sl s (.PageTable p m asid ⟨unpack48A va.bv⟩) := by
  unfold obj.Slot.set_cap
  have henc : capability.Cap.encode (.PageTable p m asid va) =
      capability.Cap.encode (.PageTable p m asid ⟨unpack48A va.bv⟩) := by
    rw [CapRt.encode_eq, CapRt.encode_eq]
    simp only [CapRt.encodeF]
    have hm1 : va.bv &&& 0xffffffffffff#64 = va.bv := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
      exact (Nat.and_two_pow_sub_one_eq_mod va.bv.toNat 48).trans (Nat.mod_eq_of_lt h48)
    rw [hm1, unpack48A_and_m48 h48]
  rw [henc]

end ptEnc

/-! ## Table-extension helpers -/

section tabExt

theorem DescRelE.monoE {G1 G2 : U64 → Nat → Prop} (hm : ∀ t s, G1 t s → G2 t s)
    {sh : Nat} {w : U64} {pte : PTE} (h : DescRelE G1 sh w pte) : DescRelE G2 sh w pte := by
  cases pte with
  | invalidPTE => exact h
  | pageTablePTE ppn => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hm _ _ h.2.2.2.2.2⟩
  | pagePTE a sm at' r => exact h

theorem descRelE_invA {G : U64 → Nat → Prop} {sh : Nat} {w : U64} {pte : PTE}
    (h : DescRelE G sh w pte) : (pte = .invalidPTE ↔ dBitA w 0 = false) := by
  cases pte with
  | invalidPTE => exact ⟨fun _ => h, fun _ => rfl⟩
  | pageTablePTE ppn =>
    exact ⟨fun e => (by cases e), fun hf => by rw [h.2.1] at hf; cases hf⟩
  | pagePTE a sm at' r =>
    exact ⟨fun e => (by cases e), fun hf => by rw [h.1] at hf; cases hf⟩

theorem ExtVsRelA.addS2PtE {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : State Unit}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {ptr : U64} {sh' : Nat}
    (hnp : ptr ∉ Pp) (hnt : ptr ∉ Tb) (hS2 : ptr ∉ S2PgE X T2) (hY : ptr ∉ Y)
    (hal : 4096 ∣ ptr.val) (hytb : ∀ y ∈ Y, wa y 4096#u64 ≠ ptr) (hsh' : 12 ≤ sh' ∧ sh' ≤ 39)
    (hinv : ∀ i : U64, i.val < 512 → dBitA (mem (peAF ptr i)) 0 = false)
    {pt : PT} (hk : σ.kheap (specPtr ptr) = some (.archObj (.pageTable pt)))
    (hty : ptType pt = .normalPtT)
    (he : ∀ i : U64, i.val < 512 → ptApply pt i.bv = .invalidPTE) :
    ExtVsRelA Pp Tb X Y (insert ptr T2) (Function.update Sh2 ptr sh') mem σ := by
  have hnt2 : ptr ∉ T2 := fun h => hS2 (Or.inl h)
  have hG : ∀ t s, G2E T2 Sh2 t s → G2E (insert ptr T2) (Function.update Sh2 ptr sh') t s := by
    rintro t s ⟨ht, rfl⟩
    have hne : t ≠ ptr := fun e => hnt2 (e ▸ ht)
    exact ⟨Set.mem_insert_of_mem _ ht, Function.update_of_ne hne _ _⟩
  have hReach : ∀ {q}, S2ReachA Pp X (insert ptr T2) (Function.update Sh2 ptr sh') mem σ q →
      S2ReachA Pp X T2 Sh2 mem σ q := by
    intro q hq
    induction hq with
    | root ha => exact .root ha
    | @stepRoot r i ha hi h3 _ =>
      have hi1k : i.val < 1024 := by have := s2GeomNumE.2.2.1; omega
      obtain ⟨es, -, her⟩ := E.s2root r ha.1
      have hd := (her ha i hi1k hi).1
      obtain ⟨hb0, hb1⟩ := (and3_bitsA _).1 h3
      generalize es ⟨i.val, hi1k⟩ = pte at hd
      cases pte with
      | invalidPTE => exact absurd (hd.symm.trans hb0) Bool.false_ne_true
      | pageTablePTE _ => exact .stepRoot ha hi h3 hd.2.2.2.2.2.1
      | pagePTE _ _ _ _ =>
        have h12 : s2Geom.topShift = 12 := hd.2.1.1 hb1
        rcases s2GeomNumE.1 with h | h <;> omega
    | @stepPt t i _ ht' h12' hi h3 _ ih =>
      obtain ⟨hb0, hb1⟩ := (and3_bitsA _).1 h3
      rcases Set.mem_insert_iff.1 ht' with rfl | ht
      · exact absurd ((hinv i hi).symm.trans hb0) Bool.false_ne_true
      · have hne : t ≠ ptr := fun e => hnt2 (e ▸ ht)
        rw [Function.update_of_ne hne] at h12'
        obtain ⟨pt0, -, -, he0⟩ := E.s2pt t ht
        have hd := (he0 ih i hi).1
        generalize ptApply pt0 i.bv = pte at hd
        cases pte with
        | invalidPTE => exact absurd (hd.symm.trans hb0) Bool.false_ne_true
        | pageTablePTE _ => exact .stepPt ih ht h12' hi h3 hd.2.2.2.2.2.1
        | pagePTE _ _ _ _ => have := hd.2.1.1 hb1; omega
  refine ⟨?_, ?_, ?_, E.wl0, E.wlo, E.xal, ?_, ?_, ?_, E.ypg, E.ypp⟩
  · intro r hr
    obtain ⟨es, hkr, her⟩ := E.s2root r hr
    exact ⟨es, hkr, fun ha i hi hmi => ⟨(her ha i hi hmi).1.monoE hG, (her ha i hi hmi).2⟩⟩
  · intro t ht
    rcases Set.mem_insert_iff.1 ht with rfl | ht'
    · refine ⟨pt, hk, hty, fun _ i hi => ?_⟩
      rw [he i hi]
      exact ⟨hinv i hi, trivial⟩
    · have hne : t ≠ ptr := fun e => hnt2 (e ▸ ht')
      obtain ⟨pt0, hk0, hty0, he0⟩ := E.s2pt t ht'
      refine ⟨pt0, hk0, hty0, fun hrc i hi => ?_⟩
      rw [Function.update_of_ne hne]
      exact ⟨(he0 (hReach hrc) i hi).1.monoE hG, (he0 (hReach hrc) i hi).2⟩
  · intro t ht
    rcases Set.mem_insert_iff.1 ht with rfl | ht'
    · rw [Function.update_self]; exact hsh'
    · have hne : t ≠ ptr := fun e => hnt2 (e ▸ ht')
      rw [Function.update_of_ne hne]; exact E.tsh t ht'
  · intro t ht
    rcases Set.mem_insert_iff.1 ht with rfl | ht'
    · exact hal
    · exact E.tal t ht'
  · intro q hq
    rcases hq with hq | hq
    · rcases Set.mem_insert_iff.1 hq with rfl | hq'
      · refine ⟨?_, hY⟩
        rintro (h | h | ⟨y, hy, h⟩)
        · exact hnp h
        · exact hnt h
        · exact hytb y hy h.symm
      · exact E.pgd q (Or.inl hq')
    · exact E.pgd q (Or.inr hq)
  · intro t ht r hr
    rcases Set.mem_insert_iff.1 ht with rfl | ht'
    · exact ⟨fun e => hS2 (Or.inr ⟨r, hr, Or.inl e⟩), fun e => hS2 (Or.inr ⟨r, hr, Or.inr e⟩)⟩
    · exact E.t2x t ht' r hr

theorem ExtVsRelA.addS1PtE {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : State Unit}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {ptr : U64} (hS2 : ptr ∉ S2PgE X T2) (hY : ptr ∉ Y) :
    ExtVsRelA Pp (insert ptr Tb) X Y T2 Sh2 mem σ :=
  ⟨E.s2root, E.s2pt, E.tsh, E.wl0, E.wlo, E.xal, E.tal,
    fun q hq => ⟨by
      rintro (h | h | h)
      · exact (E.pgd q hq).1 (Or.inl h)
      · rcases Set.mem_insert_iff.1 h with rfl | h'
        · exact hS2 hq
        · exact (E.pgd q hq).1 (Or.inr (Or.inl h'))
      · exact (E.pgd q hq).1 (Or.inr (Or.inr h)), (E.pgd q hq).2⟩,
    E.t2x,
    fun y hy h => by
      rcases h with h | h | h
      · exact E.ypg y hy (Or.inl h)
      · rcases Set.mem_insert_iff.1 h with rfl | h'
        · exact hY hy
        · exact E.ypg y hy (Or.inr (Or.inl h'))
      · exact E.ypg y hy (Or.inr (Or.inr h)),
    E.ypp⟩

theorem descRelE_s2tabA {G : U64 → Nat → Prop} {sh : Nat} {v ptr : U64}
    (hsh : 12 < sh) (hv3 : (v &&& 3#u64) = 3#u64)
    (hvm : (v &&& ept.ADDR_MASK) = core.num.U64.wrapping_sub ptr layout.PPTR_BASE)
    (hpa : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val < 2 ^ 44)
    (hG : G ptr (sh - 9)) :
    DescRelE G sh v (.pageTablePTE (ppnFromPptr (specPtr ptr))) ∧
      S2AttrE sh v (.pageTablePTE (ppnFromPptr (specPtr ptr))) := by
  have hb := (and3_bitsA v).1 hv3
  have hdaddr : dAddrA v = core.num.U64.wrapping_sub ptr layout.PPTR_BASE := by
    unfold dAddrA
    have hmask : (281474976706560#u64 : U64) = ept.ADDR_MASK := by
      unfold ept.ADDR_MASK; rfl
    rw [hmask, hvm]
  have hdtab : dTabA v = ptr := by
    unfold dTabA
    rw [hdaddr, show (18446603336221196288#u64 : U64) = layout.PPTR_BASE by unfold layout.PPTR_BASE; rfl]
    exact wa_ws ptr layout.PPTR_BASE
  have hppn : ppnFromPptr (specPtr ptr) = ppnA v := by
    apply BitVec.eq_of_toNat_eq
    simp only [ppnFromPptr, ppnA, ucast, pageBits, ppnLen, hdaddr, addr_specA,
      BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    rfl
  exact ⟨⟨hsh, hb.1, hb.2, by rw [hdaddr]; exact hpa, hppn, by rw [hdtab]; exact hG⟩, trivial⟩

end tabExt

/-! ## Local helpers -/

section helpers

theorem extWalkN_shift_pt {Z : Type} (s : State Z) (va : Word) :
    ∀ (n : Nat) (p : ExtPos),
      ∃ k, k ≤ n ∧ (extWalkN s va n p).shift = p.shift - 9 * k := by
  intro n
  induction n with
  | zero => intro p; exact ⟨0, le_refl 0, by simp [extWalkN]⟩
  | succ n ih =>
    intro p
    unfold extWalkN
    dsimp only
    split
    · obtain ⟨k, hk, heq⟩ := ih ⟨extNextSlot va (p.slot.read s) p.shift, p.shift - ptTranslationBits .normalPtT⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      rw [heq]
      change p.shift - 9 - 9 * k = p.shift - 9 * (k + 1)
      omega
    · exact ⟨0, Nat.zero_le _, by simp⟩

theorem s2Lookup_shift_pt (σ : State Unit) (r : ObjRef) (va : Word) :
    let sh := (extLookupSlot σ s2Geom r va).shift
    sh = 39 ∨ sh = 30 ∨ sh = 21 ∨ sh = 12 := by
  obtain ⟨k, hk, heq⟩ := extWalkN_shift_pt σ va (s2Geom.levels - 1) (extTopPos s2Geom r va)
  dsimp only
  unfold extLookupSlot
  rw [heq]
  have hgeom : (s2Geom.levels = 3 ∧ (extTopPos s2Geom r va).shift = 30) ∨
      (s2Geom.levels = 4 ∧ (extTopPos s2Geom r va).shift = 39) := by
    unfold extTopPos s2Geom s2GeomOf
    split_ifs <;> simp
  rcases hgeom with ⟨hl, ht⟩ | ⟨hl, ht⟩
  · rw [hl] at hk; rw [ht]; interval_cases k <;> simp
  · rw [hl] at hk; rw [ht]; interval_cases k <;> simp

theorem hiLookup_shift_pt (σ : State Unit) (r : ObjRef) (va : Word) :
    let sh := (extLookupSlot σ highGeom r va).shift
    sh = 30 ∨ sh = 21 ∨ sh = 12 := by
  obtain ⟨k, hk, heq⟩ := extWalkN_shift_pt σ va (highGeom.levels - 1) (extTopPos highGeom r va)
  have hl : highGeom.levels = 3 := rfl
  have ht : (extTopPos highGeom r va).shift = 30 := rfl
  dsimp only
  unfold extLookupSlot
  rw [heq, ht]
  rw [hl] at hk
  interval_cases k <;> simp

theorem s2LimitEq_pt {n : U64} (h : n.val = fl4A64Platform.s2IpaBits) :
    ept.ipa_limit n = ok (⟨s2IpaLimit⟩ : U64) := by
  unfold ept.ipa_limit ept.geom s2IpaLimit s2IpaBitsOf
  by_cases h42 : n ≤ 42#u64
  · have h42' : fl4A64Platform.s2IpaBits ≤ 42 := by rw [← h]; exact h42
    rw [if_pos h42, if_pos h42', bind_ok, CapRt.shl_u64_eq 1#u64 40#u64 (by decide), bind_ok]
    rfl
  · have h42' : ¬ fl4A64Platform.s2IpaBits ≤ 42 := fun h' => h42 (show n.val ≤ 42 by rw [h]; exact h')
    rw [if_neg h42, if_neg h42']
    by_cases h44 : n = 44#u64
    · have h44' : fl4A64Platform.s2IpaBits = 44 := by rw [← h, h44]; rfl
      rw [if_pos h44, if_pos h44', bind_ok, CapRt.shl_u64_eq 1#u64 44#u64 (by decide), bind_ok]
      rfl
    · have h44' : fl4A64Platform.s2IpaBits ≠ 44 := fun h' => h44 (UScalar.eq_of_val_eq (by rw [h, h']; rfl))
      rw [if_neg h44, if_neg h44', bind_ok, CapRt.shl_u64_eq 1#u64 48#u64 (by decide), bind_ok]
      rfl

theorem s2IpaLimit_lt48_pt : s2IpaLimit.toNat < 2 ^ 48 := by
  unfold s2IpaLimit s2IpaBitsOf
  split_ifs <;> decide

theorem hi_idx39_eq_pt (va : U64) (hlo : fl4_abi.consts.HIGH_VSPACE_BASE ≤ va) :
    idxA va 39#u64 = 511#u64 := by
  have h1 : 18446743936270598144 ≤ va.val := by
    have hb : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
      unfold fl4_abi.consts.HIGH_VSPACE_BASE; rfl
    rw [← hb]; exact hlo
  have h2 : va.val < 2 ^ 64 := va.bv.isLt
  apply UScalar.eq_of_val_eq
  rw [idxA_val]
  show (va.val / 2 ^ 39) % 512 = 511
  omega

theorem hi_base_ge_pt (va : U64) (hlo : fl4_abi.consts.HIGH_VSPACE_BASE ≤ va) {sh : Nat} (hsh : sh ≤ 30) :
    fl4_abi.consts.HIGH_VSPACE_BASE ≤ (va &&& ~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64)) := by
  have hlo' : (18446743936270598144 : Nat) ≤ va.val := by
    have hb : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
      unfold fl4_abi.consts.HIGH_VSPACE_BASE; rfl
    rw [← hb]; exact hlo
  have hlt : va.val < 2 ^ 64 := va.bv.isLt
  have hbase : (18446743936270598144 : Nat) = 2 ^ 64 - 2 ^ 37 := by norm_num
  have hmask : (~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64)).val = 2 ^ 64 - 2 ^ sh := by
    have hlt2 : 2 ^ sh - 1 < 2 ^ 64 := by
      have : 2 ^ sh ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hsh
      omega
    show (~~~BitVec.ofNat 64 (2 ^ sh - 1)).toNat = _
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
    have : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
    omega
  have hge : 2 ^ 64 - 2 ^ 37 ≤ (va &&& ~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64)).val := by
    have hdiv : (va &&& ~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64)).val = (va.val / 2 ^ sh) * 2 ^ sh := by
      rw [UScalar.val_and, hmask]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      by_cases hi : i < sh
      · have h1 : (2 ^ 64 - 2 ^ sh).testBit i = false := by
          have : 2 ^ 64 - 2 ^ sh = (2 ^ (64 - sh) - 1) * 2 ^ sh := by
            rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [this, Nat.testBit_mul_two_pow]; simp [Nat.not_le.mpr hi]
        have h2 : ((va.val / 2 ^ sh) * 2 ^ sh).testBit i = false := by
          rw [Nat.testBit_mul_two_pow]; simp [Nat.not_le.mpr hi]
        rw [h1, Bool.and_false, h2]
      · have hge_i : sh ≤ i := Nat.le_of_not_lt hi
        by_cases hi64 : i < 64
        · have h1 : (2 ^ 64 - 2 ^ sh).testBit i = true := by
            have : 2 ^ 64 - 2 ^ sh = (2 ^ (64 - sh) - 1) * 2 ^ sh := by
              rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [this, Nat.testBit_mul_two_pow, decide_eq_true hge_i, Bool.true_and, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by omega)
          have h2 : ((va.val / 2 ^ sh) * 2 ^ sh).testBit i = va.val.testBit i := by
            rw [Nat.testBit_mul_two_pow, decide_eq_true hge_i, Bool.true_and,
              ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_sub_cancel' hge_i]
          rw [h1, Bool.and_true, h2]
        · have h1 : va.val.testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi64)))
          have h2 : ((va.val / 2 ^ sh) * 2 ^ sh).testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_le_of_lt (Nat.div_mul_le_self _ _)
              (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi64))))
          rw [h1, Bool.false_and, h2]
    rw [hdiv]
    have hmul : 2 ^ 37 = 2 ^ (37 - sh) * 2 ^ sh := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have h2 : 2 ^ 64 - 2 ^ 37 = (2 ^ (64 - sh) - 2 ^ (37 - sh)) * 2 ^ sh := by
      rw [Nat.sub_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega), ← hmul]
    have hq : 2 ^ (64 - sh) - 2 ^ (37 - sh) ≤ va.val / 2 ^ sh := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos sh), ← h2]; omega
    exact le_trans (by rw [h2]) (Nat.mul_le_mul_right _ hq)
  have hb : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
    unfold fl4_abi.consts.HIGH_VSPACE_BASE; rfl
  show fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ _
  rw [hb, hbase]; exact hge

theorem hi_can_pt (va : U64) (hlo : fl4_abi.consts.HIGH_VSPACE_BASE ≤ va) : CapRt.Canonical va := by
  have h1 : 18446743936270598144 ≤ va.val := by
    have hb : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
      unfold fl4_abi.consts.HIGH_VSPACE_BASE; rfl
    rw [← hb]; exact hlo
  have h2 : va.val < 2 ^ 64 := va.bv.isLt
  right
  intro j hj hj47
  show va.val.testBit j = true
  have hpow : 2 ^ 64 - 2 ^ 47 ≤ va.val := by omega
  have hsub : va.val / 2 ^ j ≥ 2 ^ (64 - j) - 1 := by
    have hle : (2 ^ (64 - j) - 1) * 2 ^ j = 2 ^ 64 - 2 ^ j := by
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have h47 : 2 ^ 47 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj47
    have hge : 2 ^ 64 - 2 ^ j ≤ 2 ^ 64 - 2 ^ 47 := by omega
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 (by omega)
  have hlt : va.val / 2 ^ j < 2 ^ (64 - j) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact h2
  have heq : va.val / 2 ^ j = 2 ^ (64 - j) - 1 := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq, heq]
  have hpos : 1 ≤ 64 - j := by omega
  have hodd : (2 ^ (64 - j) - 1) % 2 = 1 := by
    rcases Nat.exists_eq_add_of_le' hpos with ⟨k, hk⟩
    rw [hk, Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  simp [hodd]

theorem mask_eq_ofNat_pt {sh : Nat} (hsh : sh = 39 ∨ sh = 30 ∨ sh = 21) :
    Fl4SpecA64.mask sh = BitVec.ofNat 64 (2 ^ sh - 1) := by
  rcases hsh with rfl | rfl | rfl <;> decide

theorem performExtMap_mem_pt {σ1 σ2 : State Unit} {cap : ArchCap} {cte : CslotPtr} {pte : PTE}
    {sl : ExtSlot}
    (hset : ((), σ2) ∈ (setCap (Z := Unit) (.archObjectCap cap) cte σ1).1)
    (hok : ExtSlotOkX σ2 sl) :
    (.ok ([] : List Data), extSlotWriteX σ2 sl pte) ∈
      ((fl4ArchPerformInvocation (Z := Unit) (.extVSpace (.map cap cte pte sl))).run σ1).1 := by
  apply mem_archExtA
  unfold performExtVSpace
  have hst : (storeExtSlot (Z := Unit) sl pte >>= fun _ => pure ([] : List Data)) σ2 =
      ({([], extSlotWriteX σ2 sl pte)}, False) := by
    rw [nd_bind_oneD (storeExtSlot_runX hok pte)]; rfl
  exact ⟨((), σ2), hset, by dsimp only; rw [hst]; rfl⟩

theorem extSlotOk_of_s2Slot_pt {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : State Unit}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {luSl : U64} {sl : ExtSlot} {sh : Nat}
    (hsl : SlotRelE (G2E T2 Sh2) (TopS2E X) luSl sl sh) : ExtSlotOkX σ sl := by
  rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, rfl, rfl⟩ | ⟨r0, j0, hr0, hj0, rfl, rfl, -⟩
  · obtain ⟨pt, hk, hty, -⟩ := E.s2pt t ht
    cases pt with
    | vsRootPT _ => cases hty
    | normalPT f =>
      obtain ⟨hal, hb, -⟩ := slot_geomA .normalPtT (Nat.mod_eq_zero_of_dvd (E.tal t ht)) hi
      exact ⟨hal, f, by rw [hb]; exact hk⟩
  · obtain ⟨es, hk, -⟩ := E.s2root r0 hr0
    exact ⟨.stage2Root es, extObjAt_someX.2 hk⟩

theorem extSlotOk_of_hiSlot_pt {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64}
    {σ : State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {luSl : U64} {sl : ExtSlot} {sh : Nat}
    (hsl : SlotRelE (G1E Tb Lv) (TopHiE Y) luSl sl sh) : ExtSlotOkX σ sl := by
  rcases hsl with ⟨t, i, ⟨ht, h1, -⟩, hi, rfl, rfl⟩ | ⟨y, j, hy, hj, rfl, rfl, -⟩
  · obtain ⟨pt, hk, hty, -⟩ := R.pt t ht
    have hty' : ptType pt = .normalPtT := by rw [hty]; unfold ptTyA; rw [if_neg (by omega)]
    cases pt with
    | vsRootPT _ => cases hty'
    | normalPT f =>
      obtain ⟨hal, hb, -⟩ := slot_geomA .normalPtT (R.al_mod ht) hi
      exact ⟨hal, f, by rw [hb]; exact hk⟩
  · obtain ⟨l1, hk, -⟩ := R.high y hy
    exact ⟨.highVSpace l1, extObjAt_someX.2 hk⟩

theorem extSlotRead_of_s2Slot_pt {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : State Unit}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {luSl : U64} {sl : ExtSlot} {sh : Nat}
    (hsl : SlotRelE (G2ReachE Pp X T2 Sh2 mem σ) (TopS2ReachE Pp X σ) luSl sl sh) :
    DescRelE (G2E T2 Sh2) sh (mem luSl) (sl.read σ) := by
  rcases hsl with ⟨t, i, ⟨⟨ht, rfl⟩, hreach⟩, hi, rfl, rfl⟩ | ⟨r0, j0, hr0, hact, hj0, rfl, rfl, rfl⟩
  · obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
    rw [readPtE hk hty (Nat.mod_eq_zero_of_dvd (E.tal t ht)) hi]
    exact (he hreach i hi).1
  · obtain ⟨es, hk, he⟩ := E.s2root r0 hr0
    have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
    have hread : ExtSlot.read σ (.root (specPtr r0) j0.val) = es ⟨j0.val, hj1024⟩ := by
      rw [readRootE hk]
      show (if h : j0.val < 1024 then es ⟨j0.val, h⟩ else .invalidPTE) = _
      rw [dif_pos hj1024]
    rw [hread]
    exact (he hact j0 hj1024 hj0).1

theorem extSlotRead_of_hiSlot_pt {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64}
    {σ : State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {luSl : U64} {sl : ExtSlot} {sh : Nat}
    (hsl : SlotRelE (G1ReachE Pp Tb Y Lv mem ksb) (TopHiReachE Pp Y mem ksb) luSl sl sh) :
    DescRelE (G1E Tb Lv) sh (mem luSl) (sl.read σ) := by
  rcases hsl with ⟨t, i, ⟨⟨ht, h1, rfl⟩, hreach⟩, hi, rfl, rfl⟩ | ⟨y, j, hy, hact, hj, rfl, rfl, rfl⟩
  · obtain ⟨pt, hk, hty, he⟩ := R.pt t ht
    have hty' : ptType pt = .normalPtT := by rw [hty]; unfold ptTyA; rw [if_neg (by omega)]
    rw [readPtE hk hty' (R.al_mod ht) hi]
    exact descE_of_pteRel h1 (R.lv t ht) (he hreach i hi)
  · obtain ⟨l1, hk, he⟩ := R.high y hy
    have hread : ExtSlot.read σ (.root (specPtr y) j.val) = l1 ⟨j.val, hj⟩ := by
      rw [readRootE hk]
      show (if h : j.val < 512 then l1 ⟨j.val, h⟩ else .invalidPTE) = _
      rw [dif_pos hj]
    rw [hread]
    exact descE_of_pteRel (k := 1) (by omega) (by omega) (he hact j hj)

theorem run_liftME_congr_pt {α β : Type} {f : α → β} {m1 m2 : SEMonad Unit α} {σ : State Unit}
    (h : m1.run σ = m2.run σ) : (NonDetE.liftME f m1).run σ = (NonDetE.liftME f m2).run σ := by
  unfold NonDetE.liftME
  change (NonDet.bind (m1.run) _ σ) = (NonDet.bind (m2.run) _ σ)
  simp only [NonDet.bind, h]

theorem liftE_gets_pt {α : Type} (f : State Unit → α) (σ : State Unit) :
    (NonDetE.liftE (ε := SyscallError) (NonDet.gets f)).run σ = ({(Except.ok (f σ), σ)}, False) := by
  unfold NonDetE.liftE ExceptT.lift NonDet.gets
  simp [Functor.map, NonDet.bind, NonDet.pure]

theorem unm_not_pp_pt {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64}
    {σ : State Unit} {ptr : U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    {pt : PT} (hk : σ.kheap (specPtr ptr) = some (.archObj (.pageTable pt))) : ptr ∉ Pp := by
  intro hpp
  obtain ⟨f, hf, -⟩ := R.pool ptr hpp
  rw [hk] at hf; cases hf

theorem unm_mem_keep_pt {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {H : Heap} {OS : Set U64} {s s2 : S} {ptr : U64}
    (hcurT : L.curW s ∈ H.tcbs) (hfitT : ∀ t ∈ H.tcbs, t.val + 4096 ≤ 2 ^ 64)
    (sA : Aligned (stA (L.curW s)))
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr)
    (hw2 : WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2 (W7.CapW H.tcbs {b | InOS OS b} ∅)) :
    ∀ i : U64, i.val < 512 → L.mem s2 (peAF ptr i) = L.mem s (peAF ptr i) := by
  intro i hi
  have hpal : ptr.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd UP.al
  have ha := peAF_alignedA hpal hi
  have hT := UP.tcb i hi
  have hnc : ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ (peAF ptr i) := by
    rintro (⟨t, ht, K, hK, he⟩ | ⟨hin, -⟩)
    · have hfit := hfitT t ht
      have := congrArg UScalar.val he
      rw [wa_valm] at this
      rcases hT t ht with h | h <;> omega
    · exact UP.os i hi hin
  have hns : stA (L.curW s) ≠ peAF ptr i := fun e => by
    have := congrArg UScalar.val e
    have e3 : (3328#u64 : U64).val = 3328 := rfl
    have hfit := hfitT _ hcurT
    rw [stA_eq, wa_valm, e3] at this
    rcases hT _ hcurT with h | h <;> omega
  rw [hw2.2.2 _ ha hnc, mem_wr_ne' sA ha hns]

/-- **Off the OS pages and the TCBs, the restart + cap write keeps memory** (the `hfr` of `Stage3PtMapShapeA`). -/
theorem restart_memkeepA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {H : Heap} {OS : Set U64} {s s2 : S}
    (hcurT : L.curW s ∈ H.tcbs) (hfitT : ∀ t ∈ H.tcbs, t.val + 4096 ≤ 2 ^ 64)
    (sA : Aligned (stA (L.curW s)))
    (hw2 : WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2 (W7.CapW H.tcbs {b | InOS OS b} ∅)) :
    ∀ b, Aligned b → ¬ InOS OS b → (∀ t ∈ H.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val) →
      L.mem s2 b = L.mem s b := by
  intro b ha hnos hT
  have hnc : ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b := by
    rintro (⟨t, ht, K, hK, he⟩ | ⟨hin, -⟩)
    · have hfit := hfitT t ht
      have := congrArg UScalar.val he
      rw [wa_valm] at this
      rcases hT t ht with h | h <;> omega
    · exact hnos hin
  have hns : stA (L.curW s) ≠ b := fun e => by
    have := congrArg UScalar.val e
    have e3 : (3328#u64 : U64).val = 3328 := rfl
    have hfit := hfitT _ hcurT
    rw [stA_eq, wa_valm, e3] at this
    rcases hT _ hcurT with h | h <;> omega
  rw [hw2.2.2 _ ha hnc, mem_wr_ne' sA ha hns]

end helpers

/-! ## Stage-2 `ARMPageTableMap` (`ept.map_table` vs `decodeS2PageTableMap`) -/

section s2PtMap
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **`ept.map_table` against `decodeS2PageTableMap`** (after `ept.root` succeeds with `(root, asid1)`). -/
theorem s2_map_pt_jA {ar : machine.Arch A}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (ptr asid0 va0 : U64) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
    (hPC : PtCapInA Z (L.mem s))
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y)
    (root asid1 ipa : U64) (hrX : root ∈ Z.X) (hrootA : S2RootOfAsidA Z.Pp Z.X σ asid1 root)
    (ha1 : asid1 ≠ 0#u64) (ha16 : asid1.val < 2 ^ 16)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
      NonDetE.whenE (ipa.bv > s2IpaLimit) (NonDetE.throwError (.invalidArgument 0))
      let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s s2Geom (specPtr root) ipa.bv)
      let old ← NonDetE.liftE (NonDet.gets fun s : State Unit => pos.slot.read s)
      NonDetE.whenE (pos.shift = pageBits ∨ old ≠ .invalidPTE) (NonDetE.throwError .deleteFirst)
      NonDetE.returnOk (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA asid1, ipa.bv &&& ~~~(mask pos.shift))))
        cte (.pageTablePTE (ppnFromPptr (specPtr ptr))) pos.slot))).run σ) :
    ept.map_table st ar s a root asid1 ipa ptr (cslotAddrA cte) ⦃ res =>
      VsTopPostA (L := L) AR Z OS m σ D s a res ⦄ := by
  obtain ⟨nIpa, hnIpa, hnvIpa⟩ := hIpa
  have hactR : ActiveS2RootA Z.Pp Z.X σ root := hrootA.active
  unfold ept.map_table
  rw [hnIpa, bind_ok, s2LimitEq_pt hnvIpa, bind_ok]
  -- Range check: ipa > s2IpaLimit
  by_cases hgt : ipa > (⟨s2IpaLimit⟩ : U64)
  · rw [if_pos hgt]
    simp only [error.invalid_arg, bind_ok]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
    rw [hD]
    have hgt' : ipa.bv > s2IpaLimit := hgt
    exact run_liftME_errA (run_bind_errorA (by simp only [NonDetE.whenE, if_pos hgt']; rfl) _)
  rw [if_neg hgt]
  have hgt' : ¬ (ipa.bv > s2IpaLimit) := hgt
  have hipa48 : ipa.val < 2 ^ 48 := by
    have hle : ipa.val ≤ s2IpaLimit.toNat := by
      have : ¬ (s2IpaLimit.toNat < ipa.val) := hgt
      omega
    exact lt_of_le_of_lt hle s2IpaLimit_lt48_pt
  -- Lookup slot
  let pos := extLookupSlot σ s2Geom (specPtr root) ipa.bv
  obtain ⟨lu, hlu, hlsh, hslR⟩ := spec_ex_fd (ept_lookup_slot_mapA E.j.1.ext hrX hactR hnvIpa ipa)
  have hwk := lookup_walk_s2A E.j.1.ext hrX hactR hnvIpa ipa
  rw [hlu, WP.spec_ok] at hwk
  have hsl : SlotRelE (G2E Z.T2 Z.Sh2) (TopS2E Z.X) lu.slot pos.slot pos.shift :=
    hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopS2E)
  rw [hlu, bind_ok]
  have hD2 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
      NonDetE.whenE (pos.shift = pageBits ∨ pos.slot.read σ ≠ .invalidPTE) (NonDetE.throwError .deleteFirst)
      NonDetE.returnOk (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA asid1, ipa.bv &&& ~~~(mask pos.shift))))
        cte (.pageTablePTE (ppnFromPptr (specPtr ptr))) pos.slot))).run σ := by
    rw [hD]
    apply run_liftME_congr_pt
    rw [run_bind_okA (by simp only [NonDetE.whenE, if_neg hgt']; rfl)]
    rw [run_bind_okA (liftE_gets_pt (fun s : State Unit => extLookupSlot s s2Geom (specPtr root) ipa.bv) σ)]
    rw [run_bind_okA (liftE_gets_pt (fun s : State Unit => pos.slot.read s) σ)]
  -- Leaf level check: lu.shift = PAGE_BITS (12)
  have hpb : ept.PAGE_BITS = 12#u64 := by unfold ept.PAGE_BITS; rfl
  by_cases h12 : lu.shift = ept.PAGE_BITS
  · rw [if_pos h12]
    have hp12 : pos.shift = pageBits := by
      unfold pageBits; rw [← hlsh, h12, hpb]; rfl
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, ?_, Or.inl trivial⟩
    rw [hD2]
    exact run_liftME_errA (run_bind_errorA (by simp only [NonDetE.whenE, if_pos (Or.inl hp12)]; rfl) _)
  rw [if_neg h12]
  have hp12 : pos.shift ≠ pageBits := by
    intro h; apply h12; apply UScalar.eq_of_val_eq
    rw [hlsh, h, hpb]; rfl
  -- Occupied slot check: (mem lu.slot &&& D_VALID) != 0
  rw [L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.ept.D_VALID.spec, bind_ok]
  simp only [lift, bind_ok, valid_bitA]
  have hDescRead := extSlotRead_of_s2Slot_pt E.j.1.ext hslR
  by_cases hv : dBitA (L.mem s lu.slot) 0 = true
  · rw [if_pos hv]
    have hneInv : pos.slot.read σ ≠ .invalidPTE := fun h => by
      rw [(descRelE_invA hDescRead).1 h] at hv; cases hv
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, ?_, Or.inl trivial⟩
    rw [hD2]
    exact run_liftME_errA (run_bind_errorA (by simp only [NonDetE.whenE, if_pos (Or.inr hneInv)]; rfl) _)
  have hvf : dBitA (L.mem s lu.slot) 0 = false := by simpa using hv
  rw [if_neg hv]
  have hInvEq : pos.slot.read σ = .invalidPTE := (descRelE_invA hDescRead).2 hvf
  -- Shift bounds from s2Lookup_shift_pt: pos.shift ∈ {39, 30, 21}
  have hshCases : pos.shift = 39 ∨ pos.shift = 30 ∨ pos.shift = 21 := by
    rcases s2Lookup_shift_pt σ (specPtr root) ipa.bv with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hp12 h).elim
  have hlsh' : lu.shift.val = pos.shift := hlsh
  have hs64 : lu.shift.val < 64 := by rcases hshCases with h | h | h <;> omega
  have e63 : (lu.shift &&& 63#u64) = lu.shift :=
    UScalar.eq_of_val_eq (by
      rw [and_maskA lu.shift 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  rw [e63, CapRt.shl_u64_eq 1#u64 lu.shift hs64, bind_ok]
  try simp only [lift, bind_ok]
  rw [ws1A lu.shift hs64]
  generalize hbase : ipa &&& ~~~(⟨BitVec.ofNat 64 (2 ^ lu.shift.val - 1)⟩ : U64) = base
  have hbv : base.bv = ipa.bv &&& ~~~(Fl4SpecA64.mask pos.shift) := by
    rw [← hbase, ← hlsh, mask_eq_ofNat_pt (by omega)]; rfl
  have hbase48 : base.val < 2 ^ 48 := by
    rw [← hbase, UScalar.val_and]; exact lt_of_le_of_lt Nat.and_le_left hipa48
  -- Restart + set_cap via set_cap_pt_unpack48A
  have hcanon : CapRt.Canonical ptr := by
    have h : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
    rw [hcap] at h; exact h.1
  let baseU : U64 := ⟨unpack48A base.bv⟩
  have hEnc : CapRt.EncWf (.PageTable ptr true asid1 baseU) :=
    ⟨hcanon, by omega, unpack48A_canonical hbase48⟩
  have hca : CapRelA (.PageTable ptr true asid1 baseU)
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA asid1, base.bv)))) :=
    ⟨ha16, rfl, rfl, Or.inr ⟨rfl, hbase48⟩⟩
  obtain ⟨x, s2, σ2, hkx, hst, hset, hsc, hσ2, HS, hksb2, R2, hcpu2, hw2, hJ2, hFr2⟩ :=
    restart_setcapJA E RS cte hab hos hEnc hca (hpt := Or.inl (PtSetA.map hcap))
  rw [cur_thread_ok, bind_ok, hst, bind_ok, set_cap_pt_unpack48A _ _ _ _ _ _ hbase48, hsc, bind_ok]
  -- make_s2_table and write
  rw [show layout.paddr ptr = ok (core.num.U64.wrapping_sub ptr layout.PPTR_BASE) from rfl, bind_ok]
  have hpaMod : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val % 4096 = 0 := by
    rw [ws_valA]; have := Nat.mod_eq_zero_of_dvd UP.al; omega
  have hpa48 : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val < 2 ^ 48 := by
    have := UP.pa; omega
  refine WP.spec_bind (s2tab_v _ hpaMod hpa48) fun ew ⟨hv3, hvm⟩ => ?_
  rw [L.write_eq, bind_ok]
  -- Build JAtZAX at Z' = { Z with T2 := insert ptr Z.T2, Sh2 := Function.update Z.Sh2 ptr (pos.shift - 9) }
  let T2' : Set U64 := insert ptr Z.T2
  let Sh2' : U64 → Nat := Function.update Z.Sh2 ptr (pos.shift - 9)
  let Z' : XSetsA := { Z with T2 := T2', Sh2 := Sh2' }
  let pte : PTE := .pageTablePTE (ppnFromPptr (specPtr ptr))
  have hco : capA st s (cslotAddrA cte) = .PageTable ptr false asid0 va0 := by rw [← capAtA_eq, hcap]
  obtain ⟨J2, hT2⟩ := hJ2 hTr hnul (by simp) (by rw [hco]; simp)
    (by rw [hco]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩)
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
    (fun _ _ _ _ e => by cases e; exact Or.inr ⟨UP.nt, fun h => hS2 (Or.inl h)⟩)
  have hmem2 := unm_mem_keep_pt E.sq.curT (fun t ht => by have := (E.sq.tcbs t ht).fits; simp only [Nat.reducePow] at this; exact this)
    (by rw [stA_eq]; exact field_aligned (E.sq.tcbs _ E.sq.curT) (by simp) (by simp)) UP hw2
  obtain ⟨tp, hkp, htp, hep⟩ := UP.spec
  have hkp1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr ptr) = some (.archObj (.pageTable tp)) :=
    stUpd_keep hkx hkp (fun _ h => by cases h)
  have hkp2 := HS.keep hkp1 (fun _ _ h => by cases h) (fun _ h => by cases h)
  have hnp : ptr ∉ Z.Pp := unm_not_pp_pt J2.1.vs hkp2
  have hE2Add : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y T2' Sh2' (L.mem s2) σ2 :=
    J2.1.ext.addS2PtE hnp UP.nt hS2 hY UP.al UP.ytb (by omega)
      (fun i hi => by rw [hmem2 i hi]; exact UP.inv i hi) hkp2 htp hep
  have hAlLu : Aligned lu.slot := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
    · rw [hluEq]; exact peAF_alignedA (Nat.mod_eq_zero_of_dvd (E.j.1.ext.tal t ht)) hi
    · rw [hluEq]; exact E.j.1.ext.foot_alignedE E.j.1.vs.yal _
        (rootFootE hr0 (E.j.1.ext.xal r0 hr0) (by have := s2GeomNumE.2.2.1; omega))
  have hW := extWordWriteA (st := st) (s := s2) (slot := lu.slot) (word := ew) hAlLu
  have hDescNew := descRelE_s2tabA (G := G2E T2' Sh2') (sh := pos.shift) (by omega) hv3 hvm UP.pa
    ⟨Set.mem_insert _ _, Function.update_self _ _ _⟩
  have hExtOk : ExtSlotOkX σ2 pos.slot := extSlotOk_of_s2Slot_pt J2.1.ext hsl
  have hPerf := performExtMap_mem_pt (pte := pte) hσ2 hExtOk
  have hInv : D = ({(.ok (.extVSpace (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA asid1, base.bv)))
      cte pte pos.slot)), σ)}, False) := by
    rw [hD2]
    apply run_liftME_okA
    have hokW : (NonDetE.whenE (pos.shift = pageBits ∨ pos.slot.read σ ≠ .invalidPTE)
        (NonDetE.throwError SyscallError.deleteFirst)).run σ = ({(Except.ok (), σ)}, False) := by
      unfold NonDetE.whenE
      rw [if_neg (by rintro (h | h); exact hp12 h; exact h hInvEq)]; rfl
    rw [run_bind_okA hokW, hbv]
    rfl
  have hfa2 : ∀ w, FootA (L := L) Z s2 w → Aligned w :=
    FootA.aligned J2.1 (fun c hc o h1 h2 => by rw [nodeAt_ksb hksb2]; exact bxi_nodes E.sys.ent.bxi c hc o h1 h2)
      E.scAl E.ap.vcAl
  have hEO2 : ExtTabOffA (L := L) Z m s2 := hEO.of_ksA hksb2 hcpu2
  have hTO2 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q := fun q hq => (hTO q hq).of_ksA hksb2 hcpu2
  have hK2 : Aligned (L.ksb s2) := hksb2 ▸ hK
  have hT2' : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2) := hksb2 ▸ hT
  have hdTab : dTabA ew = ptr := by
    unfold dTabA dAddrA
    have hmask : (281474976706560#u64 : U64) = ept.ADDR_MASK := by unfold ept.ADDR_MASK; rfl
    rw [hmask, hvm, show (18446603336221196288#u64 : U64) = layout.PPTR_BASE by unfold layout.PPTR_BASE; rfl]
    exact wa_ws ptr layout.PPTR_BASE
  have hchEmpty : ∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (dTabA ew) j)) 0 = false ∧
      ∀ pt1, σ2.kheap (specPtr (dTabA ew)) = some (.archObj (.pageTable pt1)) →
        Fl4SpecA64.ptApply pt1 j.bv = .invalidPTE := by
    rw [hdTab]
    intro j hj
    refine ⟨by rw [hmem2 j hj]; exact UP.inv j hj, fun pt1 hk1 => ?_⟩
    rw [hkp2] at hk1
    cases hk1
    exact hep j hj
  have hJ3 : JAtZAX (L := L) AR Z' (L.wr s2 lu.slot ew) a (extSlotWriteX σ2 pos.slot pte) m := by
    have hER3 : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y T2' Sh2' (L.mem (L.wr s2 lu.slot ew)) (extSlotWriteX σ2 pos.slot pte) := by
      rcases hsl with ⟨t, i, ⟨ht, hst⟩, hi, hluEq, hslEq⟩ | ⟨r0, j0, hr0, hj0, hluEq, hslEq, hshEq⟩
      · rw [hluEq] at hW ⊢; rw [hslEq]
        have hne : t ≠ ptr := fun e => hS2 (Or.inl (e ▸ ht))
        have hst' : Sh2' t = pos.shift := by show Function.update Z.Sh2 ptr (pos.shift - 9) t = pos.shift; rw [Function.update_of_ne hne]; exact hst
        exact hE2Add.of_ptWriteMapE J2.1.vs.yal (Set.mem_insert_of_mem _ ht) hi (by rw [hst']; exact hDescNew) hW.2.2
          (fun _ _ => ⟨by rw [hdTab]; exact hne.symm, hchEmpty⟩)
      · rw [hluEq] at hW ⊢; rw [hslEq]
        have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
        exact hE2Add.of_rootWriteMapE J2.1.vs.yal hr0 hj1024 (by rw [← hshEq]; exact hDescNew) hW.2.2
          (fun _ _ => hchEmpty)
    have hV3 : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem (L.wr s2 lu.slot ew)) (L.ksb (L.wr s2 lu.slot ew))
        (extSlotWriteX σ2 pos.slot pte) := by
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, hslEq⟩ | ⟨r0, j0, hr0, hj0, hluEq, hslEq, -⟩
      · rw [hluEq] at hW ⊢; rw [hslEq, hW.1]
        exact J2.1.vs.of_s2WriteE (mem' := L.mem (L.wr s2 (peAF t i) ew)) J2.1.ext (Or.inl ht)
          (J2.1.ext.tal t ht) hi (hT2' t i hi (Or.inl (Or.inl ht))) hK2
          (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)])
          (Or.inl ht) (slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi) pte
      · rw [hluEq] at hW ⊢; rw [hslEq, hW.1]
        have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
        obtain ⟨q, j, hq, hj, hpe⟩ := rootWordE (J2.1.ext.xal r0 hr0) hj1024
        have hqal : 4096 ∣ q.val := hq.elim (fun e => e ▸ al4kE (J2.1.ext.xal r0 hr0))
          (fun e => e ▸ al4kHiE (J2.1.ext.xal r0 hr0))
        exact J2.1.vs.of_s2WriteE (mem' := L.mem (L.wr s2 (peAF r0 j0) ew)) J2.1.ext
          (Or.inr ⟨r0, hr0, hq⟩) hqal hj (hT2' q j hj (Or.inl (Or.inr ⟨r0, hr0, hq⟩))) hK2
          (fun b hb hne => by rw [hW.2.2 b hb, if_neg (by rw [hpe]; exact Ne.symm hne)])
          (Or.inr ⟨r0, hr0, Or.inl rfl⟩) (sl := .root (specPtr r0) j0.val) rfl pte
    -- Build JAtZAX at Z' using J2.of_sameXA-style proof (only J.1.ext changes to Z'.T2 / Z'.Sh2)
    have hSame : SameA (L := L) (extZA Z) s2 (L.wr s2 lu.slot ew) := by
      refine ⟨hW.1, hW.2.1, fun w hw => ?_⟩
      have hne : lu.slot ≠ w := by
        intro heq; subst heq
        rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
        · rw [hluEq] at hw; exact hEO2.mem t (Or.inl (Or.inl ht)) i hi hw
        · have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
          obtain ⟨q, j, hq, hj, hpe⟩ := rootWordE (J2.1.ext.xal r0 hr0) hj1024
          rw [hluEq, hpe] at hw; exact hEO2.mem q (Or.inl (Or.inr ⟨r0, hr0, hq⟩)) j hj hw
      rw [hW.2.2 w (hfa2 w (FootA.s1_monoA hw.extMonoA)), if_neg hne]
    have hkh : ∀ p, RelPA (extZA Z) m p → (extSlotWriteX σ2 pos.slot pte).kheap p = σ2.kheap p := by
      intro p hp
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, -, hslEq⟩ | ⟨r0, j0, hr0, hj0, -, hslEq, -⟩
      · rw [hslEq]; exact kheap_writeX (by
          rw [slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi]
          intro e; subst e; exact hEO2.obj t (Or.inr (Or.inr ht)) hp)
      · rw [hslEq]; exact kheap_writeX (by
          intro e; subst e; exact hEO2.obj r0 (Or.inl hr0) hp)
    have hobj : ∀ ko, (extSlotWriteX σ2 pos.slot pte).kheap (extSlotObjX pos.slot) = some ko → ExtObjA ko →
        (∃ es, ko = .archObj (.ext (.stage2Root es)) ∧ ∃ r ∈ Z.X, specPtr r = extSlotObjX pos.slot) := by
      intro ko e hx
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, -, hslEq⟩ | ⟨r0, j0, hr0, hj0, -, hslEq, -⟩
      · rw [hslEq] at e ⊢
        have hso : extSlotObjX (ExtSlot.pt (specPtr (peAF t i))) = specPtr t :=
          slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi
        rw [hso] at e
        obtain ⟨pt', hk', -, -⟩ := hER3.s2pt t (Set.mem_insert_of_mem _ ht)
        rw [hslEq] at hk'
        obtain rfl := hk'.symm.trans e |> Option.some.inj
        rcases hx with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · rw [hslEq] at e ⊢
        obtain ⟨es, hk', -⟩ := hER3.s2root r0 hr0
        rw [hslEq] at hk'
        obtain rfl := hk'.symm.trans e |> Option.some.inj
        exact ⟨es, rfl, r0, hr0, rfl⟩
    have hv' : ∀ p x, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.vcpu x)) →
        σ2.kheap p = some (.archObj (.vcpu x)) := fun p x e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, h, -⟩ := hobj _ e (Or.inl ⟨x, rfl⟩); cases h
      · rwa [kheap_writeX hp] at e
    have hx' : ∀ p es, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.ext (.stage2Root es))) →
        ∃ r ∈ Z.X, specPtr r = p := fun p es e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, -, r, hr, hreq⟩ := hobj _ e (Or.inr (Or.inl ⟨es, rfl⟩)); exact ⟨r, hr, hreq⟩
      · exact J2.2.2.1.back p es (by rwa [kheap_writeX hp] at e)
    have hy' : ∀ p l1, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.ext (.highVSpace l1))) →
        ∃ r ∈ Z.Y, specPtr r = p := fun p l1 e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, h, -⟩ := hobj _ e (Or.inr (Or.inr ⟨l1, rfl⟩)); cases h
      · exact J2.2.2.2.back p l1 (by rwa [kheap_writeX hp] at e)
    -- Construct JAtZAX at Z' directly from J2's components
    have hVU := by
      have hsubOS : ∀ y, IsSlotA Z.th y → y ∈ OS := by
        obtain ⟨⟨Rp, Nt, extra', sp, P⟩, Y', hrun, hcur, hvs, hvc, hsub⟩ := RS; exact hsub
      have hfr := restart_memkeepA (OS := OS) E.sq.curT
        (fun t ht => by have := (E.sq.tcbs t ht).fits; simp only [Nat.reducePow] at this; exact this)
        (by rw [stA_eq]; exact field_aligned (E.sq.tcbs _ E.sq.curT) (by simp) (by simp)) hw2
      have hP02 := poolKeepA_stUpd (s := s) hkx HS E.j.1.vs
      exact s2MapVsuA (tcbs := H.tcbs) J2 hksb2 hfa2 hsubOS E.sys.ent.os hFr2 hPC (hab.isSlot E.j.1.place) hS2 hY
        UP.nt (Nat.mod_eq_zero_of_dvd UP.al) UP.inv (fun i hi => hmem2 i hi) E.ap.vs E.ap.ext hfr hT hsl hvf hW hdTab
        (hrootA.of_spec hP02.1 hP02.2) (hwk _ (agreeWA_baseU ipa base hbase))
    obtain ⟨J, V, X0, Y0⟩ := J2
    have HG : SpecGlobA σ2 (extSlotWriteX σ2 pos.slot pte) := (by constructor <;> first | rfl | exact DomKeepA.ofKey rfl)
    have hT' : TcbKeepA Z.T σ2 (extSlotWriteX σ2 pos.slot pte) :=
      TcbKeepA.of_eq fun t h => hkh _ (Or.inr (Or.inl ⟨t, h, rfl⟩))
    have hC' : ∀ c ∈ Z.C, (extSlotWriteX σ2 pos.slot pte).kheap (scRenA m c) = σ2.kheap (scRenA m c) :=
      fun c h => hkh _ (Or.inr (Or.inr (Or.inl ⟨c, h, rfl⟩)))
    have hV' : ∀ v ∈ Z.V, (extSlotWriteX σ2 pos.slot pte).kheap (specPtr v) = σ2.kheap (specPtr v) :=
      fun v h => hkh _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, h, rfl⟩))))
    have hcn' : ∀ p r, Z.th p = some (.cnode r) →
        (extSlotWriteX σ2 pos.slot pte).kheap (specPtr p) = σ2.kheap (specPtr p) :=
      fun p _ h => hkh _ (Or.inl ⟨p, by rw [h]; exact Option.some_ne_none _, rfl⟩)
    have htc' : ∀ p, Z.th p = some .tcb →
        (extSlotWriteX σ2 pos.slot pte).kheap (specPtr p) = σ2.kheap (specPtr p) :=
      fun p h => hkh _ (Or.inl ⟨p, by rw [h]; exact Option.some_ne_none _, rfl⟩)
    have R0 : SchedRestA (L := L) (extZA Z) s2 σ2 m :=
      ⟨J.rest.rq, J.rest.rqDom, J.rest.rel, J.rest.consumed, J.rest.repr, J.rest.curDom, J.rest.domTime,
        J.rest.prio, J.rest.scMem, J.rest.refillMax⟩
    have hR := (R0.of_mem hSame.toN).of_spec hT' hC' HG
    have S0 := StateRelA.of_mem (Z := extZA Z) J.st hSame
    have C0 := CdtRelA.of_mem (Z := extZA Z) J.cdt hSame
    refine ⟨{ st := ⟨fun p r hp => by rw [hcn' p r hp]; exact S0.cnode p r hp,
                     fun t' h => by rw [htc' t' h]; exact S0.tcb t' h⟩
              cdt := ⟨C0.tree, C0.cdt, C0.cdt_slot, C0.orig, C0.par_slot, C0.prev⟩
              sch := (SchedRelA.of_mem (Z := extZA Z) J.sch hSame.toN).of_spec hT' hC' HG
              ar := J.ar
              place := by rw [hSame.ksb]; exact J.place
              irq := (IrqRelA.of_mem (Z := extZA Z) J.irq hSame.toN).of_spec HG
              rest := ⟨hR.rq, hR.rqDom, hR.rel, hR.consumed, hR.repr, hR.curDom, hR.domTime, hR.prio,
                hR.scMem, hR.refillMax⟩
              thT := J.thT, csN := J.csN
              idleT := fun c hc => by rw [(hSame.toN.node hc).2.1]; exact J.idleT c hc
              idleC := fun c hc => by rw [(hSame.toN.node hc).2.2.2]; exact J.idleC c hc
              curT := fun c hc => by rw [(hSame.toN.node hc).1]; exact J.curT c hc
              cscC := fun c hc => by rw [(hSame.toN.node hc).2.2.1]; exact J.cscC c hc
              ksFit := by rw [hSame.ksb]; exact J.ksFit
              scOffD := J.scOffD
              cv := fun y hy => by rw [hSame.cap (Or.inl hy)]; exact J.cv y hy
              pml := fun y hy q mp asid e => by rw [hSame.cap (Or.inl hy)] at e; exact J.pml y hy q mp asid e
              vs := hV3
              ext := hER3
              vsu := hVU }, ?_, ?_, ?_⟩
    · refine ⟨fun v hv'' => ?_, fun q x e => V.back q x (hv' q x e), fun t h => ?_,
        fun y hy q e => V.cap y hy q (by rw [← hSame.cap (Or.inl hy)]; exact e)⟩
      · obtain ⟨x, e, h2⟩ := V.obj v hv''
        rw [(hSame.toN.vcW hv'').1, (hSame.toN.vcW hv'').2, hV' v hv'']
        exact ⟨x, e, h2⟩
      · obtain ⟨x, e, h1, h2⟩ := V.tcb t h
        rw [(hSame.toN.tcbW h).2.2.2.1, (hSame.toN.tcbW h).2.2.2.2, hkh _ (Or.inr (Or.inl ⟨t, h, rfl⟩))]
        exact ⟨x, e, h1, h2⟩
    · refine ⟨fun r hr => ?_, hx', fun y hy q l mp asid va e => X0.cap y hy q l mp asid va
        (by rw [← hSame.cap (Or.inl hy)]; exact e)⟩
      obtain ⟨es, e, -⟩ := hER3.s2root r hr
      exact ⟨es, e⟩
    · refine ⟨fun r hr => ?_, hy', fun y hy q mp asid e => Y0.cap y hy q mp asid
        (by rw [← hSame.cap (Or.inl hy)]; exact e)⟩
      obtain ⟨l1, e, -⟩ := hV3.high r hr
      exact ⟨l1, e⟩
  have hoffOS : ¬ InOS OS lu.slot := by
    have hft : ExtFootE Z.X Z.Y Z.T2 lu.slot := by
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
      · rw [hluEq]; exact .s2pt t i ht hi
      · rw [hluEq]; exact rootFootE hr0 (E.j.1.ext.xal r0 hr0) (by have := s2GeomNumE.2.2.1; omega)
    exact (E.ap.ext lu.slot hft).1
  have hOSK : OSKeep st OS s2 (L.wr s2 lu.slot ew) :=
    osKeep_tabWriteA E.sys.ent.os hoffOS (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm hne)])
  have hTree3 : TreeA st OS Z.G.chains Z.G.par (L.wr s2 lu.slot ew) := hT2.keepO hOSK
  have hCarry3 : CarryA Z (L.mem s) σ → CarryA Z' (L.mem (L.wr s2 lu.slot ew)) (extSlotWriteX σ2 pos.slot pte) := by
    have hTy : TyKeepA σ (extSlotWriteX σ2 pos.slot pte) :=
      TyKeepA.trans (setThreadState_tyA σ.curThread .restart σ _ (by rw [hset]; rfl))
        (TyKeepA.trans (setCap_tyA _ cte _ _ hσ2)
          (storeExtSlot_tyA pos.slot pte _ _ (by rw [storeExtSlot_runX hExtOk pte]; rfl)))
    have hFr3 : SlotFrA (L := L) OS (cslotAddrA cte) (.PageTable ptr true asid1 baseU) s (L.wr s2 lu.slot ew) :=
      hFr2.keepR hos hOSK
    exact fun C => C.of_slotFrA RS.sub hTr hFr3 rfl rfl (fun _ h => h) (fun _ h => Set.mem_insert_of_mem _ h)
      (fun p a v e => by cases e; exact Or.inr (Set.mem_insert _ _))
      (by rw [hcap]; exact CapFinEqA.pt2A _ _ _ _ _ _ _) hTy
  exact (WP.spec_ok _).2 ⟨.extVSpace (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA asid1, base.bv)))
    cte pte pos.slot), by rw [hInv]; exact ⟨rfl, not_false⟩,
    stUpdA σ σ.curThread x .restart, hset, extSlotWriteX σ2 pos.slot pte, [], hPerf, Z', rfl, rfl,
    hJ3, hTree3, hCarry3⟩

end s2PtMap

/-! ## `ArmHighVSpace` `ARMPageTableMap` (`vspace.map_high_page_table` vs `decodeHighPageTableMap`) -/

section hiPtMap
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **`vspace.map_high_page_table` against `decodeHighPageTableMap`**. -/
theorem hi_map_pt_jA
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (ptr asid0 va0 : U64) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr false asid0 va0)
    (hPC : PtCapInA Z (L.mem s))
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y)
    (vp vasid vaddr : U64) (vmp : Bool) (hvwf : CapWfA (.HighVSpace vp vmp vasid))
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .high (specPtr vp) (asidDataA vmp vasid)) vaddr.bv)).run σ) :
    vspace.map_high_page_table st s (cslotAddrA cte) ptr (.HighVSpace vp vmp vasid) vaddr ⦃ res =>
      VsTopPostA (L := L) AR Z OS m σ D s a (res.1, res.2, a) ⦄ := by
  have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
    fun r hr => ⟨(E.j.1.ext.s2root r hr).choose, (E.j.1.ext.s2root r hr).choose_spec.1⟩
  unfold vspace.map_high_page_table
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (check_high_vspaceA E.j.1.vs hX vp vasid 1#u64 vmp hvwf) fun rchk hchk => ?_
  rcases rchk with ⟨root, asid1⟩ | err
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    obtain ⟨e', hchkErr, hER⟩ := hchk
    refine ⟨rfl, rfl, e', ?_, hER⟩
    rw [hD]; unfold decodeHighPageTableMap; dsimp only
    exact run_liftME_errA (run_bind_errorA hchkErr _)
  -- check_high_vspace succeeded
  obtain ⟨hpair, hrootY, ha1ne, hchkOk⟩ := hchk
  have h1 : root = vp := congrArg Prod.fst hpair
  have h2 : asid1 = vasid := congrArg Prod.snd hpair
  subst root; subst asid1
  have hactY : ActiveHighRootA (L.mem s) (L.ksb s) Z.Pp vp :=
    activeHighRootA_of_vspaceForAsid E.j.1.vs hX hrootY (vspaceForAsid_of_checkExtRootA (by decide) hchkOk)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have ha16 : vasid.val < 2 ^ 16 := hvwf
  have hD1 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
      NonDetE.whenE (vaddr.bv < highVSpaceBase ∨ vaddr.bv ≥ highVSpaceTop) (NonDetE.throwError (.invalidArgument 0))
      let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s highGeom (specPtr vp) vaddr.bv)
      let old ← NonDetE.liftE (NonDet.gets fun s : State Unit => pos.slot.read s)
      NonDetE.whenE (pos.shift = pageBits ∨ old ≠ .invalidPTE) (NonDetE.throwError .deleteFirst)
      NonDetE.returnOk (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, vaddr.bv &&& ~~~(mask pos.shift))))
        cte (.pageTablePTE (ppnFromPptr (specPtr ptr))) pos.slot))).run σ := by
    rw [hD]; unfold decodeHighPageTableMap
    dsimp only
    apply run_liftME_congr_pt
    exact run_bind_okA hchkOk _
  -- Range check: vaddr < HIGH_VSPACE_BASE
  by_cases hlt : vaddr < fl4_abi.consts.HIGH_VSPACE_BASE
  · simp only [if_pos hlt, error.invalid_arg, bind_ok]
    have hlt' : vaddr.bv < highVSpaceBase := by
      show vaddr.val < highVSpaceBase.toNat
      have hb : highVSpaceBase.toNat = fl4_abi.consts.HIGH_VSPACE_BASE.val := by
        unfold highVSpaceBase fl4_abi.consts.HIGH_VSPACE_BASE; rfl
      rw [hb]; exact hlt
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
    rw [hD1]
    exact run_liftME_errA (run_bind_errorA (by simp only [NonDetE.whenE, if_pos (Or.inl hlt')]; rfl) _)
  simp only [if_neg hlt]
  have hlo : fl4_abi.consts.HIGH_VSPACE_BASE ≤ vaddr := by scalar_tac
  have hlt' : ¬ (vaddr.bv < highVSpaceBase) := by
    intro h; apply hlt
    show vaddr.val < fl4_abi.consts.HIGH_VSPACE_BASE.val
    have hb : highVSpaceBase.toNat = fl4_abi.consts.HIGH_VSPACE_BASE.val := by
      unfold highVSpaceBase fl4_abi.consts.HIGH_VSPACE_BASE; rfl
    rw [← hb]; exact h
  -- Range check: vaddr >= HIGH_VSPACE_TOP
  by_cases hge : vaddr >= fl4_abi.consts.HIGH_VSPACE_TOP
  · simp only [if_pos hge, error.invalid_arg, bind_ok]
    have hge' : vaddr.bv ≥ highVSpaceTop := by
      show highVSpaceTop.toNat ≤ vaddr.val
      have ht : highVSpaceTop.toNat = fl4_abi.consts.HIGH_VSPACE_TOP.val := by
        unfold highVSpaceTop fl4_abi.consts.HIGH_VSPACE_TOP; rfl
      rw [ht]; exact hge
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
    rw [hD1]
    exact run_liftME_errA (run_bind_errorA (by simp only [NonDetE.whenE, if_pos (Or.inr hge')]; rfl) _)
  simp only [if_neg hge]
  have hge' : ¬ (vaddr.bv ≥ highVSpaceTop) := by
    intro h; apply hge
    show fl4_abi.consts.HIGH_VSPACE_TOP.val ≤ vaddr.val
    have ht : highVSpaceTop.toNat = fl4_abi.consts.HIGH_VSPACE_TOP.val := by
      unfold highVSpaceTop fl4_abi.consts.HIGH_VSPACE_TOP; rfl
    rw [← ht]; exact h
  -- Lookup slot
  let pos := extLookupSlot σ highGeom (specPtr vp) vaddr.bv
  obtain ⟨hwb0, hwb1, hwtab⟩ := E.j.1.ext.wl0 vp hrootY
  refine WP.spec_bind (spec_andA (lookup_pt_slot_hiA E.j.1.vs E.j.1.ext hrootY hactY (hi_idx39_eq_pt vaddr hlo))
    (lookup_walk_hiA E.j.1.vs hrootY hactY ((and3_bitsA _).2 ⟨hwb0, hwb1⟩) hwtab vaddr
      (hi_idx39_eq_pt vaddr hlo))) fun lu ⟨⟨hlsh, hslR⟩, hwalkF⟩ => ?_
  have hsl : SlotRelE (G1E Z.S1 Z.Lv) (TopHiE Z.Y) lu.slot pos.slot pos.shift :=
    hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE)
  have hD2 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
      NonDetE.whenE (pos.shift = pageBits ∨ pos.slot.read σ ≠ .invalidPTE) (NonDetE.throwError .deleteFirst)
      NonDetE.returnOk (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, vaddr.bv &&& ~~~(mask pos.shift))))
        cte (.pageTablePTE (ppnFromPptr (specPtr ptr))) pos.slot))).run σ := by
    rw [hD1]
    apply run_liftME_congr_pt
    rw [run_bind_okA (by simp only [NonDetE.whenE, if_neg (not_or.2 ⟨hlt', hge'⟩)]; rfl)]
    rw [run_bind_okA (liftE_gets_pt (fun s : State Unit => extLookupSlot s highGeom (specPtr vp) vaddr.bv) σ)]
    rw [run_bind_okA (liftE_gets_pt (fun s : State Unit => pos.slot.read s) σ)]
  -- Leaf level check: lu.shift = PAGE_BITS (12)
  have hpb : vspace.PAGE_BITS = 12#u64 := by unfold vspace.PAGE_BITS; rfl
  by_cases h12 : lu.shift = vspace.PAGE_BITS
  · rw [if_pos h12]
    have hp12 : pos.shift = pageBits := by unfold pageBits; rw [← hlsh, h12, hpb]; rfl
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, ?_, Or.inl trivial⟩
    rw [hD2]
    exact run_liftME_errA (run_bind_errorA (by simp only [NonDetE.whenE, if_pos (Or.inl hp12)]; rfl) _)
  rw [if_neg h12]
  have hp12 : pos.shift ≠ pageBits := by
    intro h; apply h12; apply UScalar.eq_of_val_eq; rw [hlsh, h, hpb]; rfl
  -- Shift cases: pos.shift ∈ {30, 21}, so lu.shift ≠ TOP_LEVEL_SHIFT (39)
  have hshCases : pos.shift = 30 ∨ pos.shift = 21 := by
    rcases hiLookup_shift_pt σ (specPtr vp) vaddr.bv with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hp12 h).elim
  have hlsh' : lu.shift.val = pos.shift := hlsh
  have hneTop : lu.shift ≠ vspace.TOP_LEVEL_SHIFT := by
    intro h
    have hv39 : lu.shift.val = 39 := by rw [h]; unfold vspace.TOP_LEVEL_SHIFT; rfl
    rcases hshCases with h' | h' <;> omega
  rw [if_neg hneTop]
  -- Occupied slot check: (mem lu.slot &&& D_VALID) != 0
  rw [L.read_eq, bind_ok, eq_of_spec_fd P0.Consts.vspace.D_VALID.spec, bind_ok]
  simp only [lift, bind_ok, valid_bitA]
  have hDescRead := extSlotRead_of_hiSlot_pt E.j.1.vs hslR
  by_cases hv : dBitA (L.mem s lu.slot) 0 = true
  · rw [if_pos hv]
    have hneInv : pos.slot.read σ ≠ .invalidPTE := fun h => by
      rw [(descRelE_invA hDescRead).1 h] at hv; cases hv
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, ?_, Or.inl trivial⟩
    rw [hD2]
    exact run_liftME_errA (run_bind_errorA (by simp only [NonDetE.whenE, if_pos (Or.inr hneInv)]; rfl) _)
  have hvf : dBitA (L.mem s lu.slot) 0 = false := by simpa using hv
  rw [if_neg hv]
  have hInvEq : pos.slot.read σ = .invalidPTE := (descRelE_invA hDescRead).2 hvf
  -- Base address
  have hlsh' : lu.shift.val = pos.shift := hlsh
  have hs64 : lu.shift.val < 64 := by rcases hshCases with h | h <;> omega
  have e63 : (lu.shift &&& 63#u64) = lu.shift :=
    UScalar.eq_of_val_eq (by
      rw [and_maskA lu.shift 6 _ rfl]; exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega))
  rw [e63, CapRt.shl_u64_eq 1#u64 lu.shift hs64, bind_ok]
  try simp only [lift, bind_ok]
  rw [ws1A lu.shift hs64]
  generalize hbase : vaddr &&& ~~~(⟨BitVec.ofNat 64 (2 ^ lu.shift.val - 1)⟩ : U64) = base
  have hbv : base.bv = vaddr.bv &&& ~~~(Fl4SpecA64.mask pos.shift) := by
    rw [← hbase, ← hlsh, mask_eq_ofNat_pt (by omega)]; rfl
  have hbaseCan : CapRt.Canonical base := by
    rw [← hbase]; exact hi_can_pt _ (hi_base_ge_pt vaddr hlo (by omega))
  have hcanon : CapRt.Canonical ptr := by
    have h : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) := CapRt.decodeF_encWf _ _
    rw [hcap] at h; exact h.1
  have hEnc : CapRt.EncWf (.PageTable ptr true vasid base) := ⟨hcanon, by omega, hbaseCan⟩
  have hca : CapRelA (.PageTable ptr true vasid base)
      (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, base.bv)))) :=
    ⟨ha16, rfl, rfl, Or.inl rfl⟩
  obtain ⟨x, s2, σ2, hkx, hst, hset, hsc, hσ2, HS, hksb2, R2, hcpu2, hw2, hJ2, hFr2⟩ :=
    restart_setcapJA E RS cte hab hos hEnc hca (hpt := Or.inl (PtSetA.map hcap))
  rw [hst, bind_ok, hsc, bind_ok]
  -- make_user_table and write
  rw [show layout.paddr ptr = ok (core.num.U64.wrapping_sub ptr layout.PPTR_BASE) from rfl, bind_ok]
  have hpaMod : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val % 4096 = 0 := by
    rw [ws_valA]; have := Nat.mod_eq_zero_of_dvd UP.al; omega
  have hpa48 : (core.num.U64.wrapping_sub ptr layout.PPTR_BASE).val < 2 ^ 48 := by
    have := UP.pa; omega
  refine WP.spec_bind (s1tab_v _ hpaMod hpa48) fun ew ⟨hv3, hvm⟩ => ?_
  rw [L.write_eq, bind_ok]
  -- Determine new level n for ptr in Z.S1
  let n : Nat := (39 - (pos.shift - 9)) / 9
  have hnBounds : 1 ≤ n ∧ n ≤ 3 ∧ 39 - 9 * n = pos.shift - 9 := by
    rcases hshCases with h | h <;> simp [n, h]
  let S1' : Set U64 := insert ptr Z.S1
  let Lv' : U64 → Nat := Function.update Z.Lv ptr n
  let Z' : XSetsA := { Z with S1 := S1', Lv := Lv' }
  let pte : PTE := .pageTablePTE (ppnFromPptr (specPtr ptr))
  have hco : capA st s (cslotAddrA cte) = .PageTable ptr false asid0 va0 := by rw [← capAtA_eq, hcap]
  obtain ⟨J2, hT2⟩ := hJ2 hTr hnul (by simp) (by rw [hco]; simp)
    (by rw [hco]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by cases h⟩)
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
    (fun _ _ _ _ e => by cases e; exact Or.inr ⟨UP.nt, fun h => hS2 (Or.inl h)⟩)
  have hmem2 := unm_mem_keep_pt E.sq.curT (fun t ht => by have := (E.sq.tcbs t ht).fits; simp only [Nat.reducePow] at this; exact this)
    (by rw [stA_eq]; exact field_aligned (E.sq.tcbs _ E.sq.curT) (by simp) (by simp)) UP hw2
  obtain ⟨tp, hkp, htp, hep⟩ := UP.spec
  have hkp1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr ptr) = some (.archObj (.pageTable tp)) :=
    stUpd_keep hkx hkp (fun _ h => by cases h)
  have hkp2 := HS.keep hkp1 (fun _ _ h => by cases h) (fun _ h => by cases h)
  have R2Add : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem s2) (L.ksb s2) σ2 :=
    J2.1.vs.addPtA UP.nt UP.al UP.ytb (fun i hi => by rw [hmem2 i hi]; exact UP.inv i hi) hkp2 htp hep
      (by omega) hnBounds.2.1
  have E2Add : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s2) σ2 :=
    J2.1.ext.addS1PtE hS2 hY
  have hAlLu : Aligned lu.slot := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨y, j, hy, hj, hluEq, -, -⟩
    · rw [hluEq]; exact peAF_alignedA (E.j.1.vs.al_mod ht) hi
    · rw [hluEq]; exact peAF_alignedA (waWin_modA (E.j.1.vs.yal y hy)) hj
  have hW := extWordWriteA (st := st) (s := s2) (slot := lu.slot) (word := ew) hAlLu
  have hExtOk : ExtSlotOkX σ2 pos.slot := extSlotOk_of_hiSlot_pt J2.1.vs hsl
  have hPerf := performExtMap_mem_pt (pte := pte) hσ2 hExtOk
  have hInv : D = ({(.ok (.extVSpace (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, base.bv)))
      cte pte pos.slot)), σ)}, False) := by
    rw [hD2]
    apply run_liftME_okA
    have hokW : (NonDetE.whenE (pos.shift = pageBits ∨ pos.slot.read σ ≠ .invalidPTE)
        (NonDetE.throwError SyscallError.deleteFirst)).run σ = ({(Except.ok (), σ)}, False) := by
      unfold NonDetE.whenE
      rw [if_neg (by rintro (h | h); exact hp12 h; exact h hInvEq)]; rfl
    rw [run_bind_okA hokW, hbv]
    rfl
  have hfa2 : ∀ w, FootA (L := L) Z s2 w → Aligned w :=
    FootA.aligned J2.1 (fun c hc o h1 h2 => by rw [nodeAt_ksb hksb2]; exact bxi_nodes E.sys.ent.bxi c hc o h1 h2)
      E.scAl E.ap.vcAl
  have hEO2 : ExtTabOffA (L := L) Z m s2 := hEO.of_ksA hksb2 hcpu2
  have hTO2 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q := fun q hq => (hTO q hq).of_ksA hksb2 hcpu2
  have hK2 : Aligned (L.ksb s2) := hksb2 ▸ hK
  have hT2' : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2) := hksb2 ▸ hT
  have hdTab : dTabA ew = ptr := by
    unfold dTabA dAddrA
    have hmask : (281474976706560#u64 : U64) = vspace.ADDR_MASK := by unfold vspace.ADDR_MASK; rfl
    rw [hmask, hvm, ← pptrBase_litA]
    exact wa_ws ptr layout.PPTR_BASE
  have hchEmpty : ∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (dTabA ew) j)) 0 = false ∧
      ∀ t1, σ2.kheap (specPtr (dTabA ew)) = some (.archObj (.pageTable t1)) →
        Fl4SpecA64.ptApply t1 j.bv = .invalidPTE := by
    rw [hdTab]
    intro j hj
    refine ⟨by rw [hmem2 j hj]; exact UP.inv j hj, fun t1 hk1 => ?_⟩
    rw [hkp2] at hk1
    cases hk1
    exact hep j hj
  have hV3 : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem (L.wr s2 lu.slot ew)) (L.ksb (L.wr s2 lu.slot ew))
      (extSlotWriteX σ2 pos.slot pte) := by
    rcases hsl with ⟨t, i, ⟨ht, h1t, hst⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hj, hluEq, hslEq, hshEq⟩
    · rw [hluEq] at hW ⊢; rw [hslEq]
      have hne : t ≠ ptr := fun e => UP.nt (e ▸ ht)
      have hLvt : Lv' t = Z.Lv t := Function.update_of_ne hne _ _
      have h3t : Z.Lv t < 3 := by omega
      have hnEq : n = Z.Lv t + 1 := by omega
      have hPte := pteRel_mutA (Tb := S1') (Lv := Lv') (k := Z.Lv t) h3t hv3 hvm UP.pa
        (Set.mem_insert _ _) (by show Function.update Z.Lv ptr n ptr = Z.Lv t + 1; rw [Function.update_self, hnEq])
      have hV' := R2Add.of_ptWriteMapE hK2 (Set.mem_insert_of_mem _ ht) (by rw [hLvt]; exact h1t) hi
        (hT2' t i hi (Or.inr (Or.inr (Or.inl ht)))) (by rw [hLvt]; exact hPte) hW.2.2
        (fun _ _ => ⟨by rw [hdTab]; exact hne.symm, hchEmpty⟩)
      rw [hW.1]; exact hV'
    · rw [hluEq] at hW ⊢; rw [hslEq]
      have hnEq : n = 2 := by
        have h30 : pos.shift = 30 := hshEq
        simp [n, h30]
      have hPte := pteRel_mutA (Tb := S1') (Lv := Lv') (k := 1) (by omega) hv3 hvm UP.pa
        (Set.mem_insert _ _) (by show Function.update Z.Lv ptr n ptr = 1 + 1; rw [Function.update_self, hnEq])
      have hV' := R2Add.of_hiRootWriteMapE hK2 hy hj
        (hT2' (wa y 4096#u64) j hj (Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩)))) hPte (J2.1.ext.ypp y hy) hW.2.2
        (fun _ _ => hchEmpty)
      rw [hW.1]; exact hV'
  have hE3 : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem (L.wr s2 lu.slot ew)) (extSlotWriteX σ2 pos.slot pte) := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hj, hluEq, hslEq, -⟩
    · rw [hluEq] at hW ⊢; rw [hslEq]
      exact E2Add.of_vsWriteE (mem' := L.mem (L.wr s2 (peAF t i) ew)) J2.1.vs.yal
        (Or.inr (Or.inl (Set.mem_insert_of_mem _ ht))) (J2.1.vs.al t ht) hi
        (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)])
        (Or.inl (Set.mem_insert_of_mem _ ht)) (unm_not_pp_pt J2.1.vs (J2.1.vs.pt t ht).choose_spec.1)
        (slotObjPtE (J2.1.vs.al_mod ht) hi) pte
    · rw [hluEq] at hW ⊢; rw [hslEq]
      exact E2Add.of_vsWriteE (mem' := L.mem (L.wr s2 (peAF (wa y 4096#u64) j) ew)) J2.1.vs.yal
        (Or.inr (Or.inr ⟨y, hy, rfl⟩)) (Nat.dvd_of_mod_eq_zero (waWin_modA (J2.1.vs.yal y hy))) hj
        (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)])
        (sl := .root (specPtr y) j.val) (Or.inr hy) (fun hyP => J2.1.ext.ypg y hy (Or.inl hyP)) rfl pte
  have hJ3 : JAtZAX (L := L) AR Z' (L.wr s2 lu.slot ew) a (extSlotWriteX σ2 pos.slot pte) m := by
    have hSame : SameA (L := L) (extZA Z) s2 (L.wr s2 lu.slot ew) := by
      refine ⟨hW.1, hW.2.1, fun w hw => ?_⟩
      have hne : lu.slot ≠ w := by
        intro heq; subst heq
        rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨y, j, hy, hj, hluEq, -, -⟩
        · rw [hluEq] at hw; exact (hTO2 t ht).mem i hi hw.extMonoA
        · rw [hluEq] at hw; exact hEO2.mem (wa y 4096#u64) (Or.inr ⟨y, hy, rfl⟩) j hj hw
      rw [hW.2.2 w (hfa2 w (FootA.s1_monoA hw.extMonoA)), if_neg hne]
    have hkh : ∀ p, RelPA (extZA Z) m p → (extSlotWriteX σ2 pos.slot pte).kheap p = σ2.kheap p := by
      intro p hp
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, -, hslEq⟩ | ⟨y, j, hy, hj, -, hslEq, -⟩
      · rw [hslEq]; exact kheap_writeX (by
          rw [slotObjPtE (J2.1.vs.al_mod ht) hi]
          intro e; subst e; exact (hTO2 t ht).obj _ hp.extMonoA rfl)
      · rw [hslEq]; exact kheap_writeX (by
          intro e; subst e; exact hEO2.obj y (Or.inr (Or.inl hy)) hp)
    have hobj : ∀ ko, (extSlotWriteX σ2 pos.slot pte).kheap (extSlotObjX pos.slot) = some ko → ExtObjA ko →
        (∃ l1, ko = .archObj (.ext (.highVSpace l1)) ∧ ∃ r ∈ Z.Y, specPtr r = extSlotObjX pos.slot) := by
      intro ko e hx
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, -, hslEq⟩ | ⟨y, j, hy, hj, -, hslEq, -⟩
      · rw [hslEq] at e ⊢
        have hso : extSlotObjX (ExtSlot.pt (specPtr (peAF t i))) = specPtr t := slotObjPtE (J2.1.vs.al_mod ht) hi
        rw [hso] at e
        obtain ⟨pt', hk', -, -⟩ := hV3.pt t (Set.mem_insert_of_mem _ ht)
        rw [hslEq] at hk'
        obtain rfl := hk'.symm.trans e |> Option.some.inj
        rcases hx with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
      · rw [hslEq] at e ⊢
        obtain ⟨l1, hk', -⟩ := hV3.high y hy
        rw [hslEq] at hk'
        obtain rfl := hk'.symm.trans e |> Option.some.inj
        exact ⟨l1, rfl, y, hy, rfl⟩
    have hv' : ∀ p x, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.vcpu x)) →
        σ2.kheap p = some (.archObj (.vcpu x)) := fun p x e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, h, -⟩ := hobj _ e (Or.inl ⟨x, rfl⟩); cases h
      · rwa [kheap_writeX hp] at e
    have hx' : ∀ p es, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.ext (.stage2Root es))) →
        ∃ r ∈ Z.X, specPtr r = p := fun p es e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, h, -⟩ := hobj _ e (Or.inr (Or.inl ⟨es, rfl⟩)); cases h
      · exact J2.2.2.1.back p es (by rwa [kheap_writeX hp] at e)
    have hy' : ∀ p l1, (extSlotWriteX σ2 pos.slot pte).kheap p = some (.archObj (.ext (.highVSpace l1))) →
        ∃ r ∈ Z.Y, specPtr r = p := fun p l1 e => by
      by_cases hp : p = extSlotObjX pos.slot
      · subst hp; obtain ⟨_, -, r, hr, hreq⟩ := hobj _ e (Or.inr (Or.inr ⟨l1, rfl⟩)); exact ⟨r, hr, hreq⟩
      · exact J2.2.2.2.back p l1 (by rwa [kheap_writeX hp] at e)
    exact J2.of_sameXA hSame (by constructor <;> first | rfl | exact DomKeepA.ofKey rfl) hkh rfl rfl hv' hx' hy'
      (fun q hq hl => ⟨Set.mem_insert_of_mem _ hq, by
        have hne : q ≠ ptr := fun e => UP.nt (e ▸ hq)
        show Function.update Z.Lv ptr n q = 0
        rw [Function.update_of_ne hne]; exact hl⟩) hV3 hE3
      (by
        have hsubOS : ∀ y, IsSlotA Z.th y → y ∈ OS := by
          obtain ⟨⟨Rp, Nt, extra', sp, P⟩, Y', hrun, hcur, hvs, hvc, hsub⟩ := RS; exact hsub
        have hfr := restart_memkeepA (OS := OS) E.sq.curT
          (fun t ht => by have := (E.sq.tcbs t ht).fits; simp only [Nat.reducePow] at this; exact this)
          (by rw [stA_eq]; exact field_aligned (E.sq.tcbs _ E.sq.curT) (by simp) (by simp)) hw2
        obtain ⟨raw, hactA, htag2, hun⟩ := activeHiAsidRootA E.j.1.vs hX hrootY
          (vspaceForAsid_of_checkExtRootA (by decide) hchkOk) (by have := ha16; omega)
        have hbase' : ∀ k, lu.shift.val ≤ k → walkIdx base k 512 = walkIdx vaddr k 512 := fun k hk => by
          rw [← hbase]; exact walkIdx_baseA vaddr lu.shift.val k hk
        have hwk := hwalkF base hbase'
        have hpal : ptr.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd UP.al
        have hW' := hW
        rcases hsl with ⟨t, i, ⟨ht, h1t, hst⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hj, hluEq, hslEq, hshEq⟩
        · rw [hluEq] at hW' hwk hvf ⊢
          have hbal : Aligned (peAF t i) := peAF_alignedA (E.j.1.vs.al_mod ht) hi
          refine linkVsuA (p := t) (i := i) (v := ew) E.j.1.vs E.ap.vs hfr J2 hksb2 hfa2 hsubOS E.sys.ent.os
            hFr2 (hab.isSlot E.j.1.place) hPC UP.nt (fun h => hS2 (Or.inl h)) hpal UP.ytb UP.inv (fun i hi => hmem2 i hi) (Or.inl ht) hi
            ((E.ap.vs _ (.pt t i ht hi)).1) ?_ hvf
            ⟨raw, hactA, Or.inr ⟨htag2, hun ▸ hrootY, by rw [hun]; exact hwk⟩⟩ hW'.1 ?_ ?_ hdTab ?_
          · intro b hb heq
            rcases hb with hb | hb
            · exact extFoot_ne_vsA J2.1.ext J2.1.vs.yal (Or.inr (Or.inl ht)) (J2.1.vs.al t ht) hi hb heq
            · exact (hTO2 t ht).mem i hi (heq ▸ AsidWordsA.foot (L := L) (Z := Z) (s := s2)
                (by rw [hksb2]; exact hb))
          · intro w hw hne; rw [hW'.2.2 w hw, if_neg (Ne.symm hne)]
          · rw [hW'.2.2 _ hbal, if_pos rfl]
          · refine ⟨rfl, fun q hq => ?_⟩
            rw [hslEq]
            refine kheap_writeX ?_
            rw [slotObjPtE (J2.1.vs.al_mod ht) hi]
            intro e
            have := specPtr_inj e
            subst this
            obtain ⟨_, h1, -⟩ := J2.1.vs.pool q hq
            obtain ⟨_, h2, -⟩ := J2.1.vs.pt q ht
            rw [h1] at h2; cases h2
        · rw [hluEq] at hW' hwk hvf ⊢
          have hbal : Aligned (peAF (wa y 4096#u64) j) := peAF_alignedA (waWin_modA (J2.1.vs.yal y hy)) hj
          refine linkVsuA (p := wa y 4096#u64) (i := j) (v := ew) E.j.1.vs E.ap.vs hfr J2 hksb2 hfa2 hsubOS
            E.sys.ent.os hFr2 (hab.isSlot E.j.1.place) hPC UP.nt (fun h => hS2 (Or.inl h)) hpal UP.ytb UP.inv (fun i hi => hmem2 i hi)
            (Or.inr ⟨y, hy, rfl⟩) hj ((E.ap.vs _ (.high y j hy hj)).1) ?_ hvf
            ⟨raw, hactA, Or.inr ⟨htag2, hun ▸ hrootY, by rw [hun]; exact hwk⟩⟩ hW'.1 ?_ ?_ hdTab ?_
          · intro b hb heq
            rcases hb with hb | hb
            · exact extFoot_ne_vsA J2.1.ext J2.1.vs.yal (Or.inr (Or.inr ⟨y, hy, rfl⟩))
                (Nat.dvd_of_mod_eq_zero (waWin_modA (J2.1.vs.yal y hy))) hj hb heq
            · have F : FootA (L := L) (extZA Z) s2 b := AsidWordsA.foot (L := L)
                (Z := extZA Z) (s := s2) (by rw [hksb2]; exact hb)
              rw [heq] at F
              exact hEO2.mem (wa y 4096#u64) (Or.inr ⟨y, hy, rfl⟩) j hj F
          · intro w hw hne; rw [hW'.2.2 w hw, if_neg (Ne.symm hne)]
          · rw [hW'.2.2 _ hbal, if_pos rfl]
          · refine ⟨rfl, fun q hq => ?_⟩
            rw [hslEq]
            refine kheap_writeX ?_
            intro e
            have e' : specPtr q = specPtr y := e
            have := specPtr_inj e'
            subst this
            obtain ⟨_, h1, -⟩ := J2.1.vs.pool q hq
            obtain ⟨_, h2, -⟩ := J2.1.vs.high q hy
            rw [h1] at h2; cases h2)
  have hoffOS : ¬ InOS OS lu.slot := by
    have hft : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) lu.slot := by
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨y, j, hy, hj, hluEq, -, -⟩
      · rw [hluEq]; exact .pt t i ht hi
      · rw [hluEq]; exact .high y j hy hj
    exact (E.ap.vs lu.slot hft).1
  have hOSK : OSKeep st OS s2 (L.wr s2 lu.slot ew) :=
    osKeep_tabWriteA E.sys.ent.os hoffOS (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm hne)])
  have hTree3 : TreeA st OS Z.G.chains Z.G.par (L.wr s2 lu.slot ew) := hT2.keepO hOSK
  have hCarry3 : CarryA Z (L.mem s) σ → CarryA Z' (L.mem (L.wr s2 lu.slot ew)) (extSlotWriteX σ2 pos.slot pte) := by
    have hTy : TyKeepA σ (extSlotWriteX σ2 pos.slot pte) :=
      TyKeepA.trans (setThreadState_tyA σ.curThread .restart σ _ (by rw [hset]; rfl))
        (TyKeepA.trans (setCap_tyA _ cte _ _ hσ2)
          (storeExtSlot_tyA pos.slot pte _ _ (by rw [storeExtSlot_runX hExtOk pte]; rfl)))
    have hFr3 : SlotFrA (L := L) OS (cslotAddrA cte) (.PageTable ptr true vasid base) s (L.wr s2 lu.slot ew) :=
      hFr2.keepR hos hOSK
    exact fun C => C.of_slotFrA RS.sub hTr hFr3 rfl rfl
      (fun q ⟨hq, hl⟩ => ⟨Set.mem_insert_of_mem _ hq, by
        show 1 ≤ Function.update Z.Lv ptr n q
        by_cases e : q = ptr
        · rw [e, Function.update_self]; exact hnBounds.1
        · rw [Function.update_of_ne e]; exact hl⟩)
      (fun _ h => h)
      (fun p _ _ e => by cases e; exact Or.inl ⟨Set.mem_insert _ _, by
        show 1 ≤ Function.update Z.Lv ptr n ptr; rw [Function.update_self]; exact hnBounds.1⟩)
      (by rw [hcap]; exact CapFinEqA.pt2A _ _ _ _ _ _ _) hTy
  exact (WP.spec_ok _).2 ⟨.extVSpace (.map (.pageTableCap (specPtr ptr) .normalPtT (some (asidOfA vasid, base.bv)))
    cte pte pos.slot), by rw [hInv]; exact ⟨rfl, not_false⟩,
    stUpdA σ σ.curThread x .restart, hset, extSlotWriteX σ2 pos.slot pte, [], hPerf, Z', rfl, rfl,
    hJ3, hTree3, hCarry3⟩

end hiPtMap

/-! ## Combined `ARMPageTableMap` and full `Cap::PageTable` top (retiring `NoExtXA`) -/

section allPtMap
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

private theorem dec_ptMap_noExtRootA (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (exs : List (Cap × CslotPtr)) (p : ObjRef) (mp : Option (Asid × VSpaceRef))
    (hno : ∀ c sl rest, exs = (c, sl) :: rest →
      (∀ q a, c ≠ .archObjectCap (.ext (.stage2VSpaceCap q a))) ∧
      (∀ q a, c ≠ .archObjectCap (.ext (.highVSpaceCap q a)))) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableMap) args xSlot cte
      (.pageTableCap p .normalPtT mp) exs).run σ =
      (NonDetE.liftME Fl4ArchInvocation.spec (archDecodeInvocation (specLabelWord (archL .armPageTableMap))
        args xSlot cte (.pageTableCap p .normalPtT mp) exs)).run σ := by
  unfold fl4ArchDecodeInvocation
  by_cases hcond : args.length > 1 ∧ exs.length > 0
  · simp only [hcond, true_and, ↓reduceIte]
    rcases exs with _ | ⟨⟨vc, sl⟩, rest⟩
    · simp at hcond
    simp only [List.getElem?_cons_zero, Fl4SpecA64.the]
    have hno' := hno vc sl rest rfl
    cases vc with
    | archObjectCap ac =>
      cases ac with
      | ext e =>
        cases e with
        | stage2VSpaceCap q a => exact (hno'.1 q a rfl).elim
        | highVSpaceCap q a => exact (hno'.2 q a rfl).elim
        | stage2FrameCap fp R sz dev fmp =>
          cases mp with
          | none =>
            simp only [NonDetE.whenE, ne_self_iff_false, ↓reduceIte, ndE_pure_bindA]
          | some m0 =>
            simp only [NonDetE.whenE, NonDetE.throwError]
            rw [show (if some m0 ≠ none then (throw (.invalidCapability 0) : SEMonad Unit Unit) else pure ()).run σ =
                ({(.error (.invalidCapability 0), σ)}, False) by simp |> fun h => run_bind_errorA h _]
            symm
            apply run_liftME_errA
            show (decodePageTableInvocation (specLabelWord (archL .armPageTableMap)) args cte
              (.pageTableCap p .normalPtT (some m0))
              ((.archObjectCap (.ext (.stage2FrameCap fp R sz dev fmp)), sl) :: rest)).run σ = _
            rw [ptInv_mapA invType_ptMapA]
            exact ptDec_mappedA _ _ _ _ _ _ _ σ (by simp [hcond.1]) (by simp)
      | _ => rfl
    | _ => rfl
  · simp only [hcond, and_false, ↓reduceIte, show archL .armPageTableMap ≠ archL .armPageTableUnmap by decide]

/-- **F-E: the spec's decode of `ARMPageTableMap` on a mapped normal page-table cap** with a first extra cap and at
least two arguments is `InvalidCapability 0` (the Ext branch checks `mapped` first; the rest is l4v's). -/
private theorem dec_ptMapMapped_errA (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (p : ObjRef) (m0 : Asid × VSpaceRef) (vc : Cap) (sl : CslotPtr) (rest : List (Cap × CslotPtr))
    (σ : State Unit) (h1 : args.length > 1) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableMap) args xSlot cte
      (.pageTableCap p .normalPtT (some m0)) ((vc, sl) :: rest)).run σ =
      ({(.error (.invalidCapability 0), σ)}, False) := by
  by_cases hext : ∃ e, vc = .archObjectCap (.ext e)
  · obtain ⟨e, rfl⟩ := hext
    unfold fl4ArchDecodeInvocation
    simp only [List.length_cons, gt_iff_lt, Nat.zero_lt_succ, h1, and_self, ↓reduceIte, List.getElem?_cons_zero,
      Fl4SpecA64.the, NonDetE.whenE, NonDetE.throwError]
    exact run_bind_errorA (by simp) _
  · have hN : ∀ e, vc ≠ .archObjectCap (.ext e) := fun e h => hext ⟨e, h⟩
    rw [dec_ptMap_specA calling args xSlot cte ((vc, sl) :: rest) p (some m0)
      (fun c sl' rest' hh e he => by
        simp only [List.cons.injEq, Prod.mk.injEq] at hh
        obtain ⟨⟨rfl, rfl⟩, -⟩ := hh
        exact hN e he)]
    apply run_liftME_errA
    show (decodePageTableInvocation (specLabelWord (archL .armPageTableMap)) args cte
      (.pageTableCap p .normalPtT (some m0)) ((vc, sl) :: rest)).run σ = _
    rw [ptInv_mapA invType_ptMapA]
    exact ptDec_mappedA _ _ _ _ _ _ _ σ ⟨h1, by simp⟩ (by simp)

set_option maxHeartbeats 4000000 in
/-- **F-E: `ARMPageTableMap` on a MAPPED page-table cap** (every path is an error, so no `UnmPtA` fresh-table fact is
needed): `pt_map_all_jA` without its fresh-table premises, for `mp = true`. -/
theorem pt_map_mappedA {ar : machine.Arch A}
    (cte : CslotPtr) (ptr asid va : U64)
    (length buf : U64) (calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : CapRef) (exs : List (Cap × CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst)) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr true asid va) buf ex ⦃ res => VsTopPostA (L := L) AR Z OS m σ
        ((fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableMap) (args.map UScalar.bv)
          xSlot cte (.pageTableCap (specPtr ptr) .normalPtT (mapDataA true asid va)) exs).run σ) s a res ⦄ := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have hne48 : ¬ fl4_abi.label.ARMPageTableMap = fl4_abi.label.ARMPageTableUnmap := by
    unfold fl4_abi.label.ARMPageTableMap fl4_abi.label.ARMPageTableUnmap; decide
  unfold vspace.decode_page_table
  simp only [hct, bind_ok, hne48, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, extra0_eqA hx0]
  rcases hex with ⟨rfl, hnil⟩ | ⟨hx0n, -, vc', vrest, ⟨hvwf, habsX⟩, hmap⟩
  · have he : exs = [] := List.map_eq_nil_iff.1 hnil
    subst he
    rw [if_pos rfl]
    simp only [error.truncated, bind_ok]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, ?_, Or.inl trivial⟩
    rw [dec_ptMap_noExtRootA calling _ xSlot cte [] _ _ (fun _ _ _ h => by cases h)]
    apply run_liftME_errA
    show (decodePageTableInvocation (specLabelWord (archL .armPageTableMap)) (args.map UScalar.bv) cte
      (.pageTableCap (specPtr ptr) .normalPtT (mapDataA true asid va)) []).run σ = _
    rw [ptInv_mapA invType_ptMapA]
    exact ptDec_truncA _ _ _ _ _ _ _ σ (fun ⟨_, h⟩ => by simp at h)
  rw [if_neg hx0n]
  obtain ⟨⟨vc, xsl⟩, rest, rfl⟩ : ∃ e rest, exs = e :: rest := by
    cases exs with
    | nil => simp at hmap
    | cons e rest => exact ⟨e, rest, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨rfl, -⟩ := hmap
  dsimp only
  by_cases h2 : length >= 2#u64
  swap
  · rw [if_neg h2]
    simp only [error.truncated, bind_ok]
    have hlt2 : ¬ ((args.map UScalar.bv).length > 1) := by
      simp only [List.length_map, ← hlen]; intro h; exact h2 (by scalar_tac)
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, ?_, Or.inl trivial⟩
    unfold fl4ArchDecodeInvocation
    simp only [hlt2, false_and, ↓reduceIte, show archL .armPageTableMap ≠ archL .armPageTableUnmap by decide]
    apply run_liftME_errA
    show (decodePageTableInvocation (specLabelWord (archL .armPageTableMap)) (args.map UScalar.bv) cte
      (.pageTableCap (specPtr ptr) .normalPtT (mapDataA true asid va)) ((vc, xsl) :: rest)).run σ = _
    rw [ptInv_mapA invType_ptMapA]
    exact ptDec_truncA _ _ _ _ _ _ _ σ (fun ⟨h, _⟩ => hlt2 h)
  rw [if_pos h2]
  have h2' : 2 ≤ args.length := by
    have : 2 ≤ length.val := by scalar_tac
    omega
  obtain ⟨a0, a1, r', rfl⟩ : ∃ a0 a1 r', args = a0 :: a1 :: r' := by
    match args, h2' with
    | a0 :: a1 :: r', _ => exact ⟨_, _, _, rfl⟩
  simp only [List.map_cons, ↓reduceIte, error.invalid_cap, bind_ok]
  refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩
  exact dec_ptMapMapped_errA calling _ xSlot cte _ _ vc xsl rest σ (by simp)

set_option maxHeartbeats 4000000 in
/-- **All `ARMPageTableMap` cases** (Stage-1, Stage-2, `ArmHighVSpace`, and all error/rejection paths),
retiring `NoExtXA`. -/
theorem pt_map_all_jA {ar : machine.Arch A}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (ptr asid va : U64) (mp : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr mp asid va)
    (hPC : PtCapInA Z (L.mem s))
    (UP : UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y)
    (length buf : U64) (calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : CapRef) (exs : List (Cap × CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst)) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableMap length (cslotAddrA cte)
      (.PageTable ptr mp asid va) buf ex ⦃ res => VsTopPostA (L := L) AR Z OS m σ
        ((fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableMap) (args.map UScalar.bv)
          xSlot cte (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  by_cases hExt : (∃ p l mp' asid' va', capAtA (L.mem s) x0 = .Ept p l mp' asid' va') ∨
      (∃ p mp' asid', capAtA (L.mem s) x0 = .HighVSpace p mp' asid')
  swap
  · push_neg at hExt
    obtain ⟨hneEpt, hneHi⟩ := hExt
    have hno : ∀ c sl rest, exs = (c, sl) :: rest →
        (∀ q a, c ≠ .archObjectCap (.ext (.stage2VSpaceCap q a))) ∧
        (∀ q a, c ≠ .archObjectCap (.ext (.highVSpaceCap q a))) := by
      rintro c sl rest rfl
      rcases hex with ⟨-, hnil⟩ | ⟨-, -, a', rest', ⟨-, habs⟩, hm⟩
      · simp at hnil
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      generalize capAtA (L.mem s) x0 = cc at hneEpt hneHi habs
      cases cc with
      | Ept _ _ _ _ _ => exact (hneEpt _ _ _ _ _ rfl).elim
      | HighVSpace _ _ _ => exact (hneHi _ _ _ rfl).elim
      | Frame _ _ _ _ _ isE _ _ =>
        cases isE <;> constructor <;> intro q a h <;> simp [CapEqA, absCapA, absFrameE] at habs <;> rw [← habs] at h <;> cases h
      | PageTable p m asid va =>
        cases m
        · constructor <;> intro q a h <;> simp [CapEqA, absCapA] at habs <;> rw [← habs] at h <;> cases h
        · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp habs
          constructor <;> intro q a h <;> cases h
      | _ => constructor <;> intro q a h <;> simp [CapEqA, absCapA] at habs <;> rw [← habs] at h <;> cases h
    rw [dec_ptMap_noExtRootA calling _ xSlot cte exs _ _ hno]
    exact WP.spec_mono (pt_map_jA ar E RS cte hab hos hcap hPC UP _ invType_ptMapA length buf args hlen hargs
      x0 hx0 exs hex hneEpt hneHi hTr hnul hTO hS2 hY) fun _ h => vsTop_ofPtMapA h
  -- Otherwise x0 holds Ept or HighVSpace; unfold decode_page_table
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have hne48 : ¬ fl4_abi.label.ARMPageTableMap = fl4_abi.label.ARMPageTableUnmap := by
    unfold fl4_abi.label.ARMPageTableMap fl4_abi.label.ARMPageTableUnmap; decide
  unfold vspace.decode_page_table
  simp only [hct, bind_ok, hne48, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, extra0_eqA hx0]
  -- Truncated message: x0 = 0
  rcases hex with ⟨rfl, hnil⟩ | ⟨hx0n, -, vc', vrest, ⟨hvwf, habsX⟩, hmap⟩
  · have he : exs = [] := List.map_eq_nil_iff.1 hnil
    subst he
    rw [if_pos rfl]
    simp only [error.truncated, bind_ok]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, ?_, Or.inl trivial⟩
    rw [dec_ptMap_noExtRootA calling _ xSlot cte [] _ _ (fun _ _ _ h => by cases h)]
    apply run_liftME_errA
    show (decodePageTableInvocation (specLabelWord (archL .armPageTableMap)) (args.map UScalar.bv) cte
      (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid va)) []).run σ = _
    rw [ptInv_mapA invType_ptMapA]
    exact ptDec_truncA _ _ _ _ _ _ _ σ (fun ⟨_, h⟩ => by simp at h)
  rw [if_neg hx0n]
  obtain ⟨⟨vc, xsl⟩, rest, rfl⟩ : ∃ e rest, exs = e :: rest := by
    cases exs with
    | nil => simp at hmap
    | cons e rest => exact ⟨e, rest, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨rfl, -⟩ := hmap
  dsimp only
  -- Truncated message: length < 2
  by_cases h2 : length >= 2#u64
  swap
  · rw [if_neg h2]
    simp only [error.truncated, bind_ok]
    have hlt2 : ¬ ((args.map UScalar.bv).length > 1) := by
      simp only [List.length_map, ← hlen]; intro h; exact h2 (by scalar_tac)
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, ?_, Or.inl trivial⟩
    unfold fl4ArchDecodeInvocation
    simp only [hlt2, false_and, ↓reduceIte, show archL .armPageTableMap ≠ archL .armPageTableUnmap by decide]
    apply run_liftME_errA
    show (decodePageTableInvocation (specLabelWord (archL .armPageTableMap)) (args.map UScalar.bv) cte
      (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid va)) ((vc, xsl) :: rest)).run σ = _
    rw [ptInv_mapA invType_ptMapA]
    exact ptDec_truncA _ _ _ _ _ _ _ σ (fun ⟨h, _⟩ => hlt2 h)
  rw [if_pos h2]
  have h2' : 2 ≤ args.length := by
    have : 2 ≤ length.val := by scalar_tac
    omega
  obtain ⟨a0, a1, r', rfl⟩ : ∃ a0 a1 r', args = a0 :: a1 :: r' := by
    match args, h2' with
    | a0 :: a1 :: r', _ => exact ⟨_, _, _, rfl⟩
  simp only [List.map_cons]
  -- Mapped page-table cap -> InvalidCapability 0
  cases mp
  swap
  · simp only [↓reduceIte, error.invalid_cap, bind_ok]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩
    unfold fl4ArchDecodeInvocation
    rcases hExt with ⟨vp, vlev, vmp, vasid, vva, hv⟩ | ⟨vp, vmp, vasid, hv⟩
    · rw [hv] at habsX; simp [CapEqA, absCapA] at habsX; subst habsX
      simp only [List.length_cons, List.length_map, gt_iff_lt, Nat.zero_lt_succ, show 1 < r'.length + 1 + 1 by omega,
        and_self, ↓reduceIte, List.getElem?_cons_zero, Fl4SpecA64.the, mapDataA, NonDetE.whenE, NonDetE.throwError]
      exact run_bind_errorA (by simp) _
    · rw [hv] at habsX; simp [CapEqA, absCapA] at habsX; subst habsX
      simp only [List.length_cons, List.length_map, gt_iff_lt, Nat.zero_lt_succ, show 1 < r'.length + 1 + 1 by omega,
        and_self, ↓reduceIte, List.getElem?_cons_zero, Fl4SpecA64.the, mapDataA, NonDetE.whenE, NonDetE.throwError]
      exact run_bind_errorA (by simp) _
  rw [show mapDataA false asid va = none from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, hargs 0#u64 a0 (by simp), capA_eq, bind_ok]
  rw [← capAtA_eq]
  rcases hExt with ⟨vp, vlev, vmp, vasid, vva, hv⟩ | ⟨vp, vmp, vasid, hv⟩
  · -- Stage-2 VSpace root (`Cap::Ept`)
    rw [hv] at hvwf habsX ⊢
    simp only [CapEqA, absCapA] at habsX
    subst habsX
    have hvlev : vlev = 0#u64 := UScalar.eq_of_val_eq hvwf.1
    subst hvlev
    have hD : (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableMap)
        (a0.bv :: a1.bv :: r'.map UScalar.bv) xSlot cte (.pageTableCap (specPtr ptr) .normalPtT none)
        ((.archObjectCap (.ext (.stage2VSpaceCap (specPtr vp) (asidDataA vmp vasid))), xsl) :: rest)).run σ =
        (NonDetE.liftME Fl4ArchInvocation.extVSpace
          (decodeS2PageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
            (extRootCapA .stage2 (specPtr vp) (asidDataA vmp vasid)) a0.bv)).run σ := by
      unfold fl4ArchDecodeInvocation
      simp only [List.length_cons, List.length_map, gt_iff_lt, Nat.zero_lt_succ, show 1 < r'.length + 1 + 1 by omega,
        and_self, ↓reduceIte, List.getElem?_cons_zero, Fl4SpecA64.the, NonDetE.whenE, ne_self_iff_false,
        ndE_pure_bindA, extRootCapA]
    rw [hD]
    cases vmp
    · rw [show vspace.is_valid_vtable_root (.Ept vp 0#u64 false vasid vva) = ok false from rfl]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, error.invalid_cap, WP.spec_ok]
      refine ⟨rfl, rfl, .invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
      unfold decodeS2PageTableMap; dsimp only
      exact run_liftME_errA (run_bind_errorA (checkExtRoot_unmappedA .stage2 (specPtr vp) 1) _)
    rw [show vspace.is_valid_vtable_root (.Ept vp 0#u64 true vasid vva) = ok true from rfl]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
      fun r hr => ⟨(E.j.1.ext.s2root r hr).choose, (E.j.1.ext.s2root r hr).choose_spec.1⟩
    obtain ⟨rr, hrr, hroot⟩ := spec_ex_fd (ept_rootA E.j.1.vs hX vp vasid vva 1#u64 true hvwf.2)
    rw [hrr, bind_ok]
    rcases rr with ⟨root, asid1⟩ | err
    swap
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      obtain ⟨e', hchkErr, hER⟩ := hroot
      refine ⟨rfl, rfl, e', ?_, hER⟩
      unfold decodeS2PageTableMap; dsimp only
      exact run_liftME_errA (run_bind_errorA hchkErr _)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨hpair, hrootX, ha1ne, hchkOk⟩ : (root, asid1) = (vp, vasid) ∧ vp ∈ Z.X ∧ vasid ≠ 0#u64 ∧ _ := hroot
    have h1 : root = vp := congrArg Prod.fst hpair
    have h2 : asid1 = vasid := congrArg Prod.snd hpair
    subst root; subst asid1
    exact s2_map_pt_jA E RS hTO hEO hK hT hIpa hTr hnul cte hab hos ptr asid va hcap hPC UP hS2 hY
      vp vasid a0 hrootX
      (s2RootOfAsidA_of_vspaceForAsid E.j.1.vs hrootX (vspaceForAsid_of_checkExtRootA (by decide) hchkOk))
      ha1ne hvwf.2
      (D := (NonDetE.liftME Fl4ArchInvocation.extVSpace
        (decodeS2PageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
          (extRootCapA .stage2 (specPtr vp) (asidDataA true vasid)) a0.bv)).run σ)
      (by
        unfold decodeS2PageTableMap; dsimp only
        exact run_liftME_congr_pt (run_bind_okA hchkOk _))
  · -- ArmHighVSpace root (`Cap::HighVSpace`)
    rw [hv] at hvwf habsX ⊢
    simp only [CapEqA, absCapA] at habsX
    subst habsX
    simp only [bind_ok, ↓reduceIte]
    have hD : (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableMap)
        (a0.bv :: a1.bv :: r'.map UScalar.bv) xSlot cte (.pageTableCap (specPtr ptr) .normalPtT none)
        ((.archObjectCap (.ext (.highVSpaceCap (specPtr vp) (asidDataA vmp vasid))), xsl) :: rest)).run σ =
        (NonDetE.liftME Fl4ArchInvocation.extVSpace
          (decodeHighPageTableMap (Z := Unit) cte (.pageTableCap (specPtr ptr) .normalPtT none)
            (extRootCapA .high (specPtr vp) (asidDataA vmp vasid)) a0.bv)).run σ := by
      unfold fl4ArchDecodeInvocation
      simp only [List.length_cons, List.length_map, gt_iff_lt, Nat.zero_lt_succ, show 1 < r'.length + 1 + 1 by omega,
        and_self, ↓reduceIte, List.getElem?_cons_zero, Fl4SpecA64.the, NonDetE.whenE, ne_self_iff_false,
        ndE_pure_bindA, extRootCapA]
      rfl
    exact WP.spec_bind (hi_map_pt_jA E RS hTO hEO hK hT hTr hnul cte hab hos ptr asid va hcap hPC UP hS2 hY
      vp vasid a0 vmp hvwf hD) fun ⟨r, s1⟩ h => (WP.spec_ok _).2 h

set_option maxHeartbeats 4000000 in
/-- **Full `Cap::PageTable` top (every label, retiring `NoExtXA`)**: `decode_invocation` on a
`Cap::PageTable` at `ARMPageTableMap` (Stage-1, Stage-2, `ArmHighVSpace`), `ARMPageTableUnmap`,
and illegal labels, against `fl4ArchDecodeInvocation`, **error outcome only** (`VsErrPostA`): the unmap of a
Stage-2 table (`ptr ∈ Z.T2`) is the dedicated arm `ptUnmapT2A`, so there is no uniform success post here; the success
arms are the per-arm tops (`pt_unmap_decJA` for `ptr ∉ Z.T2`, `pt_map_all_jA`). -/
theorem decInv_pt_all_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hPC : PtCapInA Z (L.mem s)) (hFI : FinInvA Z.th (L.mem s) σ Z.G)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (ptr asid va : U64) (mp : Bool) (hcap : capAtA (L.mem s) (cslotAddrA cte) = .PageTable ptr mp asid va)
    (lbl length buf : U64) (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : CapRef) (exs : List (Cap × CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    (hMap : lbl = fl4_abi.label.ARMPageTableMap → mp = false →
      UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr ∧ ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y)
    (hno : FinPtNoOtherA st Z OS s) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.PageTable ptr mp asid va) block call cd fp buf
        ex ⦃ res => VsErrPostA σ ((fl4ArchDecodeInvocation (Z := Unit) calling
          (fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte
          (.pageTableCap (specPtr ptr) .normalPtT (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  rw [decInv_ptA]
  by_cases h48 : lbl = fl4_abi.label.ARMPageTableUnmap
  · subst h48
    have hlab : fl4LabelOf fl4_abi.label.ARMPageTableUnmap.bv = archL .armPageTableUnmap := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageTableUnmap.val = 48 by simp [fl4_abi.label.ARMPageTableUnmap]]; rfl
    rw [hlab]
    obtain ⟨b, hf, -⟩ := spec_existsA (Fl4ProofsA64.P0.cdt.is_final_capability.p0 st s (cslotAddrA cte) L.total)
    cases b
    · obtain ⟨hD, hdec, hrel, -⟩ := pt_unmap_nfJA (ar := ar) E hFI length buf calling ex (args.map UScalar.bv) xSlot
        exs cte hab ptr asid va mp hcap hf
      rw [hdec]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, .revokeFirst, hD, Or.inl hrel⟩
    cases mp
    · rw [show mapDataA false asid va = none from rfl]
      obtain ⟨hD, x, -, hset, hrest⟩ := pt_unmapU_decJA (ar := ar) E RS length buf calling ex (args.map UScalar.bv)
        xSlot exs cte hab ptr asid va hcap hFI hf
      obtain ⟨s3, σ3, hdec, -⟩ := hrest hTr hnul
      rw [hdec]
      exact (WP.spec_ok _).2 trivial
    rw [show mapDataA true asid va = some (BitVec.ofNat 16 asid.val, va.bv) from rfl]
    have hS1 : ∀ k, asidRootKind σ (BitVec.ofNat 16 asid.val) = k → (k = none ∨ k = some .stage1) →
        vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length (cslotAddrA cte)
          (.PageTable ptr true asid va) buf ex ⦃ res => VsErrPostA σ
            ((fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableUnmap)
              (args.map UScalar.bv) xSlot cte (.pageTableCap (specPtr ptr) .normalPtT
                (some (BitVec.ofNat 16 asid.val, va.bv))) exs).run σ) s a res ⦄ := by
      rintro k hk hk'
      obtain ⟨hD, x, -, hset, hrest⟩ := pt_unmapS1_decJA K E RS hTO hEO hK hT length buf calling ex
        (args.map UScalar.bv) xSlot exs cte hab ptr asid va hPC hcap hFI hf hno (by subst hk; exact hk')
      obtain ⟨s3, σ3, fa, hdec, -, hJ, -⟩ := hrest hTr hnul
      rw [hdec]
      exact WP.spec_bind hJ fun _ _ => (WP.spec_ok _).2 trivial
    rcases hk : asidRootKind σ (BitVec.ofNat 16 asid.val) with _ | k
    · exact hS1 _ hk (Or.inl rfl)
    by_cases hk1 : k = .stage1
    · subst hk1; exact hS1 _ hk (Or.inr rfl)
    obtain ⟨hD, x, -, hset, hrest⟩ := pt_unmap_decJA K E RS hTO hEO hK hT hIpa length buf calling ex
      (args.map UScalar.bv) xSlot exs cte hab ptr asid va hPC hcap hFI hf hno k hk hk1
    obtain ⟨s3, σ3, fa, hdec, -, hJ, -⟩ := hrest hTr hnul
    rw [hdec]
    exact WP.spec_bind hJ fun _ _ => (WP.spec_ok _).2 trivial
  by_cases h47 : lbl = fl4_abi.label.ARMPageTableMap
  · subst h47
    have hlab : fl4LabelOf fl4_abi.label.ARMPageTableMap.bv = archL .armPageTableMap := by
      rw [fl4LabelOf_bvA, show fl4_abi.label.ARMPageTableMap.val = 47 by simp [fl4_abi.label.ARMPageTableMap]]; rfl
    rw [hlab]
    by_cases hmp : mp = true
    · subst hmp
      exact WP.spec_mono (pt_map_mappedA (AR := AR) (Z := Z) (OS := OS) (m := m) (σ := σ) cte ptr asid va length buf calling ex args hlen x0 hx0 xSlot exs hex)
        fun _ h => VsTopPostA.errOnly h
    obtain ⟨UP, hS2, hY⟩ := hMap rfl (by simpa using hmp)
    exact WP.spec_mono (pt_map_all_jA E RS hTO hEO hK hT hIpa hTr hnul cte hab hos ptr asid va mp hcap hPC UP hS2 hY
      length buf calling ex args hlen hargs x0 hx0 xSlot exs hex) fun _ h => VsTopPostA.errOnly h
  rw [decode_pt_otherA lbl length _ buf ex ptr asid va mp h48 h47]
  have hv48 : lbl.val ≠ 48 := fun e => h48 (UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMPageTableUnmap]))
  have hv47 : lbl.val ≠ 47 := fun e => h47 (UScalar.eq_of_val_eq (by rw [e]; simp [fl4_abi.label.ARMPageTableMap]))
  rw [dec_ptOtherA calling _ xSlot cte exs _
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).1) (by decide) hv47)
    (by rw [fl4LabelOf_bvA]; exact labNA_neA (fun n hn => (labNA_tabA n hn).2.1) (by decide) hv48)]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩

end allPtMap

end

end Fl4ProofsA64.P3

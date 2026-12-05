/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, G): **the Stage-2 `ARMPageTableMap` VU, once for both arms** (`s2MapVsuA`):
`linkVsuS2A` fed from the arm's descriptor-slot case analysis (`SlotRelE`), plus the walk-index agreement of the
looked-up address, its aligned base and the cap's `unpack48A` base (`agreeWA_baseU`), and the pool-keep of the
restart + cap write (`poolKeepA_stUpd`). No premise. New module.
-/
import Fl4ProofsA64.P3.VsS2MapVsuA
import Fl4ProofsA64.P3.ExtMapFrA
import Fl4ProofsA64.P3.VsHiMapVsuA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- Aligning down keeps the walk's indices (any entry count) from that shift up. -/
theorem walkIdx_baseG (a : U64) (sh k n : Nat) (hsk : sh ≤ k) :
    walkIdx (a &&& ~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64)) k n = walkIdx a k n := by
  have h : (a &&& ~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64)).val / 2 ^ k = a.val / 2 ^ k := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
    show (a.bv &&& ~~~(BitVec.ofNat 64 (2 ^ sh - 1))).toNat >>> k = a.bv.toNat >>> k
    rw [← BitVec.toNat_ushiftRight, ← BitVec.toNat_ushiftRight]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    by_cases h64 : k + i < 64
    · simp [h64, show ¬ k + i < sh by omega]
    · rw [BitVec.getLsbD_of_ge a.bv (k + i) (by show 64 ≤ k + i; omega)]
      simp
  unfold walkIdx
  rw [h]


/-- The `unpack48A` of an address agrees with it on the index bits below bit 48. -/
theorem walkIdx_unpack48G (b : U64) (k e : Nat) (hke : k + e ≤ 48) :
    walkIdx (⟨unpack48A b.bv⟩ : U64) k (2 ^ e) = walkIdx b k (2 ^ e) := by
  unfold walkIdx
  congr 2
  show (unpack48A b.bv).toNat / 2 ^ k % 2 ^ e = b.val / 2 ^ k % 2 ^ e
  unfold unpack48A
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < e
    · have hlt : i + k < 48 := by omega
      simp only [hi, decide_true, Bool.true_and]
      rw [BitVec.toNat_or, Nat.testBit_or]
      have hM : (0xffff000000000000#64 : BitVec 64).toNat = 18446462598732840960 := by rfl
      have h0 : (18446462598732840960 % 2 ^ 48) = 0 := by norm_num
      have h := Nat.testBit_mod_two_pow 18446462598732840960 48 (i + k)
      rw [h0, Nat.zero_testBit, decide_eq_true hlt, Bool.true_and] at h
      rw [hM, ← h, Bool.or_false]
      rfl
    · simp [hi]

theorem agreeWA_baseU (ipa base : U64) {sh : Nat}
    (hbase : ipa &&& ~~~(⟨BitVec.ofNat 64 (2 ^ sh - 1)⟩ : U64) = base) :
    AgreeWA (⟨unpack48A base.bv⟩ : U64) ipa sh := fun k e hk hke => by
  rw [walkIdx_unpack48G base k e hke, ← hbase, walkIdx_baseG ipa sh k _ hk]

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {s s2 : S} {a : A}
  {σ σ2 : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- The restart and the in-place cap write keep the pools and the ASID table. -/
theorem poolKeepA_stUpd {x : Fl4SpecA64.Tcb} (hkx : σ.kheap σ.curThread = some (.tcb x))
    (HS : SpecSlotA (stUpdA σ σ.curThread x .restart) σ2)
    (V : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s) (L.ksb s) σ) : PoolKeepA Z.Pp σ σ2 := by
  refine ⟨HS.asid, fun q hq => ?_⟩
  obtain ⟨f, hf, -⟩ := V.pool q hq
  have h1 := stUpd_keep (ts := .restart) hkx hf (fun _ h => by cases h)
  rw [HS.keep h1 (fun _ _ h => by cases h) (fun _ h => by cases h), hf]


/-- **`VsUniqA` after the Stage-2 `ARMPageTableMap`'s descriptor write** (module docstring). -/
theorem s2MapVsuA {tcbs : Set U64} {T Ω Sg : Set U64} {sl ptr asid1 baseU root ew lslot : U64}
    {pos : Fl4SpecA64.ExtPos} {s3 : S}
    (J2 : JAtZAX (L := L) AR Z s2 a σ2 m) (hks2 : L.ksb s2 = L.ksb s)
    (hfa : ∀ w, FootA (L := L) Z s2 w → Aligned w) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hO : OSOK T Ω Sg OS)
    (F2 : SlotFrA (L := L) OS sl (.PageTable ptr true asid1 baseU) s s2) (hPC : PtCapInA Z (L.mem s))
    (hab : IsSlotA Z.th sl) (hS2 : ptr ∉ S2PgE Z.X Z.T2) (hY : ptr ∉ Z.Y) (hnt : ptr ∉ Z.S1)
    (hpal : ptr.val % 4096 = 0)
    (hinv : ∀ i : U64, i.val < 512 → dBitA (L.mem s (peAF ptr i)) 0 = false)
    (hzfr : ∀ i : U64, i.val < 512 → L.mem s2 (peAF ptr i) = L.mem s (peAF ptr i))
    (hapV : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → ¬ InOS OS b ∧ ∀ t ∈ tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val)
    (hapE : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → ¬ InOS OS b ∧ ∀ t ∈ tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val)
    (hfr : ∀ b, Aligned b → ¬ InOS OS b → (∀ t ∈ tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val) → L.mem s2 b = L.mem s b)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hsl : SlotRelE (G2E Z.T2 Z.Sh2) (TopS2E Z.X) lslot pos.slot pos.shift)
    (hvf : dBitA (L.mem s lslot) 0 = false)
    (hW : ExtWordWriteA (st := st) s2 s3 lslot ew) (hdTab : dTabA ew = ptr)
    (hroot : S2RootOfAsidA Z.Pp Z.X σ2 asid1 root)
    (hwalk : WalkSlotA (· ∈ Z.T2) (L.mem s) baseU root Fl4SpecA64.s2Geom.topShift
      (Fl4SpecA64.s2Geom.topMask + 1) lslot) :
    VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y (insert ptr Z.T2) (Function.update Z.Sh2 ptr (pos.shift - 9)) (L.mem s3)
      (L.ksb s3) (extSlotWriteX σ2 pos.slot (.pageTablePTE (ppnFromPptr (specPtr ptr)))) := by
  -- the written word is a word of an S2 page
  have hq : ∃ q j : U64, j.val < 512 ∧ lslot = peAF q j ∧ q.val % 4096 = 0 ∧ q ∈ S2PgE Z.X Z.T2 := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
    · exact ⟨t, i, hi, hluEq, J2.1.ext.tal t ht |> Nat.mod_eq_zero_of_dvd, Or.inl ht⟩
    · have hj1024 : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
      obtain ⟨q, j, hq, hj, hpe⟩ := rootWordE (J2.1.ext.xal r0 hr0) hj1024
      refine ⟨q, j, hj, hluEq.trans hpe, ?_, Or.inr ⟨r0, hr0, hq⟩⟩
      exact Nat.mod_eq_zero_of_dvd (hq.elim (fun e => e ▸ al4kE (J2.1.ext.xal r0 hr0))
        (fun e => e ▸ al4kHiE (J2.1.ext.xal r0 hr0)))
  obtain ⟨q, j, hj, hqe, hq4, hqS⟩ := hq
  have hwF : ExtFootE Z.X Z.Y Z.T2 lslot := by
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
    · rw [hluEq]; exact .s2pt t i ht hi
    · rw [hluEq]; exact rootFootE hr0 (J2.1.ext.xal r0 hr0) (by have := s2GeomNumE.2.2.1; omega)
  have hbal : Aligned lslot := hfa lslot (.nslot _ (.ext _ hwF))
  refine linkVsuS2A (n := pos.shift - 9) (w0 := lslot) (v := ew) hapV hapE hfr J2 hks2 hfa hsub hO F2 hPC hnt
    (fun h => hS2 (Or.inl h)) hpal hinv hzfr hwF ((hapE _ hwF).1) ?_ ?_ hvf hroot hwalk ?_ hW.1 ?_ ?_ hdTab ?_
  · -- no Stage-1 footprint word is the written word
    intro b hb heq
    subst heq
    cases hb with
    | asid hi' hh =>
      exact hT q j hj (Or.inl hqS) (hqe ▸ atAF_asWA hh)
    | pool q' lo hq' hl =>
      exact extFoot_ne_vsA J2.1.ext J2.1.vs.yal (Or.inl hq') (Nat.dvd_of_mod_eq_zero (J2.1.vs.pal q' hq'))
        hl hwF rfl
    | pt t' j' ht' hj' =>
      exact extFoot_ne_vsA J2.1.ext J2.1.vs.yal (Or.inr (Or.inl ht')) (J2.1.vs.al t' ht') hj' hwF rfl
    | high y' j' hy' hj' =>
      exact extFoot_ne_vsA J2.1.ext J2.1.vs.yal (Or.inr (Or.inr ⟨y', hy', rfl⟩))
        (Nat.dvd_of_mod_eq_zero (waWin_modA (J2.1.vs.yal y' hy'))) hj' hwF rfl
  · intro j' hj' heq
    have := (peAF_injA_s hpal hq4 hj' hj (heq.trans hqe)).1
    exact hS2 (this ▸ hqS)
  · -- no unmapped page-table cap names `ptr` after the cap write (`ptOnce`)
    intro y hy a' v' hc
    have hsl' : IsSlotA Z.th sl := hab
    have := J2.1.vsu.ptOnce y hy ptr ⟨a', v', hc⟩ sl hsl' ⟨true, asid1, baseU, F2.1⟩
    subst this
    rw [F2.1] at hc
    cases hc
  · intro w hw hne
    rw [hW.2.2 w hw, if_neg (Ne.symm hne)]
  · rw [hW.2.2 _ hbal, if_pos rfl]
  · refine ⟨rfl, fun q' hq' => ?_⟩
    rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, hslEq⟩ | ⟨r0, j0, hr0, hj0, hluEq, hslEq, -⟩
    · rw [hslEq]
      refine kheap_writeX ?_
      rw [slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi]
      intro e
      have := specPtr_inj e
      subst this
      obtain ⟨_, h1, -⟩ := J2.1.vs.pool q' hq'
      obtain ⟨_, h2, -⟩ := J2.1.ext.s2pt q' ht
      rw [h1] at h2; cases h2
    · rw [hslEq]
      refine kheap_writeX ?_
      intro e
      have e' : specPtr q' = specPtr r0 := e
      have := specPtr_inj e'
      subst this
      obtain ⟨_, h1, -⟩ := J2.1.vs.pool q' hq'
      obtain ⟨_, h2, -⟩ := J2.1.ext.s2root q' hr0
      rw [h1] at h2; cases h2

end arm

end

end Fl4ProofsA64.P3

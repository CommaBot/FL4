/-
P3 (AArch64, E0.5b): **the `n`-fold subframe insertion with the J5 slot** — `insert_subframes_refinesA` (FrSubframeA) with
the carried J5 slot (`J5A.insSubA` per step), `FrLamA` (kept by each insertion: `FrLamA.derivA` over `CapsFromA.of_insA`)
and the slot facts the `JStage3A` arm reads: every slot off the window keeps its cap and revocable bit, each window slot
holds its subframe cap, non-revocable.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.FrSubframeA
import Fl4ProofsA64.P3.Stage3CnInsSubA
import Fl4ProofsA64.P3.Stage3CapDerivA
import Fl4ProofsA64.P3.CapInsSpecQA
import Fl4ProofsA64.P3.DelStepSpecA
import Fl4ProofsA64.P1.S1aSubLoop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The spec slots `insert_subframes` writes: the `count` slots from `first` of the CNode `dest` (E0.5c). -/
def SubDmA (dest : U64) (r first count : Nat) : Fl4SpecA64.CslotPtr → Prop :=
  fun sl => ∃ j < count, sl = (specPtr dest, Fl4SpecA64.natToCref r (first + j))

/-- The caps it writes: unmapped, non-device 4 KiB frame caps. -/
def SubPcA : Fl4SpecA64.Cap → Prop :=
  fun c => ∃ p rr, c = .archObjectCap (.frameCap p rr .armSmallPage false none)

section subframe_j5
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {n : Nat}

set_option maxHeartbeats 8000000 in
/-- **`vspace.insert_subframes` with the J5 slot and `FrLamA`** (module docstring). -/
theorem insert_subframes_j5A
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
    (J50 : J5A st Z H OS s0 σ0 m) (hLam0 : FrLamA st OS s0) (hoff4 : offset.val % 4096 = 0)
    (hS0 : SInvXA σ0 m n) (hdo : ¬ IrqNodeA (L.ksb s) dest) :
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
        J5A st { Z with G := G2 } H OS s2 σ2 m ∧ FrLamA st OS s2 ∧
        (∀ y ∈ OS, (∀ j < count.val, y ≠ cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) →
          capA st s2 y = capA st s0 y ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s2 y = Fl4ProofsA64.P1.W7.R.ST.revA st s0 y) ∧
        (∀ j < count.val, ∀ z : U64, z.val = j * 4096 →
          capA st s2 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) =
            .Frame (wa fp (wa offset z)) .Small vm false false false 0#u64 0#u64 ∧
          Fl4ProofsA64.P1.W7.R.ST.revA st s2 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = false) ∧
        WritesIn st s0 s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
        SubQA (SubDmA dest r first.val count.val) SubPcA σ0 σ2 ∧ SInvXA σ2 m n ∧
        (∀ j < count.val, DerivA (capA st s2 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j)))) (.Frame fp .Large rt false mp e asid va)) ⦄ := by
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
        J5A st { Z with G := G1 } H OS s1 σ1 m ∧ FrLamA st OS s1 ∧
        (∀ y ∈ OS, (∀ j < i.val, y ≠ cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) →
          capA st s1 y = capA st s0 y ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s1 y = Fl4ProofsA64.P1.W7.R.ST.revA st s0 y) ∧
        (∀ j < i.val, ∀ z : U64, z.val = j * 4096 →
          capA st s1 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) =
            .Frame (wa fp (wa offset z)) .Small vm false false false 0#u64 0#u64 ∧
          Fl4ProofsA64.P1.W7.R.ST.revA st s1 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = false) ∧
        WritesIn st s0 s1 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
        SubQA (SubDmA dest r first.val count.val) SubPcA σ0 σ1 ∧ SInvXA σ1 m n ∧
        (∀ j < i.val, DerivA (capA st s1 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j)))) (.Frame fp .Large rt false mp e asid va)))
  · rintro ⟨s1, i⟩ ⟨hi, σ1, G1, hm1, hJ1, hT1, hks1, hcpu1, hnul1, hsrc1, hall1, hJ51, hLam1, hKeep1, hWin1, hWr1, hQ1, hSI1, hDer1⟩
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
        (k := wa offset i1) (by omega)
      try dsimp only at hstep
      have hO := E.sys.ent.os
      have hsOS : cslotAddrA ss ∈ OS := hsub _ (hAs.isSlot hJ1.1.place)
      have hdOS : cslotAddrA sd ∈ OS := hsub _ (hAd.isSlot hJ1.1.place)
      have hcs1 : capA st s1 (cslotAddrA ss) = .Frame fp .Large rt false mp e asid va := hsrc1
      have hss_ne_sd : cslotAddrA ss ≠ cslotAddrA sd := fun e => by rw [e, hdn] at hsrc1; cases hsrc1
      have hk4 : (wa offset i1).val + 4096 ≤ 2 ^ 21 := by omega
      have hfit : fp.val + 2 ^ 21 ≤ 2 ^ 64 := by have : fp.val < 2 ^ 64 := fp.hBounds; omega
      have hki' : (wa offset i1).val = offset.val + i.val * 4096 := hki
      have hkk : (offset.val / 4096 + i.val) * 4096 = (wa offset i1).val := by omega
      have hpk : (wa fp (wa offset i1)).val = fp.val + (offset.val / 4096 + i.val) * 4096 := by rw [hqval, hkk]
      have hkb : (offset.val / 4096 + i.val) * 4096 + 4096 ≤ 2 ^ 21 := by omega
      have hS : Fl4ProofsA64.P1.W7.R.ST.SubA
          (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64) (capA st s1 (cslotAddrA ss)) := by
        rw [hcs1]; exact Fl4ProofsA64.P1.W7.R.ST.subA_large hpk hkb hfit
      have hsF : isFrA (capA st s1 (cslotAddrA ss)) = true := by rw [hcs1]; rfl
      have hcF : isFrA (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64) = true := rfl
      have hsn1 : capA st s1 (cslotAddrA ss) ≠ .Null := by rw [hcs1]; intro h; cases h
      have hsG : cslotAddrA ss ∈ G1.chains.flatten := (hT1.lk.members _).2 ⟨hsOS, hsn1⟩
      have hnN : NxA st s1 (cslotAddrA ss) ≠ 0#u64 → NxA st s1 (cslotAddrA ss) ∈ OS :=
        fun h => ((hT1.lk.members _).1 ((hT1.lk.lkF hO.nz).nxm _ hsG h)).1
      have hno : ∀ x ∈ G1.chains.flatten, physA (capA st s1 x) = true →
          DisjA (capA st s1 x) (capA st s1 (cslotAddrA ss)) ∨
            (isFrA (capA st s1 x) = true ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s1 x = false) ∨
            WithinA (capA st s1 (cslotAddrA ss)) (capA st s1 x) :=
        fun x hx hp => hLam1 (cslotAddrA ss) hsOS fp rt mp e asid va hcs1 x ((hT1.lk.members x).1 hx).1 hp
      obtain ⟨hfnOff, hal1⟩ := subframe_foot_offA E hJ1 hks1 hcpu1
      have hst : ∀ s', WritesIn st s1 s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
          ∀ ii : U64, ii.val < 5376 → L.mem s' (irqStAddrA (L.ksb s1) ii) = L.mem s1 (irqStAddrA (L.ksb s1) ii) :=
        fun s' w ii hi => w.mem_eq (hal1 _ (.irq ii hi)) (hfnOff _ (.irq ii hi))
      have hIns : cdt.insert st s1 (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64)
          (cslotAddrA ss) (cslotAddrA sd) = cdt.insert_with_cap st s1
          (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64) (capA st s1 (cslotAddrA ss))
          (cslotAddrA ss) (cslotAddrA sd) := by
        unfold cdt.insert; rw [capA_eq, bind_ok]
      have hw : CapRt.EncWf (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64) :=
        subframe_encWfA hfpC hfpAl hvm (by omega)
      obtain ⟨s2, hs2, σ2, G2, hGeq, hG2, hm2, hJ2, hT2, hks2, hcpu2, hnul2, hkeep2, hsd2, hwS2, hSS2⟩ := spec_existsA hstep
      have mJ := J5A.insSubA (σ' := σ2) (m := m) (m' := m) hO hJ51 hT1 hsOS hdOS (hAs.isSlot hJ1.1.place)
        (hAd.isSlot hJ1.1.place) hsn1 hdn hdc hw hS hsF hcF hno hst
      rw [← hIns] at mJ
      obtain ⟨s2', hs2', wJ, edJ, hfullJ, ekJ, J52⟩ := spec_existsA mJ
      rw [hs2] at hs2'
      have e1 : s2' = s2 := (okinj hs2').symm
      subst s2'
      have mB := insWC_bitsA hO hsOS hdOS hss_ne_sd rfl hw hnN
      rw [← hIns] at mB
      obtain ⟨s2'', hs2'', hbk, hrd, hfd⟩ := spec_existsA mB
      rw [hs2] at hs2''
      have e2 : s2'' = s2 := (okinj hs2'').symm
      subst s2''
      rw [hs2, bind_ok]
      have hinc : (i + 1#u64) ⦃ i4 => i4.val = i.val + 1 ⦄ := by step as ⟨i4, hi4⟩; omega
      obtain ⟨i4, hi4Ok, hi4Val⟩ := spec_ex_fd hinc
      rw [hi4Ok, bind_ok, WP.spec_ok]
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
      have hslne : ∀ j, j < count.val → j ≠ i.val →
          cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j)) ≠ cslotAddrA sd := fun j hj hji e => by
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
      have hGJ : G2 = ⟨insG (cslotAddrA ss) (cslotAddrA sd) G1.chains, insParA G1.par (cslotAddrA ss) (cslotAddrA sd)
          (isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s1 (cslotAddrA ss)) (capA st s1 (cslotAddrA ss))
            (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64)
            (revFA (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64)
              (capA st s1 (cslotAddrA ss))))⟩ := by
        rw [hGeq]
        unfold insGA
        have hbeq : insBA σ1 ss (absCapA (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64))
            (absCapA (capA st s1 (cslotAddrA ss))) =
            isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s1 (cslotAddrA ss)) (capA st s1 (cslotAddrA ss))
              (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64)
              (revFA (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64)
                (capA st s1 (cslotAddrA ss))) := by
          unfold insBA
          rw [hJ1.1.cdt.orig ss hAs]
          obtain ⟨_, -, hcr⟩ := hJ1.1.st.getAbsA hAs
          rw [hsrc1] at hcr
          have hwfN := subframe_wfA (vm := vm) hcr.1 hvm hk4
          have hsr := subframe_srA (vm := vm) hcr.1 hk4
          have hS' := hS
          rw [hcs1] at hS'
          rw [hcs1]
          exact sbp_eqFrA _ _ _ rfl hcF hsr ((Fl4ProofsA64.P1.W7.R.ST.sraA_frame_iff rfl).2 ⟨hcF, hS'.win, hS'.reg⟩)
            trivial hwfN
        rw [hbeq]
        rfl
      have hxk : capA st s2 (cslotAddrA ss) = capA st s1 (cslotAddrA ss) := by
        rcases hfullJ with e | ⟨p, b, ii, d, i1', h1, h2, -⟩
        · first | exact e | exact e.symm
        · rw [h1] at hsF; simp [isFrA] at hsF
      have hek : ∀ y ∈ OS, y ≠ cslotAddrA sd → capA st s2 y = capA st s1 y := fun y hy hyd => by
        by_cases hys : y = cslotAddrA ss
        · rw [hys]; exact hxk
        · exact ekJ y hy hys hyd
      have hrv : ∀ y ∈ OS, y ≠ cslotAddrA sd →
          Fl4ProofsA64.P1.W7.R.ST.revA st s2 y = Fl4ProofsA64.P1.W7.R.ST.revA st s1 y := fun y hy hyd => (hbk y hy hyd).1
      have hrdf : Fl4ProofsA64.P1.W7.R.ST.revA st s2 (cslotAddrA sd) = false := by rw [hrd]; exact revFA_frame hcF (capA st s1 (cslotAddrA ss))
      have hDsubF : DerivA (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64)
          (.Frame fp .Large rt false mp e asid va) := by
        refine DerivA.sub fp (wa fp (wa offset i1)) .Large rt vm mp e asid va false false 0#u64 0#u64
          (offset.val / 4096 + i.val) hpk ?_
        intro bits hb
        have hb21 : capability.FrameSize.bits .Large = ok 21#u64 := rfl
        rw [hb21] at hb
        have := okinj hb
        subst this
        exact ⟨by simpa using hkb, by simpa using hfit⟩
      have hDsub : DerivA (.Frame (wa fp (wa offset i1)) .Small vm false false false 0#u64 0#u64)
          (capA st s1 (cslotAddrA ss)) := by rw [hcs1]; exact hDsubF
      have FC : CapsFromA st OS s1 s2 :=
        CapsFromA.of_insA hsOS hdOS hDsub hdn edJ hfullJ (fun p b ii d h => by rw [hcs1] at h; cases h) ekJ
          (fun y hy hyd => (hbk y hy hyd).1) (fun _ => hrdf)
      have hLam2 : FrLamA st OS s2 := FrLamA.derivA FC hLam1
      have hKeep2 : ∀ y ∈ OS, (∀ j < i4.val, y ≠ cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) →
          capA st s2 y = capA st s0 y ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s2 y = Fl4ProofsA64.P1.W7.R.ST.revA st s0 y := by
        intro y hy hyj
        have hyd : y ≠ cslotAddrA sd := hyj i.val (by omega)
        rw [hek y hy hyd, hrv y hy hyd]
        exact hKeep1 y hy (fun j hj => hyj j (by omega))
      have hWin2 : ∀ j < i4.val, ∀ z : U64, z.val = j * 4096 →
          capA st s2 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) =
            .Frame (wa fp (wa offset z)) .Small vm false false false 0#u64 0#u64 ∧
          Fl4ProofsA64.P1.W7.R.ST.revA st s2 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))) = false := by
        intro j hj z hz
        by_cases hji : j = i.val
        · subst hji
          have hz1 : z = i1 := UScalar.eq_of_val_eq (by omega)
          subst hz1
          exact ⟨edJ, hrdf⟩
        · have hne := hslne j (by omega) hji
          have hj' : j < i.val := by omega
          obtain ⟨c1, c2⟩ := hWin1 j hj' z hz
          have hAdj : AbsSlotA Z.th (specPtr dest, Fl4SpecA64.natToCref r (first.val + j)) :=
            ⟨dest, rfl, Or.inl (by rw [natToCref_lengthA r _ (by omega)]; exact hth)⟩
          have hOSj := hsub _ (hAdj.isSlot hJ1.1.place)
          exact ⟨by rw [hek _ hOSj hne]; exact c1, by rw [hrv _ hOSj hne]; exact c2⟩
      have hWr2 : WritesIn st s0 s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) := hWr1.trans1 hwS2
      have hQ2 : SubQA (SubDmA dest r first.val count.val) SubPcA σ0 σ2 := by
        obtain ⟨asc, hgs, hceq⟩ := getCap_eqA hJ1.1.st hAs
        obtain ⟨dc, hgd0, -⟩ := getCap_eqA hJ1.1.st hAd
        have hgd : ∀ y ∈ (getCap (Z := Unit) sd σ1).1, y.2 = σ1 := fun y hy => by
          rw [hgd0] at hy; obtain rfl : y = (dc, σ1) := hy; rfl
        have hceq' : absCapA (.Frame fp .Large rt false mp e asid va) = asc := by
          have h := hceq; rw [hsrc1] at h; exact h
        have hmf : maxFreeIndexUpdate asc = asc := by
          rw [← hceq']; first | rfl | simp [absCapA, absFrameE, maxFreeIndexUpdate]
        have hsa : specCapAtA σ1 ss = some asc := getCap_specAtA (by rw [hgs]; exact Set.mem_singleton _)
        exact hQ1.trans (SubQA.ofInsert hgs hgd hm2 hSS2 (absSlot_kheapA hJ1.1.st hAs)
          (absSlot_kheapA hJ1.1.st hAd) hmf hsa ⟨i.val, hiLt, rfl⟩
          ⟨_, _, by first | rfl | simp [absCapA, absFrameE]⟩)
      have hSI2 : SInvXA σ2 m n := by
        have hnode : ¬ IrqNodeA (L.ksb s1) (fl4Ptr sd.1) := by
          show ¬ IrqNodeA (L.ksb s1) (fl4Ptr (specPtr dest))
          rw [hks1, fl4Ptr_specPtr]; exact hdo
        refine SInvXA.capInsert hSI1 (r := ((), σ2)) ?_ hm2
        refine ⟨fun irq hirq e => ?_, fun ⟨irq, hirq, n, g, e⟩ => by cases e⟩
        exact absurd ((specPtr_fl4Ptr _).trans e) (offNode_ofA hJ1.1.irq hnode irq hirq)
      have hDer2 : ∀ j < i4.val, DerivA (capA st s2 (cslotAddrA (specPtr dest, Fl4SpecA64.natToCref r (first.val + j))))
          (.Frame fp .Large rt false mp e asid va) := by
        intro j hj
        by_cases hji : j = i.val
        · subst hji; rw [edJ]; exact hDsubF
        · have hne := hslne j (by omega) hji
          have hj' : j < i.val := by omega
          have hAdj : AbsSlotA Z.th (specPtr dest, Fl4SpecA64.natToCref r (first.val + j)) :=
            ⟨dest, rfl, Or.inl (by rw [natToCref_lengthA r _ (by omega)]; exact hth)⟩
          rw [hek _ (hsub _ (hAdj.isSlot hJ1.1.place)) hne]
          exact hDer1 j hj'
      have J5new : J5A st { Z with G := G2 } H OS s2 σ2 m := by rw [hGJ]; exact J52
      refine ⟨⟨by dsimp only; omega, σ2, G2, ?_, hJ2, hT2, hks2, hcpu2, hnul2, hsrc2, hall2, J5new, hLam2, hKeep2, hWin2, hWr2, hQ2, hSI2, hDer2⟩, by dsimp only; omega⟩
      rw [hzip]
      exact mapMx_appendA _ _ _ hm1 (by
        unfold Fl4Spec.NonDet.mapMx Fl4Spec.NonDet.bind
        exact ⟨((), σ2), hm2, Set.mem_singleton _⟩)
    · rw [if_neg hlt, WP.spec_ok]
      have hieq : i.val = count.val := by have : ¬ (i.val < count.val) := hlt; omega
      rw [hieq] at hm1
      refine ⟨σ1, G1, hm1, hJ1, hT1, hJ51, hLam1, fun y hy hyj => hKeep1 y hy (fun j hj => hyj j (by omega)), fun j hj z hz => hWin1 j (by omega) z hz, hWr1, hQ1, hSI1, fun j hj => hDer1 j (by omega)⟩
  · exact ⟨by change 0 ≤ count.val; omega, σ0, Z.G, Set.mem_singleton _, hJ0, hT0, hks0, hcpu0, hnul0, hsrc0,
      fun j _ hj => hall0 j hj, J50, hLam0, fun y hy _ => ⟨rfl, rfl⟩, fun j hj => absurd hj (by simp), WritesIn.refl s0 _, SubQA.refl σ0, hS0, fun j hj => absurd hj (by simp)⟩


end subframe_j5

end

end Fl4ProofsA64.P3

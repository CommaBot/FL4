/-
P3 (aarch64, A64-P3 Untyped W5): **the level-0 words of a Retype's new `HighVSpace`s**: the table descriptor at 511,
zeros below 256, and the empty level-1 table.

* `UtHighZW`: those words of every window.
* **`utRetype_highWordsA`**: after a non-reset RAM Retype of `HighVSpace`s from `CrtP`, they hold in every new object
  (`utRetype_frameA`'s creation loop with the words carried; one object by `ut_highVSpaceA`).

Named premises:
* [P] `hK`, `hK0`: FL4's `kernel_ttbr1_entry` at every arch state, zero below 256.
* [J] `hk`: the window starts in the kernel window.

New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtRtFrameA
import Fl4ProofsA64.P3.UtRetVcpuA
import Fl4ProofsA64.P3.UtVsObjA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- The level-0 words and the (zero) level-1 words of every window. -/
def UtHighZW (st : machine.Store S) [L : LawfulStore st] (aligned z : U64) (len : Nat) (s : S) : Prop :=
  ∀ l, l < len →
    (dBitA (L.mem s (peAF (bjA aligned z l) 511#u64)) 0 = true ∧
      dBitA (L.mem s (peAF (bjA aligned z l) 511#u64)) 1 = true ∧
      dTabA (L.mem s (peAF (bjA aligned z l) 511#u64)) = wa (bjA aligned z l) 4096#u64) ∧
    (∀ i : U64, i.val < 256 → L.mem s (peAF (bjA aligned z l) i) = 0#u64) ∧
    ∀ i : U64, i.val < 512 → L.mem s (peAF (wa (bjA aligned z l) 4096#u64) i) = 0#u64

set_option maxHeartbeats 4000000 in
/-- **A new `HighVSpace`'s level-0 words** (module docstring). -/
theorem utRetype_highWordsA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (hn1 : nt.val = 14) (hal4 : aligned.val % 4096 = 0)
    (hk : 18446603336221196288 ≤ aligned.val) {k : U64 → U64}
    (hK : ∀ (a : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      UtHighZW st aligned (zA nt.val us) win.val r.2.1 ⦄ := by
  obtain ⟨-, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨-, -, hV1, hUZ1, -⟩ := hSA
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  have hM := hT.lk
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  have hs0 : capA st s1 slot ≠ .Null := by rw [C.cap]; exact fun h => by cases h
  have hsn : ∀ j, j < win.val → slot ≠ djA dest off j := fun j hj e => hs0 (by rw [e]; exact C.dn j hj)
  have hz13 : (zA nt.val us).val = 13 := by rw [hn1]; exact zA_14 us
  have hX : 2 ^ (zA nt.val us).val = 8192 := by rw [hz13]; norm_num
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
  have hwf : ∀ j, j < win.val → CapRt.EncWf (newCapA nt.val (bjA aligned (zA nt.val us) j) us false) := fun j hj =>
    newCapA_encWf _ _ _ _ (hcan j hj) C.hus
  have hdn1 : ∀ s', RtSrc st s1 slot p sb false aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) s' →
      ∀ j, j < win.val → capA st s' (djA dest off j) = .Null := fun s' h1 j hj => by
    obtain ⟨-, -, -, hc1, -, -⟩ := h1.facts C.os C.src
    rw [hc1 _ (C.dO j hj) (fun e => hsn j hj e.symm)]; exact C.dn j hj
  have hbj : ∀ l, l < win.val → (bjA aligned (zA nt.val us) l).val = aligned.val + l * 8192 ∧
      aligned.val + l * 8192 + 8192 ≤ p.val + 2 ^ sb.val ∧ p.val + fi1.val ≤ aligned.val + l * 8192 := by
    intro l hl
    have h1 : (l + 1) * 8192 ≤ win.val * 8192 := Nat.mul_le_mul_right _ hl
    have hAw' := hAw
    rw [hX] at hAw'
    have hfit' := hfit
    rw [hX] at hfit'
    have := bjA_val (base := aligned) (z := zA nt.val us) (j := l) (by rw [hX]; omega)
    rw [hX] at this
    exact ⟨this, by omega, by omega⟩
  have hf8 : ∀ l, l < win.val → (bjA aligned (zA nt.val us) l).val + 8192 ≤ 2 ^ 64 := by
    intro l hl
    have h1 : (l + 1) * 8192 ≤ win.val * 8192 := Nat.mul_le_mul_right _ hl
    have := hfit
    rw [hX] at this
    rw [(hbj l hl).1]; omega
  have pv : ∀ l, l < win.val → ∀ i : U64, i.val < 512 →
      (peAF (bjA aligned (zA nt.val us) l) i).val = aligned.val + l * 8192 + 8 * i.val := by
    intro l hl i hi
    have := hf8 l hl
    rw [peAF_valA (by omega) hi, (hbj l hl).1]
  -- a write of `OS` slot words keeps the carried words
  have inOS : ∀ (l : Nat), l < win.val → ∀ i : U64, i.val < 512 →
      Aligned (peAF (bjA aligned (zA nt.val us) l) i) ∧ ¬ InOS OS1 (peAF (bjA aligned (zA nt.val us) l) i) := by
    intro l hl i hi
    have e := pv l hl i hi
    refine ⟨by show _ % 8 = 0; rw [e]; omega, fun ⟨y, hy, g1, g2⟩ => ?_⟩
    have := (hbj l hl).2.1
    have := (hbj l hl).2.2
    have nw : ¬ W7.CapW H1.tcbs H1.omega Sg (peAF (bjA aligned (zA nt.val us) l) i) :=
      in_free_not_capw C.heap hV1 C.src C.cap (by rw [e]; omega) (by rw [e]; omega)
    have al0 := C.os.al0 hy
    unfold Aligned at al0
    obtain ⟨d, hd⟩ : ∃ d : U64, d.val = (peAF (bjA aligned (zA nt.val us) l) i).val - y.val :=
      ⟨⟨BitVec.ofNat 64 ((peAF (bjA aligned (zA nt.val us) l) i).val - y.val)⟩, by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩
    have d8 : d.val % 8 = 0 := by
      rw [e] at g1 hd
      omega
    have ey : wa y d = peAF (bjA aligned (zA nt.val us) l) i := by
      apply UScalar.eq_of_val_eq
      rw [wa_valP, hd]
      rw [Nat.mod_eq_of_lt (by have := (peAF (bjA aligned (zA nt.val us) l) i).hBounds; simp at this; omega)]
      omega
    exact nw (ey ▸ C.os.cw hy (k := d) (by rw [hd]; omega) d8)
  have pv1 : ∀ l, l < win.val → ∀ i : U64, i.val < 512 →
      (peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i).val = aligned.val + l * 8192 + 4096 + 8 * i.val := by
    intro l hl i hi
    have hf := hf8 l hl
    have l1 : (wa (bjA aligned (zA nt.val us) l) 4096#u64).val = aligned.val + l * 8192 + 4096 := by
      rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl, (hbj l hl).1]
      refine Nat.mod_eq_of_lt ?_
      rw [(hbj l hl).1] at hf
      omega
    rw [peAF_valA (by rw [l1]; rw [(hbj l hl).1] at hf; omega) hi, l1]
  have inOS1 : ∀ (l : Nat), l < win.val → ∀ i : U64, i.val < 512 →
      Aligned (peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i) ∧
        ¬ InOS OS1 (peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i) := by
    intro l hl i hi
    have e := pv1 l hl i hi
    refine ⟨by show _ % 8 = 0; rw [e]; omega, fun ⟨y, hy, g1, g2⟩ => ?_⟩
    have := (hbj l hl).2.1
    have := (hbj l hl).2.2
    have nw : ¬ W7.CapW H1.tcbs H1.omega Sg (peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i) :=
      in_free_not_capw C.heap hV1 C.src C.cap (by rw [e]; omega) (by rw [e]; omega)
    have al0 := C.os.al0 hy
    unfold Aligned at al0
    obtain ⟨d, hd⟩ : ∃ d : U64, d.val = (peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i).val - y.val :=
      ⟨⟨BitVec.ofNat 64 ((peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i).val - y.val)⟩, by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩
    have d8 : d.val % 8 = 0 := by
      rw [e] at g1 hd
      omega
    have ey : wa y d = peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i := by
      apply UScalar.eq_of_val_eq
      rw [wa_valP, hd]
      rw [Nat.mod_eq_of_lt (by
        have := (peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i).hBounds; simp at this; omega)]
      omega
    exact nw (ey ▸ C.os.cw hy (k := d) (by rw [hd]; omega) d8)
  let V : S → Nat → Prop := fun s' j => j ≤ win.val ∧ UtHighZW st aligned (zA nt.val us) j s'
  have keepOS : ∀ (s s' : S) (j : Nat), WritesIn st s s' (InOS OS1) → V s j → V s' j := by
    intro s s' j w h
    refine ⟨h.1, fun l hlj => ?_⟩
    have hl : l < win.val := lt_of_lt_of_le hlj h.1
    have m : ∀ i : U64, i.val < 512 → L.mem s' (peAF (bjA aligned (zA nt.val us) l) i) =
        L.mem s (peAF (bjA aligned (zA nt.val us) l) i) := fun i hi =>
      w.mem_eq (inOS l hl i hi).1 (inOS l hl i hi).2
    obtain ⟨g1, g2, g3⟩ := h.2 l hlj
    refine ⟨?_, fun i hi => by rw [m i (by omega)]; exact g2 i hi,
      fun i hi => by rw [w.mem_eq (inOS1 l hl i hi).1 (inOS1 l hl i hi).2]; exact g3 i hi⟩
    rw [m 511#u64 (by simp)]
    exact g1
  refine WP.spec_mono (untyped.retype.genJK ar a1 C.cap nt us dest off win aligned false C.hn C.hz hfit
    (J := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned (zA nt.val us) j) us false) s'' i ∧
      ZTc st H1 s1 aligned (zA nt.val us) win.val s'' i ∧ V s'' i)
    (K := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned (zA nt.val us) j) us false) s'' i ∧
      ZTc st H1 s1 aligned (zA nt.val us) win.val s'' (i + 1) ∧ V s'' (i + 1))
    (fun _ _ s' a' j hj h => ?_) (fun s' h1 s'' i hi h => ?_) (fun s' h1 => ?_)) ?_
  · obtain ⟨hL, hZ, hVs⟩ := h
    have P1s := create_object.hCOZ (ar := ar) hA C.heap C.os hV1 C.src C.cap nt us win aligned false C.hn
      (fun h => by cases h) hal hA0 hAw hpf hnA C.nc (hnF slot C.src p sb fi1 C.cap) s' a' j hj hZ
    obtain ⟨-, hzero, -⟩ := id hZ
    have hb := hbj j hj
    have al : (bjA aligned (zA nt.val us) j).val % 4096 = 0 := by rw [hb.1]; omega
    have hf := hf8 j hj
    -- a word of window `j` is zero before its creation
    have wz : ∀ w : U64, Aligned w → aligned.val + j * 8192 ≤ w.val → w.val < aligned.val + j * 8192 + 8192 →
        L.mem s' w = 0#u64 := by
      intro w al g1 g2
      have h1 : (j + 1) * 8192 ≤ win.val * 8192 := Nat.mul_le_mul_right _ hj
      generalize 2 ^ (zA nt.val us).val = X at hzero hX
      subst hX
      exact hzero w al g1 (by omega)
    have l1 : (wa (bjA aligned (zA nt.val us) j) 4096#u64).val = aligned.val + j * 8192 + 4096 := by
      rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl, hb.1]
      refine Nat.mod_eq_of_lt ?_
      rw [hb.1] at hf
      omega
    have z0 : ∀ i : U64, i.val < 512 → L.mem s' (peAF (bjA aligned (zA nt.val us) j) i) = 0#u64 := by
      intro i hi
      have e := pv j hj i hi
      exact wz _ (inOS j hj i hi).1 (by omega) (by omega)
    have z1 : ∀ i : U64, i.val < 512 →
        L.mem s' (peAF (wa (bjA aligned (zA nt.val us) j) 4096#u64) i) = 0#u64 := by
      intro i hi
      have e : (peAF (wa (bjA aligned (zA nt.val us) j) 4096#u64) i).val = aligned.val + j * 8192 + 4096 + 8 * i.val := by
        rw [peAF_valA (by rw [l1]; rw [hb.1] at hf; omega) hi, l1]
      exact wz _ (by show _ % 8 = 0; rw [e]; omega) (by omega) (by omega)
    have M := ut_highVSpaceA (st := st) ar s' a' nt (bjA aligned (zA nt.val us) j) us false k hn1 al
      (by rw [hb.1]; omega) hf z0 z1 (hK a') hK0
    refine WP.spec_mono (spec_andA P1s M) ?_
    rintro r ⟨⟨hc, hk', hZ'⟩, -, -, hw, -, q0, q511, q1, -⟩
    refine ⟨hc, hL.keep C.os (fun l hl => C.dO l (by omega)) hk', hZ', hj, fun l hlj => ?_⟩
    have hl : l < win.val := lt_of_lt_of_le hlj hj
    by_cases e : l = j
    · subst e
      exact ⟨q511, q0, q1⟩
    · have m : ∀ i : U64, i.val < 512 → L.mem r.2.1 (peAF (bjA aligned (zA nt.val us) l) i) =
          L.mem s' (peAF (bjA aligned (zA nt.val us) l) i) := by
        intro i hi
        refine hw.mem_eq (inOS l hl i hi).1 ?_
        unfold W7.R.ST.InWin
        rw [pv l hl i hi, hb.1]
        rcases Nat.lt_or_ge l j with g | g
        · have : (l + 1) * 8192 ≤ j * 8192 := Nat.mul_le_mul_right _ g
          omega
        · have : (j + 1) * 8192 ≤ l * 8192 := Nat.mul_le_mul_right _ (by omega)
          omega
      have m1 : ∀ i : U64, i.val < 512 → L.mem r.2.1 (peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i) =
          L.mem s' (peAF (wa (bjA aligned (zA nt.val us) l) 4096#u64) i) := by
        intro i hi
        refine hw.mem_eq (inOS1 l hl i hi).1 ?_
        unfold W7.R.ST.InWin
        rw [pv1 l hl i hi, hb.1]
        rcases Nat.lt_or_ge l j with g | g
        · have : (l + 1) * 8192 ≤ j * 8192 := Nat.mul_le_mul_right _ g
          omega
        · have : (j + 1) * 8192 ≤ l * 8192 := Nat.mul_le_mul_right _ (by omega)
          omega
      obtain ⟨g1, g2, g3⟩ := hVs.2 l (by omega)
      refine ⟨?_, fun i hi => by rw [m i (by omega)]; exact g2 i hi, fun i hi => by rw [m1 i hi]; exact g3 i hi⟩
      rw [m 511#u64 (by simp)]
      exact g1
  · -- one insert
    have hnx : NxA st s'' slot ≠ 0#u64 → NxA st s'' slot ∈ OS1 := (MdbLk.nxG C.os h.1.1 h.1.2.2.1).2
    refine WP.spec_mono (WP.spec_and
      (UtLoopA.step C.os hi h.1 C.dO (hdn1 s' h1) C.dc hinj hsn hwf (fun j _ => newCapA_ne _ _ _ _))
      (WP.spec_and
        (cdt.insert_new_cap.zqW (Zq := fun s j => ZTc st H1 s1 aligned (zA nt.val us) win.val s j) C.os
          (fun _ _ _ h w => ZTc.capw C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc h w)
          (C.dO i hi) (MdbLk.nxG C.os h.1.1 h.1.2.2.1) h.2.1)
        (utInsert_inOSA C.os C.src (C.dO i hi) hnx))) ?_
    rintro r ⟨hl, hz, hw⟩
    exact ⟨hl, hz, keepOS _ _ _ hw h.2.2⟩
  · -- the source rewritten
    obtain ⟨-, -, -, -, -, hW⟩ := h1.facts C.os C.src
    have L0 := h1.lk C.os C.src hM hs0
    have hsG : slot ∈ G.flatten := (hM.members slot).2 ⟨C.src, hs0⟩
    refine ⟨⟨L0, by rw [utPA_zero]; exact hT.tree, hsG, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun y x => ?_, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
      ZTc.start C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc hUZ1 C.hd hW,
      Nat.zero_le _, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    rw [utPA_zero]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  rintro r ⟨-, s', -, -, -, hV⟩
  exact hV.2

end

end

end Fl4ProofsA64.P3

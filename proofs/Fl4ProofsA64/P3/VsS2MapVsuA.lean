/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, G): **`VsUniqA` after a Stage-2 `ARMPageTableMap`** (`linkVsuS2A`):
`VsUniqA.of_linkS2` at the descriptor write after the cap write, with the arm's facts, plus the ASID-specific root fact of
`vspace_for_asid` (`s2RootOfAsidA_of_vspaceForAsid`). The uniqueness of the unmapped cap (`hOutU`) is an input. No
premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqLinkS2A
import Fl4ProofsA64.P3.VsFindA
import Fl4ProofsA64.P3.VsPtMapVsuA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section s2root
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

theorem s2RootOfAsidA_of_vspaceForAsid {mem : U64 → U64} {ksb : U64}
    (hR : VsRelA Pp Tb Lv X Y mem ksb σ) {asid : U64} {r : U64} (hr : r ∈ X)
    (hv : Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = some (specPtr r)) :
    S2RootOfAsidA Pp X σ asid r := by
  generalize ha : asidOfA asid = a at hv
  have haEq0 : a = BitVec.ofNat 16 asid.val := ha.symm
  have ha0 : 0 < a := by
    by_contra hle
    unfold Fl4SpecA64.vspaceForAsid Fl4Spec.Lookup.oassert at hv
    rw [ite_eq_right_iff.mpr (fun h => absurd h hle)] at hv; cases hv
  rw [vspaceForAsid_posA ha0] at hv
  unfold specVsA at hv
  cases htab : σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf a) with
  | none => simp [htab] at hv
  | some pref =>
    cases hpo : Fl4SpecA64.asidPoolsOf σ pref with
    | none => simp [htab, hpo] at hv
    | some f =>
      cases hfe : f (Fl4SpecA64.asidLowBitsOf a) with
      | none => simp [htab, hpo, hfe] at hv
      | some ent =>
        simp only [htab, hpo, hfe, Option.bind, Option.some.injEq] at hv
        have ha16 : a.toNat < 65536 := by
          have := a.isLt; simpa [Fl4SpecA64.asidRepLen, Fl4SpecA64.asidLen] using this
        have haEq : BitVec.ofNat 16 a.toNat = a := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha16]
        let hi : U64 := ⟨BitVec.ofNat 64 (a.toNat / 512)⟩
        have hiv : hi.val = a.toNat / 512 := by
          show (BitVec.ofNat 64 (a.toNat / 512)).toNat = _; rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)
        have hhi : hi.val < 128 := by omega
        have htabR := hR.table hi hhi
        rw [hiv, ← asidHi_eqA ha16, haEq, htab] at htabR
        have hpne : mem (atAF ksb hi) ≠ 0#u64 := by
          intro hz; rw [hz, optPtrA_zero] at htabR; cases htabR
        rw [optPtrA_ne hpne] at htabR
        have hpref : pref = specPtr (mem (atAF ksb hi)) := Option.some.inj htabR
        subst hpref
        have hP : mem (atAF ksb hi) ∈ Pp := hR.tmem hi hhi hpne
        obtain ⟨f0, hkh0, -⟩ := hR.pool _ hP
        rw [asidPoolsOf_eqA hkh0] at hpo
        obtain rfl := Option.some.inj hpo
        cases ent with
        | asidPoolVSpace v =>
          change v = specPtr r at hv
          subst hv
          subst haEq0
          exact ⟨hr, _, f0, ha0, hP, htab, hkh0, hfe⟩


end s2root

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {s s2 s3 : S} {a : A}
  {σ σ2 σ3 : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem linkVsuS2A {tcbs : Set U64} {n : Nat}
    (hapV : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → ¬ InOS OS b ∧ ∀ t ∈ tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val)
    (hapE : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → ¬ InOS OS b ∧ ∀ t ∈ tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val)
    (hfr : ∀ b, Aligned b → ¬ InOS OS b → (∀ t ∈ tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val) → L.mem s2 b = L.mem s b)
    (J2 : JAtZAX (L := L) AR Z s2 a σ2 m) (hks2 : L.ksb s2 = L.ksb s)
    (hfa : ∀ w, FootA (L := L) Z s2 w → Aligned w)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {Ω T Sg : Set U64} (hO : OSOK T Ω Sg OS)
    {sl : U64} {ptr asid1 base : U64}
    (F2 : SlotFrA (L := L) OS sl (.PageTable ptr true asid1 base) s s2)
    (hPC : PtCapInA Z (L.mem s)) (hnt : ptr ∉ Z.S1) (hnt2 : ptr ∉ Z.T2) (hpal : ptr.val % 4096 = 0)
    (hinv : ∀ i : U64, i.val < 512 → dBitA (L.mem s (peAF ptr i)) 0 = false)
    (hzfr : ∀ i : U64, i.val < 512 → L.mem s2 (peAF ptr i) = L.mem s (peAF ptr i))
    {w0 : U64} (hw0F : ExtFootE Z.X Z.Y Z.T2 w0) (hbOS : ¬ InOS OS w0)
    (hwV : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → b ≠ w0)
    (hwptr : ∀ j : U64, j.val < 512 → peAF ptr j ≠ w0)
    (hold : dBitA (L.mem s w0) 0 = false)
    {r : U64} (hroot : S2RootOfAsidA Z.Pp Z.X σ2 asid1 r)
    (hwalk : WalkSlotA (· ∈ Z.T2) (L.mem s) base r Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w0)
    (hOutU : ∀ y, IsSlotA Z.th y → ∀ a' v' : U64, capAtA (L.mem s2) y = .PageTable ptr false a' v' → False)
    {v : U64} (hks3 : L.ksb s3 = L.ksb s2)
    (hm3 : ∀ w, Aligned w → w ≠ w0 → L.mem s3 w = L.mem s2 w)
    (hv : L.mem s3 w0 = v) (hdv : dTabA v = ptr)
    (hP : PoolKeepA Z.Pp σ2 σ3) :
    VsUniqA Z.th Z.Pp Z.S1 Z.X Z.Y (insert ptr Z.T2) (Function.update Z.Sh2 ptr n) (L.mem s3) (L.ksb s3) σ3 := by
  have hmemE : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s2 b = L.mem s b := fun b hb =>
    hfr b (hfa b (.nslot b (.ext b hb))) (hapE b hb).1 (hapE b hb).2
  have hOSK : OSKeep st OS s2 s3 := osKeep_tabWriteA hO hbOS hm3
  have hbal : Aligned w0 := hfa w0 (.nslot w0 (.ext w0 hw0F))
  have hold2 : (L.mem s2 w0 &&& 3#u64) ≠ 3#u64 := by
    rw [hmemE w0 hw0F]
    intro h
    have := ((and3_bits_sh _).1 h).1
    rw [hold] at this; cases this
  rw [hks3]
  refine J2.1.vsu.of_linkS2 J2.1.ext (asid := asid1) (va := base) (n := n) ?_ hnt
    (fun b hb hne => hm3 b (hfa b (.nslot b (.ext b hb))) hne) ?_ hP hold2 (by rw [hv]; exact hdv) ?_ ?_ ?_ ?_ ?_
  · exact hnt2
  · intro b hb
    have hb' : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b := by rw [← hks2]; exact hb
    exact hm3 b (hfa b (.nslot b (.vs b hb))) (hwV b hb')
  · intro j hj h
    rw [hm3 _ (peAF_alignedA hpal hj) (hwptr j hj), hzfr j hj] at h
    have := ((and3_bits_sh _).1 h).1
    rw [hinv j hj] at this; cases this
  · obtain ⟨hr, p, f, ha0, hp, htab, hkh, hf⟩ := hroot
    refine ⟨r, ⟨hr, p, f, ha0, hp, htab, hkh, hf⟩, ?_⟩
    refine hwalk.of_mem' ?_
    rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨ht', rfl⟩)
    · exact hmemE _ (rootFootE hr (J2.1.ext.xal _ hr)
        (Nat.lt_of_lt_of_le (walkIdx_lt base sh' _ (Nat.succ_pos _) (Nat.le_trans s2Top1k (by norm_num))) s2Top1k))
    · exact hmemE _ (.s2pt t' _ ht' (walkIdx_lt base sh' 512 (by norm_num) (by norm_num)))
  · intro y hy
    rw [capAtA_eq, capAtA_eq]
    exact hOSK.capA (hsub y hy)
  · intro y hy a' v' hc
    by_cases e : y = sl
    · subst e
      rw [F2.1] at hc
      cases hc; exact ⟨rfl, rfl⟩
    · rw [(F2.2 y (hsub y hy)).1 e] at hc
      rcases hPC y hy ptr a' v' hc with h | h
      · exact absurd h.1 hnt
      · exact absurd h hnt2
  · exact hOutU

end

end Fl4ProofsA64.P3

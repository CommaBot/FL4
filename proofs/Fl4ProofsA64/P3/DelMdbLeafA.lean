/-
P3 (AArch64, delete hooks E4; Architect Option H): **the MDB words across the loop's `empty_slot`**, exported for the
twin hook hypotheses (`P3/DelStepMdbA`'s `EmpMdbA`):

* **`empty_slot_fbA`**: `MDB_FIRST_BADGED` (bit 49) of every other `OS` slot is kept, but `x`'s successor takes the
  `or` with `x`'s;
* **`empty_slot_mdbWA`**: `EmpMdbA`, from it, A64 P1's `cdt.empty_slot.rvb` (bit 48) and `cdt.empty_slot.mdbFL` (the
  links).

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelStepMdbA
import Fl4ProofsA64.P1.MdbEmpty
import Fl4ProofsA64.P1.MdbTreeU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {T Ω Sg OS : Set U64}

theorem fb_of_bitA {s s' : S} {y : U64} (h : L.mem s' (wa y 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB = L.mem s (wa y 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) :
    fbA st s' y = fbA st s y := by
  unfold fbA; rw [h]

theorem revA_congr_bitA {s s' : S} {y : U64}
    (h : L.mem s' (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB) : Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y := by
  unfold Fl4ProofsA64.P1.W7.R.ST.revA; unfold RVB at h; rw [h]

theorem fb_setA (w : U64) : ((((w &&& ~~~ Fl4ProofsA64.P1.W7.R.ST.FB) ||| Fl4ProofsA64.P1.W7.R.ST.FB) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) = true := by
  have e : ((w &&& ~~~ Fl4ProofsA64.P1.W7.R.ST.FB) ||| Fl4ProofsA64.P1.W7.R.ST.FB) &&& Fl4ProofsA64.P1.W7.R.ST.FB = Fl4ProofsA64.P1.W7.R.ST.FB := by
    rw [UScalar.eq_equiv_bv_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not]
    cases w.bv.getLsbD i <;> cases (Fl4ProofsA64.P1.W7.R.ST.FB : U64).bv.getLsbD i <;> simp
  rw [e]; rfl

theorem fb_clrA (w : U64) : ((((w &&& ~~~ Fl4ProofsA64.P1.W7.R.ST.FB) ||| 0#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) = false := by
  have e : ((w &&& ~~~ Fl4ProofsA64.P1.W7.R.ST.FB) ||| 0#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB = 0#u64 := by
    rw [UScalar.eq_equiv_bv_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i
    have z : (0#u64 : U64).bv.getLsbD i = false := by
      have : (0#u64 : U64).bv = 0#64 := rfl
      rw [this]; simp
    simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not, z]
    cases w.bv.getLsbD i <;> cases (Fl4ProofsA64.P1.W7.R.ST.FB : U64).bv.getLsbD i <;> simp
  rw [e]; rfl

set_option maxHeartbeats 2000000 in
/-- **`empty_slot` and bit 49** (module docstring). -/
theorem empty_slot_fbA (hO : OSOK T Ω Sg OS) {s : S} {a : A} {x : U64} (hx : x ∈ OS)
    {cl : capability.Cap} {Pw : U64 → Prop} (hpw : ∀ b, Pw b → ¬ InOS OS b)
    (hpcd : ∀ (s1 : S) (a1 : A), L.ksb s1 = L.ksb s →
      objects.post_cap_deletion st ar s1 a1 cl ⦃ r => WritesIn st s1 r.1 Pw ⦄)
    (hn : capA st s x ≠ .Null)
    (hpP : L.mem s (wa x 16#u64) ≠ 0#u64 → L.mem s (wa x 16#u64) ∈ OS)
    (hnN : NxA st s x ≠ 0#u64 → NxA st s x ∈ OS) :
    cdt.empty_slot st ar s a x cl ⦃ r => ∀ y ∈ OS, y ≠ x →
      fbA st r.1 y = if NxA st s x ≠ 0#u64 ∧ y = NxA st s x then (fbA st s y || fbA st s x)
        else fbA st s y ⦄ := by
  unfold cdt.empty_slot
  rw [capA_eq, bind_ok]
  rw [is_null_f hn, bind_ok, if_neg (by simp)]
  rw [slot_prev_eq, bind_ok, next_eq, bind_ok, slot_fb_eqA, bind_ok]
  simp only [obj.Slot.is_null, bind_ok]
  refine WP.spec_bind (Pₘ := fun s1 => (∀ y ∈ OS, L.mem s1 (wa y 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB = L.mem s (wa y 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) ∧
      L.ksb s1 = L.ksb s) ?_ fun s1 h1 => ?_
  · split
    · exact (WP.spec_ok _).2 ⟨fun _ _ => rfl, rfl⟩
    · rename_i hp0
      have hP0 : L.mem s (wa x 16#u64) ≠ 0#u64 := by simpa using hp0
      rw [set_next_eq, WP.spec_ok]
      refine ⟨fun y hy => ?_, L.ksb_wr _ _ _⟩
      by_cases e : y = L.mem s (wa x 16#u64)
      · rw [e, w24_self hO s (hpP hP0), ptr_bits _ _ _ _ fbc1]
      · rw [w24_wr24 hO s (hpP hP0) hy e]
  obtain ⟨b1, k1⟩ := h1
  refine WP.spec_bind (Pₘ := fun s2 => (∀ y ∈ OS, fbA st s2 y =
        if NxA st s x ≠ 0#u64 ∧ y = NxA st s x then (fbA st s y || fbA st s x) else fbA st s y) ∧
      L.ksb s2 = L.ksb s) ?_ fun s2 h2 => ?_
  · split
    · rename_i hn0
      have hN0 : NxA st s x = 0#u64 := by simpa using hn0
      refine (WP.spec_ok _).2 ⟨fun y hy => ?_, k1⟩
      rw [if_neg (fun h => h.1 hN0)]
      exact fb_of_bitA (b1 y hy)
    · rename_i hn0
      have hN0 : NxA st s x ≠ 0#u64 := by simpa using hn0
      have hNO := hnN hN0
      rw [set_prev_eq, bind_ok, slot_fb_eqA, bind_ok]
      have e3 : fbA st (L.wr s1 (wa (NxA st s x) 16#u64) (L.mem s (wa x 16#u64))) (NxA st s x) =
          fbA st s (NxA st s x) := fb_of_bitA (by rw [w24_wr16 hO s1 hNO hNO]; exact b1 _ hNO)
      have key : ∀ (v : U64) (b : Bool), (v = Fl4ProofsA64.P1.W7.R.ST.FB ∨ v = 0#u64) →
          (∀ w : U64, ((((w &&& ~~~ Fl4ProofsA64.P1.W7.R.ST.FB) ||| v) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) = b) →
          b = (fbA st s (NxA st s x) || fbA st s x) →
          let s3 := L.wr s1 (wa (NxA st s x) 16#u64) (L.mem s (wa x 16#u64))
          let s2 := L.wr s3 (wa (NxA st s x) 24#u64) ((L.mem s3 (wa (NxA st s x) 24#u64) &&& ~~~ Fl4ProofsA64.P1.W7.R.ST.FB) ||| v)
          (∀ y ∈ OS, fbA st s2 y =
            if NxA st s x ≠ 0#u64 ∧ y = NxA st s x then (fbA st s y || fbA st s x) else fbA st s y) ∧
          L.ksb s2 = L.ksb s := by
        intro v b hv hb hbe
        refine ⟨fun y hy => ?_, by simp only [L.ksb_wr]; exact k1⟩
        by_cases e : y = NxA st s x
        · rw [if_pos ⟨hN0, e⟩, e]
          unfold fbA at hbe ⊢
          rw [w24_self hO _ hNO, hb, hbe]
        · rw [if_neg (fun h => e h.2)]
          exact fb_of_bitA (by rw [w24_wr24 hO _ hNO hy e, w24_wr16 hO s1 hNO hy]; exact b1 y hy)
      by_cases hnf : fbA st (L.wr s1 (wa (NxA st s x) 16#u64) (L.mem s (wa x 16#u64))) (NxA st s x) = true
      · rw [if_pos hnf, set_fb_eq_t]
        exact (WP.spec_ok _).2 (key Fl4ProofsA64.P1.W7.R.ST.FB true (Or.inl rfl) fb_setA (by rw [← e3, hnf]; rfl))
      · rw [if_neg hnf]
        have hnf' : fbA st s (NxA st s x) = false := by rw [← e3]; simpa using hnf
        have run : ∀ (v : U64) (c : Bool), fbA st s x = c → v = (if c then Fl4ProofsA64.P1.W7.R.ST.FB else 0#u64) →
            obj.Slot.set_first_badged st (NxA st s x)
              (L.wr s1 (wa (NxA st s x) 16#u64) (L.mem s (wa x 16#u64))) (fbA st s x) =
            ok (L.wr (L.wr s1 (wa (NxA st s x) 16#u64) (L.mem s (wa x 16#u64))) (wa (NxA st s x) 24#u64)
              ((L.mem (L.wr s1 (wa (NxA st s x) 16#u64) (L.mem s (wa x 16#u64))) (wa (NxA st s x) 24#u64) &&&
                ~~~ Fl4ProofsA64.P1.W7.R.ST.FB) ||| v)) := fun v c e ev => by
          rw [e, ev]
          cases c
          · exact set_fb_eq_f _ _
          · exact set_fb_eq_t _ _
        by_cases hf : fbA st s x = true
        · rw [run Fl4ProofsA64.P1.W7.R.ST.FB true hf rfl]
          exact (WP.spec_ok _).2 (key Fl4ProofsA64.P1.W7.R.ST.FB true (Or.inl rfl) fb_setA (by rw [hf, hnf']; rfl))
        · have hf' : fbA st s x = false := by simpa using hf
          rw [run 0#u64 false hf' rfl]
          exact (WP.spec_ok _).2 (key 0#u64 false (Or.inr rfl) fb_clrA (by rw [hf', hnf']; rfl))
  obtain ⟨b2, k2⟩ := h2
  rw [clear_eq, bind_ok]
  refine WP.spec_mono (hpcd _ a (by simp only [L.ksb_wr]; exact k2)) fun r hr => ?_
  intro y hy hne
  have kx : SK st s2
      (L.wr (L.wr (L.wr (L.wr s2 x 0#u64) (wa x 8#u64) 0#u64) (wa x 16#u64) 0#u64) (wa x 24#u64) 0#u64) y :=
    (((SK.wr0 hO s2 hx hy hne _).trans (SK.wr hO _ hx hy hne (by simp) (by simp) _)).trans
      (SK.wr hO _ hx hy hne (by simp) (by simp) _)).trans (SK.wr hO _ hx hy hne (by simp) (by simp) _)
  rw [fb_of_bitA (st := st) (s := s2) (s' := r.1) (y := y) (by rw [(SK.of_w hO hr hpw hy).2.2.2, kx.2.2.2])]
  exact b2 y hy

/-- **`EmpMdbA` along `empty_slot`** (module docstring). -/
theorem empty_slot_mdbWA (hO : OSOK T Ω Sg OS) (h0 : ∀ y ∈ OS, y ≠ 0#u64) {G : List (List U64)} {s : S}
    (hM : MdbLk st OS G s) (hRO : RngOneA64 st G s) (hK : KindA st OS s) {a : A} {x : U64} (hx : x ∈ OS)
    {cl : capability.Cap} {Pw : U64 → Prop} (hpw : ∀ b, Pw b → ¬ InOS OS b)
    (hpcd : ∀ (s1 : S) (a1 : A), L.ksb s1 = L.ksb s →
      objects.post_cap_deletion st ar s1 a1 cl ⦃ r => WritesIn st s1 r.1 Pw ⦄)
    (hn : capA st s x ≠ .Null) :
    cdt.empty_slot st ar s a x cl ⦃ r => EmpMdbA st G x s r.1 ⦄ := by
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have F := hM.lkF h0
  have hxG : x ∈ G.flatten := (hM.members x).2 ⟨hx, hn⟩
  have hpP : L.mem s (wa x 16#u64) ≠ 0#u64 → L.mem s (wa x 16#u64) ∈ OS := fun h => inOS _ (F.pvm _ hxG h)
  have hnN : NxA st s x ≠ 0#u64 → NxA st s x ∈ OS := fun h => inOS _ (F.nxm _ hxG h)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (cdt.empty_slot.mdbFL hO h0 hM hRO hK hx hpw hpcd)
    (cdt.empty_slot.rvb hO hx hpw hpcd (fun _ => hpP) (fun _ => hnN)))
    (empty_slot_fbA hO hx hpw hpcd hn hpP hnN)) ?_
  rintro r ⟨⟨⟨-, hnx, -⟩, hrv⟩, hfb⟩
  obtain ⟨hk, hp⟩ := hnx hn
  refine ⟨fun y hy ne => revA_congr_bitA (hrv y (inOS y hy) ne), fun y hy ne => hfb y (inOS y hy) ne,
    fun y hy ne => ?_⟩
  by_cases e : L.mem s (wa x 16#u64) ≠ 0#u64 ∧ y = L.mem s (wa x 16#u64)
  · rw [if_pos e, e.2]; exact hp e.1
  · rw [if_neg e]
    refine hk y (inOS y hy) ne fun h => e ⟨?_, h⟩
    rw [← h]; exact h0 y (inOS y hy)

end

end

end Fl4ProofsA64.P3

/-
P3 (AArch64, delete hooks E4; Architect Option H): **the MDB words across the loop's `cdt::swap`**, exported for the
twin hook hypotheses (`P3/DelStepMdbA`'s `SwapMdbA`):

* **`cdt_swap_flagsA`**: bits 48/49 (`MDB_REVOCABLE` / `MDB_FIRST_BADGED`) move with the transposition;
* **`cdt_swap_mdbWA`**: `SwapMdbA`, from it and A64 P1's `cdt.swap.lrN` (the links).

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelStepMdbA
import Fl4ProofsA64.P1.MdbNull
import Fl4ProofsA64.P1.MdbSwap
import Fl4ProofsA64.P1.MdbTreeU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The two MDB flag bits. -/
abbrev FLGA : U64 := RVB ||| Fl4ProofsA64.P1.W7.R.ST.FB

theorem u64_and_assocA (a b c : U64) : a &&& b &&& c = a &&& (b &&& c) := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [UScalar.bv_and, BitVec.and_assoc]

theorem flg_ptrA : FLGA &&& obj.MDB_PTR_MASK = 0#u64 := by unfold obj.MDB_PTR_MASK; rfl

/-- A link write keeps the flag bits. -/
theorem flg_linkA (w n : U64) :
    ((w &&& ~~~ obj.MDB_PTR_MASK) ||| (n &&& obj.MDB_PTR_MASK)) &&& FLGA = w &&& FLGA :=
  Fl4ProofsA64.P1.W7.R.ST.ptr_bits _ _ _ _ flg_ptrA

theorem bit_choiceA (v B : U64) (k : Nat) (hB : B.bv = BitVec.twoPow 64 k) (hk : k < 64) :
    (if ((v &&& B) != 0#u64) = true then B else 0#u64) = v &&& B := by
  have h : (v &&& B).bv = if v.bv.getLsbD k then B.bv else 0#64 := by
    have e1 : (v &&& B).bv = v.bv &&& BitVec.twoPow 64 k :=
      (UScalar.bv_and v B).trans (congrArg (fun x : BitVec 64 => v.bv &&& x) hB)
    have e2 : (if v.bv.getLsbD k then B.bv else 0#64) = (if v.bv.getLsbD k then BitVec.twoPow 64 k else 0#64) :=
      congrArg (fun x : BitVec 64 => if v.bv.getLsbD k then x else 0#64) hB
    exact e1.trans ((BitVec.and_twoPow v.bv k).trans e2.symm)
  have hne : B.bv ≠ 0#64 := by
    intro e
    have := congrArg (fun x : BitVec 64 => x.getLsbD k) (hB.symm.trans e)
    simp only [BitVec.getLsbD_twoPow, BitVec.getLsbD_zero] at this
    simp [hk] at this
  cases hb : v.bv.getLsbD k
  · rw [hb] at h
    have e0 : v &&& B = 0#u64 := by rw [UScalar.eq_equiv_bv_eq]; exact h
    rw [e0]; simp
  · rw [hb] at h
    have eB : v &&& B = B := by rw [UScalar.eq_equiv_bv_eq]; exact h
    have nz : B ≠ 0#u64 := fun e => hne (by rw [e]; rfl)
    rw [eB, if_pos (by simpa using nz)]

theorem flg_writeA (w n v : U64) :
    ((((w &&& ~~~ (obj.MDB_PTR_MASK ||| RVB ||| Fl4ProofsA64.P1.W7.R.ST.FB)) ||| (n &&& obj.MDB_PTR_MASK)) |||
      (v &&& RVB)) ||| (v &&& Fl4ProofsA64.P1.W7.R.ST.FB)) &&& FLGA = v &&& FLGA := by
  have d1 : RVB &&& obj.MDB_PTR_MASK = 0#u64 := rvbc
  have d2 : Fl4ProofsA64.P1.W7.R.ST.FB &&& obj.MDB_PTR_MASK = 0#u64 := fbc1
  rw [UScalar.eq_equiv_bv_eq] at d1 d2 ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e1 := congrArg (fun x : BitVec 64 => x.getLsbD i) d1
  have e2 := congrArg (fun x : BitVec 64 => x.getLsbD i) d2
  have z : (0#u64 : U64).bv.getLsbD i = false := by
    have : (0#u64 : U64).bv = 0#64 := rfl
    rw [this]; simp
  simp only [UScalar.bv_and, BitVec.getLsbD_and, z] at e1 e2
  have hi' : i < UScalarTy.U64.numBits := hi
  simp only [FLGA, UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not]
  revert e1 e2
  cases (RVB : U64).bv.getLsbD i <;> cases (Fl4ProofsA64.P1.W7.R.ST.FB : U64).bv.getLsbD i <;>
    cases (obj.MDB_PTR_MASK : U64).bv.getLsbD i <;> simp [hi']

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}

/-- `set_next_flags` with the flags read from a `NEXT` word `v`: the written word's flags are `v`'s. -/
theorem set_nf_flgA (s : S) (x n v : U64) :
    obj.Slot.set_next_flags st x s n ((v &&& RVB) != 0#u64) ((v &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64)
      ⦃ s' => ∃ w, s' = L.wr s (wa x 24#u64) w ∧ w &&& FLGA = v &&& FLGA ⦄ := by
  have hr := bit_choiceA v RVB 48 (by decide) (by decide)
  have hf := bit_choiceA v Fl4ProofsA64.P1.W7.R.ST.FB 49 (by decide) (by decide)
  have h : obj.Slot.set_next_flags st x s n ((v &&& RVB) != 0#u64) ((v &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64)
      = ok (L.wr s (wa x 24#u64) ((((L.mem s (wa x 24#u64) &&&
          ~~~ (obj.MDB_PTR_MASK ||| RVB ||| Fl4ProofsA64.P1.W7.R.ST.FB)) ||| (n &&& obj.MDB_PTR_MASK)) |||
          (v &&& RVB)) ||| (v &&& Fl4ProofsA64.P1.W7.R.ST.FB))) := by
    have er : (if ((v &&& RVB) != 0#u64) = true then ok RVB else ok 0#u64 : Result U64) = ok (v &&& RVB) := by
      rw [← apply_ite ok, hr]
    have ef : (if ((v &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) = true then ok Fl4ProofsA64.P1.W7.R.ST.FB else ok 0#u64 :
        Result U64) = ok (v &&& Fl4ProofsA64.P1.W7.R.ST.FB) := by
      rw [← apply_ite ok, hf]
    unfold obj.Slot.set_next_flags obj.Slot.next_word
    simp only [lift, bind_ok, cte_next, L.read_eq, rvb_val, fb_val]
    rw [er, ef]
    simp only [bind_ok, L.write_eq]
  rw [h, WP.spec_ok]
  exact ⟨_, rfl, flg_writeA _ _ _⟩

theorem w24_linkA (hO : OSOK T Ω Sg OS) (s : S) {p y : U64} (hp : p ∈ OS) (hy : y ∈ OS) (n : U64) :
    L.mem (L.wr s (wa p 24#u64) ((L.mem s (wa p 24#u64) &&& ~~~ obj.MDB_PTR_MASK) ||| (n &&& obj.MDB_PTR_MASK)))
      (wa y 24#u64) &&& FLGA = L.mem s (wa y 24#u64) &&& FLGA := by
  by_cases e : y = p
  · subst e
    rw [w24_self hO _ hy, flg_linkA]
  · rw [w24_wr24 hO _ hp hy e]

set_option maxHeartbeats 4000000 in
/-- **`swap` and bits 48 / 49** (cdt.rs:67–94; the proof follows A64 P1's `cdt.swap.rvb`). -/
theorem cdt_swap_flagsA (hO : OSOK T Ω Sg OS) {s : S} {pv nx : U64 → U64} (hL : LR st OS s pv nx) {x1 x2 : U64}
    {c1 c2 : capability.Cap} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hne : x1 ≠ x2) (hs1 : obj.sext48 x1 = ok x1)
    (hs2 : obj.sext48 x2 = ok x2) (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2)
    (hp1 : pv x1 ≠ 0#u64 → pv x1 ∈ OS) (hn1 : nx x1 ≠ 0#u64 → nx x1 ∈ OS)
    (hp2 : pv x2 ≠ 0#u64 → pv x2 ∈ OS) (hn2 : nx x2 ≠ 0#u64 → nx x2 ∈ OS) :
    cdt.swap st s c1 x1 c2 x2 ⦃ s' => ∀ y ∈ OS,
      L.mem s' (wa (swp x1 x2 y) 24#u64) &&& FLGA = L.mem s (wa y 24#u64) &&& FLGA ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨a1, b1, he1, -⟩ := CapRt.decode_encode c1 hw1
  obtain ⟨a2, b2, he2, -⟩ := CapRt.decode_encode c2 hw2
  unfold cdt.swap
  rw [set_cap_eq he2, bind_ok, set_cap_eq he1, bind_ok]
  have L2 : LR st OS (L.wr (L.wr (L.wr (L.wr s x1 a2) (wa x1 8#u64) b2) x2 a1) (wa x2 8#u64) b1) pv nx :=
    (hL.wr2 hO hx1).wr2 hO hx2
  have K2 : ∀ y ∈ OS, L.mem (L.wr (L.wr (L.wr (L.wr s x1 a2) (wa x1 8#u64) b2) x2 a1) (wa x2 8#u64) b1)
      (wa y 24#u64) = L.mem s (wa y 24#u64) := fun y hy =>
    ((set_cap_links hO hx2 y hy).2).trans ((set_cap_links hO hx1 y hy).2)
  generalize L.wr (L.wr (L.wr (L.wr s x1 a2) (wa x1 8#u64) b2) x2 a1) (wa x2 8#u64) b1 = s2 at L2 K2 ⊢
  rw [slot_prev_eq s2 x1, bind_ok, (L2 x1 hx1).1, next_eq, bind_ok, (L2 x1 hx1).2, revocable_eqA, bind_ok,
    slot_fb_eqA, bind_ok]
  have efb : fbA st s2 x1 = ((L.mem s (wa x1 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) := by
    show ((L.mem s2 (wa x1 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) = _
    rw [K2 x1 hx1]
  have erv : ((L.mem s2 (wa x1 24#u64) &&& RVB) != 0#u64) = ((L.mem s (wa x1 24#u64) &&& RVB) != 0#u64) := by
    rw [K2 x1 hx1]
  rw [efb, erv]
  simp only [obj.Slot.is_null, bind_ok]
  -- stage 3: `P1.NEXT := x2`
  refine WP.spec_bind (Pₘ := fun s3 => LR st OS s3 pv (LkAbs.s3 0#u64 pv nx x1 x2) ∧
      ∀ y ∈ OS, L.mem s3 (wa y 24#u64) &&& FLGA = L.mem s (wa y 24#u64) &&& FLGA) ?_ fun s3 h3 => ?_
  · split
    · rename_i hp0
      have hP0 : pv x1 = 0#u64 := by simpa using hp0
      refine (WP.spec_ok _).2 ⟨L2.congr (fun _ _ => rfl) fun z _ => ?_, fun y hy => by rw [K2 y hy]⟩
      unfold LkAbs.s3; simp [hP0]
    · rename_i hp0
      have hP0 : pv x1 ≠ 0#u64 := by simpa using hp0
      rw [set_next_eq, WP.spec_ok]
      refine ⟨(L2.nw hO (hp1 hP0) (link_bits _ _) hs2).congr (fun _ _ => rfl) fun z _ => ?_,
        fun y hy => by rw [w24_linkA hO s2 (hp1 hP0) hy x2, K2 y hy]⟩
      unfold LkAbs.s3; by_cases e : z = pv x1 <;> simp [e, hP0]
  obtain ⟨L3, B3⟩ := h3
  -- stage 4: `N1.PREV := x2`
  refine WP.spec_bind (Pₘ := fun s4 => LR st OS s4 (LkAbs.s4 0#u64 pv nx x1 x2) (LkAbs.s3 0#u64 pv nx x1 x2) ∧
      ∀ y ∈ OS, L.mem s4 (wa y 24#u64) &&& FLGA = L.mem s (wa y 24#u64) &&& FLGA) ?_ fun s4 h4 => ?_
  · split
    · rename_i hn0
      have hN0 : nx x1 = 0#u64 := by simpa using hn0
      refine (WP.spec_ok _).2 ⟨L3.congr (fun z _ => ?_) (fun _ _ => rfl), B3⟩
      unfold LkAbs.s4; simp [hN0]
    · rename_i hn0
      have hN0 : nx x1 ≠ 0#u64 := by simpa using hn0
      rw [set_prev_eq, WP.spec_ok]
      refine ⟨(L3.prev hO (hn1 hN0) x2).congr (fun z _ => ?_) (fun _ _ => rfl),
        fun y hy => by rw [w24_wr16 hO s3 (hn1 hN0) hy]; exact B3 y hy⟩
      unfold LkAbs.s4; by_cases e : z = nx x1 <;> simp [e, hN0]
  obtain ⟨L4, B4⟩ := h4
  have hP2 : LkAbs.s4 0#u64 pv nx x1 x2 x2 ≠ 0#u64 → LkAbs.s4 0#u64 pv nx x1 x2 x2 ∈ OS := by
    unfold LkAbs.s4; split
    · exact fun _ => hx2
    · exact hp2
  have hN2 : LkAbs.s3 0#u64 pv nx x1 x2 x2 ≠ 0#u64 → LkAbs.s3 0#u64 pv nx x1 x2 x2 ∈ OS := by
    unfold LkAbs.s3; split
    · exact fun _ => hx2
    · exact hn2
  rw [slot_prev_eq s4 x2, bind_ok, (L4 x2 hx2).1, next_eq, bind_ok, (L4 x2 hx2).2, revocable_eqA, bind_ok,
    slot_fb_eqA, bind_ok]
  have ev : ∀ B : U64, FLGA &&& B = B →
      L.mem s4 (wa x2 24#u64) &&& B = L.mem s (wa x2 24#u64) &&& B := fun B hB => by
    rw [← hB, ← u64_and_assocA, ← u64_and_assocA, B4 x2 hx2]
  have erv2 : ((L.mem s4 (wa x2 24#u64) &&& RVB) != 0#u64) = ((L.mem s (wa x2 24#u64) &&& RVB) != 0#u64) := by
    rw [ev RVB (by rfl)]
  have efb2 : fbA st s4 x2 = ((L.mem s (wa x2 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) := by
    show ((L.mem s4 (wa x2 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) = _
    rw [ev Fl4ProofsA64.P1.W7.R.ST.FB (by rfl)]
  rw [erv2, efb2]
  -- stages 5–8: slot 1 and slot 2 get each other's flags
  rw [set_prev_eq s4 x1 _, bind_ok]
  refine WP.spec_bind (set_nf_flgA _ x1 _ _) ?_
  rintro s6 ⟨w6, rfl, hw6⟩
  rw [set_prev_eq _ x2 _, bind_ok]
  refine WP.spec_bind (set_nf_flgA _ x2 _ _) ?_
  rintro s8 ⟨w8, rfl, hw8⟩
  have B8 : ∀ y ∈ OS, L.mem (L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64)
      (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6) (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8)
      (wa (swp x1 x2 y) 24#u64) &&& FLGA = L.mem s (wa y 24#u64) &&& FLGA := fun y hy => by
    by_cases e1 : y = x1
    · rw [show swp x1 x2 y = x2 by simp [swp, e1], w24_self hO _ hx2, hw8, e1]
    by_cases e2 : y = x2
    · rw [show swp x1 x2 y = x1 by simp [swp, e2, hne.symm], w24_wr24 hO _ hx2 hx1 hne,
        w24_wr16 hO _ hx2 hx1, w24_self hO _ hx1, hw6, e2]
    rw [show swp x1 x2 y = y by simp [swp, e1, e2], w24_wr24 hO _ hx2 hy e2, w24_wr16 hO _ hx2 hy,
      w24_wr24 hO _ hx1 hy e1, w24_wr16 hO _ hx1 hy]
    exact B4 y hy
  generalize L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64) (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6)
    (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8 = s8 at B8 ⊢
  try simp only [obj.Slot.is_null, bind_ok]
  have sw : ∀ y ∈ OS, swp x1 x2 y ∈ OS := fun y hy => swp_os hx1 hx2 hy
  -- stage 9: `P2.NEXT := x1`
  refine WP.spec_bind (Pₘ := fun s9 => ∀ y ∈ OS, L.mem s9 (wa y 24#u64) &&& FLGA = L.mem s8 (wa y 24#u64) &&& FLGA)
    ?_ fun s9 h9 => ?_
  · split
    · exact (WP.spec_ok _).2 fun _ _ => rfl
    · rename_i hp0
      have hP0 : LkAbs.s4 0#u64 pv nx x1 x2 x2 ≠ 0#u64 := by simpa using hp0
      rw [set_next_eq, WP.spec_ok]
      exact fun y hy => w24_linkA hO s8 (hP2 hP0) hy x1
  have fin : ∀ s10 : S, (∀ y ∈ OS, L.mem s10 (wa y 24#u64) = L.mem s9 (wa y 24#u64)) →
      ∀ y ∈ OS, L.mem s10 (wa (swp x1 x2 y) 24#u64) &&& FLGA = L.mem s (wa y 24#u64) &&& FLGA :=
    fun s10 h10 y hy => by rw [h10 _ (sw y hy), h9 _ (sw y hy)]; exact B8 y hy
  -- stage 10: `N2.PREV := x1`
  split
  · exact (WP.spec_ok _).2 (fin s9 fun _ _ => rfl)
  · rename_i hn0
    have hN0 : LkAbs.s3 0#u64 pv nx x1 x2 x2 ≠ 0#u64 := by simpa using hn0
    rw [set_prev_eq, WP.spec_ok]
    exact fin _ fun y hy => w24_wr16 hO s9 (hN2 hN0) hy x1

/-- **`SwapMdbA` along `cdt::swap`** (module docstring; the hypotheses of `cdt.swap.lrN`). -/
theorem cdt_swap_mdbWA (hO : OSOK T Ω Sg OS) (h0 : ∀ y ∈ OS, y ≠ 0#u64) {G : List (List U64)} {s : S}
    (hM : MdbLk st OS G s) (hN : NullLk st OS s) {x1 x2 : U64} {c1 c2 : capability.Cap} (hx1 : x1 ∈ OS)
    (hx2 : x2 ∈ G.flatten) (hne : x1 ≠ x2) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2)
    (hc1 : capA st s x1 = c1) (hc2 : capA st s x2 = c2) (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2) :
    cdt.swap st s c1 x1 c2 x2 ⦃ s' => SwapMdbA st G x1 x2 s s' ⦄ := by
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have F := hM.lkF h0
  have o2 := inOS x2 hx2
  have nm : ∀ y ∈ OS, y ∉ G.flatten → capA st s y = .Null := fun y hy hn => by
    by_contra h; exact hn ((hM.members y).2 ⟨hy, h⟩)
  have N1 : x1 ∈ G.flatten ∨ (L.mem s (wa x1 16#u64) = 0#u64 ∧ NxA st s x1 = 0#u64) := by
    by_cases m : x1 ∈ G.flatten
    · exact Or.inl m
    · exact Or.inr (hN x1 hx1 (nm x1 hx1 m))
  have hp1 : L.mem s (wa x1 16#u64) ≠ 0#u64 → L.mem s (wa x1 16#u64) ∈ OS := fun h => by
    rcases N1 with m | ⟨e, -⟩
    · exact inOS _ (F.pvm _ m h)
    · exact absurd e h
  have hn1 : NxA st s x1 ≠ 0#u64 → NxA st s x1 ∈ OS := fun h => by
    rcases N1 with m | ⟨-, e⟩
    · exact inOS _ (F.nxm _ m h)
    · exact absurd e h
  have r1 : x1 ∉ G.flatten → ∀ y, y ∈ G.flatten → NxA st s y ≠ x1 ∧ L.mem s (wa y 16#u64) ≠ x1 :=
    fun n1 y hy => ⟨fun e => n1 (by rw [← e]; exact F.nxm y hy (by rw [e]; exact h0 x1 hx1)),
      fun e => n1 (by rw [← e]; exact F.pvm y hy (by rw [e]; exact h0 x1 hx1))⟩
  have key : ∀ y ∈ G.flatten,
      LkAbs.sN 0#u64 (fun z => L.mem s (wa z 16#u64)) (NxA st s) x1 x2 (LkAbs.tr x1 x2 y) =
        LkAbs.tr x1 x2 (NxA st s y) := by
    intro y hy
    by_cases m1 : x1 ∈ G.flatten
    · exact (LkAbs.sw_ok F m1 hx2 hne hy).1
    · obtain ⟨p1, q1⟩ := hN x1 hx1 (nm x1 hx1 m1)
      obtain ⟨a, -, -, -⟩ := LkAbs.sw_null F m1 (h0 x1 hx1) p1 q1 (r1 m1) hx2 hy
      exact a
  have e : ∀ a, Equiv.swap x1 x2 a = swp x1 x2 a := fun a => by rw [Equiv.swap_apply_def]; rfl
  refine WP.spec_mono (WP.spec_and (cdt.swap.lrN hO h0 hM hN hx1 hx2 hne hs1 hs2 hc1 hc2)
    (cdt_swap_flagsA hO (LR.self s) hx1 o2 hne hs1 hs2 hw1 hw2 hp1 hn1
      (fun h => inOS _ (F.pvm _ hx2 h)) (fun h => inOS _ (F.nxm _ hx2 h)))) ?_
  rintro s' ⟨⟨hLR, -⟩, hf⟩ a ha
  have haO := inOS a ha
  have aO : swp x1 x2 a ∈ OS := swp_os hx1 o2 haO
  have fl := hf a haO
  have ex : ∀ B : U64, FLGA &&& B = B →
      L.mem s' (wa (swp x1 x2 a) 24#u64) &&& B = L.mem s (wa a 24#u64) &&& B := fun B hB => by
    rw [← hB, ← u64_and_assocA, ← u64_and_assocA, fl]
  rw [e, e]
  refine ⟨?_, ?_, ?_⟩
  · rw [(hLR _ aO).2, swp_tr, swp_tr]; exact key a ha
  · show ((L.mem s' (wa (swp x1 x2 a) 24#u64) &&& RVB) != 0#u64) = ((L.mem s (wa a 24#u64) &&& RVB) != 0#u64)
    rw [ex RVB (by rfl)]
  · show ((L.mem s' (wa (swp x1 x2 a) 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64) =
      ((L.mem s (wa a 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) != 0#u64)
    rw [ex Fl4ProofsA64.P1.W7.R.ST.FB (by rfl)]

/-- **`SwapMdbA` along `cdt::cap_swap_for_delete`** (`x2` a member, `x1` any other `OS` slot). -/
theorem cdt_cap_swap_for_delete_mdbWA (hO : OSOK T Ω Sg OS) (h0 : ∀ y ∈ OS, y ≠ 0#u64) {G : List (List U64)}
    {s : S} (hM : MdbLk st OS G s) (hN : NullLk st OS s) {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ G.flatten)
    (hne : x1 ≠ x2) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2) :
    cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => SwapMdbA st G x1 x2 s s' ⦄ := by
  unfold cdt.cap_swap_for_delete
  simp only [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, bind_ok]
  split
  · rename_i heq
    exact absurd (by simpa using heq) hne
  rw [capA_eq, bind_ok, capA_eq, bind_ok]
  exact cdt_swap_mdbWA hO h0 hM hN hx1 hx2 hne hs1 hs2 rfl rfl (CapRt.decodeF_encWf _ _)
    (CapRt.decodeF_encWf _ _)

end

end

end Fl4ProofsA64.P3

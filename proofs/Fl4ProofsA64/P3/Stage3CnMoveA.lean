/-
P3 (AArch64, merge line, D8 step 5 (iii)): **the MDB slot and the cap relation across `cdt::move_cap`**.

* `moveCap_fbA`: `move_cap` and the first-badged bit, exactly (the twin of `P3/MoveA.moveCap_bitA`, bit 48).
* `CapsFromA.of_moveA`: the slot caps after a move are derived from those before (`P3/Stage3CapDerivA`).
* `J5A.moveA`: the concrete J5 slot across a move, at the ghost `mvGA` (`MdbInvA.ren_swp`, `IrqRunA.ren`,
  `HandlersActiveA.ren`), for a new cap of the source's shape, badge and IRQ.

Both are for the CNode Move arm and, twice, the Rotate arm. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapDerivA
import Fl4ProofsA64.P3.MoveA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "FBB" => (562949953421312#u64 : U64)

theorem nf_bitsFA (w n r f M P R : U64) (hP : P &&& R = 0#u64) (hr : r &&& R = 0#u64) (hM : ~~~M &&& R = 0#u64) :
    ((((w &&& ~~~M) ||| (n &&& P)) ||| r) ||| f) &&& R = f &&& R := by
  rw [UScalar.eq_equiv_bv_eq] at hP hr hM ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i
  have h1 := congrArg (fun x => BitVec.getLsbD x i) hP
  have h2 := congrArg (fun x => BitVec.getLsbD x i) hr
  have h3 := congrArg (fun x => BitVec.getLsbD x i) hM
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not] at h1 h2 h3 ⊢
  revert h1 h2 h3
  cases w.bv.getLsbD i <;> cases n.bv.getLsbD i <;> cases r.bv.getLsbD i <;> cases f.bv.getLsbD i <;>
    cases M.bv.getLsbD i <;> cases P.bv.getLsbD i <;> cases R.bv.getLsbD i <;> (try simp) <;> omega

theorem ptr_bitsFA (a n M R : U64) (h : M &&& R = 0#u64) (h' : ~~~(~~~M) &&& R = 0#u64) :
    ((a &&& ~~~M) ||| (n &&& M)) &&& R = a &&& R := by
  rw [UScalar.eq_equiv_bv_eq] at h ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i
  have h1 := congrArg (fun x => BitVec.getLsbD x i) h
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not] at h1 ⊢
  revert h1
  have : i < 64 → True := fun _ => trivial
  by_cases hi : i < 64
  · cases a.bv.getLsbD i <;> cases n.bv.getLsbD i <;> cases R.bv.getLsbD i <;> cases M.bv.getLsbD i <;>
      simp [hi]
  · simp [BitVec.getLsbD_of_ge _ i (by simpa using hi)]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`set_next_flags` writes the first-badged bit = `first_badged`.** -/
theorem set_nf_fbE (s : S) (x n : U64) (r f : Bool) :
    obj.Slot.set_next_flags st x s n r f ⦃ s' => ∃ w, s' = L.wr s (wa x 24#u64) w ∧
      w &&& FBB = (if f then FBB else 0#u64) ⦄ := by
  unfold obj.Slot.set_next_flags obj.Slot.next_word
  simp only [lift, bind_ok, cte_next, L.read_eq, fb_val, rvb_val]
  cases r <;> cases f <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, L.write_eq, WP.spec_ok] <;>
    (refine ⟨_, rfl, ?_⟩; rw [nf_bitsFA] <;> first | rfl | (unfold obj.MDB_PTR_MASK; rfl))

variable {T Ω Sg OS : Set U64}

variable (st) in
/-- The first-badged bit of every `OS` slot's `NEXT` word agrees between `s` and `s'`. -/
def BitFA (OS : Set U64) (s s' : S) : Prop :=
  ∀ y ∈ OS, L.mem s' (wa y 24#u64) &&& FBB = L.mem s (wa y 24#u64) &&& FBB

theorem linkFbA (hO : OSOK T Ω Sg OS) (s : S) {q : Prop} [Decidable q] {p x : U64} (hp : ¬ q → p ∈ OS)
    {f : S → Result S}
    (hf : f = (fun s => obj.Slot.set_next st p s x) ∨ f = (fun s => obj.Slot.set_prev st p s x)) :
    (if q then ok s else f s) ⦃ s' => BitFA st OS s s' ⦄ := by
  by_cases h : q
  · rw [if_pos h]; exact (WP.spec_ok _).2 fun _ _ => rfl
  · rw [if_neg h]
    rcases hf with rfl | rfl
    · dsimp only; rw [set_next_eq, WP.spec_ok]
      intro y hy
      by_cases e : y = p
      · rw [e, w24_self hO s (hp h)]
        exact ptr_bitsFA _ _ _ _ (by unfold obj.MDB_PTR_MASK; rfl) (by unfold obj.MDB_PTR_MASK; rfl)
      · rw [w24_wr24 hO s (hp h) hy e]
    · dsimp only; rw [set_prev_eq, WP.spec_ok]; exact fun y hy => by rw [w24_wr16 hO s (hp h) hy]

set_option maxHeartbeats 2000000 in
/-- **`move_cap` and the first-badged bit**: every slot but the two keeps it, `dest` gets the source's. -/
theorem moveCap_fbA (hO : OSOK T Ω Sg OS) {s : S} {src dest : U64} {nc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hw : CapRt.EncWf nc)
    (hpP : L.mem s (wa src 16#u64) ≠ 0#u64 → L.mem s (wa src 16#u64) ∈ OS)
    (hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS) :
    cdt.move_cap st s nc src dest ⦃ s' =>
      (∀ y ∈ OS, y ≠ src → y ≠ dest → fbA st s' y = fbA st s y) ∧ fbA st s' dest = fbA st s src ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.move_cap
  have hf1 : obj.Slot.first_badged st src s = ok (fbA st s src) := by
    unfold obj.Slot.first_badged obj.Slot.next_word fbA
    simp only [lift, bind_ok, cte_next, L.read_eq, fb_val]
  rw [slot_prev_eq s src, bind_ok, next_eq, bind_ok, revocable_eqA, bind_ok, hf1, bind_ok]
  obtain ⟨w0, w1, he, -⟩ := CapRt.decode_encode nc hw
  rw [set_cap_eq he, bind_ok]
  have K1 : ∀ y ∈ OS, L.mem (L.wr (L.wr s dest w0) (wa dest 8#u64) w1) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy => (set_cap_links hO hd y hy).2
  generalize L.wr (L.wr s dest w0) (wa dest 8#u64) w1 = s1 at K1 ⊢
  rw [set_prev_eq, bind_ok]
  have K2 : ∀ y ∈ OS, L.mem (L.wr s1 (wa dest 16#u64) (L.mem s (wa src 16#u64))) (wa y 24#u64) =
      L.mem s (wa y 24#u64) := fun y hy => (w24_wr16 hO s1 hd hy _).trans (K1 y hy)
  generalize L.wr s1 (wa dest 16#u64) (L.mem s (wa src 16#u64)) = s2 at K2 ⊢
  refine WP.spec_bind (set_nf_fbE s2 dest _ _ (fbA st s src)) ?_
  rintro s3 ⟨w3, rfl, hw3⟩
  have K3 : ∀ y ∈ OS, y ≠ dest → L.mem (L.wr s2 (wa dest 24#u64) w3) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy e => (w24_wr24 hO s2 hd hy e w3).trans (K2 y hy)
  have D3 : L.mem (L.wr s2 (wa dest 24#u64) w3) (wa dest 24#u64) &&& FBB =
      (if fbA st s src then FBB else 0#u64) := by
    rw [w24_self hO s2 hd]; exact hw3
  generalize L.wr s2 (wa dest 24#u64) w3 = s3 at K3 D3 ⊢
  rw [clear_eq, bind_ok]
  have K4 : ∀ y ∈ OS, y ≠ src → L.mem (L.wr (L.wr (L.wr (L.wr s3 src 0#u64) (wa src 8#u64) 0#u64)
      (wa src 16#u64) 0#u64) (wa src 24#u64) 0#u64) (wa y 24#u64) = L.mem s3 (wa y 24#u64) := fun y hy e => by
    rw [w24_wr24 hO _ hsrc hy e, w24_wr16 hO _ hsrc hy, (set_cap_links hO hsrc y hy).2]
  generalize L.wr (L.wr (L.wr (L.wr s3 src 0#u64) (wa src 8#u64) 0#u64) (wa src 16#u64) 0#u64)
    (wa src 24#u64) 0#u64 = s4 at K4 ⊢
  simp only [obj.Slot.is_null, bind_ok]
  refine WP.spec_bind (linkFbA hO s4 (p := L.mem s (wa src 16#u64)) (x := dest) ?_ (Or.inl rfl))
    fun s5 h5 => ?_
  · exact fun h => hpP (by simpa using h)
  refine WP.spec_mono (linkFbA hO s5 (p := NxA st s src) (x := dest) ?_ (Or.inr rfl)) fun s6 h6 => ?_
  · exact fun h => hnN (by simpa using h)
  refine ⟨fun y hy e1 e2 => ?_, ?_⟩
  · unfold fbA; rw [h6 y hy, h5 y hy, K4 y hy e1, K3 y hy e2]
  · have e : L.mem s6 (wa dest 24#u64) &&& FBB = (if fbA st s src then FBB else 0#u64) := by
      rw [h6 dest hd, h5 dest hd, K4 dest hd hsd.symm]; exact D3
    show (L.mem s6 (wa dest 24#u64) &&& FBB != 0#u64) = fbA st s src
    rw [e]
    cases fbA st s src <;> rfl

/-! ## The revocable bit across the MDB operations (E0.5b) -/

theorem revA_of_rvbA {s s' : S} {y z : U64}
    (h : L.mem s' (wa y 24#u64) &&& (281474976710656#u64 : U64) = (if ((L.mem s (wa z 24#u64) &&& (281474976710656#u64 : U64)) != 0#u64) then (281474976710656#u64 : U64) else 0#u64)) :
    Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s z := by
  unfold Fl4ProofsA64.P1.W7.R.ST.revA
  have h' : L.mem s' (wa y 24#u64) &&& (281474976710656#u64 : U64) =
      (if ((L.mem s (wa z 24#u64) &&& (281474976710656#u64 : U64)) != 0#u64) then 281474976710656#u64
        else 0#u64) := h
  rw [h']
  cases ((L.mem s (wa z 24#u64) &&& (281474976710656#u64 : U64)) != 0#u64) <;> rfl

theorem revA_of_rvb_eqA {s s' : S} {y : U64}
    (h : L.mem s' (wa y 24#u64) &&& (281474976710656#u64 : U64) = L.mem s (wa y 24#u64) &&& (281474976710656#u64 : U64)) :
    Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y := by
  unfold Fl4ProofsA64.P1.W7.R.ST.revA
  have h' : L.mem s' (wa y 24#u64) &&& (281474976710656#u64 : U64) = L.mem s (wa y 24#u64) &&& 281474976710656#u64 := h
  rw [h']

/-- **`move_cap` and the revocable bit**: the others' are kept, `dest` takes `src`'s. -/
theorem moveCap_revA (hO : OSOK T Ω Sg OS) {s : S} {src dest : U64} {nc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hw : CapRt.EncWf nc)
    (hpP : L.mem s (wa src 16#u64) ≠ 0#u64 → L.mem s (wa src 16#u64) ∈ OS)
    (hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS) :
    cdt.move_cap st s nc src dest ⦃ s' =>
      (∀ y ∈ OS, y ≠ src → y ≠ dest → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y) ∧
      Fl4ProofsA64.P1.W7.R.ST.revA st s' dest = Fl4ProofsA64.P1.W7.R.ST.revA st s src ⦄ :=
  WP.spec_mono (moveCap_bitA hO hsrc hd hsd hw hpP hnN)
    (fun _ h => ⟨fun y hy e1 e2 => revA_of_rvb_eqA (h.1 y hy e1 e2), revA_of_rvbA h.2.1⟩)

/-- **`move_cap` and the revocable bit**, over the tree (`moveCap_revA`). -/
theorem moveCap_revT (hO : OSOK T Ω Sg OS) {s : S} {G : List (List U64)} {par : U64 → Option U64}
    (hT : TreeA st OS G par s) {src dest : U64} {nc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hsn : capA st s src ≠ .Null) (hw : CapRt.EncWf nc) :
    cdt.move_cap st s nc src dest ⦃ s' =>
      (∀ y ∈ OS, y ≠ src → y ≠ dest → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y) ∧
      Fl4ProofsA64.P1.W7.R.ST.revA st s' dest = Fl4ProofsA64.P1.W7.R.ST.revA st s src ⦄ := by
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hsG : src ∈ G.flatten := (hT.lk.members _).2 ⟨hsrc, hsn⟩
  exact moveCap_revA hO hsrc hd hsd hw (fun h => inOS _ (F.pvm _ hsG h)) (fun h => inOS _ (F.nxm _ hsG h))

/-- The slot caps after a move: `dest` holds the new cap (derived from the source's), the source is null. -/
theorem CapsFromA.of_moveA {s s' : S} {src dest : U64} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    {nc : capability.Cap} (hn : DerivA nc (capA st s src)) (hdn : capA st s dest = .Null)
    (ed : capA st s' dest = nc) (es : capA st s' src = .Null)
    (ek : ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y) (hal : UA nc (capA st s src))
    (hr : ∀ y ∈ OS, y ≠ src → y ≠ dest → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y)
    (hrd : Fl4ProofsA64.P1.W7.R.ST.revA st s' dest = Fl4ProofsA64.P1.W7.R.ST.revA st s src) : CapsFromA st OS s s' := by
  refine ⟨fun u hu => ?_, fun v hv => ?_, fun u hu fu => ?_⟩
  · by_cases e1 : u = src
    · exact Or.inl (e1 ▸ es)
    by_cases e2 : u = dest
    · exact Or.inr ⟨src, hsrc, by rw [e2, ed]; exact hn⟩
    exact Or.inr ⟨u, hu, by rw [ek u hu e1 e2]; exact .refl _⟩
  · by_cases e1 : v = src
    · exact Or.inr ⟨dest, hd, by rw [ed, e1]; exact hn⟩
    by_cases e2 : v = dest
    · exact Or.inl (e2 ▸ hdn)
    exact Or.inr ⟨v, hv, by rw [ek v hv e1 e2]; exact .refl _⟩
  · by_cases e1 : u = src
    · rw [e1, es] at fu; simp [isFrA] at fu
    by_cases e2 : u = dest
    · right
      rw [e2, ed] at fu
      exact ⟨src, hsrc, by rw [← hn.isFr]; exact fu, by rw [e2, ed]; exact hal.base.symm,
        by rw [e2, ed]; exact hal.top.symm, by rw [e2]; exact hrd.symm⟩
    · right
      exact ⟨u, hu, by rw [← ek u hu e1 e2]; exact fu, by rw [ek u hu e1 e2], by rw [ek u hu e1 e2],
        (hr u hu e1 e2).symm⟩

/-- **The concrete J5 slot across `cdt::move_cap`** (module docstring). -/
theorem J5A.moveA {Z : XSetsA} {H : Heap} {s : S} {σ σ' : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState}
    (hO : OSOK H.tcbs H.omega H.frame OS) (J : J5A st Z H OS s σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s) {src dest : U64} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hSs : IsSlotA Z.th src) (hSd : IsSlotA Z.th dest)
    (hsn : capA st s src ≠ .Null) (hdn : capA st s dest = .Null) (hdc : obj.sext48 dest = ok dest)
    {nc : capability.Cap} (hw : CapRt.EncWf nc) (hn : nc ≠ .Null) (hal : UA nc (capA st s src))
    (hsh : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s src))
    (hbd : badgeA nc = badgeA (capA st s src))
    (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s src = .IrqHandler i)
    (hst : ∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    cdt.move_cap st s nc src dest ⦃ s' =>
      WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧ capA st s' dest = nc ∧ capA st s' src = .Null ∧
      (∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y) ∧
      J5A st { Z with G := mvGA Z.G src dest } H OS s' σ' m' ⦄ := by
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hsG : src ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsrc, hsn⟩
  have hdG : dest ∉ Z.G.chains.flatten := fun h => ((hT.lk.members _).1 h).2 hdn
  have hpP : L.mem s (wa src 16#u64) ≠ 0#u64 → L.mem s (wa src 16#u64) ∈ OS :=
    fun h => inOS _ (F.pvm _ hsG h)
  have hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS := fun h => inOS _ (F.nxm _ hsG h)
  have r1 : ∀ y, y ∈ Z.G.chains.flatten → NxA st s y ≠ dest ∧ L.mem s (wa y 16#u64) ≠ dest :=
    fun y hy => ⟨fun e => hdG (by rw [← e]; exact F.nxm y hy (by rw [e]; exact hO.nz dest hd)),
      fun e => hdG (by rw [← e]; exact F.pvm y hy (by rw [e]; exact hO.nz dest hd))⟩
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
    (cdt.move_cap.lrF (osokA hO) (LR.self s) hsrc hd hsd hdc hw hpP hnN)
    (cdt.move_cap.tree hO hT hsG hd hdn hdc hw hn hal))
    (moveCap_bitA hO hsrc hd hsd hw hpP hnN))
    (moveCap_fbA hO hsrc hd hsd hw hpP hnN)) ?_
  rintro s' ⟨⟨⟨⟨w, hLR, ed, es, ek⟩, -⟩, hb, hdb, -⟩, hfk, hfd⟩
  have hrevk : ∀ y ∈ OS, y ≠ src → y ≠ dest → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y := fun y hy e1 e2 => by
    unfold Fl4ProofsA64.P1.W7.R.ST.revA
    have : L.mem s' (wa y 24#u64) &&& (281474976710656#u64 : U64) = L.mem s (wa y 24#u64) &&& 281474976710656#u64 :=
      hb y hy e1 e2
    rw [this]
  have hrevd : Fl4ProofsA64.P1.W7.R.ST.revA st s' dest = Fl4ProofsA64.P1.W7.R.ST.revA st s src := by
    unfold Fl4ProofsA64.P1.W7.R.ST.revA
    have : L.mem s' (wa dest 24#u64) &&& (281474976710656#u64 : U64) =
        (if ((L.mem s (wa src 24#u64) &&& (281474976710656#u64 : U64)) != 0#u64) then 281474976710656#u64 else 0#u64) :=
      hdb
    rw [this]
    cases h : ((L.mem s (wa src 24#u64) &&& (281474976710656#u64 : U64)) != 0#u64) <;> rfl
  have sw : ∀ a ∈ Z.G.chains.flatten, (a = src ∧ swp dest src a = dest) ∨
      (a ≠ src ∧ a ≠ dest ∧ swp dest src a = a) := fun a ha => by
    have had : a ≠ dest := fun e => hdG (e ▸ ha)
    by_cases e : a = src
    · exact Or.inl ⟨e, by unfold swp; rw [if_neg had, if_pos e]⟩
    · exact Or.inr ⟨e, had, by unfold swp; rw [if_neg had, if_neg e]⟩
  have capR : ∀ a ∈ Z.G.chains.flatten, Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s' (swp dest src a)) =
        Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s a) ∧ badgeA (capA st s' (swp dest src a)) = badgeA (capA st s a) ∧
      (∀ i, capA st s' (swp dest src a) = .IrqHandler i ↔ capA st s a = .IrqHandler i) := fun a ha => by
    rcases sw a ha with ⟨e, ew⟩ | ⟨e1, e2, ew⟩
    · rw [ew, ed, e]; exact ⟨hsh, hbd, hirq⟩
    · rw [ew, ek a (inOS a ha) e1 e2]; exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
  have M : MdbInvA st (renG dest src Z.G.chains) (Fl4Proofs.P3.Mdb.conjPar (Equiv.swap dest src) Z.G.par) s' := by
    refine MdbInvA.ren_swp hT.lk hT.tree J.1.1 (hO.nz dest hd) (hO.nz src hsrc) (fun a ha => ?_)
      (fun a ha => ⟨(capR a ha).1, (capR a ha).2.1⟩) (fun a ha => ?_) (fun a ha => ?_)
    · have hm : swp dest src a ∈ OS := by
        rcases sw a ha with ⟨-, ew⟩ | ⟨-, -, ew⟩
        · rw [ew]; exact hd
        · rw [ew]; exact inOS a ha
      rw [(hLR _ hm).2]
      exact (LkAbs.mv_ok F (x1 := dest) (x2 := src) hdG r1 hsG ha).1
    · rcases sw a ha with ⟨e, ew⟩ | ⟨e1, e2, ew⟩
      · rw [ew, e]; exact hrevd
      · rw [ew]; exact hrevk a (inOS a ha) e1 e2
    · rcases sw a ha with ⟨e, ew⟩ | ⟨e1, e2, ew⟩
      · rw [ew, e]; exact hfd
      · rw [ew]; exact hfk a (inOS a ha) e1 e2
  refine ⟨w, ed, es, ek, ⟨M, ?_, ?_⟩, J.2.1, fun y hy hns => ?_⟩
  · exact Fl4ProofsA64.P1.W7.R.ST.IrqRunA.ren J.1.2.1 (fun y hy i => (capR y hy).2.2 i)
  · exact Fl4ProofsA64.P1.W7.R.ST.HandlersActiveA.ren J.1.2.2 (fun y hy i h => ((capR y hy).2.2 i).1 h) w.1 (hst s' w)
  · have e1 : y ≠ src := fun e => hns (e ▸ hSs)
    have e2 : y ≠ dest := fun e => hns (e ▸ hSd)
    rw [ek y hy e1 e2]; exact J.2.2 y hy hns

end

end

end Fl4ProofsA64.P3

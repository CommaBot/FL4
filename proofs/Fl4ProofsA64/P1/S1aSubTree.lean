/-
P1 (aarch64, E0.4): **the derivation tree along a subframe insertion** (`vspace.derive_subframe`'s
`insert_subframes` inserts a 4 KiB `Small` frame cap as the child of a `Large` frame cap's slot).

`cdt.insert_with_cap.tree` / `.tr` take `UA nc sc` (same base and size), which a subframe does not satisfy. The
untyped invariant `UtInvA` only constrains untyped caps and their relation to physical caps, so a non-untyped
physical child whose range lies inside its non-untyped parent's range keeps every field:

* **`SubA d c`**: `d`, `c` non-untyped physical, `d`'s range within `c`'s, `d`'s range non-wrapping.
* **`UtInvA.insSub`**: the insertion of `dest` after `src` as its child, `src` kept, `dest` a `SubA` of it.
* **`cdt.insert_with_cap.treeSub`** / **`.trSub`**: `tree` / `tr` with `SubA nc sc` in place of `UA nc sc` and
  without the (vacuous, `sc` is no untyped cap) `hut`.

Named premises: none.
-/
import Fl4ProofsA64.P1.MdbTreeC
import Fl4ProofsA64.P1.MdbInvInsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64}

/-- **A non-untyped physical cap inside another's range** (module docstring). -/
structure SubA (d c : capability.Cap) : Prop where
  dnu : isUtA d = false
  cnu : isUtA c = false
  dph : physA d = true
  cph : physA c = true
  win : WithinA d c
  reg : baseA d ≤ topA d

set_option maxHeartbeats 2000000 in
/-- **Insertion of `dest` after `src` as its child (`bp`) or its sibling, a `SubA` of the unchanged `src`** (module
docstring): `dest` gets the parent `if bp then some src else par src`. -/
theorem UtInvA.insSubGen {s s' : S} (hU : UtInvA st OS par s) (hP : ParIn OS par) {src dest : U64}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdp : ∀ z, par z ≠ some dest) (hdn : par dest = none)
    (hk : ∀ y ∈ OS, y ≠ dest → capA st s' y = capA st s y)
    (hS : SubA (capA st s' dest) (capA st s src)) (bp : Bool) :
    UtInvA st OS (Function.update par dest (if bp then some src else par src)) s' := by
  have hnp : (if bp then some src else par src) ≠ some dest := by cases bp <;> simp [hsd, hdp src]
  have hD : ∀ y x, Mdb.Desc (Function.update par dest (if bp then some src else par src)) y x ↔
      Mdb.Desc par y x ∨ (y = dest ∧ ((bp = true ∧ x = src) ∨ Mdb.Desc par src x)) := by
    intro y x
    rw [Mdb.desc_update_iff hdp hdn hnp, np_desc_iffA]
  have ndD : ∀ x, ¬ Mdb.Desc par dest x := fun x => Mdb.not_desc_of_none hdn
  have nDd : ∀ y, ¬ Mdb.Desc par y dest := fun y => Mdb.not_desc_of_no_child hdp
  have up : ∀ {a z}, Mdb.Desc par a z → Mdb.Desc (Function.update par dest (if bp then some src else par src)) a z :=
    fun e => (hD _ _).2 (Or.inl e)
  have dn : ∀ {z}, ((bp = true ∧ z = src) ∨ Mdb.Desc par src z) →
      Mdb.Desc (Function.update par dest (if bp then some src else par src)) dest z :=
    fun e => (hD _ _).2 (Or.inr ⟨rfl, e⟩)
  obtain ⟨w1, w2⟩ := hS.win
  have notUt : ∀ {x p b i : U64} {e : Bool}, capA st s' x = .Untyped p b i e → x ≠ dest :=
      fun {x p b i e} hc ex => by
    have h := hS.dnu
    rw [← ex, hc] at h
    simp [isUtA] at h
  have srcNe : ∀ {x : U64} {p b i : U64} {e : Bool}, capA st s x = .Untyped p b i e → src ≠ x := fun {x p b i e} hc ex => by
    have h := hS.cnu
    rw [ex, hc] at h
    simp [isUtA] at h
  refine ⟨fun x hx hp => ?_, fun x hx p b i d hc y hy => ?_, fun x hx p b i d hc y hy hp => ?_,
    fun x hx y hy hxy p b i i' d d' hcx hcy => ?_, fun x hx p b i d hc => ?_,
    fun x hx p b i d hc y hy hyx hp hd => ?_, fun x y hd hu => ?_⟩
  -- reg
  · by_cases e : x = dest
    · rw [e]; exact hS.reg
    · rw [hk x hx e] at hp ⊢; exact hU.reg x hx hp
  -- inc
  · have hxd : x ≠ dest := notUt hc
    rw [hk x hx hxd] at hc
    rcases (hD y x).1 hy with h0 | ⟨hyd, ⟨-, hxs⟩ | h0⟩
    · have hyd : y ≠ dest := fun e => ndD x (by rw [← e]; exact h0)
      obtain ⟨hyO, -⟩ := desc_in hP h0
      obtain ⟨g1, g2, g3⟩ := hU.inc x hx p b i d hc y h0
      rw [hk y hyO hyd]; exact ⟨g1, g2, g3⟩
    · exact absurd hxs.symm (srcNe hc)
    · obtain ⟨g1, g2, g3⟩ := hU.inc x hx p b i d hc src h0
      rw [hyd]
      exact ⟨hS.dph, by omega, by omega⟩
  -- noov
  · have hxd : x ≠ dest := notUt hc
    rw [hk x hx hxd] at hc ⊢
    by_cases hyd : y = dest
    · rw [hyd]
      left
      rcases hU.noov x hx p b i d hc src hsrc hS.cph with g | ⟨g1, -⟩
      · unfold DisjRA at g ⊢
        omega
      · rw [hS.cnu] at g1; simp at g1
    · rw [hk y hy hyd] at hp ⊢
      exact hU.noov x hx p b i d hc y hy hp
  -- excl
  · have hxd : x ≠ dest := notUt hcx
    have hyd : y ≠ dest := notUt hcy
    rw [hk x hx hxd] at hcx; rw [hk y hy hyd] at hcy
    exact hU.excl x hx y hy hxy p b i i' d d' hcx hcy
  -- fib
  · have hxd : x ≠ dest := notUt hc
    rw [hk x hx hxd] at hc
    exact hU.fib x hx p b i d hc
  -- drange
  · have hxd : x ≠ dest := notUt hc
    rw [hk x hx hxd] at hc hd
    by_cases hyD : y = dest
    · rw [hyD] at hd hp ⊢
      have hd0 : ¬ DisjA (capA st s src) (capA st s x) := by
        intro hdisj
        apply hd
        unfold DisjA at hdisj ⊢
        omega
      rcases hU.drange x hx p b i d hc src hsrc (srcNe hc) hS.cph hd0 with g | g
      · exact Or.inl (dn (Or.inr g))
      · have h := hU.anc src x g (by rw [hc]; rfl)
        rw [hS.cnu] at h; simp at h
    · rw [hk y hy hyD] at hp hd
      rcases hU.drange x hx p b i d hc y hy hyx hp hd with g | g
      · exact Or.inl (up g)
      · exact Or.inr (up g)
  -- anc
  · rcases (hD y x).1 hd with h0 | ⟨hyd, -⟩
    · have hyd : y ≠ dest := fun e => ndD x (by rw [← e]; exact h0)
      have hxd : x ≠ dest := fun e => nDd y (by rw [← e]; exact h0)
      obtain ⟨hyO, hxO⟩ := desc_in hP h0
      rw [hk y hyO hyd] at hu; rw [hk x hxO hxd]; exact hU.anc x y h0 hu
    · rw [hyd, hS.dnu] at hu; simp at hu

/-- **Insertion of `dest` after `src` as its child, a `SubA` of the unchanged `src`** (`insSubGen` at `bp = true`). -/
theorem UtInvA.insSub {s s' : S} (hU : UtInvA st OS par s) (hP : ParIn OS par) {src dest : U64}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdp : ∀ z, par z ≠ some dest) (hdn : par dest = none)
    (hk : ∀ y ∈ OS, y ≠ dest → capA st s' y = capA st s y)
    (hS : SubA (capA st s' dest) (capA st s src)) :
    UtInvA st OS (Function.update par dest (some src)) s' := by
  simpa using hU.insSubGen hP hsrc hd hsd hdp hdn hk hS true

set_option maxHeartbeats 2000000 in
/-- **`insert_with_cap` of a subframe as `src`'s child keeps the tree** (module docstring). -/
theorem cdt.insert_with_cap.treeSub (hO : OSOK T Ω Sg OS) {s : S} (hT : TreeA st OS G par s) {src dest : U64}
    {nc sc : capability.Cap} (hsrc : src ∈ G.flatten) (hd : dest ∈ OS) (hd0 : capA st s dest = .Null)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (hA : SubA nc sc) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => TreeA st OS (insG src dest G)
      (Function.update par dest (some src)) s' ⦄ := by
  have hM := hT.lk
  have h0 : ∀ y ∈ OS, y ≠ 0#u64 := hO.nz
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have F := hM.lkF h0
  have os := inOS src hsrc
  have hs0 : capA st s src ≠ .Null := ((hM.members src).1 hsrc).2
  have hsc0 : sc ≠ .Null := by rw [← hsc]; exact hs0
  have dG : dest ∉ G.flatten := fun hm => ((hM.members dest).1 hm).2 hd0
  have hsd : src ≠ dest := fun e => dG (e ▸ hsrc)
  have hNm : NxA st s src ≠ 0#u64 → NxA st s src ∈ G.flatten := F.nxm _ hsrc
  have hNd : NxA st s src ≠ dest := fun e => by
    have h1 : NxA st s src ≠ 0#u64 := fun e0 => h0 dest hd (e ▸ e0)
    exact dG (e ▸ hNm h1)
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lr hO (LR.self s) os hd hsd hdc hsc hsc0 hw
    (fun h => inOS _ (hNm h))) (cdt.insert_with_cap.srcU hO os hd hsd hsc hw (fun h => inOS _ (hNm h)))) ?_
  rintro s' ⟨⟨hL, ed, -, ns, ek, -⟩, hsu⟩
  have hk : ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y := ek
  have hxk : capA st s' src = capA st s src := by
    rcases hsu.1 with e | ⟨p, b, j, e0, j1, es, -, -⟩
    · rw [e, hsc]
    · have h := hA.cnu
      rw [es] at h
      simp [isUtA] at h
  have hk' : ∀ y ∈ OS, y ≠ dest → capA st s' y = capA st s y := fun y hy hyd => by
    by_cases e : y = src
    · rw [e]; exact hxk
    · exact hk y hy e hyd
  have hLk : MdbLk st OS (insG src dest G) s' := by
    refine hM.ins h0 hsrc hd hd0 (by rw [ed]; exact hnc) (fun y hy hyd => ?_) ?_ ?_ ?_ (fun hN => ?_)
      (fun y hy h1 h2 => ?_) (fun y hy h1 h2 => ?_)
    · by_cases e : y = src
      · rw [e]
        exact ⟨fun h => absurd h ns, fun h => absurd h hs0⟩
      · rw [hk y hy e hyd]
    · rw [(hL src os).2]; simp
    · rw [(hL dest hd).1]; simp [hNd.symm]
    · rw [(hL dest hd).2]; simp [hsd.symm]
    · rw [(hL _ (inOS _ (hNm hN))).1]; simp [hN]
    · rw [(hL y hy).2]; simp [h1, h2]
    · rw [(hL y hy).1]; simp [h1, h2]
  refine ⟨hLk, by rw [insG_eq]; exact hT.tree.insert hsrc dG (Or.inl rfl), ?_⟩
  refine hT.ut.insSub hT.parIn os hd hsd (fun z e => dG (hT.tree.par_mem z dest e).2) ?_ hk' ?_
  · cases e : par dest with
    | none => rfl
    | some q => exact absurd (hT.tree.par_mem dest q e).1 dG
  · rw [ed, hsc]; exact hA

/-- **`insert_with_cap` of a subframe keeps `TR`** (`treeSub` + `utRev`). -/
theorem cdt.insert_with_cap.trSub (hO : OSOK T Ω Sg OS) {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hT : TreeA st OS G par s) (hR : UtRev st OS s) {src dest : U64} {nc sc : capability.Cap}
    (hsrc : src ∈ OS) (hs0 : capA st s src ≠ .Null) (hd : dest ∈ OS) (hd0 : capA st s dest = .Null)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (hA : SubA nc sc) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => TR st OS s' ⦄ := by
  have hsG : src ∈ G.flatten := (hT.lk.members src).2 ⟨hsrc, hs0⟩
  have F := hT.lk.lkF hO.nz
  have hsd : src ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  exact WP.spec_mono (WP.spec_and (cdt.insert_with_cap.treeSub hO hT hsG hd hd0 hdc hsc hw hnc hA)
    (cdt.insert_with_cap.utRev hO hR hsrc hd hsd hdc hsc (by rw [← hsc]; exact hs0) hw
      (fun h => ((hT.lk.members _).1 (F.nxm _ hsG h)).1))) fun _ ⟨h1, h2⟩ => ⟨⟨_, _, h1⟩, h2⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1

/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 4): **`find_high_asid` and `ept::find` against l4v's
`vspace_for_asid`**, the twins of `find_asid_findA` (`P3/VsFindA`) for the tags `ROOT_HIGH` and `ROOT_S2`.

* `ent_kind`: a nonzero pool entry under `VsRelA` names a root whose spec kind is its tag's (Stage 1, Stage 2, high);
* `HighFindRelA` / `S2FindRelA` and `find_high_asidA` / `ept_findA`: an `Ok w` is l4v's `vspace_for_asid` and a root of
  the right kind in the right set; an `Err` is l4v's `None` or a root of another kind.

Named premises: none (`hX` is `Stage2CoreA.obj`, as in `find_asid_findA`). New module.
-/
import Fl4ProofsA64.P3.A64ArchSwC
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

theorem rs2 : vspace.ROOT_HIGH = 2#u64 := by unfold vspace.ROOT_HIGH; rfl
theorem rss : vspace.ROOT_S2 = 1#u64 := by unfold vspace.ROOT_S2; rfl

theorem tag_eq_iff (w k : U64) (hk : k.val < 4) : w &&& 3#u64 = k ↔ tagA w = k.val := by
  constructor
  · intro h; unfold tagA; rw [← and3_valA, h]
  · intro h; apply UScalar.eq_of_val_eq; rw [and3_valA]; unfold tagA at h; exact h

/-- What the entry of a root says of its kind. -/
def RootKindOfTag (σ : State Unit) (X Y : Set U64) (w : U64) : Prop :=
  (tagA w = 0 ∧ rootKindAt σ (specPtr (untagA w)) = .stage1) ∨
  (tagA w = 1 ∧ rootKindAt σ (specPtr (untagA w)) = .stage2 ∧ untagA w ∈ X) ∨
  (tagA w = 2 ∧ rootKindAt σ (specPtr (untagA w)) = .high ∧ untagA w ∈ Y)

theorem ent_kind {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {mem : U64 → U64} {ksb : U64} {σ : State Unit}
    (hR : VsRelA Pp Tb Lv X Y mem ksb σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {w : U64} (hw : w ≠ 0#u64) (hk : EntKindA Tb Lv X Y w) : RootKindOfTag σ X Y w := by
  rcases hk with h | ⟨h0, hT, -⟩ | ⟨h1, hx⟩ | ⟨h2, hy⟩
  · exact absurd h hw
  · obtain ⟨t, hkt, -⟩ := hR.pt _ hT
    exact Or.inl ⟨h0, rootKind_ptA hkt⟩
  · obtain ⟨es, hes⟩ := hX _ hx
    exact Or.inr (Or.inl ⟨h1, rootKind_s2A hes, hx⟩)
  · obtain ⟨l1, hl, -⟩ := hR.high _ hy
    exact Or.inr (Or.inr ⟨h2, rootKind_highA hl, hy⟩)

/-- What `find_high_asid`'s result says of l4v's `vspace_for_asid`. -/
def HighFindRelA (σ : State Unit) (Y : Set U64) (a : Asid) : core.result.Result U64 error.LookupFault → Prop
  | .Ok w => vspaceForAsid a σ = some (specPtr w) ∧ rootKindAt σ (specPtr w) = .high ∧ w ∈ Y
  | .Err _ => ∀ p, vspaceForAsid a σ = some p → rootKindAt σ p ≠ .high

/-- What `ept::find`'s result says of l4v's `vspace_for_asid`. -/
def S2FindRelA (σ : State Unit) (X : Set U64) (a : Asid) : core.result.Result U64 error.LookupFault → Prop
  | .Ok w => vspaceForAsid a σ = some (specPtr w) ∧ rootKindAt σ (specPtr w) = .stage2 ∧ w ∈ X
  | .Err _ => ∀ p, vspaceForAsid a σ = some p → rootKindAt σ p ≠ .stage2

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : State Unit}

set_option maxHeartbeats 2000000 in
theorem find_high_asidA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es)))) {asid : U64}
    (h16 : asid.val < 65536) :
    vspace.find_high_asid st s asid ⦃ r => HighFindRelA σ Y (BitVec.ofNat 16 asid.val) r ⦄ := by
  unfold vspace.find_high_asid
  refine WP.spec_bind (find_asid_rawA hR h16) fun r hr => ?_
  rcases r with w | e
  · obtain ⟨hs, hw0, hk⟩ := hr
    have K := ent_kind hR hX hw0 hk
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rs2]
    split
    · rename_i hne
      have hne' : ¬ w &&& 3#u64 = 2#u64 := by simpa using hne
      have ht : tagA w ≠ 2 := fun h => hne' ((tag_eq_iff w 2#u64 (by decide)).2 h)
      refine (WP.spec_ok _).2 ?_
      show ∀ p, vspaceForAsid _ σ = some p → rootKindAt σ p ≠ .high
      intro p hp
      rw [hs] at hp
      obtain rfl := Option.some.inj hp
      rcases K with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
      · rw [h]; decide
      · rw [h]; decide
      · exact absurd h ht
    · rename_i hz
      have ht : w &&& 3#u64 = 2#u64 := by apply UScalar.eq_of_val_eq; simpa using hz
      have ht2 : tagA w = 2 := (tag_eq_iff w 2#u64 (by decide)).1 ht
      refine (WP.spec_ok _).2 ?_
      show vspaceForAsid _ σ = some (specPtr (w &&& (~~~ (3#u64 : U64)))) ∧ _
      have hu : w &&& (~~~ (3#u64 : U64)) = untagA w := rfl
      rw [hu]
      rcases K with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hk2, hy⟩
      · rw [ht2] at h; cases h
      · rw [ht2] at h; cases h
      · exact ⟨hs, hk2, hy⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    show ∀ p, vspaceForAsid _ σ = some p → rootKindAt σ p ≠ .high
    exact fun p hp => by
      have hr' : vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hr
      rw [hr'] at hp; cases hp

set_option maxHeartbeats 2000000 in
theorem ept_findA {s : S} (hR : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es)))) {asid : U64}
    (h16 : asid.val < 65536) :
    ept.find st s asid ⦃ r => S2FindRelA σ X (BitVec.ofNat 16 asid.val) r ⦄ := by
  unfold ept.find
  refine WP.spec_bind (find_asid_rawA hR h16) fun r hr => ?_
  rcases r with w | e
  · obtain ⟨hs, hw0, hk⟩ := hr
    have K := ent_kind hR hX hw0 hk
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rss]
    split
    · rename_i hne
      have hne' : ¬ w &&& 3#u64 = 1#u64 := by simpa using hne
      have ht : tagA w ≠ 1 := fun h => hne' ((tag_eq_iff w 1#u64 (by decide)).2 h)
      refine (WP.spec_ok _).2 ?_
      show ∀ p, vspaceForAsid _ σ = some p → rootKindAt σ p ≠ .stage2
      intro p hp
      rw [hs] at hp
      obtain rfl := Option.some.inj hp
      rcases K with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
      · rw [h]; decide
      · exact absurd h ht
      · rw [h]; decide
    · rename_i hz
      have ht : w &&& 3#u64 = 1#u64 := by apply UScalar.eq_of_val_eq; simpa using hz
      have ht1 : tagA w = 1 := (tag_eq_iff w 1#u64 (by decide)).1 ht
      refine (WP.spec_ok _).2 ?_
      show vspaceForAsid _ σ = some (specPtr (w &&& (~~~ (3#u64 : U64)))) ∧ _
      have hu : w &&& (~~~ (3#u64 : U64)) = untagA w := rfl
      rw [hu]
      rcases K with ⟨h, -⟩ | ⟨-, hk2, hx⟩ | ⟨h, -⟩
      · rw [ht1] at h; cases h
      · exact ⟨hs, hk2, hx⟩
      · rw [ht1] at h; cases h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    show ∀ p, vspaceForAsid _ σ = some p → rootKindAt σ p ≠ .stage2
    exact fun p hp => by
      have hr' : vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hr
      rw [hr'] at hp; cases hp

end

end

end Fl4ProofsA64.P3.Wit2

/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, RO3): **`VsUniqA` at a smaller Stage-2 table set** (`PtUnmT2A`'s
shrink-before-cap-write: `JAtZAX.shrinkT2A`).

* `S2ReachA.mono` / `S2EntryA.mono`: reachability at `T2' ⊆ T2` is reachability at `T2`;
* `S2WalkTabA.reachT2`: a `T2'`-entry in a slot of the walk's table makes that table `T2'`-reachable;
* `walk_shrinkT2`: **the walk of an address to a `T2'`-reachable entry stays inside `T2'`** (the forest property
  `inj2` identifies the `T2'`-path with the walk, as `walk_shrink2`);
* `VsUniqA.shrinkT2`: the record at `T2'` (`Stage-1` half and the caps unchanged).

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section t2
variable {th : TypedHeapA} {Pp S1 X Y T2 T2' : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {ksb : U64}
  {σ : Fl4SpecA64.State Unit}

theorem S2ReachA.mono (hT : T2' ⊆ T2) {q : U64} (h : S2ReachA Pp X T2' Sh2 mem σ q) :
    S2ReachA Pp X T2 Sh2 mem σ q := by
  induction h with
  | root ha => exact .root ha
  | stepRoot ha hi h3 hc => exact .stepRoot ha hi h3 (hT hc)
  | stepPt _ ht h12 hi h3 hc ih => exact .stepPt ih (hT ht) h12 hi h3 (hT hc)

theorem S2EntryA.mono (hT : T2' ⊆ T2) {w : U64} (h : S2EntryA Pp X T2' Sh2 mem σ w) :
    S2EntryA Pp X T2 Sh2 mem σ w := by
  rcases h with ⟨r, i, ha, hi, e⟩ | ⟨t, i, hr, ht, h12, hi, e⟩
  · exact Or.inl ⟨r, i, ha, hi, e⟩
  · exact Or.inr ⟨t, i, hr.mono hT, hT ht, h12, hi, e⟩

/-- **A `T2'`-entry in a slot of the walk's table makes that table `T2'`-reachable.** -/
theorem S2WalkTabA.reachT2 (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) (hT : T2' ⊆ T2) {t : U64} {sh n : Nat}
    {i : U64} (ht : S2WalkTabA Pp X T2 Sh2 mem σ t sh n) (hi : i.val < n)
    (hw : S2EntryA Pp X T2' Sh2 mem σ (peAF t i)) : S2ReachA Pp X T2' Sh2 mem σ t := by
  rcases ht with ⟨ha, rfl, rfl⟩ | ⟨htT, hr, rfl, rfl⟩
  · have hi1k : i.val < 1024 := by have := s2Top1k; omega
    rcases hw with ⟨r', i', ha', hi', e⟩ | ⟨t1, i1, hr1, ht1, h121, hi1', e⟩
    · have hi'1k : i'.val < 1024 := by have := s2Top1k; omega
      have := root_root_eq E ha'.1 ha.1 hi'1k hi1k e.symm
      subst this
      exact .root ha'
    · exact absurd e (root_tab_ne E ha.1 (hT ht1) hi1k hi1')
  · rcases hw with ⟨r', i', ha', hi', e⟩ | ⟨t1, i1, hr1, ht1, h121, hi1', e⟩
    · have hi'1k : i'.val < 1024 := by have := s2Top1k; omega
      exact absurd e.symm (root_tab_ne E ha'.1 htT hi'1k hi)
    · have := (peAF_injA_s (Nat.mod_eq_zero_of_dvd (E.tal t1 (hT ht1))) (Nat.mod_eq_zero_of_dvd (E.tal t htT))
        hi1' hi e.symm).1
      subst this
      exact hr1

/-- **The walk of an address to a `T2'`-reachable entry stays inside `T2'`.** -/
theorem walk_shrinkT2 (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ)
    (hT : T2' ⊆ T2) {va t w : U64} {sh n : Nat} (W : WalkSlotA (· ∈ T2) mem va t sh n w)
    (ht : S2WalkTabA Pp X T2 Sh2 mem σ t sh n) (hw : S2EntryA Pp X T2' Sh2 mem σ w) :
    S2ReachA Pp X T2' Sh2 mem σ t ∧ WalkSlotA (· ∈ T2') mem va t sh n w := by
  revert ht hw
  induction W with
  | here t sh n =>
    intro ht hw
    have hn := ht.n_pos
    exact ⟨ht.reachT2 E hT (walkIdx_lt va sh n hn.1 hn.2) hw, .here t sh n⟩
  | @down t sh n w h3 h12 hc W' ih =>
    intro ht hw
    have hn := ht.n_pos
    have hi := walkIdx_lt va sh n hn.1 hn.2
    obtain ⟨ht', hent⟩ := S2WalkTabA.step E ht hi h3 h12 hc
    obtain ⟨hR', hW'⟩ := ih ht' hw
    have key : ∀ q, S2EntryA Pp X T2' Sh2 mem σ q → (mem q &&& 3#u64) = 3#u64 →
        dTabA (mem q) = dTabA (mem (peAF t (walkIdx va sh n))) → dTabA (mem q) ∈ T2' →
        S2ReachA Pp X T2' Sh2 mem σ t ∧ dTabA (mem (peAF t (walkIdx va sh n))) ∈ T2' := by
      intro q hq hqv hdq hq2
      have := U.inj2 q _ (hq.mono hT) hent hqv h3 hdq (by rw [hdq]; exact hc)
      subst this
      exact ⟨ht.reachT2 E hT hi hq, by rw [← hdq]; exact hq2⟩
    obtain ⟨hr, hch⟩ : S2ReachA Pp X T2' Sh2 mem σ t ∧ dTabA (mem (peAF t (walkIdx va sh n))) ∈ T2' := by
      rcases hR'.inv with hr | ⟨r, i, ha, hi', h3', hc', hq⟩ | ⟨t1, i, hr1, ht1, h121, hi1, h3', hc', hq⟩
      · exact absurd rfl (E.t2x _ hc _ hr.1).1
      · exact key (peAF r i) (Or.inl ⟨r, i, ha, hi', rfl⟩) h3' hq.symm hc'
      · exact key (peAF t1 i) (Or.inr ⟨t1, i, hr1, ht1, h121, hi1, rfl⟩) h3' hq.symm hc'
    exact ⟨hr, .down t sh n w h3 h12 hch hW'⟩

/-- **`VsUniqA` at a smaller Stage-2 table set.** -/
theorem VsUniqA.shrinkT2 (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    (hT : T2' ⊆ T2) : VsUniqA th Pp S1 X Y T2' Sh2 mem ksb σ where
  t2 y hy ptr asid va hcap hP w hw h3 hd := by
    have hw0 := hw.mono hT
    obtain ⟨r, hr, hws⟩ := U.t2 y hy ptr asid va hcap (hT hP) w hw0 h3 hd
    refine ⟨r, hr, ?_⟩
    exact (walk_shrinkT2 E U hT hws (Or.inl ⟨hr.active, rfl, rfl⟩) hw).2
  s1 := U.s1
  out y hy ptr asid va hcap := ⟨(U.out y hy ptr asid va hcap).1, fun h => (U.out y hy ptr asid va hcap).2 (hT h)⟩
  inj2 w1 w2 h1 h2 v1 v2 hd hP := U.inj2 w1 w2 (h1.mono hT) (h2.mono hT) v1 v2 hd (hT hP)
  rootInj2 := U.rootInj2
  inj1 := U.inj1
  rootInj1 := U.rootInj1
  rootOnce := U.rootOnce
  ptOnce := U.ptOnce

end t2

end

end Fl4ProofsA64.P3

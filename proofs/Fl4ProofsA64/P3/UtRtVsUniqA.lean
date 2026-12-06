/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`): **`VsUniqA` across a creation's growth of the VSpace sets**
(`utGrow_vsUniqA`): from `UtVsGrowA` (only unreferenced objects join `Tb`, `X`, `Y`) and the new caps being old
page-table caps or unmapped ones naming no Stage-2 table. Every walk of the grown sets is an old one. No named premise.
New module.
-/
import Fl4ProofsA64.P3.UtVsGrowA
import Fl4ProofsA64.P3.VsUniqShrinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Classical

local notation "wa" => core.num.U64.wrapping_add

variable {th th' : TypedHeapA} {Pp Tb Tb' X X' Y Y' T2 : Set U64} {Lv Lv' Sh2 : U64 → Nat} {mem mem' : U64 → U64}
  {ksb : U64} {σ σ' : Fl4SpecA64.State Unit}

theorem utGrow_vsUniqA (V : VsRelA Pp Tb Lv X Y mem ksb σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (G : UtVsGrowA Pp Tb Tb' X X' Y Y' T2 Lv Lv' mem mem' ksb σ σ')
    (U : VsUniqA th Pp Tb X Y T2 Sh2 mem ksb σ)
    (hc : ∀ y, IsSlotA th' y → ∀ ptr asid va : U64, ∀ mp : Bool, capAtA mem' y = .PageTable ptr mp asid va →
      (∃ y0, IsSlotA th y0 ∧ capAtA mem y0 = .PageTable ptr mp asid va) ∨ (mp = false ∧ ptr ∉ Tb' ∧ ptr ∉ T2))
    (hnw : ∀ y0, IsSlotA th y0 → ∀ ptr asid va : U64, capAtA mem y0 = .PageTable ptr false asid va → ptr ∉ Tb')
    (hr : ∀ y, IsSlotA th' y → ∀ r, RootUnmA r (capAtA mem' y) →
      (∃ y0, IsSlotA th y0 ∧ RootUnmA r (capAtA mem y0) ∧ ∀ z, IsSlotA th' z → RootKindA r (capAtA mem' z) →
        z = y ∨ ∃ s, IsSlotA th s ∧ RootKindA r (capAtA mem s) ∧ s ≠ y0) ∨
      -- a root the creation just made: in no set, the only root-kind cap of its object
      (r ∉ Tb ∧ r ∉ X ∧ r ∉ Y ∧ ∀ z, IsSlotA th' z → RootKindA r (capAtA mem' z) → z = y))
    (hpr : ∀ y, IsSlotA th' y → ∀ r, PtUnmA r (capAtA mem' y) →
      (∃ y0, IsSlotA th y0 ∧ PtUnmA r (capAtA mem y0) ∧ ∀ z, IsSlotA th' z → PtKindA r (capAtA mem' z) →
        z = y ∨ ∃ s, IsSlotA th s ∧ PtKindA r (capAtA mem s) ∧ s ≠ y0) ∨
      -- a table the creation just made: the only `PageTable` cap of its object
      ∀ z, IsSlotA th' z → PtKindA r (capAtA mem' z) → z = y) :
    VsUniqA th' Pp Tb' X' Y' T2 Sh2 mem' ksb σ' := by
  -- Stage 2: entries and roots of the grown sets are old ones, with their words
  have e2 : ∀ w, S2EntryA Pp X' T2 Sh2 mem' σ' w → S2EntryA Pp X T2 Sh2 mem σ w ∧ mem' w = mem w := by
    intro w hw
    have hold : S2EntryA Pp X T2 Sh2 mem σ w := by
      rcases hw with ⟨r, i, hr, hi, e⟩ | ⟨t, i, hr, ht, h12, hi, e⟩
      · exact Or.inl ⟨r, i, utS2Root_oldA V G hr, hi, e⟩
      · exact Or.inr ⟨t, i, utS2Reach_oldA V E G hr, ht, h12, hi, e⟩
    exact ⟨hold, G.kext _ (hold.foot E.xal)⟩
  have root2 : ∀ asid r, S2RootOfAsidA Pp X' σ' asid r → S2RootOfAsidA Pp X σ asid r := by
    intro asid r h
    have ha := utS2Root_oldA V G h.active
    obtain ⟨-, p, f, h0, hp, ht, hk, hf⟩ := h
    rw [G.ktab] at ht
    rw [G.kheap p (Or.inl hp)] at hk
    exact ⟨ha.1, p, f, h0, hp, ht, hk, hf⟩
  have root2up : ∀ asid r, S2RootOfAsidA Pp X σ asid r → S2RootOfAsidA Pp X' σ' asid r := by
    rintro asid r ⟨hr, p, f, h0, hp, ht, hk, hf⟩
    exact ⟨G.xs hr, p, f, h0, hp, by rw [G.ktab]; exact ht, by rw [G.kheap p (Or.inl hp)]; exact hk, hf⟩
  -- Stage 1: walks of the grown sets are old ones, in old tables, with their words
  have e1 : ∀ tag sh t (i : U64), VsPathA Pp Tb' Y' mem' ksb tag sh t → i.val < 512 →
      VsPathA Pp Tb Y mem ksb tag sh t ∧ S1TabA Tb Y t ∧ mem' (peAF t i) = mem (peAF t i) := by
    intro tag sh t i hp hi
    have hold := utVsPath_oldA V G hp
    rcases (V.path_props hold).2 with ⟨ht, -, -⟩ | ⟨-, -, y, hy, -, rfl⟩
    · exact ⟨hold, Or.inl ht, G.kmem _ (.pt t i ht hi)⟩
    · exact ⟨hold, Or.inr ⟨y, hy, rfl⟩, G.kmem _ (.high y i hy hi)⟩
  have act1 : ∀ asid raw, ActiveAsidRootA mem ksb Pp asid raw → ActiveAsidRootA mem' ksb Pp asid raw := by
    rintro asid raw ⟨hi, lo, h1, h2, h3, pool, hp, h0, h4, h5, h6⟩
    exact ⟨hi, lo, h1, h2, h3, pool, hp, h0, (G.asid h1).trans h4, (G.kmem _ (.pool pool lo hp h2)).trans h5, h6⟩
  -- a Stage-2 walk reads old words only
  have w2 : ∀ va t sh n w, WalkSlotA (· ∈ T2) mem va t sh n w → S2WalkTabA Pp X T2 Sh2 mem σ t sh n →
      WalkSlotA (· ∈ T2) mem' va t sh n w := by
    intro va t sh n w W
    induction W with
    | here t sh n => intro _; exact .here t sh n
    | @down t sh n w h3 h12 hP W' ih =>
      intro ht
      have hn := ht.n_pos
      have hi := walkIdx_lt va sh n hn.1 hn.2
      obtain ⟨ht', hent⟩ := S2WalkTabA.step E ht hi h3 h12 hP
      have em : mem' (peAF t (walkIdx va sh n)) = mem (peAF t (walkIdx va sh n)) := G.kext _ (hent.foot E.xal)
      exact .down t sh n w (by rw [em]; exact h3) h12 (by rw [em]; exact hP) (by rw [em]; exact ih ht')
  have w1 : ∀ va t sh n w, WalkSlotA (S1TabA Tb Y) mem va t sh n w → n = 512 →
      (∃ tag, VsPathA Pp Tb Y mem ksb tag sh t) → S1TabA Tb Y t → WalkSlotA (S1TabA Tb' Y') mem' va t sh n w := by
    intro va t sh n w W
    induction W with
    | here t sh n => intro _ _ _; exact .here t sh n
    | @down t sh n w h3 h12 hP W' ih =>
      intro hn ht htb
      subst hn
      have hi := walkIdx_lt va sh 512 (by norm_num) (by norm_num)
      obtain ⟨tag, hp⟩ := ht
      have em : mem' (peAF t (walkIdx va sh 512)) = mem (peAF t (walkIdx va sh 512)) := by
        rcases htb with h | ⟨y, hy, rfl⟩
        · exact G.kmem _ (.pt t _ h hi)
        · exact G.kmem _ (.high y _ hy hi)
      have hP' : S1TabA Tb' Y' (dTabA (mem (peAF t (walkIdx va sh 512)))) :=
        hP.imp (fun h => G.tb h) fun ⟨y, hy, e⟩ => ⟨y, G.ys hy, e⟩
      exact .down t sh 512 w (by rw [em]; exact h3) h12 (by rw [em]; exact hP')
        (by rw [em]; exact ih rfl ⟨tag, .child hp htb h12 hi h3⟩ hP)
  exact
    { t2 := fun y hy ptr asid va hcap hT w hw h3 hd => by
        obtain ⟨y0, hy0, hc0⟩ := (hc y hy ptr asid va true hcap).resolve_right (fun h => by cases h.1)
        obtain ⟨hw0, em⟩ := e2 w hw
        rw [em] at h3 hd
        obtain ⟨r, hr, hws⟩ := U.t2 y0 hy0 ptr asid va hc0 hT w hw0 h3 hd
        exact ⟨r, root2up _ _ hr, w2 _ _ _ _ _ hws (Or.inl ⟨hr.active, rfl, rfl⟩)⟩
      s1 := fun y hy ptr asid va hcap _ tag sh t i hpath _ h12 hi h3 hd => by
        obtain ⟨y0, hy0, hc0⟩ := (hc y hy ptr asid va true hcap).resolve_right (fun h => by cases h.1)
        obtain ⟨hp0, htb0, em⟩ := e1 tag sh t i hpath hi
        rw [em] at h3 hd
        have hS : ptr ∈ Tb := hd ▸ V.child_tb hp0 htb0 h12 hi h3
        obtain ⟨raw, hact, hw⟩ := U.s1 y0 hy0 ptr asid va hc0 hS tag sh t i hp0 htb0 h12 hi h3 hd
        refine ⟨raw, act1 _ _ hact, ?_⟩
        rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
        · exact Or.inl ⟨h0, G.tb hr, w1 _ _ _ _ _ hws rfl ⟨0#u64, .native hact h0 hr⟩ (Or.inl hr)⟩
        · exact Or.inr ⟨h2, G.ys hy2, w1 _ _ _ _ _ hws rfl ⟨2#u64, .high hact h2 hy2⟩
            (Or.inr ⟨untagA raw, hy2, rfl⟩)⟩
      out := fun y hy ptr asid va hcap => by
        rcases hc y hy ptr asid va false hcap with ⟨y0, hy0, hc0⟩ | h
        · exact ⟨hnw y0 hy0 ptr asid va hc0, (U.out y0 hy0 ptr asid va hc0).2⟩
        · exact h.2
      inj2 := fun a b ha hb va vb e hT => by
        obtain ⟨ha0, ea⟩ := e2 a ha
        obtain ⟨hb0, eb⟩ := e2 b hb
        rw [ea] at va e hT
        rw [eb] at vb e
        exact U.inj2 a b ha0 hb0 va vb e hT
      rootInj2 := fun a1 a2 r h1 h2 => U.rootInj2 a1 a2 r (root2 _ _ h1) (root2 _ _ h2)
      inj1 := fun tag tag' sh sh' t t' i i' p1 _ s1 i1 v1 p2 _ s2 i2 v2 e _ => by
        obtain ⟨q1, b1, m1⟩ := e1 tag sh t i p1 i1
        obtain ⟨q2, b2, m2⟩ := e1 tag' sh' t' i' p2 i2
        rw [m1] at v1 e
        rw [m2] at v2 e
        exact U.inj1 tag tag' sh sh' t t' i i' q1 b1 s1 i1 v1 q2 b2 s2 i2 v2 e (V.child_tb q1 b1 s1 i1 v1)
      rootInj1 := fun a1 a2 raw h1 h2 => U.rootInj1 a1 a2 raw (G.root h1) (G.root h2)
      rootOnce := fun y hy r h => by
        have hI : RootInstA Pp X' mem' ksb σ' r → RootInstA Pp X mem ksb σ r := fun hi =>
          hi.imp (fun ⟨a, raw, h, e⟩ => ⟨a, raw, G.root h, e⟩) (fun ⟨a, h⟩ => ⟨a, root2 _ _ h⟩)
        rcases hr y hy r h with ⟨y0, hy0, h0, hz⟩ | ⟨h1, h2, h3, hz⟩
        · obtain ⟨hn, hu⟩ := U.rootOnce y0 hy0 r h0
          refine ⟨fun hi => hn (hI hi), fun z hz' hk => ?_⟩
          rcases hz z hz' hk with e | ⟨s, hs, hks, hne⟩
          · exact e
          · exact absurd (hu s hs hks) hne
        · refine ⟨fun hi => ?_, hz⟩
          rcases (hI hi |>.mem V) with h | h | h
          exacts [h1 h, h2 h, h3 h]
      ptOnce := fun y hy r h => by
        rcases hpr y hy r h with ⟨y0, hy0, h0, hz⟩ | hz
        · refine fun z hz' hk => ?_
          rcases hz z hz' hk with e | ⟨s, hs, hks, hne⟩
          · exact e
          · exact absurd (U.ptOnce y0 hy0 r h0 s hs hks) hne
        · exact hz }

end Fl4ProofsA64.P3

/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, G): **`VsUniqA` across linking a fresh Stage-2 table** (`VsUniqA.of_linkS2`):
one invalid descriptor `w0` of a reachable Stage-2 table or root is replaced by a table descriptor naming a zero table
`ptr ∉ T2`, and `ptr` joins `T2` (its shift `n` recorded in `Sh2`). The cap of `ptr` that was unmapped is now mapped at
`(asid, va)`, and `w0` is on the walk of `va` from the root installed at `asid`. The facts about caps are inputs:
the new cap is the only mapped cap naming `ptr` (`hcap`, `hmapped`) and no unmapped cap names it afterwards (`hOutU`,
from the unmapped-table-cap uniqueness conjunct). No premise. New module.
-/
import Fl4ProofsA64.P3.VsWalkS2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section link2
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
  {σ σ' : Fl4SpecA64.State Unit}

/-- A walk whose read words are kept or the one overwritten (which was not a valid descriptor) survives. -/
theorem WalkSlotA.of_link2 {P Q : U64 → Prop} (hPQ : ∀ x, P x → Q x) {w0 va t0 : U64} {n0 : Nat}
    (hword : ∀ t' sh' n', ((t' = t0 ∧ n' = n0) ∨ (P t' ∧ n' = 512)) →
      peAF t' (walkIdx va sh' n') ≠ w0 → mem' (peAF t' (walkIdx va sh' n')) = mem (peAF t' (walkIdx va sh' n')))
    (hold : (mem w0 &&& 3#u64) ≠ 3#u64) {t w : U64} {sh n : Nat}
    (hc : (t = t0 ∧ n = n0) ∨ (P t ∧ n = 512))
    (h : WalkSlotA P mem va t sh n w) : WalkSlotA Q mem' va t sh n w := by
  induction h with
  | here t sh n => exact .here t sh n
  | @down t sh n w h3 h12 hP hw ih =>
    have hne : peAF t (walkIdx va sh n) ≠ w0 := fun e => hold (e ▸ h3)
    have e : mem' (peAF t (walkIdx va sh n)) = mem (peAF t (walkIdx va sh n)) := hword t sh n hc hne
    refine .down t sh n w ?_ h12 ?_ ?_
    · rw [e]; exact h3
    · rw [e]; exact hPQ _ hP
    · rw [e]; exact ih (Or.inr ⟨hP, rfl⟩)

variable {ptr w0 : U64} {n : Nat}

/-- Stage-2 reach after the link was reach before, or the new table. -/
theorem S2ReachA.of_link2 (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hptr : ptr ∉ T2) (hm : ∀ b, ExtFootE X Y T2 b → b ≠ w0 → mem' b = mem b)
    (hP : PoolKeepA Pp σ σ') (hdn : dTabA (mem' w0) = ptr)
    (hz : ∀ j : U64, j.val < 512 → (mem' (peAF ptr j) &&& 3#u64) ≠ 3#u64) {q : U64}
    (h : S2ReachA Pp X (insert ptr T2) (Function.update Sh2 ptr n) mem' σ' q) :
    q = ptr ∨ S2ReachA Pp X T2 Sh2 mem σ q := by
  induction h with
  | root ha => exact Or.inr (.root (ha.of_spec hP.1 hP.2))
  | @stepRoot r i ha hi h3 hT =>
    have hf : ExtFootE X Y T2 (peAF r i) := rootFootE ha.1 (hxal r ha.1) (Nat.lt_of_lt_of_le hi s2Top1k)
    by_cases e : peAF r i = w0
    · left; rw [e, hdn]
    · right
      have ha0 := ha.of_spec hP.1 hP.2
      have e2 := hm _ hf e
      rw [e2] at h3 hT ⊢
      have hch := (s2_root_childA E ha0.1 ha0 hi h3).1
      exact .stepRoot ha0 hi h3 hch
  | @stepPt t i hr ht h12 hi h3 hT ih =>
    by_cases etp : t = ptr
    · subst etp; exact absurd h3 (hz i hi)
    · have ht0 : t ∈ T2 := (Set.mem_insert_iff.1 ht).resolve_left etp
      have ih0 : S2ReachA Pp X T2 Sh2 mem σ t := ih.resolve_left etp
      have h12' : 12 < Sh2 t := by simpa [Function.update_of_ne etp] using h12
      have hf : ExtFootE X Y T2 (peAF t i) := .s2pt t i ht0 hi
      by_cases e : peAF t i = w0
      · left; rw [e, hdn]
      · right
        have e2 := hm _ hf e
        rw [e2] at h3 hT ⊢
        have hch := (s2_child_validA E ih0 ht0 h12' hi h3).1
        exact .stepPt ih0 ht0 h12' hi h3 hch

/-- A valid word of a reachable Stage-2 entry names a tracked table. -/
theorem s2Entry_childA (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) {w : U64}
    (h : S2EntryA Pp X T2 Sh2 mem σ w) (h3 : (mem w &&& 3#u64) = 3#u64) : dTabA (mem w) ∈ T2 := by
  rcases h with ⟨r, i, ha, hi, e⟩ | ⟨t, i, hr, ht, h12, hi, e⟩
  · subst e; exact (s2_root_childA E ha.1 ha hi h3).1
  · subst e; exact (s2_child_validA E hr ht h12 hi h3).1

theorem S2EntryA.of_link2 (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ) (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hptr : ptr ∉ T2) (hm : ∀ b, ExtFootE X Y T2 b → b ≠ w0 → mem' b = mem b)
    (hP : PoolKeepA Pp σ σ') (hdn : dTabA (mem' w0) = ptr)
    (hz : ∀ j : U64, j.val < 512 → (mem' (peAF ptr j) &&& 3#u64) ≠ 3#u64) {w : U64}
    (h : S2EntryA Pp X (insert ptr T2) (Function.update Sh2 ptr n) mem' σ' w) :
    S2EntryA Pp X T2 Sh2 mem σ w ∨ ∃ j : U64, j.val < 512 ∧ w = peAF ptr j := by
  rcases h with ⟨r, i, ha, hi, e⟩ | ⟨t, i, hr, ht, h12, hi, e⟩
  · exact Or.inl (Or.inl ⟨r, i, ha.of_spec hP.1 hP.2, hi, e⟩)
  · by_cases etp : t = ptr
    · subst etp; exact Or.inr ⟨i, hi, e⟩
    · have ht0 : t ∈ T2 := (Set.mem_insert_iff.1 ht).resolve_left etp
      have h12' : 12 < Sh2 t := by simpa [Function.update_of_ne etp] using h12
      have hr0 := (S2ReachA.of_link2 E hxal hptr hm hP hdn hz hr).resolve_left etp
      exact Or.inl (Or.inr ⟨t, i, hr0, ht0, h12', hi, e⟩)

theorem VsUniqA.of_linkS2 (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (E : ExtVsRelA Pp S1 X Y T2 Sh2 mem σ)
    {asid va : U64} (hptr : ptr ∉ T2) (hnt : ptr ∉ S1)
    (hmE : ∀ b, ExtFootE X Y T2 b → b ≠ w0 → mem' b = mem b)
    (hV : ∀ b, VsFootA Pp S1 Y ksb b → mem' b = mem b)
    (hP : PoolKeepA Pp σ σ')
    (hold : (mem w0 &&& 3#u64) ≠ 3#u64) (hdn : dTabA (mem' w0) = ptr)
    (hz : ∀ j : U64, j.val < 512 → (mem' (peAF ptr j) &&& 3#u64) ≠ 3#u64)
    (hw : ∃ r, S2RootOfAsidA Pp X σ asid r ∧
      WalkSlotA (· ∈ T2) mem va r Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w0)
    (hcap : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y)
    (hnm : ∀ y, IsSlotA th y → ∀ a v : U64, capAtA mem y = .PageTable ptr true a v → a = asid ∧ v = va)
    (hOutU : ∀ y, IsSlotA th y → ∀ a v : U64, capAtA mem y = .PageTable ptr false a v → False) :
    VsUniqA th Pp S1 X Y (insert ptr T2) (Function.update Sh2 ptr n) mem' ksb σ' where
  t2 y hy ptr' asid' va' hc hT' w hw' h3 hd := by
    have hxal := E.xal
    have hwe := S2EntryA.of_link2 (n := n) E hxal hptr hmE hP hdn hz hw'
    have hfoot : ∀ va0 r' : U64, r' ∈ X → ∀ sh' : Nat,
        ExtFootE X Y T2 (peAF r' (walkIdx va0 sh' (Fl4SpecA64.s2Geom.topMask + 1))) :=
      fun va0 r' hr' sh' => rootFootE hr' (hxal r' hr')
        (Nat.lt_of_lt_of_le (walkIdx_lt va0 sh' _ (Nat.succ_pos _) (Nat.le_trans s2Top1k (by norm_num))) s2Top1k)
    have hwalk : ∀ va0 r : U64, r ∈ X → ∀ {w1 : U64}, WalkSlotA (· ∈ T2) mem va0 r Fl4SpecA64.s2Geom.topShift
        (Fl4SpecA64.s2Geom.topMask + 1) w1 →
        WalkSlotA (· ∈ insert ptr T2) mem' va0 r Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w1 :=
      fun va0 r hr w1 hw1 => WalkSlotA.of_link2 (P := (· ∈ T2)) (Q := (· ∈ insert ptr T2))
        (fun x hx => Set.mem_insert_of_mem _ hx) (t0 := r) (n0 := Fl4SpecA64.s2Geom.topMask + 1)
        (fun t' sh' n' hc' hne => by
          rcases hc' with ⟨e1, rfl⟩ | ⟨ht', rfl⟩
          · rw [e1]; exact hmE _ (hfoot va0 r hr sh') (e1 ▸ hne)
          · exact hmE _ (.s2pt t' _ ht' (walkIdx_lt va0 sh' 512 (by norm_num) (by norm_num))) hne)
        hold (Or.inl ⟨rfl, rfl⟩) hw1
    rcases hwe with hwo | ⟨j, hj, hwj⟩
    · have hf : ExtFootE X Y T2 w := hwo.foot hxal
      by_cases ew : w = w0
      · subst ew
        have hpp : ptr' = ptr := by rw [← hd, hdn]
        subst hpp
        have hc0 : capAtA mem y = .PageTable ptr' true asid' va' := by rw [← hcap y hy]; exact hc
        obtain ⟨h1, h2⟩ := hnm y hy asid' va' hc0
        subst h1; subst h2
        obtain ⟨r, hr, hws⟩ := hw
        exact ⟨r, hr.of_spec hP.1 hP.2, hwalk _ r hr.1 hws⟩
      · have f2 : mem' w = mem w := hmE w hf ew
        rw [f2] at h3 hd
        have hch := s2Entry_childA E hwo h3
        have hT0 : ptr' ∈ T2 := by
          rcases Set.mem_insert_iff.1 hT' with e | e
          · exact absurd (e ▸ hd ▸ hch) hptr
          · exact e
        have hne : ptr' ≠ ptr := fun e => hptr (e ▸ hT0)
        have hc0 : capAtA mem y = .PageTable ptr' true asid' va' := by rw [← hcap y hy]; exact hc
        obtain ⟨r, hr, hws⟩ := U.t2 y hy ptr' asid' va' hc0 hT0 w hwo h3 hd
        exact ⟨r, hr.of_spec hP.1 hP.2, hwalk _ r hr.1 hws⟩
    · rw [hwj] at h3; exact absurd h3 (hz j hj)
  s1 y hy ptr' asid' va' hc hS tag sh t i hpath htab h12 hi h3 hd := by
    have hc0 : capAtA mem y = .PageTable ptr' true asid' va' := by rw [← hcap y hy]; exact hc
    have path0 := hpath.of_mem hV
    have hf : mem' (peAF t i) = mem (peAF t i) := by
      rcases htab with ht | ⟨y0, hy0, rfl⟩
      · exact hV _ (.pt t i ht hi)
      · exact hV _ (.high y0 i hy0 hi)
    rw [hf] at h3 hd
    obtain ⟨raw, hact, hw1⟩ := U.s1 y hy ptr' asid' va' hc0 hS tag sh t i path0 htab h12 hi h3 hd
    have hact' : ActiveAsidRootA mem' ksb Pp asid' raw :=
      ActiveAsidRootA.of_mem (mem := mem') (mem' := mem) (Tb := S1) (Y := Y) (fun b hb => (hV b hb).symm) hact
    have hS1f : ∀ t' sh', S1TabA S1 Y t' →
        mem' (peAF t' (walkIdx va' sh' 512)) = mem (peAF t' (walkIdx va' sh' 512)) := by
      intro t' sh' h
      have hl := walkIdx_lt va' sh' 512 (by norm_num) (by norm_num)
      rcases h with ht | ⟨y0, hy0, rfl⟩
      · exact hV _ (.pt t' _ ht hl)
      · exact hV _ (.high y0 _ hy0 hl)
    refine ⟨raw, hact', ?_⟩
    rcases hw1 with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · refine Or.inl ⟨h0, hr, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inl hr)
      · exact hS1f _ _ h
    · refine Or.inr ⟨h2, hy2, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inr ⟨untagA raw, hy2, rfl⟩)
      · exact hS1f _ _ h
  out y hy ptr' asid' va' hc := by
    have hc0 : capAtA mem y = .PageTable ptr' false asid' va' := by rw [← hcap y hy]; exact hc
    refine ⟨(U.out y hy ptr' asid' va' hc0).1, fun h => ?_⟩
    rcases Set.mem_insert_iff.1 h with e | e
    · exact hOutU y hy asid' va' (e ▸ hc0)
    · exact (U.out y hy ptr' asid' va' hc0).2 e
  inj2 w1 w2 h1 h2 v1 v2 hd hT := by
    have hxal := E.xal
    have e1 := S2EntryA.of_link2 (n := n) E hxal hptr hmE hP hdn hz h1
    have e2 := S2EntryA.of_link2 (n := n) E hxal hptr hmE hP hdn hz h2
    rcases e1 with h1' | ⟨j, hj, hwj⟩
    swap
    · rw [hwj] at v1; exact absurd v1 (hz j hj)
    rcases e2 with h2' | ⟨j, hj, hwj⟩
    swap
    · rw [hwj] at v2; exact absurd v2 (hz j hj)
    by_cases b1 : w1 = w0 <;> by_cases b2 : w2 = w0
    · rw [b1, b2]
    · exfalso
      have f2 := hmE w2 (h2'.foot hxal) b2
      rw [f2] at hd v2
      subst b1
      exact hptr (by have := s2Entry_childA E h2' v2; rwa [← hd, hdn] at this)
    · exfalso
      have f1 := hmE w1 (h1'.foot hxal) b1
      rw [f1] at hd v1
      subst b2
      exact hptr (by have := s2Entry_childA E h1' v1; rwa [hd, hdn] at this)
    · have f1 := hmE w1 (h1'.foot hxal) b1
      have f2 := hmE w2 (h2'.foot hxal) b2
      rw [f1] at v1 hd hT
      rw [f2] at v2 hd
      have hch := s2Entry_childA E h1' v1
      exact U.inj2 w1 w2 h1' h2' v1 v2 hd hch
  rootInj2 a1 a2 r h1 h2 :=
    U.rootInj2 a1 a2 r (S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h1)
      (S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h2)
  inj1 tag tag' sh sh' t t' i i' p1 tb1 h12 hi v1 p2 tb2 h12' hi' v2 hd hS := by
    have hf : ∀ t i, S1TabA S1 Y t → i.val < 512 → mem' (peAF t i) = mem (peAF t i) := by
      intro t i htb hi
      rcases htb with ht | ⟨y0, hy0, rfl⟩
      · exact hV _ (.pt t i ht hi)
      · exact hV _ (.high y0 i hy0 hi)
    rw [hf t i tb1 hi] at v1 hd hS
    rw [hf t' i' tb2 hi'] at v2 hd
    exact U.inj1 tag tag' sh sh' t t' i i' (p1.of_mem hV) tb1 h12 hi v1 (p2.of_mem hV) tb2 h12' hi' v2 hd hS
  rootInj1 a1 a2 raw h1 h2 :=
    U.rootInj1 a1 a2 raw (ActiveAsidRootA.of_mem (Tb := S1) (Y := Y) hV h1)
      (ActiveAsidRootA.of_mem (Tb := S1) (Y := Y) hV h2)
  rootOnce y hy r h := by
    rw [hcap y hy] at h
    obtain ⟨hn, hu⟩ := U.rootOnce y hy r h
    refine ⟨fun hi => hn (hi.imp (fun ⟨a, raw, h1, e⟩ => ⟨a, raw, ActiveAsidRootA.of_mem (Tb := S1) (Y := Y) hV h1, e⟩)
      (fun ⟨a, h1⟩ => ⟨a, S2RootOfAsidA.of_spec hP.1.symm (fun p hp => (hP.2 p hp).symm) h1⟩)), fun z hz hk => ?_⟩
    rw [hcap z hz] at hk
    exact hu z hz hk
  ptOnce y hy r h z hz hk := by
    rw [hcap y hy] at h
    rw [hcap z hz] at hk
    exact U.ptOnce y hy r h z hz hk

end link2

end

end Fl4ProofsA64.P3

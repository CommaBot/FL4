/-
P4 (DESIGN.md §9), S4a, AArch64: **`storePte` of an invalid entry into a table of the subject's label** keeps
`Integrity` and `PasRefined` (l4v `store_pte_respects` + `store_InvalidPTE_state_objs_in_policy` +
`store_InvalidPTE_state_asids_to_policy`): the writing step under `unmap_page` / `unmap_page_table`.

* `getPt_mem`, `storePte_mem`: the memberships of `getPt` / `storePte`.
* `storePte_invalid_step`: the step lemma. The premise is `aag.objAbs (tableBase ptT p) = aag.subject` (the owner of the
  table): the caller derives it from `VsReach.owned` and the walk (`unmapPage`, `unmapPageTable`: next modules).

No premises.
-/
import Fl4ProofsA64.P4.AcVsUnmap
import Fl4ProofsA64.P4.AcCsMon

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem vsAssert_mem {σ : State Z} {c : Prop} {y : Unit × State Z}
    (h : y ∈ ((NonDet.assert c : SMonad Z Unit) σ).1) : c ∧ y = ((), σ) :=
  ⟨h.1, h.2⟩

theorem getPt_mem {σ : State Z} {b : ObjRef} {y : PT × State Z} (h : y ∈ ((getPt b : SMonad Z PT) σ).1) :
    σ.kheap b = some (.archObj (.pageTable y.1)) ∧ y.2 = σ := by
  unfold getPt NonDet.getsMap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (ptsOf σ, σ) := hy1
  subst e1
  have hv : ptsOf σ b = some y.1 ∧ y.2 = σ := by
    cases hh : ptsOf σ b with
    | none => simp [hh, NonDet.assertOpt, NonDet.fail] at h1
    | some pt => simp [hh, NonDet.assertOpt, NonDet.pure] at h1; rw [h1]; exact ⟨rfl, rfl⟩
  refine ⟨?_, hv.2⟩
  have hh := hv.1
  unfold ptsOf optMap aobjsOf aobjOf ptOf at hh
  unfold optMap at hh
  cases hk : σ.kheap b with
  | none => rw [hk] at hh; simp at hh
  | some ko' =>
    rw [hk] at hh
    cases ko' with
    | archObj ao =>
      cases ao with
      | pageTable vv => simp at hh; subst hh; rfl
      | _ => simp at hh
    | _ => simp at hh

theorem storePte_mem {σ : State Z} {ptT : PtType} {p : ObjRef} {pte : PTE} {x : Unit × State Z}
    (h : x ∈ ((storePte ptT p pte : SMonad Z Unit) σ).1) :
    ∃ pt, σ.kheap (tableBase ptT p) = some (.archObj (.pageTable pt)) ∧
      x = ((), updHeap σ (tableBase ptT p) (.archObj (.pageTable (ptUpd pt (tableIndex ptT p) pte)))) := by
  unfold storePte at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (tableBase ptT p, y1.2) := pure_mem hy2
  have e1 : y1 = ((), σ) := (vsAssert_mem hy1).2
  subst e1
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk3, e3⟩ := getPt_mem hy3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 : y4 = ((), y3.2) := (vsAssert_mem hy4).2
  subst e4
  unfold setPt at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  obtain ⟨hk5, e5⟩ := getPt_mem hy5
  obtain ⟨old, hold, rfl⟩ := setObject_memC h5
  refine ⟨y3.1, hk3, ?_⟩
  show ((), updHeap y5.2 _ _) = _
  rw [e5, e3]

/-- **Writing an invalid entry into a table of the subject's label.** -/
theorem storePte_invalid_step {σ : State Z} {ptT : PtType} {p : ObjRef} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs (tableBase ptT p) = aag.subject)
    (h : x ∈ ((storePte ptT p .invalidPTE : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨pt, hk, rfl⟩ := storePte_mem h
  refine ⟨Integrity.of_ownedUpd σ _ _ hown, ?_⟩
  exact hp.of_vsObjShrink hk rfl rfl rfl rfl (by simp [IsVsObj]) (by simp [IsVsObj]) (ptUpd_invalid_shrink pt _)

end

end Fl4ProofsA64.P4

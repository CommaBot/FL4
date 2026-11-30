/-
P3 (line mmuAD, gen 42b57, the Architect's ruling 02:11Z, step 4): **the deletion loop's finalisation step at the record
`VmEptDelSt`, the native VSpace caps** — a final page-table, page-directory, PDPT or PML4 cap, and a VSpace-mapped
frame cap of any finality (P3/DelW's `FinObjHypWRcZG finaliseCapVF` post, P3/VmDelFin's `FinPostVE`).

* **`VmEptState.finVsK`**: XTopJointFinVs's `JAtZB.finVsJb` (the native VSpace finalisation over `JAtZB`, its footprint
  `VsW` / `VKeep` exposed) at any `IsVsFin` cap with work, and P3/EptFinRoot's `VmEptState.ofVsW` with the spec frame
  P3/VsShrSpec's `vsShr_finaliseCap_arch`: `VmEptState` after at the exempt set `finVsJb` gives (`Z.vx`, but for an
  ASID pool cap).
* **`VmEptDelSt.finVsL`**: a final table cap (not an ASID pool), by P3/VmDelFin's `finLiftR`; the slot's `RdLX` by
  `rdLO_noRefB` with XTopJointFinVs's `JAtZB.vs_ready` and XTopJointWJLFin's `JAtZB.vs_tcbReady` (gen 42b57: both
  generalised in place from `JAtZ`), the slot's `VsPend` from `finVsJb`.
* **`VmEptDelSt.finFrVsL`**: a VSpace-mapped frame cap, final or not (`FinWork`'s mapped-frame case), by `finLift`.

`PPR0` by P3/VmDelFin's `ppr0_finaliseCapVF_arch`; these caps are not `FinaliseHooked`, so `finaliseCapVF` is
`finaliseCap` (P3/VirtF13). Premise: `ArchRefines` [P] only (as `JAtZB.finVsJb`). No named premise added. New file (root
import after P3/VsShrSpec).
-/
import Fl4Proofs.P3.VmDelFinNat
import Fl4Proofs.P3.VsShrSpec
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **A native VSpace finalisation at `VmEptState`** (module docstring). From `ArchRefines` [P]. -/
theorem VmEptState.finVsK [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {sl : Fl4Spec.CslotPtr} {c : capability.Cap} (hDS : DState (L := L) Z.th s σ Z.G) (hAs : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c)
    (hfinP : ∀ p bb, c = .AsidPool p bb → ∀ y, IsSlot Z.th y → y ≠ cslotAddr sl →
      Vs.VKey (capV (L.mem s) y) ≠ Vs.VKey c) (hvf : IsVsFin c)
    (hac : ∃ ac, absCap c = .archObjectCap ac) (b : Bool) (hw : FinWork c b) :
    objects.finalise_cap st arI s a c b false ⦃ r =>
      r.1.1 = finRem c b ∧ CleanCap r.1.2 ∧ CapWf r.1.2 ∧ ∃ σ',
        ((absCap r.1.1, absCap r.1.2), σ') ∈ (Fl4Spec.finaliseCap (Z := Unit) (absCap c) b σ).1 ∧
        (∃ E : Set U64, VmEptState (L := L) arI V X XL AR { Z with vx := E } H Cs Ac Lst D r.2.1 r.2.2 σ' ∧
          (E = Z.vx ∨ ∃ p bb, c = .AsidPool p bb)) ∧
        (Z.vx = ∅ → Vs.VsPend Z.th (L.mem r.2.1) (L.ksb r.2.1) (cslotAddr sl)) ∧
        SlotsSame Z.th (L.mem s) (L.mem r.2.1) ∧ L.ksb r.2.1 = L.ksb s ⦄ := by
  have B := J.1.1
  have Ap : VsApart (L := L) Z H Cs s := ⟨fun q z hq hqC => absurd (B.hscC q z hq) hqC⟩
  refine WP.spec_mono (B.finVsJb hA Ap hDS hAs hc hfinP hvf hac b hw) ?_
  rintro r ⟨h1, h2, h3, σ1, hm, ⟨E, B1, hE⟩, hPd, hSS, hkb, hW, hVK⟩
  obtain ⟨ac, hacE⟩ := hac
  have hP : VsShr σ σ1 := by rw [hacE] at hm; exact vsShr_finaliseCap_arch hm
  exact ⟨h1, h2, h3, σ1, hm, ⟨E, J.ofVsW B1 hSS hW hVK hP, hE⟩, hPd, hSS, hkb⟩

set_option maxHeartbeats 4000000 in
/-- **A final native table cap's finalisation at the record** (module docstring): a page-table, page-directory, PDPT or
PML4 cap. -/
theorem VmEptDelSt.finVsL [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR) {G : MdbGhost} {Vv : XVs}
    {kb : U64} (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {c : capability.Cap}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c) (hv : VsK c) (hnp : ∀ p bb, c ≠ .AsidPool p bb)
    (hfin : Fl4Spec.isFinalCap' (absCap c) σ) :
    objects.finalise_cap st arI s a c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) false ⦃ r =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl c r ⦄ := by
  have B := J.st.1.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  have hcv := capV_of_capAt hc
  have hxm : cslotAddr sl ∈ G.chains.flatten := (hDS.1.2.2.1.members _).2 ⟨hAs.isSlot, _, hc, fun h => by
    subst h
    rcases hv with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e⟩
  have hvf : IsVsFin c := by
    rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  have hac : ∃ ac, absCap c = .archObjectCap ac := by
    rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨_, rfl⟩
  have hw : FinWork c true := by
    refine Or.inl ⟨Or.inl rfl, ?_, ?_⟩
    · rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    · intro f l e
      rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        cases e
  have hn0 : ∀ q, ¬ RefsObj q c := fun q h => by
    rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact h
  have hh : ¬ Fl4Spec.FinaliseHooked (absCap c) := by
    rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact id
  have hr0 : finRem c true = .Null := by
    rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have ed : decide (Fl4Spec.isFinalCap' (absCap c) σ) = true := decide_eq_true hfin
  rw [ed]
  refine WP.spec_mono (J.st.finVsK arI hA hDS hAs hc (fun p bb e => absurd e (hnp p bb)) hvf hac true hw) ?_
  rintro r ⟨h1, h2, h3, σ1, hm, ⟨E, J1, hE⟩, hPd, hSS, hks⟩
  have hE' : E = (Z.mv G Vv).vx := hE.resolve_right fun ⟨p, bb, e⟩ => hnp p bb e
  subst hE'
  replace J1 : VmEptState (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D r.2.1 r.2.2 σ1 := J1
  have hcv1 : capV (L.mem r.2.1) (cslotAddr sl) = c := by rw [hSS.capV hAs.isSlot, hcv]
  have hr1 : r.1.1 = .Null := h1.trans hr0
  have hmV : ((absCap r.1.1, absCap r.1.2), σ1) ∈
      (Fl4Spec.finaliseCapVF (Z := Unit) (absCap c) (decide (Fl4Spec.isFinalCap' (absCap c) σ)) σ).1 := by
    rw [ed, VirtF13.finaliseCapVF_eq _ _ hh]; exact hm
  have hpp : PPR0 σ1 := by
    rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ppr0_finaliseCapVF_arch (fun _ h => by cases h) hmV J.pp
  refine J.finLiftR arI hkb hAs hc (by rw [ed]; exact hr0) hr1 h2 h3 hmV J1 hSS hks hpp
    ⟨rdLO_noRefB arI (Z := Z) (G := G) (V := Vv) J1.1.1 J1.1.1.live.1 (B.vs_ready hxm hcv hv hcv1)
      (by rw [hcv1]; exact hn0) (JAtZB.vs_tcbReady arI B hxm hcv hv hcv1), hPd⟩
    ⟨fun p l a' v h _ => ?_, fun p l a' v h _ => ?_⟩ (fun v h => ?_) fun t h => ?_
  all_goals (try rw [hcv1] at h)
  all_goals (subst h; rcases hv with ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ |
    ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> cases e)

set_option maxHeartbeats 4000000 in
/-- **A VSpace-mapped frame cap's finalisation at the record** (module docstring), final or not. -/
theorem VmEptDelSt.finFrVsL [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR) {G : MdbGhost} {Vv : XVs}
    {kb : U64} (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {p r asid va : U64} {sz : capability.FrameSize} {d : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Frame p sz r d true false asid va)) :
    objects.finalise_cap st arI s a (.Frame p sz r d true false asid va)
      (decide (Fl4Spec.isFinalCap' (absCap (.Frame p sz r d true false asid va)) σ)) false ⦃ res =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.Frame p sz r d true false asid va) res ⦄ := by
  have B := J.st.1.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  refine WP.spec_mono (J.st.finVsK arI hA hDS hAs hc (fun _ _ e => by cases e) rfl ⟨_, rfl⟩ _
    (Or.inr ⟨p, sz, r, d, false, asid, va, rfl⟩)) ?_
  rintro res ⟨h1, h2, h3, σ1, hm, ⟨E, J1, hE⟩, -, hSS, hks⟩
  have hE' : E = (Z.mv G Vv).vx := hE.resolve_right fun ⟨_, _, e⟩ => by cases e
  subst hE'
  replace J1 : VmEptState (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D res.2.1 res.2.2 σ1 := J1
  have hcv1 : capV (L.mem res.2.1) (cslotAddr sl) = .Frame p sz r d true false asid va := by
    rw [hSS.capV hAs.isSlot]; exact capV_of_capAt hc
  have hap0 : physF (.Frame p sz r d true false asid va) = false ∨ FrApartH H (.Frame p sz r d true false asid va) := by
    have h := J1.1.1.cobj hAs.isSlot
    rw [hcv1] at h
    exact Or.inr h
  have hmV : ((absCap res.1.1, absCap res.1.2), σ1) ∈ (Fl4Spec.finaliseCapVF (Z := Unit)
      (absCap (.Frame p sz r d true false asid va))
      (decide (Fl4Spec.isFinalCap' (absCap (.Frame p sz r d true false asid va)) σ)) σ).1 := by
    rw [VirtF13.finaliseCapVF_eq _ _ id]; exact hm
  exact J.finLift arI hkb hAs hc hap0 (fun q h => h) rfl rfl h1 h2 h3 hmV J1 hSS hks
    (ppr0_finaliseCapVF_arch (fun _ h => by cases h) hmV J.pp)
    ⟨fun _ _ _ _ h _ => (by rw [hcv1] at h; cases h), fun _ _ _ _ h _ => (by rw [hcv1] at h; cases h)⟩
    (fun v h => by cases h)

end

end

end Fl4Proofs.P3

/-
P4 (DESIGN.md §9), S4a, AArch64: **the unmap invocations keep `Integrity` and `PasRefined`** (l4v
`perform_page_invocation_pas_refined` for `PageUnmap`, `perform_page_table_invocation_pas_refined` for `PageTableUnmap`).

* `authDerived_unmapData`: clearing the map data of a frame / page-table cap confers no more.
* `cap_asid_owned`: the ASID in a cap held in a subject-labelled slot is the subject's.
* `performPgInvUnmap_step`: premises `RootAlignedA` ([J-align]), the slot is the subject's, and
  `capsOfState σ ctSlot = some (.archObjectCap cap)` ([J-slot], decode links the invocation's cap to its slot).
-/
import Fl4ProofsA64.P4.AcVsUnmapOps

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem cap_shape (a : ArchCap) (h : a.isFrameCap = true ∨ a.isPageTableCap = true) :
    (∃ p R sz d m, a = .frameCap p R sz d m) ∨ (∃ p R sz d m, a = .ext (.stage2FrameCap p R sz d m)) ∨
      (∃ p t m, a = .pageTableCap p t m) := by
  rcases a with _ | _ | ⟨p, R, sz, d, m⟩ | ⟨p, t, m⟩ | _ | _ | _ | e
  · exfalso; simp [ArchCap.isFrameCap, ArchCap.isPageTableCap] at h
  · exfalso; simp [ArchCap.isFrameCap, ArchCap.isPageTableCap] at h
  · exact Or.inl ⟨p, R, sz, d, m, rfl⟩
  · exact Or.inr (Or.inr ⟨p, t, m, rfl⟩)
  · exfalso; simp [ArchCap.isFrameCap, ArchCap.isPageTableCap] at h
  · exfalso; simp [ArchCap.isFrameCap, ArchCap.isPageTableCap] at h
  · exfalso; simp [ArchCap.isFrameCap, ArchCap.isPageTableCap] at h
  · cases e with
    | stage2VSpaceCap _ _ => exfalso; simp [ArchCap.isFrameCap, ArchCap.isPageTableCap] at h
    | highVSpaceCap _ _ => exfalso; simp [ArchCap.isFrameCap, ArchCap.isPageTableCap] at h
    | stage2FrameCap p R sz d m => exact Or.inr (Or.inl ⟨p, R, sz, d, m, rfl⟩)

theorem authDerived_unmapData (a : ArchCap) (h : a.isFrameCap = true ∨ a.isPageTableCap = true) :
    AuthDerived (.archObjectCap (updateMapData a none)) (.archObjectCap a) := by
  rcases cap_shape a h with ⟨p, R, sz, d, m, rfl⟩ | ⟨p, R, sz, d, m, rfl⟩ | ⟨p, t, m, rfl⟩
  all_goals exact
    { refs := fun o ho => by simpa [objRefsAc, archObjRefsAc, updateMapData, aobjRef, ArchCap.acapObj] using ho
      auth := fun x hx => by simpa [capAuthConferred, archCapAuthConferred, updateMapData] using hx
      untyped := fun o ho => by simpa [untypedRange] using ho
      reply := fun r r' hh => by cases hh
      asid := fun a' asid hh ha => by
        cases hh
        simp [acapAsid, updateMapData] at ha
      irq := fun i hi => by simpa [capIrqsControlled] using hi }

theorem mem_acapAsid_of_mapData {a : ArchCap} (h : a.isFrameCap = true ∨ a.isPageTableCap = true) {asid : Asid}
    {v : VSpaceRef} (hm : a.acapMapData = some (asid, v)) : asid ∈ acapAsid a := by
  rcases cap_shape a h with ⟨p, R, sz, d, m, rfl⟩ | ⟨p, R, sz, d, m, rfl⟩ | ⟨p, t, m, rfl⟩
  · simp [ArchCap.acapMapData] at hm; exact ⟨v, hm⟩
  · simp [ArchCap.acapMapData, ExtArchCap.frameMapData] at hm; exact ⟨v, hm⟩
  · simp [ArchCap.acapMapData] at hm; exact ⟨v, hm⟩

theorem cap_asid_owned {σ : State Z} (hp : PasRefined aag σ) {ctSlot : CslotPtr} {a : ArchCap}
    (hslot : capsOfState σ ctSlot = some (.archObjectCap a)) (hown : aag.objAbs ctSlot.1 = aag.subject) {asid : Asid}
    (hm : asid ∈ acapAsid a) : aag.asidAbs asid = aag.subject := by
  have := (CapPolicyOk.of_slot hp hslot).asid a asid rfl hm
  rw [hown] at this
  exact (hp.wf.1 _ this).symm

/-- Clearing the map data of the cap in the (subject's) slot. -/
theorem clearMap_setCap {σ : State Z} (hp : PasRefined aag σ) (cap : ArchCap) (ctSlot : CslotPtr)
    (hown : aag.objAbs ctSlot.1 = aag.subject) (hslot : capsOfState σ ctSlot = some (.archObjectCap cap))
    (hfc : cap.isFrameCap = true ∨ cap.isPageTableCap = true) {x : Unit × State Z}
    (h : x ∈ ((setCap (.archObjectCap (updateMapData cap none)) ctSlot : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨p, cref⟩ := ctSlot
  have hpol := CapPolicyOk.of_derived (σ' := σ) (CapPolicyOk.of_slot hp hslot)
    (authDerived_unmapData cap hfc) (fun _ _ hh => hh)
  obtain ⟨i2, p2, -⟩ := setCap_step hp hown hpol h
  exact ⟨i2, p2⟩

/-- The last step of the page unmap. -/
theorem unmapCapTail_step {σ : State Z} (hp : PasRefined aag σ) (cap : ArchCap) (ctSlot : CslotPtr)
    (hown : aag.objAbs ctSlot.1 = aag.subject) (hslot : capsOfState σ ctSlot = some (.archObjectCap cap))
    (hfc : cap.isFrameCap = true ∨ cap.isPageTableCap = true) {x : Unit × State Z}
    (h : x ∈ ((do
        let oldCap ← getCap ctSlot
        setCap (.archObjectCap (updateMapData oldCap.theArchCap none)) ctSlot : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨y3, hy3, h3⟩ := bind_mem h
  obtain ⟨hc3, e3⟩ := getCap_memC hy3
  have hc3' : y3.1 = .archObjectCap cap := by rw [hslot] at hc3; exact (Option.some.inj hc3).symm
  rw [e3] at h3
  rw [hc3'] at h3
  have hcap : (Cap.archObjectCap cap).theArchCap = cap := rfl
  rw [hcap] at h3
  exact clearMap_setCap hp cap ctSlot hown hslot hfc h3

/-- The last step of the page-table unmap. -/
theorem unmapCapTailPt_step {σ : State Z} (hp : PasRefined aag σ) (cap : ArchCap) (ctSlot : CslotPtr)
    (hown : aag.objAbs ctSlot.1 = aag.subject) (hslot : capsOfState σ ctSlot = some (.archObjectCap cap))
    (hfc : cap.isPageTableCap = true) {x : Unit × State Z}
    (h : x ∈ ((do
        let oldCap ← NonDet.liftM Cap.theArchCap (getCap ctSlot)
        setCap (.archObjectCap (updateMapData oldCap none)) ctSlot : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  unfold NonDet.liftM at hy1
  obtain ⟨y0, hy0, h0⟩ := bind_mem hy1
  obtain ⟨hc0, e0⟩ := getCap_memC hy0
  have hc0' : y0.1 = .archObjectCap cap := by rw [hslot] at hc0; exact (Option.some.inj hc0).symm
  have e1 : y1 = (cap, σ) := by
    have : y1 = (Cap.theArchCap y0.1, y0.2) := h0
    rw [this, hc0', e0]; rfl
  subst e1
  exact clearMap_setCap hp cap ctSlot hown hslot (Or.inr hfc) h1

/-- **`performPgInvUnmap` keeps `Integrity` and `PasRefined`.** -/
theorem performPgInvUnmap_step {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ) (cap : ArchCap)
    (ctSlot : CslotPtr) (hown : aag.objAbs ctSlot.1 = aag.subject)
    (hslot : capsOfState σ ctSlot = some (.archObjectCap cap)) {x : Unit × State Z}
    (h : x ∈ ((performPgInvUnmap cap ctSlot : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold performPgInvUnmap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨hfc, e1⟩ := vsAssert_mem hy1
  subst e1
  cases hm : cap.acapMapData with
  | none =>
    rw [hm] at h1
    exact unmapCapTail_step hp cap ctSlot hown hslot (Or.inl hfc) h1
  | some av =>
    obtain ⟨asid, vaddr⟩ := av
    rw [hm] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    obtain ⟨i1, p1, v1⟩ := unmapPage_step hp hroot _ asid vaddr _
      (cap_asid_owned hp hslot hown (mem_acapAsid_of_mapData (Or.inl hfc) hm)) hy2
    have hslot2 : capsOfState y2.2 ctSlot = some (.archObjectCap cap) := by rw [v1.nv.caps]; exact hslot
    obtain ⟨i2, p2⟩ := unmapCapTail_step p1 cap ctSlot hown hslot2 (Or.inl hfc) h2
    exact ⟨Integrity.trans i1 i2, p2⟩

end

end Fl4ProofsA64.P4

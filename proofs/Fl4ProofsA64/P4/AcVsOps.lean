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

/-- **`performPgInvUnmap` keeps `Integrity` and `PasRefined`.** -/
theorem performPgInvUnmap_step {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ) (cap : ArchCap)
    (ctSlot : CslotPtr) (hown : aag.objAbs ctSlot.1 = aag.subject)
    (hslot : capsOfState σ ctSlot = some (.archObjectCap cap)) {x : Unit × State Z}
    (h : x ∈ ((performPgInvUnmap cap ctSlot : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨p, cref⟩ := ctSlot
  unfold performPgInvUnmap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨hfc, e1⟩ := vsAssert_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have hstep : Integrity aag σ y2.2 ∧ PasRefined aag y2.2 ∧ VsStep σ y2.2 := by
    cases hm : cap.acapMapData with
    | none =>
      rw [hm] at hy2
      have : y2 = ((), σ) := hy2
      rw [this]
      exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩
    | some av =>
      obtain ⟨asid, vaddr⟩ := av
      rw [hm] at hy2
      exact unmapPage_step hp hroot _ asid vaddr _
        (cap_asid_owned hp hslot hown (mem_acapAsid_of_mapData (Or.inl hfc) hm)) hy2
  obtain ⟨i1, p1, v1⟩ := hstep
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hc3, e3⟩ := getCap_memC hy3
  rw [v1.nv.caps] at hc3
  have hc3' : y3.1 = .archObjectCap cap := by rw [hslot] at hc3; exact (Option.some.inj hc3).symm
  rw [e3] at h3
  rw [hc3'] at h3
  have hcap : (Cap.archObjectCap cap).theArchCap = cap := rfl
  rw [hcap] at h3
  have hslot2 : capsOfState y2.2 (p, cref) = some (.archObjectCap cap) := by rw [v1.nv.caps]; exact hslot
  have hpol := CapPolicyOk.of_derived (σ' := y2.2) (CapPolicyOk.of_slot p1 hslot2)
    (authDerived_unmapData cap (Or.inl hfc)) (fun _ _ hh => hh)
  obtain ⟨i2, p2, -⟩ := setCap_step p1 hown hpol h3
  exact ⟨Integrity.trans i1 i2, p2⟩

end

end Fl4ProofsA64.P4

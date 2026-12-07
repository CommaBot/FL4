/-
P4 (DESIGN.md §9), S4a, AArch64: **`performPtInvMap` and `performPgInvMap` keep `Integrity` and `PasRefined`** (l4v
`perform_page_table_invocation_pas_refined`, `perform_page_invocation_pas_refined`, map cases).

Premises (named, from decode, S4b): the slot is the subject's, the new cap satisfies `CapPolicyOk` ([W-cap]: its ASID
is the subject's, the objects it names are the subject's or allowed), the table written is the subject's, and
`MapPre` ([J-empty], [W-link]; `AcVsMap`).
-/
import Fl4ProofsA64.P4.AcVsMap

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem CapSlotUpd.nonVs {cref : CnodeIndex} {c : Cap} {ko ko' : KernelObject} (h : CapSlotUpd cref c ko ko') :
    ¬ IsVsObj ko ∧ ¬ IsVsObj ko' := by
  cases ko <;> cases ko' <;> simp [CapSlotUpd, IsVsObj] at h ⊢

theorem setCap_vsKeep {σ : State Z} {c : Cap} {p : ObjRef} {cref : CnodeIndex} {x : Unit × State Z}
    (h : x ∈ ((setCap c (p, cref) : SMonad Z Unit) σ).1) : VsKeepA σ x.2 := by
  obtain ⟨ko, ko', hk, hup, rfl⟩ := setCap_mem h
  obtain ⟨n1, n2⟩ := hup.nonVs
  exact VsKeepA.of_update hk n1 n2 rfl rfl

theorem MapPre.of_keep {σ σ' : State Z} {Q : ObjRef} {e : PTE} (hK : VsKeepA σ σ') (hm : MapPre aag σ Q e) :
    MapPre aag σ' Q e where
  edges := hm.edges
  newTbl ht := by
    obtain ⟨pt0, hpt0, hemp, hne⟩ := hm.newTbl ht
    refine ⟨pt0, ?_, hemp, hne⟩
    have h1 : vsOf (σ'.kheap (pptrFromPte e)) = vsOf (σ.kheap (pptrFromPte e)) :=
      congrFun (congrArg Prod.fst hK) (pptrFromPte e)
    rw [hpt0] at h1
    have h2 : vsOf (some (.archObj (.pageTable pt0))) = some (.archObj (.pageTable pt0)) := by simp [vsOf, IsVsObj]
    rw [h2] at h1
    exact (vsOf_eq_some.mp h1).1

theorem tlbWhen_mon (c : Prop) [Decidable c] (md : Option (Asid × VSpaceRef)) {σ : State Z} {x : Unit × State Z}
    (h : x ∈ ((NonDet.when c (do
        let (asid, vaddr) ← NonDet.assertOpt md
        invalidateTlbByAsidVa asid vaddr : SMonad Z Unit) : SMonad Z Unit) σ).1) : MOnly σ x.2 := by
  unfold NonDet.when at h
  by_cases hc : c
  · rw [if_pos hc] at h
    obtain ⟨y1, hy1, h1⟩ := bind_mem h
    cases md with
    | none => simp [NonDet.assertOpt, NonDet.fail] at hy1
    | some av =>
      obtain ⟨asid, vaddr⟩ := av
      have e1 : y1 = ((asid, vaddr), σ) := hy1
      subst e1
      exact invalidateTlbByAsidVa_mon asid vaddr h1
  · rw [if_neg hc] at h
    have : x = ((), σ) := h
    subst this
    exact MOnly.refl _

/-- **`performPtInvMap` keeps `Integrity` and `PasRefined`.** -/
theorem performPtInvMap_step {σ : State Z} (hp : PasRefined aag σ) (cap : ArchCap) (ctSlot : CslotPtr) (pte : PTE)
    (slot : ObjRef) (level : VmLevel) (hown : aag.objAbs ctSlot.1 = aag.subject)
    (hpol : CapPolicyOk aag σ ctSlot.1 (.archObjectCap cap))
    (hQ : aag.objAbs (tableBase (levelType level) slot) = aag.subject)
    (hm : MapPre aag σ (tableBase (levelType level) slot) pte) {x : Unit × State Z}
    (h : x ∈ ((performPtInvMap cap ctSlot pte slot level : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨p, cref⟩ := ctSlot
  unfold performPtInvMap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨i1, p1, -⟩ := setCap_step hp hown hpol hy1
  have hK := setCap_vsKeep hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨i2, p2, v2⟩ := storePte_map_step p1 hQ (hm.of_keep hK) hy2
  have m3 := doMachineOp_MOnly (machineOpLift_keep _) h2
  obtain ⟨i3, p3, -⟩ := MOnly.step p2 m3
  exact ⟨Integrity.trans i1 (Integrity.trans i2 i3), p3⟩

/-- **`performPgInvMap` keeps `Integrity` and `PasRefined`.** -/
theorem performPgInvMap_step {σ : State Z} (hp : PasRefined aag σ) (cap : ArchCap) (ctSlot : CslotPtr) (pte : PTE)
    (slot : ObjRef) (level : VmLevel) (hown : aag.objAbs ctSlot.1 = aag.subject)
    (hpol : CapPolicyOk aag σ ctSlot.1 (.archObjectCap cap))
    (hQ : aag.objAbs (tableBase (levelType level) slot) = aag.subject)
    (hm : MapPre aag σ (tableBase (levelType level) slot) pte) {x : Unit × State Z}
    (h : x ∈ ((performPgInvMap cap ctSlot pte slot level : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨p, cref⟩ := ctSlot
  unfold performPgInvMap at h
  obtain ⟨y0, hy0, h0⟩ := bind_mem h
  obtain ⟨-, e0⟩ := getPte_mem hy0
  obtain ⟨y1, hy1, h1⟩ := bind_mem h0
  rw [e0] at hy1
  obtain ⟨i1, p1, -⟩ := setCap_step hp hown hpol hy1
  have hK := setCap_vsKeep hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨i2, p2, v2⟩ := storePte_map_step p1 hQ (hm.of_keep hK) hy2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have m3 := doMachineOp_MOnly (machineOpLift_keep _) hy3
  obtain ⟨i3, p3, -⟩ := MOnly.step p2 m3
  have m4 := tlbWhen_mon _ _ h3
  obtain ⟨i4, p4, -⟩ := MOnly.step p3 m4
  exact ⟨Integrity.trans i1 (Integrity.trans i2 (Integrity.trans i3 i4)), p4⟩

end

end Fl4ProofsA64.P4

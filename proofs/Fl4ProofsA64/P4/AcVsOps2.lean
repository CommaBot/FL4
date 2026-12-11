/-
P4 (DESIGN.md §9), S4a, AArch64: **`performPtInvUnmap` keeps `Integrity` and `PasRefined`** (l4v
`perform_page_table_invocation_pas_refined`, unmap case).

* `slots_tableBase`: every slot `uptoEnumStep p (p+8) (p + mask b)` lists lies in the table at `p`.
* `mapMx_storePte_step`: clearing a list of slots of owned tables.
* `performPtInvUnmap_step`: premises `RootAlignedA` ([J-align]), the cap's table is aligned to its size
  (`hcal`, [J-align], l4v `cap_aligned`), the slot is the subject's and holds the cap ([J-slot]).
-/
import Fl4ProofsA64.P4.AcVsOps
import Fl4ProofsA64.P4.AcUtMem2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem slots_off {b : Nat} (hb : b = 12 ∨ b = 13) {p slot : Word} (hal : isAligned p b)
    (hs : slot ∈ uptoEnumStep p (p + BitVec.ofNat 64 wordSize) (p + mask b)) : (slot - p).toNat < 2 ^ b := by
  obtain ⟨k, hk⟩ := hal
  have hp64 := p.isLt
  rcases hb with rfl | rfl
  · have e12 : (mask 12 : Word) = BitVec.ofNat 64 4095 := by unfold mask; decide
    have hno : p.toNat + 2 ^ 12 ≤ 2 ^ 64 := by omega
    have hb := uptoEnumStep_bound (L := 2 ^ 12) (a := p) (c := p + mask 12) (p := slot) (by decide) (by decide)
      hno (by decide) (by rw [e12]; bv_omega) hs
    rw [BitVec.toNat_sub]
    omega
  · have e13 : (mask 13 : Word) = BitVec.ofNat 64 8191 := by unfold mask; decide
    have hno : p.toNat + 2 ^ 13 ≤ 2 ^ 64 := by omega
    have hb := uptoEnumStep_bound (L := 2 ^ 13) (a := p) (c := p + mask 13) (p := slot) (by decide) (by decide)
      hno (by decide) (by rw [e13]; bv_omega) hs
    rw [BitVec.toNat_sub]
    omega

theorem slots_tableBase {ptT : PtType} {p slot : ObjRef} (hal : isAligned p (ptBits ptT))
    (hs : slot ∈ uptoEnumStep p (p + ((1 : Word) <<< pteBits)) (p + mask (ptBits ptT))) :
    tableBase ptT slot = p := by
  have h8 : (1 : Word) <<< pteBits = BitVec.ofNat 64 wordSize := by
    unfold pteBits wordSizeBits wordSize; decide
  rw [h8] at hs
  have hoff := slots_off (ptBits_cases ptT) hal hs
  have e : p + (slot - p) = slot := by bv_omega
  have := tableBase_slot (ptT := ptT) hal hoff
  rwa [e] at this

theorem mapMx_storePte_step {ptT : PtType} :
    ∀ (l : List ObjRef) {σ : State Z} {x : Unit × State Z}, PasRefined aag σ →
      (∀ s ∈ l, aag.objAbs (tableBase ptT s) = aag.subject) →
      x ∈ ((NonDet.mapMx (fun s => storePte ptT s .invalidPTE) l : SMonad Z Unit) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ VsStep σ x.2
  | [], σ, x, hp, _, h => by
    have : x = ((), σ) := h
    subst this
    exact ⟨Integrity.refl _ _, hp, VsStep.refl _⟩
  | a :: tl, σ, x, hp, ho, h => by
    obtain ⟨y, hy, h1⟩ := bind_mem (m := storePte ptT a .invalidPTE) (f := fun _ => NonDet.mapMx _ tl) h
    obtain ⟨i1, p1⟩ := storePte_invalid_step hp (ho a (List.mem_cons_self ..)) hy
    obtain ⟨i2, p2, v2⟩ := mapMx_storePte_step tl p1 (fun s hs => ho s (List.mem_cons_of_mem _ hs)) h1
    exact ⟨Integrity.trans i1 i2, p2, (VsStep.storePte hy).trans v2⟩

/-- **`performPtInvUnmap` keeps `Integrity` and `PasRefined`.** -/
theorem performPtInvUnmap_step {σ : State Z} (hp : PasRefined aag σ) (hroot : RootAlignedA σ) (cap : ArchCap)
    (ctSlot : CslotPtr) (hown : aag.objAbs ctSlot.1 = aag.subject)
    (hslot : capsOfState σ ctSlot = some (.archObjectCap cap))
    (hcal : cap.acapMapData ≠ none → isAligned cap.acapObj (ptBits cap.acapPtType)) {x : Unit × State Z}
    (h : x ∈ ((performPtInvUnmap cap ctSlot : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold performPtInvUnmap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  obtain ⟨hpc, e1⟩ := vsAssert_mem hy1
  subst e1
  cases hm : cap.acapMapData with
  | none =>
    rw [hm] at h1
    exact unmapCapTailPt_step hp cap ctSlot hown hslot hpc h1
  | some av =>
    obtain ⟨asid, vaddr⟩ := av
    rw [hm] at h1
    have hpobj : aag.objAbs cap.acapObj = aag.subject := by
      have hobj : cap.acapObj ∈ objRefsAc (.archObjectCap cap) := by
        rcases cap with _ | _ | _ | ⟨p, t, m⟩ | _ | _ | _ | _ <;> simp [ArchCap.isPageTableCap] at hpc
        simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj]
      have hau : Auth.control ∈ capAuthConferred (.archObjectCap cap) := by
        rcases cap with _ | _ | _ | ⟨p, t, m⟩ | _ | _ | _ | _ <;> simp [ArchCap.isPageTableCap] at hpc
        simp [capAuthConferred, archCapAuthConferred]
      have := (CapPolicyOk.of_slot hp hslot).objs _ _ hobj hau
      rw [hown] at this
      exact (hp.wf.1 _ this).symm
    obtain ⟨z0, hz0, h0⟩ := bind_mem h1
    have ez0 : z0 = (cap.acapObj, σ) := hz0
    subst ez0
    obtain ⟨z1, hz1, h1'⟩ := bind_mem h0
    obtain ⟨i1, p1, v1⟩ := unmapPageTable_step hp hroot asid vaddr _
      (cap_asid_owned hp hslot hown (mem_acapAsid_of_mapData (Or.inr hpc) hm)) hz1
    obtain ⟨z2, hz2, h2'⟩ := bind_mem h1'
    have ez2 : z2 = (_, z1.2) := hz2
    subst ez2
    obtain ⟨z3, hz3, h3'⟩ := bind_mem h2'
    obtain ⟨i3, p3, v3⟩ := mapMx_storePte_step (ptT := cap.acapPtType) _ p1
      (fun s hs => by rw [slots_tableBase (hcal (by rw [hm]; simp)) hs]; exact hpobj) hz3
    obtain ⟨z4, hz4, h4'⟩ := bind_mem h3'
    have m4 := doMachineOp_MOnly (machineOpLift_keep _) hz4
    obtain ⟨i4, p4, -⟩ := MOnly.step p3 m4
    have hslot2 : capsOfState z4.2 ctSlot = some (.archObjectCap cap) := by
      have := (v1.trans (v3.trans (VsStep.of_mOnly m4))).nv.caps
      rw [this]; exact hslot
    obtain ⟨i5, p5⟩ := unmapCapTailPt_step p4 cap ctSlot hown hslot2 hpc h4'
    exact ⟨Integrity.trans i1 (Integrity.trans i3 (Integrity.trans i4 i5)), p5⟩

end

end Fl4ProofsA64.P4

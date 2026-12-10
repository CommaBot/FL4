/-
P4 (DESIGN.md §9), confidentiality **C8-A3, stage S1b: from the integrity-side `*InvOk` to the premises of the C7-A3 theorems.**

`MapInvOk`, `AsidPoolInvOk`, `AsidCtlInvOk`, `UnmapInvOk` / `PtInvOk` (`AcVsTop`) give the readability and ownership premises. Explicit
extra premises: `PasRefined` (ASID control and the unmaps), `PolicyWfNI` (ASID control, for `CdtLab`) and **`RootAlignedA`** (the unmaps),
which no `*InvOk` gives. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchUnmapPtInv
import Fl4ProofsA64.P4.ConfArchAsidCtl
import Fl4ProofsA64.P4.AcVsTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State DetExt}

theorem MapInvOk.reads {ctSlot : CslotPtr} {cap : ArchCap} {pte : PTE} {slot : ObjRef} {level : VmLevel}
    (h : MapInvOk aag σ ctSlot cap pte slot level) : aag.canRead ctSlot.1 ∧ aag.canRead (tableBase (levelType level) slot) :=
  ⟨canRead_of_owned h.1, canRead_of_owned h.2.2.1⟩

theorem AsidPoolInvOk.reads {asid : Asid} {poolPtr : ObjRef} {ctSlot : CslotPtr}
    (h : AsidPoolInvOk aag σ (.assign asid poolPtr ctSlot)) : aag.canRead ctSlot.1 ∧ aag.canRead poolPtr := by
  obtain ⟨acap, h1, -, -, -, hp⟩ := h
  exact ⟨canRead_of_owned h1, canRead_of_owned hp.own⟩

theorem AsidCtlInvOk.reads {frame : ObjRef} {slot parent : CslotPtr} {base : Asid}
    (h : AsidCtlInvOk aag σ (.makePool frame slot parent base)) (hp : PasRefined aag σ) (hn : PolicyWfNI aag) :
    aag.canRead parent.1 ∧ aag.canRead slot.1 ∧ aag.canRead frame ∧ aag.objAbs parent.1 = aag.objAbs slot.1 ∧ CdtLab aag σ := by
  obtain ⟨-, hreg, hpar, hsl, -⟩ := h
  have hfr : aag.objAbs frame = aag.subject := hreg frame le_rfl (by have := Nat.two_pow_pos pageBits; omega)
  exact ⟨canRead_of_owned hpar, canRead_of_owned hsl, canRead_of_owned hfr, hpar.trans hsl.symm, CdtLab.ofPas hp hn⟩

/-- A mapped frame or page-table capability in the subject's slot: its ASID is the subject's. -/
theorem UnmapInvOk.unmapOk {ctSlot : CslotPtr} {cap : ArchCap} (h : UnmapInvOk aag σ ctSlot cap)
    (hc : cap.isFrameCap = true ∨ cap.isPageTableCap = true) (hp : PasRefined aag σ) (hr : RootAlignedA σ) :
    ∀ a v, cap.acapMapData = some (a, v) → UnmapOk aag a σ :=
  fun _ _ hm => ⟨cap_asid_owned hp h.2 h.1 (mem_acapAsid_of_mapData hc hm), hp, hr⟩

/-- A page-table capability in the subject's slot: the table object is the subject's. -/
theorem UnmapInvOk.tableOwned {ctSlot : CslotPtr} {cap : ArchCap} (h : UnmapInvOk aag σ ctSlot cap)
    (hc : cap.isPageTableCap = true) (hp : PasRefined aag σ) : aag.objAbs cap.acapObj = aag.subject := by
  have hm : cap.acapObj ∈ objRefsAc (.archObjectCap cap) ∧ Auth.control ∈ capAuthConferred (.archObjectCap cap) := by
    cases cap <;> simp [ArchCap.isPageTableCap] at hc
    exact ⟨by simp [objRefsAc, archObjRefsAc, aobjRef, ArchCap.acapObj], by simp [capAuthConferred, archCapAuthConferred]⟩
  have e := hp.objs _ _ _ (.caps ctSlot _ cap.acapObj .control h.2 hm.1 hm.2)
  rw [h.1] at e
  exact (hp.wf.1 _ e).symm

/-! ### The C7-A3 theorems with the integrity-side premises -/

variable {l : L}

theorem performPgInvMap_rr_invOk (cap : ArchCap) (ctSlot : CslotPtr) (pte : PTE) (slot : ObjRef) (level : VmLevel) :
    ReadsRespects aag l (fun σ : State DetExt => MapInvOk aag σ ctSlot cap pte slot level)
      (performPgInvMap cap ctSlot pte slot level : SMonad DetExt Unit) :=
  fun s t hI hA hs ht x hx y hy => performPgInvMap_rr aag l cap ctSlot pte slot level s t hI hA hs.reads ht.reads x hx y hy

theorem performPtInvMap_rr_invOk (cap : ArchCap) (ctSlot : CslotPtr) (pte : PTE) (slot : ObjRef) (level : VmLevel) :
    ReadsRespects aag l (fun σ : State DetExt => MapInvOk aag σ ctSlot cap pte slot level)
      (performPtInvMap cap ctSlot pte slot level : SMonad DetExt Unit) :=
  fun s t hI hA hs ht x hx y hy => performPtInvMap_rr aag l cap ctSlot pte slot level s t hI hA hs.reads ht.reads x hx y hy

theorem performAsidPoolInvocation_rr_invOk (asid : Asid) (poolPtr : ObjRef) (ctSlot : CslotPtr) :
    ReadsRespects aag l (fun σ : State DetExt => AsidPoolInvOk aag σ (.assign asid poolPtr ctSlot))
      (performAsidPoolInvocation (.assign asid poolPtr ctSlot) : SMonad DetExt Unit) :=
  fun s t hI hA hs ht x hx y hy => performAsidPoolInvocation_rr aag l asid poolPtr ctSlot s t hI hA hs.reads ht.reads x hx y hy

theorem performAsidControlInvocation_rr_invOk (hn : PolicyWfNI aag) (frame : ObjRef) (slot parent : CslotPtr) (base : Asid) :
    ReadsRespects aag l (fun σ : State DetExt => AsidCtlInvOk aag σ (.makePool frame slot parent base) ∧ PasRefined aag σ)
      (performAsidControlInvocation (.makePool frame slot parent base) : SMonad DetExt Unit) :=
  fun s t hI hA hs ht x hx y hy => performAsidControlInvocation_rr aag l frame slot parent base s t hI hA
    (hs.1.reads hs.2 hn) (ht.1.reads ht.2 hn) x hx y hy

/-- The page unmap: the invocation's own `assert` gives that the capability is a frame capability. -/
theorem performPgInvUnmap_rr_invOk (cap : ArchCap) (ctSlot : CslotPtr) :
    ReadsRespects aag l (fun σ : State DetExt => UnmapInvOk aag σ ctSlot cap ∧ PasRefined aag σ ∧ RootAlignedA σ)
      (performPgInvUnmap cap ctSlot : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have hc : cap.isFrameCap = true := by
    have h := hx
    unfold performPgInvUnmap at h
    obtain ⟨y1, hy1, -⟩ := bind_mem h
    exact (vsAssert_mem hy1).1
  exact performPgInvUnmap_rr aag l cap ctSlot s t hI hA
    ⟨canRead_of_owned hs.1.1, hs.1.unmapOk (Or.inl hc) hs.2.1 hs.2.2⟩
    ⟨canRead_of_owned ht.1.1, ht.1.unmapOk (Or.inl hc) ht.2.1 ht.2.2⟩ x hx y hy

theorem performPtInvUnmap_rr_invOk (cap : ArchCap) (ctSlot : CslotPtr) :
    ReadsRespects aag l (fun σ : State DetExt => PtInvOk aag σ (.pageTableUnmap cap ctSlot) ∧ PasRefined aag σ ∧ RootAlignedA σ)
      (performPtInvUnmap cap ctSlot : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  have hc : cap.isPageTableCap = true := by
    have h := hx
    unfold performPtInvUnmap at h
    obtain ⟨y1, hy1, -⟩ := bind_mem h
    exact (vsAssert_mem hy1).1
  have pre : ∀ σ : State DetExt, PtInvOk aag σ (.pageTableUnmap cap ctSlot) ∧ PasRefined aag σ ∧ RootAlignedA σ →
      aag.canRead ctSlot.1 ∧ ∀ a v, cap.acapMapData = some (a, v) →
        UnmapOk aag a σ ∧ aag.canRead cap.acapObj ∧ isAligned cap.acapObj (ptBits cap.acapPtType) :=
    fun σ ⟨⟨hu, hal⟩, hp, hr⟩ => ⟨canRead_of_owned hu.1, fun a v hm =>
      ⟨hu.unmapOk (Or.inr hc) hp hr a v hm, canRead_of_owned (hu.tableOwned hc hp), hal (by rw [hm]; simp)⟩⟩
  exact performPtInvUnmap_rr aag l cap ctSlot s t hI hA (pre s hs) (pre t ht) x hx y hy

end

end Fl4ProofsA64.P4

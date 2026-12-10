/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2b-3: the page-table unmap invocation** (l4v `perform_pt_inv_unmap_reads_respects`).
Premises: the capability slot is readable; for a mapped capability also `UnmapOk` (the ASID is the subject's, `PasRefined`,
`RootAlignedA`), the table object readable and aligned (`PtInvOk` gives the alignment). No free hooks. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchUnmapPt

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- Storing the same entry at slots of readable tables, one after another. -/
theorem mapMx_storePte_rr (aag : PASA L) (l : L) (ptT : PtType) (pte : PTE) :
    ∀ (xs : List ObjRef), (∀ a ∈ xs, aag.canRead (tableBase ptT a)) →
      ReadsRespects aag l (fun _ : State DetExt => True) (NonDet.mapMx (fun a => storePte ptT a pte) xs : SMonad DetExt Unit)
  | [], _ => fun s t hI hA _ _ x hx y hy => by
    have e : x = ((), s) := hx
    have f : y = ((), t) := hy
    rw [e, f]; exact ⟨rfl, hI, hA⟩
  | a :: xs, h => fun s t hI hA _ _ x hx y hy => by
    have e : (NonDet.mapMx (fun a => storePte ptT a pte) (a :: xs) : SMonad DetExt Unit) =
        (storePte ptT a pte >>= fun _ => NonDet.mapMx (fun a => storePte ptT a pte) xs) := rfl
    rw [e] at hx hy
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    obtain ⟨z1, hz1, g1⟩ := bind_mem hy
    obtain ⟨a1, b1⟩ := storePte_rr' aag l hI hA ptT a pte (h a List.mem_cons_self) hy1 hz1
    exact mapMx_storePte_rr aag l ptT pte xs (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ _ a1 b1 trivial trivial x h1 y g1

/-- **`performPtInvUnmap`** respects `ReadsEquiv`. -/
theorem performPtInvUnmap_rr (aag : PASA L) (l : L) (cap : ArchCap) (ctSlot : CslotPtr) :
    ReadsRespects aag l (fun σ : State DetExt => aag.canRead ctSlot.1 ∧ ∀ a v, cap.acapMapData = some (a, v) →
        UnmapOk aag a σ ∧ aag.canRead cap.acapObj ∧ isAligned cap.acapObj (ptBits cap.acapPtType))
      (performPtInvUnmap cap ctSlot : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  refine ⟨rfl, ?_⟩
  unfold performPtInvUnmap at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨-, rfl⟩ := vsAssert_mem hy1
  obtain ⟨-, rfl⟩ := vsAssert_mem hz1
  have tail : ReadsRespects aag l (fun _ : State DetExt => True)
      (NonDet.liftM Cap.theArchCap (getCap ctSlot) >>= fun c => setCap (.archObjectCap (updateMapData c none)) ctSlot :
        SMonad DetExt Unit) := by
    intro s' t' a b _ _ x hx y hy
    obtain ⟨c1, hc1, h3⟩ := bind_mem hx
    obtain ⟨d1, hd1, g3⟩ := bind_mem hy
    obtain ⟨⟨c, s3⟩, hy3, h4⟩ := bind_mem hc1
    obtain ⟨⟨c', t3⟩, hz3, g4⟩ := bind_mem hd1
    obtain ⟨rfl, rfl, rfl⟩ := getCap_pair a b hs.1 hy3 hz3
    rw [pure_mem h4] at h3
    rw [pure_mem g4] at g3
    exact ⟨rfl, setCap_rr aag l a b hs.1 h3 g3⟩
  rcases hm : cap.acapMapData with _ | ⟨asid, va⟩ <;> rw [hm] at h1 g1
  · exact (tail s t hI hA trivial trivial x h1 y g1).2
  obtain ⟨hu, hrd, hal⟩ := hs.2 _ _ hm
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  rw [pure_mem hy2] at h2
  rw [pure_mem hz2] at g2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  obtain ⟨-, a1, b1⟩ := unmapPageTable_rr aag l asid va _ s t hI hA hu (ht.2 _ _ hm).1 y3 hy3 z3 hz3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨z4, hz4, g4⟩ := bind_mem g3
  rw [pure_mem hy4] at h4
  rw [pure_mem hz4] at g4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  obtain ⟨z5, hz5, g5⟩ := bind_mem g4
  obtain ⟨-, a2, b2⟩ := mapMx_storePte_rr aag l cap.acapPtType .invalidPTE _
    (fun w hw => by rw [slots_tableBase hal hw]; exact hrd) _ _ a1 b1 trivial trivial y5 hy5 z5 hz5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  obtain ⟨z6, hz6, g6⟩ := bind_mem g5
  obtain ⟨a3, b3⟩ := mop_rest_rr aag l a2 b2 _ _ hy6 hz6
  exact (tail _ _ a3 b3 trivial trivial x h6 y g6).2

end

end Fl4ProofsA64.P4

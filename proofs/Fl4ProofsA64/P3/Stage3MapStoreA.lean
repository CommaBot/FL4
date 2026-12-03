/-
P3 (AArch64, merge line, D8 step 5 (ii), the map arms): **l4v's `store_pte` followed by the map's machine steps is a
`VsSpecA` step** (`perfPgMap_unA`: the outcome of `perform_pg_inv_map` with the steps after the store `UnQ`-related;
`VsSpecA.of_ptStoreA`). Reusable. No named premise. New module.
-/
import Fl4ProofsA64.P3.VsMapPageA
import Fl4ProofsA64.P3.Stage3UnmapSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4Spec Fl4SpecA64

noncomputable section

/-- `perfPgMap_memA` with the machine steps after the store `UnQ`-related. -/
theorem perfPgMap_unA {σ1 σ2 σ3 : State Unit} {cap : ArchCap} {cte : CslotPtr} {pte old : PTE} {sl : ObjRef}
    {lv : VmLevel} {asid : Asid} {v : VSpaceRef} (hmd : cap.acapMapData = some (asid, v))
    (h1 : getPte (Z := Unit) (levelType lv) sl σ1 = ({(old, σ1)}, False))
    (h2 : ((), σ2) ∈ (setCap (Z := Unit) (.archObjectCap cap) cte σ1).1)
    (h3 : storePte (Z := Unit) (levelType lv) sl pte σ2 = ({((), σ3)}, False)) :
    ∃ σ', (([] : List Data), σ') ∈ (performPageInvocation (Z := Unit) (.pageMap cap cte (pte, sl, lv)) σ1).1 ∧
      MsA σ3 σ' ∧ UnQ σ3 σ' := by
  obtain ⟨-, ⟨⟨⟨⟩, σ4⟩, h4⟩, h4m⟩ := doMachineOp_okA (mop := cleanByVA_PoU sl (addrFromPPtr sl))
    (machineOpLift_okA _) σ3
  have hm4 : MsA σ3 σ4 := h4m _ h4
  have hu4 : UnQ σ3 σ4 := doMachineOp_unQ _ σ3 _ h4
  have hg : (old, σ1) ∈ (getPte (Z := Unit) (levelType lv) sl σ1).1 := by rw [h1]; exact Set.mem_singleton _
  have hs : ((), σ3) ∈ (storePte (Z := Unit) (levelType lv) sl pte σ2).1 := by rw [h3]; exact Set.mem_singleton _
  by_cases ho : old ≠ .invalidPTE
  · obtain ⟨-, ⟨⟨⟨⟩, σ5⟩, h5⟩, h5m⟩ := invTlbVa_okA asid v σ4
    refine ⟨σ5, ?_, msA_trans _ _ _ hm4 (h5m _ h5), hu4.trans (invTlbVa_unQ asid v σ4 _ h5)⟩
    simp only [performPageInvocation, performPgInvMap, nd_bind_applyA, Set.mem_setOf_eq]
    refine ⟨((), σ5), ⟨(old, σ1), hg, ((), σ2), h2, ((), σ3), hs, ((), σ4), h4, ?_⟩, Set.mem_singleton _⟩
    simp only [NonDet.when, hmd, NonDet.assertOpt]
    rw [if_pos ho]
    show ((), σ5) ∈ ((NonDet.pure (asid, v) >>= fun x => invalidateTlbByAsidVa (Z := Unit) x.1 x.2) σ4).1
    rw [nd_bind_applyA]
    exact ⟨((asid, v), σ4), Set.mem_singleton _, h5⟩
  · refine ⟨σ4, ?_, hm4, hu4⟩
    simp only [performPageInvocation, performPgInvMap, nd_bind_applyA, Set.mem_setOf_eq]
    refine ⟨((), σ4), ⟨(old, σ1), hg, ((), σ2), h2, ((), σ3), hs, ((), σ4), h4, ?_⟩, Set.mem_singleton _⟩
    simp only [NonDet.when, ho, ↓reduceIte]
    exact Set.mem_singleton _

/-- **A page-table write then `UnQ` steps is a `VsSpecA` step.** -/
theorem VsSpecA.of_ptStoreA {σ σ' : Fl4SpecA64.State Unit} {q : Fl4SpecA64.ObjRef} {t t' : Fl4SpecA64.PT}
    (hk : σ.kheap q = some (.archObj (.pageTable t))) (h : UnQ (ptSetA σ q t') σ') : VsSpecA σ σ' := by
  have h0 : QvA σ (ptSetA σ q t') := vmA_refl _
  refine VsSpecA.of_qvA (QvA.trans h0 h.1) (fun r => ?_) h.1.asidTable
  have hs : ∀ a, (ptSetA σ q t').kheap r = some (.archObj a) → (∀ v, a ≠ .vcpu v) →
      σ'.kheap r = (ptSetA σ q t').kheap r ∨ (∃ u u', (ptSetA σ q t').kheap r = some (.archObj (.pageTable u)) ∧
        σ'.kheap r = some (.archObj (.pageTable u'))) := fun _ _ _ => by
    rcases h.2 r with e | ⟨u, u', a, b, -, -⟩
    · exact Or.inl e
    · exact Or.inr ⟨u, u', a, b⟩
  by_cases hr : r = q
  · subst hr
    have e1 : (ptSetA σ r t').kheap r = some (.archObj (.pageTable t')) := by rw [ptSetA_kheap, if_pos rfl]
    refine Or.inr ?_
    rcases h.2 r with e | ⟨u, u', -, b, -, -⟩
    · exact ⟨_, _, hk, e.trans e1, (fun _ e => by cases e), (fun _ e => by cases e)⟩
    · exact ⟨_, _, hk, b, (fun _ e => by cases e), (fun _ e => by cases e)⟩
  · have e1 : (ptSetA σ q t').kheap r = σ.kheap r := by rw [ptSetA_kheap, if_neg hr]
    rcases h.2 r with e | ⟨u, u', a, b, -, -⟩
    · exact Or.inl (e.trans e1)
    · exact Or.inr ⟨_, _, e1.symm.trans a, b, (fun _ e => by cases e), (fun _ e => by cases e)⟩

end

end Fl4ProofsA64.P3

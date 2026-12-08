/-
P4 (DESIGN.md §9), S2f, x86 gate: **the VSpace `[J-x86-bridge?]` facts from the x86 P3 relations** (`Vs.VsRel`, `Vs.PtRel`, `Vs.PoolsIn`, `Vs.PtPlaced`; all in `JAtZ.xtop`).

* `vsReach_inSets`: a table reached from the ASID table is an object of one of the ghost sets `P`, `L4`, `L3`, `L2`, `L1` (the pool by `VsRel`, its native entry by
  `PoolsIn`, a child by `PtRel`: the entry names the next set's table, `eT w ∈ L(k+1)`).
* `vsTable_in_sets`: the table a set object's entry points to is in the next set.
* `VsAligned.ofVs`: so it is 4 KiB aligned (`PtPlaced`). `VsAligned` asks it of the reached tables only: P3's `PtRel` relates the sets' tables, and
  a spec table outside the sets (a fresh or detached one) is not related.
-/
import Fl4Proofs.P4.AcVsAsid
import Fl4Proofs.P4.AcVsWalk

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Vs
open Classical

noncomputable section

section
variable {P L4 L3 L2 L1 : Set U64} {m : U64 → U64} {ksb : U64} {σ : State Unit}

theorem idx_conv (i : BitVec 9) : ∃ i' : U64, i'.val = i.toNat ∧ Fl4Spec.ucast 9 i'.bv = i := by
  refine ⟨⟨BitVec.setWidth 64 i⟩, ?_, ?_⟩
  · show (BitVec.setWidth 64 i).toNat = i.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (by decide))]
  · unfold Fl4Spec.ucast
    simp

theorem vsTable_in_sets (hR : VsRel P m ksb σ) (hPt : PtRel L4 L3 L2 L1 m σ) {q p : ObjRef} {ko : KernelObject} {u : U64}
    (hu : u.bv = q) (hmem : u ∈ P ∨ u ∈ L4 ∨ u ∈ L3 ∨ u ∈ L2 ∨ u ∈ L1) (hk : σ.kheap q = some ko) (hvt : VsTable ko p) :
    ∃ u' : U64, u'.bv = p ∧ (u' ∈ L3 ∨ u' ∈ L2 ∨ u' ∈ L1) := by
  have hk' : σ.kheap u.bv = some ko := by rw [hu]; exact hk
  rcases hmem with hP | h4 | h3 | h2 | h1
  · obtain ⟨f, hkf, -⟩ := hR.pool u hP
    rw [hkf] at hk'; cases Option.some.inj hk'; simp [VsTable] at hvt
  · obtain ⟨f, hkf, hrel⟩ := hPt.l4 u h4
    rw [hkf] at hk'; cases Option.some.inj hk'
    simp only [VsTable] at hvt
    obtain ⟨i, t, at', r, hi, hfi, hp⟩ := hvt
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have h := hrel i' (by unfold UserPml4 at hi; omega)
    rw [hc, hfi] at h
    simp only [PML4ERel] at h
    obtain ⟨-, hA, hT⟩ := h
    exact ⟨_, by rw [eT_bv, hA]; exact hp.symm, Or.inl hT⟩
  · obtain ⟨f, hkf, hrel⟩ := hPt.l3 u h3
    rw [hkf] at hk'; cases Option.some.inj hk'
    simp only [VsTable] at hvt
    obtain ⟨i, t, at', r, hfi, hp⟩ := hvt
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have h := hrel i' (by omega)
    rw [hc, hfi] at h
    simp only [PDPTERel] at h
    obtain ⟨-, -, hA, hT⟩ := h
    exact ⟨_, by rw [eT_bv, hA]; exact hp.symm, Or.inr (Or.inl hT)⟩
  · obtain ⟨f, hkf, hrel⟩ := hPt.l2 u h2
    rw [hkf] at hk'; cases Option.some.inj hk'
    simp only [VsTable] at hvt
    obtain ⟨i, t, at', r, hfi, hp⟩ := hvt
    obtain ⟨i', hv, hc⟩ := idx_conv i
    have h := hrel i' (by omega)
    rw [hc, hfi] at h
    simp only [PDERel] at h
    obtain ⟨-, -, hA, hT⟩ := h
    exact ⟨_, by rw [eT_bv, hA]; exact hp.symm, Or.inr (Or.inr hT)⟩
  · obtain ⟨f, hkf, -⟩ := hPt.l1 u h1
    rw [hkf] at hk'; cases Option.some.inj hk'; simp [VsTable] at hvt

theorem vsReach_inSets (hR : VsRel P m ksb σ) (hPt : PtRel L4 L3 L2 L1 m σ) (hPI : PoolsIn P L4 m) {q : ObjRef} (h : VsReach σ q) :
    ∃ u : U64, u.bv = q ∧ (u ∈ P ∨ u ∈ L4 ∨ u ∈ L3 ∨ u ∈ L2 ∨ u ∈ L1) := by
  induction h with
  | pool hi p f htab hk =>
    obtain ⟨u, hu, hP⟩ := asidTable_in_P hR htab
    exact ⟨u, hu, Or.inl hP⟩
  | root pl r ko hr' hk hpe ih =>
    obtain ⟨u, hu, hmem⟩ := ih
    have hk' : σ.kheap u.bv = some ko := by rw [hu]; exact hk
    have hP : u ∈ P := by
      rcases hmem with h | h | h | h | h
      · exact h
      · obtain ⟨f, hkf, -⟩ := hPt.l4 u h; rw [hkf] at hk'; cases Option.some.inj hk'; simp [PoolEnt] at hpe
      · obtain ⟨f, hkf, -⟩ := hPt.l3 u h; rw [hkf] at hk'; cases Option.some.inj hk'; simp [PoolEnt] at hpe
      · obtain ⟨f, hkf, -⟩ := hPt.l2 u h; rw [hkf] at hk'; cases Option.some.inj hk'; simp [PoolEnt] at hpe
      · obtain ⟨f, hkf, -⟩ := hPt.l1 u h; rw [hkf] at hk'; cases Option.some.inj hk'; simp [PoolEnt] at hpe
    obtain ⟨f, hkf, hf⟩ := hR.pool u hP
    rw [hkf] at hk'
    cases Option.some.inj hk'
    obtain ⟨lo, hlo⟩ := hpe
    obtain ⟨w, hw, hwL⟩ := poolEnt_in_L4 hPI hP hf hlo
    exact ⟨w, hw, Or.inr (Or.inl hwL)⟩
  | child q p ko hr' hk hvt ih =>
    obtain ⟨u, hu, hmem⟩ := ih
    obtain ⟨u', hu', hm'⟩ := vsTable_in_sets hR hPt hu hmem hk hvt
    exact ⟨u', hu', by rcases hm' with h | h | h <;> simp [h]⟩

/-- **`VsAligned` from the VSpace relation** (module docstring). -/
theorem VsAligned.ofVs (hR : VsRel P m ksb σ) (hPt : PtRel L4 L3 L2 L1 m σ) (hPI : PoolsIn P L4 m)
    (hPl : PtPlaced L4 L3 L2 L1) : VsAligned σ := by
  intro q ko p hr hk hvt
  obtain ⟨u, hu, hmem⟩ := vsReach_inSets hR hPt hPI hr
  obtain ⟨u', hu', hm'⟩ := vsTable_in_sets hR hPt hu hmem hk hvt
  have h := hPl u' (by rcases hm' with h | h | h <;> simp [h])
  rw [← hu']
  exact h

end

end

end Fl4Proofs.P4

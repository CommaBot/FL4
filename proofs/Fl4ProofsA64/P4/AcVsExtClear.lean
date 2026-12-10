/-
P4 (DESIGN.md §9), S4c, AArch64: **clearing a slot of FL4's tables by an owner** (the write half of `extUnmapPage` /
`extUnmapTable`): `storeExtSlot sl .invalidPTE`, for an Ext root slot (`.root r i`) and for a `PageTable` slot
(`.pt a`, `storePte .normalPtT a .invalidPTE`). The table object is subject-owned (`objAbs = subject`; the walk-is-subject
argument, `VsReach.owned`, supplies it for the slot a walk finds), the write is `Integrity.of_ownedUpd`, and `PasRefined`
follows from the `PteShrink` (`extSetEntry_invalid_shrink`, `ptUpd_invalid_shrink`). Every step keeps the non-VSpace
objects (`NvEq`). No premises.
-/
import Fl4ProofsA64.P4.AcVsUnmapOps
import Fl4ProofsA64.P4.AcVsExtShrink
import Fl4ProofsA64.P4.AcCsPol
import Fl4ProofsA64.P4.AcCsMon
import Fl4ProofsA64.P4.AcIpcSend
import Fl4ProofsA64.P3.Stage3UnmapSpecA

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem NvEq.of_vsUpd {σ : State Z} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (ho : IsVsObj old) (hn : IsVsObj new) : NvEq σ (updHeap σ p new) := by
  intro q ko0 hv
  by_cases hq : q = p
  · subst hq
    rw [updHeap_eq, hold]
    constructor
    · intro e; exact absurd (Option.some.inj e ▸ hn) hv
    · intro e; exact absurd (Option.some.inj e ▸ ho) hv
  · rw [updHeap_ne hq]

/-- **Replacing a subject-owned VSpace object by a smaller one** (module docstring). -/
theorem vsObjShrink_step {σ : State Z} {p : ObjRef} {ko ko' : KernelObject} (hp : PasRefined aag σ)
    (hown : aag.objAbs p = aag.subject) (hold : σ.kheap p = some ko) (hv : IsVsObj ko) (hv' : IsVsObj ko')
    (h : PteShrink ko ko') :
    Integrity aag σ (updHeap σ p ko') ∧ PasRefined aag (updHeap σ p ko') ∧ NvEq σ (updHeap σ p ko') :=
  ⟨Integrity.of_ownedUpd σ p ko' hown, hp.of_vsObjShrink hold rfl rfl rfl rfl hv hv' h, NvEq.of_vsUpd hold hv hv'⟩

section

/-- **`storeExtSlot` of `invalidPTE` at an Ext root slot** of a subject-owned root. -/
theorem storeExtSlot_root_clear {σ : State Z} {r : ObjRef} {i : Nat} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs r = aag.subject)
    (h : x ∈ ((storeExtSlot (.root r i) .invalidPTE : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvRa σ x.2 := by
  unfold storeExtSlot at h
  obtain ⟨⟨o, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨hg, es⟩ := getsThe_mem' h1
  simp only at hg es
  rw [es] at h2
  have hk : σ.kheap r = some (.archObj (.ext o)) := by
    unfold extObjAt at hg
    split at hg
    · rename_i o' hk'
      cases hg
      exact hk'
    · cases hg
  obtain ⟨old, hold, ex⟩ := setObject_memC h2
  rw [ex]
  have t := vsObjShrink_step hp hown hk (by simp [IsVsObj]) (by simp [IsVsObj]) (extSetEntry_invalid_shrink o i)
  exact ⟨t.1, t.2.1, t.2.2, RootAlignedA.write hk (fun _ h => by simp [PoolEnt] at h) (fun _ => ⟨_, rfl⟩)⟩

end

/-- **`storePte` of `invalidPTE` into a `PageTable` slot** of a subject-owned table. -/
theorem storePte_normal_clear {σ : State Unit} {a : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs (tableBase .normalPtT a) = aag.subject)
    (h : x ∈ ((storePte .normalPtT a .invalidPTE : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvEq σ x.2 := by
  unfold storePte at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : s1 = σ := (Prod.mk.inj (assert_memS h1).2).2
  rw [e1] at h2
  obtain ⟨⟨base, s2⟩, h3, h4⟩ := bind_mem h2
  have e2 : (base, s2) = (tableBase .normalPtT a, σ) := pure_mem h3
  rw [(Prod.mk.inj e2).1, (Prod.mk.inj e2).2] at h4
  obtain ⟨⟨pt, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨es3, hk⟩ := Fl4ProofsA64.P3.getPt_memA h5
  have es3' : s3 = σ := es3
  rw [es3'] at h6
  obtain ⟨⟨u4, s4⟩, h7, h8⟩ := bind_mem h6
  have e4 : s4 = σ := (Prod.mk.inj (assert_memS h7).2).2
  rw [e4] at h8
  unfold setPt at h8
  obtain ⟨⟨pt', s5⟩, h9, h10⟩ := bind_mem h8
  obtain ⟨es5, -⟩ := Fl4ProofsA64.P3.getPt_memA h9
  have es5' : s5 = σ := es5
  rw [es5'] at h10
  obtain ⟨old, hold, ex⟩ := setObject_memC h10
  rw [ex]
  exact vsObjShrink_step hp hown hk (by simp [IsVsObj]) (by simp [IsVsObj])
    (ptUpd_invalid_shrink pt _)

end

end Fl4ProofsA64.P4

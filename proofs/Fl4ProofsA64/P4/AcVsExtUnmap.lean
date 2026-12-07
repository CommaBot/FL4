/-
P4 (DESIGN.md §9), S4c, AArch64: **`extUnmapPage` / `extUnmapTable` of a subject's ASID** (FL4's Stage-2 / HighVSpace
unmaps, the `Ext/Stage2` counterparts of l4v's `unmap_page` / `unmap_page_table`): they find the root the ASID names
(`findExtRoot`: of FL4 kind `k`), walk to the slot (`extLookupSlot` / `extFindTableSlot`) and clear it. The root is
subject-owned (`vspaceForAsid_owned`, from `aag.asidAbs asid = subject` through the `lookup` edge), so every table the walk
enters is (`AcVsExtWalk`), and clearing an owned table's slot is `Integrity.of_ownedUpd` + `PteShrink`
(`AcVsExtClear`, S4a's `storePte_invalid_step`). Both functions catch every failure (`pure ()`), so each outcome is the
state unchanged or the one cleared slot. No premises (`k` is an FL4 kind, `k ≠ .stage1`).
-/
import Fl4ProofsA64.P4.AcVsExtWalk
import Fl4ProofsA64.P4.AcVsExtClear
import Fl4ProofsA64.P4.AcVsPt

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- **`storeExtSlot` of `invalidPTE` into a slot of a subject-owned table.** -/
theorem storeExtSlot_clear {σ : State Z} (hp : PasRefined aag σ) {sl : ExtSlot} (hown : aag.objAbs extSlotObj sl = aag.subject)
    {x : Unit × State Z} (h : x ∈ ((storeExtSlot sl .invalidPTE : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases sl with
  | root r i =>
    obtain ⟨a, b, -⟩ := storeExtSlot_root_clear hp hown h
    exact ⟨a, b⟩
  | pt a =>
    exact storePte_invalid_step hp hown (show x ∈ ((storePte .normalPtT a .invalidPTE : SMonad Z Unit) σ).1 from h)

/-- **`findExtRoot`**: the state is unchanged, and an `ok` root is the ASID's root, of kind `k`. -/
theorem findExtRoot_mem {σ : State Z} {k : ExtRootKind} {asid : Asid} {y : Except LookupFailure ObjRef × State Z}
    (h : y ∈ ((findExtRoot k asid : LFMonad Z ObjRef) σ).1) :
    y.2 = σ ∧ ∀ r, y.1 = Except.ok r → vspaceForAsid asid σ = some r ∧ rootKindAt σ r = k := by
  unfold findExtRoot findAnyRootForAsid at h
  rcases bindE_mem h with ⟨r, s1, h1, h2⟩ | ⟨e, s1, h1, e1⟩
  · obtain ⟨vo, s0, hm, h1'⟩ := bindE_liftE_mem h1
    have e0 : (vo, s0) = (vspaceForAsid asid σ, σ) := hm
    obtain ⟨e0a, e0b⟩ := Prod.mk.inj e0
    have e0b' := e0b.symm
    subst e0b'
    cases vo with
    | none =>
      have := throwE_mem (show (Except.ok r, s1) ∈ ((NonDetE.throwError LookupFailure.invalidRoot :
        NonDetE (State Z) LookupFailure ObjRef) s0).1 from h1')
      exact absurd (Prod.mk.inj this).1 (by intro x; cases x)
    | some v =>
      have := returnOkE_mem (show (Except.ok r, s1) ∈ ((NonDetE.returnOk v :
        NonDetE (State Z) LookupFailure ObjRef) s0).1 from h1')
      obtain ⟨e2a, e2b⟩ := Prod.mk.inj this
      have e2a' := Except.ok.inj e2a
      subst e2a'
      have e2b' := e2b.symm
      subst e2b'
      obtain ⟨kd, s2, h3, h4⟩ := bindE_liftE_mem h2
      have e3 : (kd, s2) = (rootKindAt s1 r, s1) := h3
      obtain ⟨e3a, e3b⟩ := Prod.mk.inj e3
      have e3b' := e3b.symm
      subst e3b'
      rcases unlessE_bind_mem h4 with ⟨hk, h5⟩ | ⟨-, h5⟩
      · have := returnOkE_mem h5
        subst this
        refine ⟨rfl, fun r' hr' => ?_⟩
        have hr'' : r = r' := Except.ok.inj hr'
        subst hr''
        exact ⟨e0a.symm, by rw [← e3a]; exact hk⟩
      · subst h5
        exact ⟨rfl, fun r' hr' => by cases hr'⟩
  · have e1' : y = (Except.error e, s1) := e1
    obtain ⟨vo, s0, hm, h1'⟩ := bindE_liftE_mem h1

end

end Fl4ProofsA64.P4

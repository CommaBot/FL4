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
theorem storeExtSlot_clear {σ : State Z} (hp : PasRefined aag σ) {sl : ExtSlot} (hown : aag.objAbs (extSlotObj sl) = aag.subject)
    {x : Unit × State Z} (h : x ∈ ((storeExtSlot sl .invalidPTE : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvRa σ x.2 := by
  cases sl with
  | root r i => exact storeExtSlot_root_clear hp hown h
  | pt a =>
    have h' : x ∈ ((storePte .normalPtT a .invalidPTE : SMonad Z Unit) σ).1 := h
    obtain ⟨i1, p1⟩ := storePte_invalid_step hp hown h'
    obtain ⟨pt, hk, rfl⟩ := storePte_mem h'
    exact ⟨i1, p1, NvEq.of_vsUpd hk (by simp [IsVsObj]) (by simp [IsVsObj]),
      RootAlignedA.write hk (fun _ h => by simp [PoolEnt] at h) (fun ⟨_, e⟩ => by cases e)⟩

/-- `NonDetE.catch` with `pure ()`: every outcome keeps the triple (copy of S4a's `catch_pive`). -/
theorem catch_ipn {ε : Type} {σ : State Z} {m : NonDetE (State Z) ε Unit}
    (hm : ∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ NvRa σ y.2) {x : Unit × State Z}
    (h : x ∈ ((NonDetE.catch m (fun _ => return ()) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvRa σ x.2 := by
  unfold NonDetE.catch at h
  obtain ⟨⟨r, s'⟩, hr, h2⟩ := bind_mem h
  have hx : x.2 = s' := by
    cases r with
    | ok a => have : x = (a, s') := h2; rw [this]
    | error e => have : x = ((), s') := h2; rw [this]
  rw [hx]
  exact hm _ hr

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
        NonDetE (State Z) LookupFailure ObjRef) σ).1 from h1')
      exact absurd (Prod.mk.inj this).1 (by intro x; cases x)
    | some v =>
      have := returnOkE_mem (show (Except.ok r, s1) ∈ ((NonDetE.returnOk v :
        NonDetE (State Z) LookupFailure ObjRef) σ).1 from h1')
      obtain ⟨e2a, e2b⟩ := Prod.mk.inj this
      have e2a' := Except.ok.inj e2a
      subst e2a'
      have e2b' := e2b.symm
      subst e2b'
      obtain ⟨kd, s2, h3, h4⟩ := bindE_liftE_mem h2
      have e3 : (kd, s2) = (rootKindAt σ r, σ) := h3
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
    have e0 : (vo, s0) = (vspaceForAsid asid σ, σ) := hm
    obtain ⟨e0a, e0b⟩ := Prod.mk.inj e0
    have e0b' := e0b.symm
    subst e0b'
    cases vo with
    | none =>
      have := throwE_mem (show (Except.error e, s1) ∈ ((NonDetE.throwError LookupFailure.invalidRoot :
        NonDetE (State Z) LookupFailure ObjRef) σ).1 from h1')
      obtain ⟨-, e5⟩ := Prod.mk.inj this
      subst e1'
      exact ⟨e5, fun r hr => by cases hr⟩
    | some v =>
      have := returnOkE_mem (show (Except.error e, s1) ∈ ((NonDetE.returnOk v :
        NonDetE (State Z) LookupFailure ObjRef) σ).1 from h1')
      exact absurd (Prod.mk.inj this).1 (by intro x; cases x)

/-- The root a subject ASID names, and the walk start: the top position of the root is OK. -/
theorem extRoot_top {σ : State Z} (hp : PasRefined aag σ) {k : ExtRootKind} (hk : k ≠ .stage1) {asid : Asid} {r : ObjRef}
    (hasid : aag.asidAbs asid = aag.subject) (hv : vspaceForAsid asid σ = some r) (hkind : rootKindAt σ r = k)
    (va : Word) : ExtPosOK σ (fun q => aag.objAbs q = aag.subject) (extTopPos k.geom r va) := by
  obtain ⟨hreach, -⟩ := vspaceForAsid_reach hv
  rw [rootShift_of_kind hk hkind] at hreach
  exact extTopPos_ok _ va hreach (vspaceForAsid_owned hp hv hasid)

theorem owned_hP {σ : State Z} (hp : PasRefined aag σ) :
    ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh →
      pageBits < sh → aag.objAbs q = aag.subject → aag.objAbs (pptrFromPte e) = aag.subject :=
  fun q sh ko e hk hpe ht hr hsh hq => owned_child hp hr hk hpe ht hsh hq

/-- **`extUnmapPage`** of a subject's ASID. -/
theorem extUnmapPage_step {σ : State Z} (hp : PasRefined aag σ) {k : ExtRootKind} (hk : k ≠ .stage1) (pgsz : VMPageSize)
    (asid : Asid) (va : VSpaceRef) (pptr : ObjRef) (hasid : aag.asidAbs asid = aag.subject) {x : Unit × State Z}
    (h : x ∈ ((extUnmapPage k pgsz asid va pptr : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvRa σ x.2 := by
  refine catch_ipn (fun y hy => ?_) h
  have same : y.2 = σ → Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ NvRa σ y.2 := fun e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp, NvRa.refl _⟩
  rcases unlessE_bind_mem hy with ⟨-, h1⟩ | ⟨-, h1⟩
  swap
  · exact same (Prod.mk.inj h1).2
  rcases bindE_mem h1 with ⟨r, s1, h2, h3⟩ | ⟨e, s1, h2, h3⟩
  swap
  · obtain ⟨hs, -⟩ := findExtRoot_mem h2
    exact same (by rw [(Prod.mk.inj h3).2]; exact hs)
  obtain ⟨hs, hok⟩ := findExtRoot_mem h2
  simp only at hs
  have hs' := hs.symm
  subst hs'
  obtain ⟨hv, hkind⟩ := hok r rfl
  obtain ⟨pos, s2, h4, h5⟩ := bindE_liftE_mem h3
  have e4 : (pos, s2) = (extLookupSlot σ k.geom r va, σ) := h4
  obtain ⟨e4a, e4b⟩ := Prod.mk.inj e4
  have e4b' := e4b.symm
  subst e4b'
  have hOK : ExtPosOK σ (fun q => aag.objAbs q = aag.subject) pos := by
    rw [e4a]
    exact extWalkN_ok (owned_hP hp) va _ _ (extRoot_top hp hk hasid hv hkind va)
  rcases unlessE_bind_mem h5 with ⟨-, h6⟩ | ⟨-, h6⟩
  swap
  · exact same (Prod.mk.inj h6).2
  obtain ⟨pte, s3, h7, h8⟩ := bindE_liftE_mem h6
  have e7 : (pte, s3) = (pos.slot.read σ, σ) := h7
  obtain ⟨e7a, e7b⟩ := Prod.mk.inj e7
  have e7b' := e7b.symm
  subst e7b'
  rcases unlessE_bind_mem h8 with ⟨-, h9⟩ | ⟨-, h9⟩
  swap
  · exact same (Prod.mk.inj h9).2
  obtain ⟨a, s4, h10, h11⟩ := liftE_mem h9
  obtain ⟨i1, p1, n1⟩ := storeExtSlot_clear hp hOK.2 h10
  have e11 : y.2 = s4 := (Prod.mk.inj h11).2
  rw [e11]
  exact ⟨i1, p1, n1⟩

/-- **`extUnmapTable`** of a subject's ASID. -/
theorem extUnmapTable_step {σ : State Z} (hp : PasRefined aag σ) {k : ExtRootKind} (hk : k ≠ .stage1) (asid : Asid)
    (va : VSpaceRef) (pt : ObjRef) (hasid : aag.asidAbs asid = aag.subject) {x : Unit × State Z}
    (h : x ∈ ((extUnmapTable k asid va pt : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ NvRa σ x.2 := by
  refine catch_ipn (fun y hy => ?_) h
  have same : y.2 = σ → Integrity aag σ y.2 ∧ PasRefined aag y.2 ∧ NvRa σ y.2 := fun e => by
    rw [e]; exact ⟨Integrity.refl _ _, hp, NvRa.refl _⟩
  rcases bindE_mem hy with ⟨r, s1, h2, h3⟩ | ⟨e, s1, h2, h3⟩
  swap
  · obtain ⟨hs, -⟩ := findExtRoot_mem h2
    exact same (by rw [(Prod.mk.inj h3).2]; exact hs)
  obtain ⟨hs, hok⟩ := findExtRoot_mem h2
  simp only at hs
  have hs' := hs.symm
  subst hs'
  obtain ⟨hv, hkind⟩ := hok r rfl
  obtain ⟨sl, s2, h4, h5⟩ := bindE_liftE_mem h3
  have e4 : (sl, s2) = (extFindTableSlot σ k.geom r va pt, σ) := h4
  obtain ⟨e4a, e4b⟩ := Prod.mk.inj e4
  have e4b' := e4b.symm
  subst e4b'
  cases sl with
  | none =>
    have := returnOkE_mem (show y ∈ ((NonDetE.returnOk () : NonDetE (State Z) LookupFailure Unit) σ).1 from h5)
    rw [this]
    exact ⟨Integrity.refl _ _, hp, NvRa.refl _⟩
  | some sl0 =>
    obtain ⟨a, s4, h10, h11⟩ := liftE_mem (show y ∈ ((NonDetE.liftE (storeExtSlot sl0 .invalidPTE) :
      NonDetE (State Z) LookupFailure Unit) σ).1 from h5)
    have hOwn : aag.objAbs (extSlotObj sl0) = aag.subject := by
      exact extFindTableN_ok (owned_hP hp) va pt (k.geom.levels - 1) (extTopPos k.geom r va) sl0
        (extRoot_top hp hk hasid hv hkind va) e4a.symm
    obtain ⟨i1, p1, n1⟩ := storeExtSlot_clear hp hOwn h10
    have e11 : y.2 = s4 := (Prod.mk.inj h11).2
    rw [e11]
    exact ⟨i1, p1, n1⟩

end

end Fl4ProofsA64.P4

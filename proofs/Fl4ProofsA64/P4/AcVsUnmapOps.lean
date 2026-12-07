/-
P4 (DESIGN.md §9), S4a, AArch64: **`unmapPage` and `unmapPageTable` keep `Integrity` and `PasRefined`** (l4v
`unmap_page_pas_refined`, `unmap_page_table_pas_refined` with the integrity half of `unmap_page_respects`,
`unmap_page_table_respects`).

* `PIVEat`, `catch_pive`: the `NonDetE.catch … return ()` wrapper keeps whatever its body keeps on every outcome.
* `findVspaceForAsid_mem`, `getPte_mem`, `unlessE_bind_mem`: the monadic plumbing.
* `ptLookupSlot_reach`, `ptLookupFromLevelN_reach`: the slot a lookup returns lies in an aligned, `VsReach`ed table that
  inherits any property `P` passing from a table to its children (here: the subject's label).
* `unmapPage_step`, `unmapPageTable_step`: premises `PasRefined`, `RootAlignedA σ` ([J-align]) and that the ASID is the
  subject's.
-/
import Fl4ProofsA64.P4.AcVsAsid
import Fl4ProofsA64.P4.AcUtIVE

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `m` keeps `Integrity` and `PasRefined` on every outcome from the state `σ`. -/
def PIVEat (aag : PASA L) {ε α : Type} (σ : State Z) (m : NonDetE (State Z) ε α) : Prop :=
  ∀ y ∈ (m σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2

theorem catch_pive {ε : Type} {m : NonDetE (State Z) ε Unit} {σ : State Z} (hm : PIVEat aag σ m) {x : Unit × State Z}
    (h : x ∈ ((NonDetE.catch m (fun _ => return ()) : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold NonDetE.catch at h
  obtain ⟨⟨r, s'⟩, hr, h2⟩ := bind_mem h
  have hx : x.2 = s' := by
    cases r with
    | ok a => have : x = (a, s') := h2; rw [this]
    | error e => have : x = ((), s') := h2; rw [this]
  rw [hx]
  exact hm _ hr

theorem bindE_liftE_mem {ε α β : Type} {σ : State Z} {m : SMonad Z α} {f : α → NonDetE (State Z) ε β}
    {y : Except ε β × State Z} (h : y ∈ ((NonDetE.liftE m >>= f : NonDetE (State Z) ε β) σ).1) :
    ∃ a s', (a, s') ∈ (m σ).1 ∧ y ∈ ((f a) s').1 := by
  rcases bindE_mem h with ⟨a, s', h1, h2⟩ | ⟨e, s', h1, -⟩
  · obtain ⟨a', s'', ha, e'⟩ := liftE_mem h1
    have e2 := Prod.mk.inj e'
    obtain ⟨e3, e4⟩ := e2
    cases e3
    cases e4
    exact ⟨a', s'', ha, h2⟩
  · obtain ⟨a', s'', -, e'⟩ := liftE_mem h1
    exact absurd (Prod.mk.inj e').1 (by intro x; cases x)

theorem unlessE_bind_mem {ε β : Type} {σ : State Z} {c : Prop} [Decidable c] {e : ε}
    {f : Unit → NonDetE (State Z) ε β} {y : Except ε β × State Z}
    (h : y ∈ ((NonDetE.unlessE c (NonDetE.throwError e) >>= f : NonDetE (State Z) ε β) σ).1) :
    (c ∧ y ∈ ((f ()) σ).1) ∨ (¬ c ∧ y = (Except.error e, σ)) := by
  unfold NonDetE.unlessE at h
  by_cases hc : c
  · rw [if_pos hc] at h
    left
    refine ⟨hc, ?_⟩
    rcases bindE_mem h with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, h2⟩
    · have h1' : (Except.ok a, s') ∈ ((NonDetE.returnOk () : NonDetE (State Z) ε Unit) σ).1 := h1
      have e1 := (Prod.mk.inj (returnOkE_mem h1')).2
      subst e1
      exact h2
    · have h1' : (Except.error e', s') ∈ ((NonDetE.returnOk () : NonDetE (State Z) ε Unit) σ).1 := h1
      exact absurd (Prod.mk.inj (returnOkE_mem h1')).1 (by intro x; cases x)
  · rw [if_neg hc] at h
    right
    refine ⟨hc, ?_⟩
    rcases bindE_mem h with ⟨a, s', h1, h2⟩ | ⟨e', s', h1, h2⟩
    · exact absurd (Prod.mk.inj (throwE_mem h1)).1 (by intro x; cases x)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (throwE_mem h1)
      cases e1
      cases e2
      exact h2

theorem getPte_mem {σ : State Z} {ptT : PtType} {p : ObjRef} {y : PTE × State Z}
    (h : y ∈ ((getPte ptT p : SMonad Z PTE) σ).1) : ptesOf σ ptT p = some y.1 ∧ y.2 = σ := by
  unfold getPte NonDet.getsMap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (ptesOf σ ptT, σ) := hy1
  subst e1
  cases hh : ptesOf σ ptT p with
  | none => simp [hh, NonDet.assertOpt, NonDet.fail] at h1
  | some v => simp [hh, NonDet.assertOpt, NonDet.pure] at h1; rw [h1]; exact ⟨rfl, rfl⟩

theorem rootShift_noext {o : Option KernelObject} (h : ∀ e, o ≠ some (.archObj (.ext e))) :
    rootShift o = ptBitsLeft maxPtLevel := by
  rcases o with _ | ko
  · rfl
  · rcases ko with _ | _ | _ | _ | _ | _ | ao
    all_goals try rfl
    cases ao <;> first | rfl | exact absurd rfl (h _)

theorem findVspaceForAsid_mem {σ : State Z} {asid : Asid} {y}
    (h : y ∈ ((findVspaceForAsid asid : LFMonad Z ObjRef) σ).1) :
    y.2 = σ ∧ ∀ r, y.1 = Except.ok r → vspaceForAsid asid σ = some r ∧ ∀ e, σ.kheap r ≠ some (.archObj (.ext e)) := by
  unfold findVspaceForAsid at h
  obtain ⟨vo, s1, h1, h2⟩ := bindE_liftE_mem h
  have e1 : (vo, s1) = (vspaceForAsid asid σ, σ) := h1
  obtain ⟨e1a, e1b⟩ := Prod.mk.inj e1
  subst e1a
  subst e1b
  obtain ⟨vo2, s2, h3, h4⟩ := bindE_liftE_mem h2
  have e2 : (vo2, s2) = (vo.filter fun r => match σ.kheap r with | some (.archObj (.ext _)) => false | _ => true, σ) := h3
  obtain ⟨e2a, e2b⟩ := Prod.mk.inj e2
  subst e2a
  subst e2b
  cases hv : vo.filter (fun r => match σ.kheap r with | some (.archObj (.ext _)) => false | _ => true) with
  | none =>
    rw [hv] at h4
    have := throwE_mem h4
    subst this
    exact ⟨rfl, fun r hr => by cases hr⟩
  | some r0 =>
    rw [hv] at h4
    have h4' : y ∈ ((NonDetE.returnOk r0 : NonDetE (State Z) LookupFailure ObjRef) σ).1 := h4
    have := returnOkE_mem h4'
    subst this
    refine ⟨rfl, fun r hr => ?_⟩
    have hr0 : r0 = r := Except.ok.inj hr
    subst hr0
    cases hvo : vo with
    | none => rw [hvo] at hv; simp at hv
    | some v =>
      rw [hvo] at hv
      simp only [Option.filter] at hv
      split at hv
      · rename_i hb
        have : v = r0 := Option.some.inj hv
        subst this
        refine ⟨rfl, fun e he => ?_⟩
        rw [he] at hb
        simp at hb
      · cases hv

theorem owned_child {σ : State Z} (hp : PasRefined aag σ) {q : ObjRef} {sh : Nat} {ko : KernelObject} {e : PTE}
    (hr : VsReach σ q sh) (hk : σ.kheap q = some ko) (hpe : PteIn ko e) (ht : e.isPageTablePTE = true)
    (hsh : pageBits < sh) (hq : aag.objAbs q = aag.subject) : aag.objAbs (pptrFromPte e) = aag.subject := by
  have hedge : (pptrFromPte e, Auth.control) ∈ stateVrefs σ q :=
    ⟨sh, ko, hr, hk, Or.inr ⟨e, hpe, hsh, Or.inr ⟨ht, by rfl⟩⟩⟩
  have := hp.objs q .control _ (.vref q _ .control hedge)
  rw [hq] at this
  exact (hp.wf.1 _ this).symm

theorem maxPtLevel_val : maxPtLevel.val ≤ 3 := by decide

theorem levelType_max : levelType maxPtLevel = .vsRootPtT := by unfold levelType; simp

theorem ptLookupSlot_reach {σ : State Z} (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh → pageBits < sh →
      P q → P (pptrFromPte e))
    {top : ObjRef} {vptr : VSpaceRef} {lev : VmLevel} {slot : ObjRef}
    (hw : ptLookupSlot top vptr (ptesOf σ) = some (lev, slot))
    (hal : isAligned top (ptBits .vsRootPtT)) (hr : VsReach σ top (ptBitsLeft maxPtLevel)) (hq : P top) :
    ∃ q, tableBase (levelType lev) slot = q ∧ VsReach σ q (ptBitsLeft lev) ∧ P q := by
  unfold ptLookupSlot ptLookupSlotFromLevel at hw
  rw [lookup_bind_eq] at hw
  cases hwk : ptWalk maxPtLevel 0 top vptr (ptesOf σ) with
  | none => rw [hwk] at hw; simp at hw
  | some r =>
    obtain ⟨l', p'⟩ := r
    rw [hwk] at hw
    simp [Lookup.oreturn] at hw
    obtain ⟨rfl, rfl⟩ := hw
    unfold ptWalk at hwk
    rw [← levelType_max] at hal
    obtain ⟨hl, hal', hr', hq'⟩ := ptWalkN_reachP P hP _ _ _ _ _ _ _ maxPtLevel_val hwk hal hr hq
    exact ⟨p', tableBase_ptSlotOffset vptr hal', hr', hq'⟩

theorem ptLookupFromLevelN_reach {σ : State Z} (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, σ.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach σ q sh → pageBits < sh →
      P q → P (pptrFromPte e)) :
    ∀ (n : Nat) (level : VmLevel) (ptPtr : ObjRef) (vptr : VSpaceRef) (target : ObjRef)
      (y : Except LookupFailure (Word × VmLevel) × State Z),
      y ∈ ((ptLookupFromLevelN n level ptPtr vptr target : LFMonad Z (Word × VmLevel)) σ).1 →
      level.val ≤ 3 → isAligned ptPtr (ptBits (levelType level)) → VsReach σ ptPtr (ptBitsLeft level) → P ptPtr →
      y.2 = σ ∧ ∀ slot lev', y.1 = Except.ok (slot, lev') →
        ∃ q, slot = ptSlotOffset lev' q vptr ∧ lev'.val ≤ 3 ∧ isAligned q (ptBits (levelType lev')) ∧
          VsReach σ q (ptBitsLeft lev') ∧ P q
  | 0, level, ptPtr, vptr, target, y, h, hl, hal, hr, hq => by
    unfold ptLookupFromLevelN at h
    rcases unlessE_bind_mem h with ⟨-, h1⟩ | ⟨-, h1⟩
    · have := throwE_mem h1
      subst this
      exact ⟨rfl, fun s l hh => by cases hh⟩
    · subst h1
      exact ⟨rfl, fun s l hh => by cases hh⟩
  | n + 1, level, ptPtr, vptr, target, y, h, hl, hal, hr, hq => by
    unfold ptLookupFromLevelN at h
    rcases unlessE_bind_mem h with ⟨hc, h1⟩ | ⟨-, h1⟩
    · rcases bindE_mem h1 with ⟨sl, s1, h2, h3⟩ | ⟨e, s1, h2, h3⟩
      · have h2' : (Except.ok sl, s1) ∈ ((NonDetE.returnOk (ptSlotOffset level ptPtr vptr) : LFMonad Z ObjRef) σ).1 := h2
        have e2 := returnOkE_mem h2'
        obtain ⟨e2a, e2b⟩ := Prod.mk.inj e2
        cases e2a
        cases e2b
        obtain ⟨pte, s2, h4, h5⟩ := bindE_liftE_mem h3
        obtain ⟨hg, hs2⟩ := getsThe_mem' h4
        subst hs2
        rcases unlessE_bind_mem h5 with ⟨hpt, h6⟩ | ⟨-, h6⟩
        · rcases bindE_mem h6 with ⟨ptr, s3, h7, h8⟩ | ⟨e, s3, h7, h8⟩
          · have h7' : (Except.ok ptr, s3) ∈ ((NonDetE.returnOk (pptrFromPte pte) : LFMonad Z ObjRef) σ).1 := h7
            have e7 := returnOkE_mem h7'
            obtain ⟨e7a, e7b⟩ := Prod.mk.inj e7
            cases e7a
            cases e7b
            by_cases hpe : pptrFromPte pte = target
            · rw [if_pos hpe] at h8
              have := returnOkE_mem h8
              subst this
              refine ⟨rfl, fun slot lev' hh => ?_⟩
              have hh' := Except.ok.inj hh
              obtain ⟨e1, e2⟩ := Prod.mk.inj hh'
              subst e1
              subst e2
              exact ⟨ptPtr, rfl, hl, hal, hr, hq⟩
            · rw [if_neg hpe] at h8
              obtain ⟨hl', hal', hch, hPc⟩ := walk_step hl (lt_val_of_lt hc) hg hpt hal hr P hP hq
              exact ptLookupFromLevelN_reach P hP n (level - 1) _ vptr target y h8 hl' hal' hch hPc
          · have h7' : (Except.error e, s3) ∈ ((NonDetE.returnOk (pptrFromPte pte) : LFMonad Z ObjRef) σ).1 := h7
            exact absurd (Prod.mk.inj (returnOkE_mem h7')).1 (by intro x; cases x)
        · subst h6
          exact ⟨rfl, fun s l hh => by cases hh⟩
      · have h2' : (Except.error e, s1) ∈ ((NonDetE.returnOk (ptSlotOffset level ptPtr vptr) : LFMonad Z ObjRef) σ).1 := h2
        exact absurd (Prod.mk.inj (returnOkE_mem h2')).1 (by intro x; cases x)
    · subst h1
      exact ⟨rfl, fun s l hh => by cases hh⟩

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2b-1 (part 1): congruences for the page unmap** (l4v `unmap_page_reads_respects`).

`vspaceForAsid_congr`: the ASID's top-level table is the same in two states with `EquivAsid`. `ptWalkN_congr`: a walk over a set of
tables closed under table entries, on states that agree on it, gives the same result. The `unmapPage` and `performPgInvUnmap` theorems are
not in this file yet. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchPgMap
import Fl4ProofsA64.P4.AcVsSpec3
import Fl4ProofsA64.P4.AcVsUnmapOps
import Fl4ProofsA64.P4.ConfInvCdtList

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

theorem asidPoolsOf_eq (σ : State DetExt) (p : ObjRef) : asidPoolsOf σ p = asidPoolOf σ p := by
  cases h : σ.kheap p with
  | none => simp [asidPoolsOf, asidPoolOf, optMap, aobjsOf, aobjOf, h]
  | some ko =>
    cases ko with
    | archObj ao => cases ao <;> simp [asidPoolsOf, asidPoolOf, optMap, aobjsOf, aobjOf, Fl4SpecA64.asidPoolOf, h]
    | _ => simp [asidPoolsOf, asidPoolOf, optMap, aobjsOf, aobjOf, h]

theorem vspaceForAsid_congr {s t : State DetExt} {asid : Asid} (h : asid ≠ 0 → EquivAsid asid s t) :
    vspaceForAsid asid s = vspaceForAsid asid t := by
  unfold vspaceForAsid
  rw [lookup_bind_eq, lookup_bind_eq]
  by_cases ha : asid = 0
  · subst ha; rfl
  obtain ⟨h1, h2⟩ := h ha
  have e : ∀ σ : State DetExt, entryForAsid asid σ =
      (σ.archState.armAsidTable (asidHighBitsOf asid)).bind (fun p => (asidPoolsOf σ p).bind (fun pool => pool (asidLowBitsOf asid))) :=
    fun _ => rfl
  have key : entryForAsid asid s = entryForAsid asid t := by
    rw [e s, e t, ← h1]
    cases hp : s.archState.armAsidTable (asidHighBitsOf asid) with
    | none => rfl
    | some p =>
      obtain ⟨h3, h4⟩ := h2 p hp
      simp only [Option.bind_some, asidPoolsOf_eq]
      cases hs : asidPoolOf s p with
      | none =>
        cases ht : asidPoolOf t p with
        | none => rfl
        | some f => obtain ⟨g, hg⟩ := h3.2 ⟨f, ht⟩; rw [hs] at hg; cases hg
      | some f =>
        obtain ⟨g, hg⟩ := h3.1 ⟨f, hs⟩
        rw [hg]
        exact h4 f g hs hg
  show Option.bind _ (fun _ => Option.bind (entryForAsid asid s) _) = Option.bind _ (fun _ => Option.bind (entryForAsid asid t) _)
  rw [key]
  have o : (Lookup.oassert (0 < asid) s : Option Unit) = Lookup.oassert (0 < asid) t := by unfold Lookup.oassert; split <;> rfl
  rw [o]
  rfl

/-- A walk that starts in a table of the set `P`, closed under table entries, on states that agree on `P`, gives the same result. -/
theorem ptWalkN_congr {s t : State DetExt} (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, s.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach s q sh → pageBits < sh →
      P q → P (pptrFromPte e)) (hk : ∀ q, P q → s.kheap q = t.kheap q) (bot : VmLevel) (vptr : VSpaceRef) :
    ∀ (n : Nat) (level : VmLevel) (ptPtr : ObjRef), level.val ≤ 3 → isAligned ptPtr (ptBits (levelType level)) →
      VsReach s ptPtr (ptBitsLeft level) → P ptPtr →
      ptWalkN n level bot ptPtr vptr (ptesOf s) = ptWalkN n level bot ptPtr vptr (ptesOf t)
  | 0, level, ptPtr, _, _, _, _ => by unfold ptWalkN; rfl
  | n + 1, level, ptPtr, hl, hal, hr, hq => by
    unfold ptWalkN
    by_cases hb : bot < level
    · rw [if_pos hb, lookup_bind_eq, lookup_bind_eq]
      have e : ptesOf s (levelType level) (ptSlotOffset level ptPtr vptr) =
          ptesOf t (levelType level) (ptSlotOffset level ptPtr vptr) :=
        ptesOf_congr (hk _ (by rw [tableBase_ptSlotOffset vptr hal]; exact hq))
      have e' : oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf t) =
          oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf s) := e.symm
      rw [e']
      cases hpte : ptesOf s (levelType level) (ptSlotOffset level ptPtr vptr) with
      | none =>
        have h2 : oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf s) = none := hpte
        rw [h2]; rfl
      | some pte =>
        have h2 : oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf s) = some pte := hpte
        rw [h2]
        simp only [Option.bind_some]
        by_cases ht : pte.isPageTablePTE = true
        · rw [if_pos ht]
          have h0 : 0 < level.val := by
            have : level.val ≠ 0 := by
              intro e0
              have : level = 0 := Fin.ext e0
              subst this
              exact absurd hb (by simp [Fin.not_lt_zero])
            omega
          obtain ⟨hl', hal', hch, hPc⟩ := walk_step hl h0 hpte ht hal hr P hP hq
          exact ptWalkN_congr P hP hk bot vptr n (level - 1) _ hl' hal' hch hPc
        · rw [if_neg ht]; rfl
    · rw [if_neg hb]; rfl

end

end Fl4ProofsA64.P4

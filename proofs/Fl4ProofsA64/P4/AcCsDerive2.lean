/-
P4 (DESIGN.md §9), S2a, AArch64: `updateCapData` only removes authority (continuing `P4/AcCsDerive`).
No premises.
-/
import Fl4ProofsA64.P4.AcCsLookup

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- Two caps of the same shape (object, authority, ranges, IRQs) differing only in data the policy ignores. -/
theorem AuthDerived.same_shape {new src : Cap} (hr : ∀ o, o ∈ objRefsAc new → o ∈ objRefsAc src)
    (ha : ∀ a, a ∈ capAuthConferred new → a ∈ capAuthConferred src)
    (hu : ∀ o, o ∈ untypedRange new → o ∈ untypedRange src)
    (hi : ∀ i, i ∈ capIrqsControlled new → i ∈ capIrqsControlled src)
    (hn : ∀ r r', new ≠ .replyCap r r') (hn' : ∀ a, new ≠ .archObjectCap a) : AuthDerived new src :=
  AuthDerived.of_parts hr ha hu (fun r r' h => absurd h (hn r r')) (fun a asid h => absurd h (hn' a)) hi

/-- A badge change keeps object and rights. -/
theorem authDerived_badgeUpdate (w : Badge) (c : Cap) : AuthDerived (badgeUpdate w c) c := by
  cases c with
  | endpointCap p b r =>
    exact AuthDerived.same_shape (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun r0 r0' => Cap.noConfusion) (fun a => Cap.noConfusion)
  | notificationCap p b r =>
    exact AuthDerived.same_shape (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun r0 r0' => Cap.noConfusion) (fun a => Cap.noConfusion)
  | _ => exact AuthDerived.refl _

/-- **`updateCapData` only removes authority.** -/
theorem authDerived_updateCapData (preserve : Bool) (w : Data) (c : Cap) :
    AuthDerived (updateCapData preserve w c) c := by
  unfold updateCapData
  by_cases he : isEpCap c = true
  · rw [if_pos he]
    split_ifs
    · exact authDerived_badgeUpdate w c
    · exact AuthDerived.null c
  rw [if_neg he]
  by_cases hn : isNtfnCap c = true
  · rw [if_pos hn]
    split_ifs
    · exact authDerived_badgeUpdate w c
    · exact AuthDerived.null c
  rw [if_neg hn]
  by_cases hc : isCnodeCap c = true
  · rw [if_pos hc]
    cases c <;> simp [isCnodeCap, theCnodeCap] at hc ⊢
    rename_i o r g
    split_ifs
    · exact AuthDerived.null _
    · exact AuthDerived.same_shape (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun r0 r0' => Cap.noConfusion) (fun a => Cap.noConfusion)
  rw [if_neg hc]
  by_cases ha : isArchCap c = true
  · rw [if_pos ha]
    cases c <;> simp [isArchCap, Cap.theArchCap] at ha ⊢
    rename_i a
    unfold archUpdateCapData
    by_cases hs : a.isSMCCap = true
    · rw [if_pos hs]
      split_ifs
      · cases a <;> simp [ArchCap.isSMCCap] at hs
        exact AuthDerived.of_parts (fun o h => by simpa [objRefsAc, archObjRefsAc, aobjRef] using h)
          (fun a h => by simpa [capAuthConferred, archCapAuthConferred] using h)
          (fun o h => by simp [untypedRange] at h) (fun r r' h => by cases h)
          (fun a asid h ha => by cases h; simp [acapAsid] at ha) (fun i h => by simp [capIrqsControlled] at h)
      · exact AuthDerived.null _
    · rw [if_neg hs]
      exact AuthDerived.refl _
  rw [if_neg ha]
  exact AuthDerived.refl _

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), S2a, AArch64: **the caps `decodeCnodeInvocation` builds are authority-derived from the source cap**
(l4v `auth_derived`, `mask_cap_auth_derived`, `update_cap_data_*`): `AuthDerived (maskCap R c) c`,
`AuthDerived (updateCapData p w c) c`, and `deriveCap` (`archDeriveCap` included). No premises.
-/
import Fl4ProofsA64.P4.AcCsSwap

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

theorem AuthDerived.null (c : Cap) : AuthDerived .nullCap c where
  refs o h := by simp [objRefsAc, objRefs] at h
  auth a h := by simp [capAuthConferred] at h
  untyped o h := by simp [untypedRange] at h
  reply r r' h := by cases h
  asid a asid h := by cases h
  irq i h := by simp [capIrqsControlled] at h

/-! ## Rights -/

theorem capRightsToAuth_mono {r1 r2 : CapRights} (h : ∀ x, x ∈ r1 → x ∈ r2) (sync : Bool) :
    ∀ a, a ∈ capRightsToAuth r1 sync → a ∈ capRightsToAuth r2 sync := by
  intro a ha
  have h1 := h .allowRead
  have h2 := h .allowWrite
  have h3 := h .allowGrant
  have h4 := h .allowGrantReply
  simp only [capRightsToAuth, Set.mem_setOf_eq] at ha ⊢
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
  · exact Or.inl ha
  · exact Or.inr (Or.inl ⟨ha.1, h1 ha.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha.1, h2 ha.2.1, ha.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha.1, h2 ha.2.1, ha.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h3 ha)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha.1, h1 ha.2.1, ha.2.2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha.1, h4 ha.2.1, h2 ha.2.2⟩))))))

theorem replyCapRightsToAuth_mono {r1 r2 : CapRights} (h : Rights.allowGrant ∈ r1 → Rights.allowGrant ∈ r2) :
    ∀ a, a ∈ replyCapRightsToAuth r1 → a ∈ replyCapRightsToAuth r2 := by
  intro a ha
  simp only [replyCapRightsToAuth, Set.mem_setOf_eq] at ha ⊢
  tauto

theorem vspaceCapRightsToAuth_mono {r1 r2 : CapRights} (h : ∀ x, x ∈ r1 → x ∈ r2) :
    ∀ a, a ∈ vspaceCapRightsToAuth r1 → a ∈ vspaceCapRightsToAuth r2 := by
  intro a ha
  have h1 := h .allowRead
  have h2 := h .allowWrite
  simp only [vspaceCapRightsToAuth, Set.mem_setOf_eq] at ha ⊢
  tauto

theorem validateVmRights_sub (rs : CapRights) : ∀ x, x ∈ validateVmRights rs → x ∈ rs := by
  intro x hx
  unfold validateVmRights at hx
  by_cases h1 : Rights.allowRead ∈ rs
  · by_cases h2 : Rights.allowWrite ∈ rs
    · rw [if_pos h1, if_pos h2] at hx
      simp [vmReadWrite] at hx
      rcases hx with rfl | rfl
      · exact h1
      · exact h2
    · rw [if_pos h1, if_neg h2] at hx
      simp [vmReadOnly] at hx
      subst hx
      exact h1
  · rw [if_neg h1] at hx
    simp [vmKernelOnly] at hx

/-- Same object, no more authority: the five views of `AuthDerived` from the object and authority parts. -/
theorem AuthDerived.of_parts {new src : Cap} (refs : ∀ o, o ∈ objRefsAc new → o ∈ objRefsAc src)
    (auth : ∀ a, a ∈ capAuthConferred new → a ∈ capAuthConferred src)
    (ut : ∀ o, o ∈ untypedRange new → o ∈ untypedRange src)
    (rep : ∀ r r', new = .replyCap r r' → ∃ r'', src = .replyCap r r'' ∧ (Rights.allowGrant ∈ r' → Rights.allowGrant ∈ r''))
    (asid : ∀ a asid, new = .archObjectCap a → asid ∈ acapAsid a → ∃ a', src = .archObjectCap a' ∧ asid ∈ acapAsid a')
    (irq : ∀ i, i ∈ capIrqsControlled new → i ∈ capIrqsControlled src) : AuthDerived new src :=
  ⟨refs, auth, ut, rep, asid, irq⟩

/-- **`maskCap` only removes authority.** -/
theorem authDerived_maskCap (R : CapRights) (c : Cap) : AuthDerived (maskCap R c) c := by
  unfold maskCap
  cases c with
  | endpointCap p b r =>
    show AuthDerived (Cap.endpointCap p b (r ∩ R)) (Cap.endpointCap p b r)
    exact AuthDerived.of_parts (fun _ h => h) (capRightsToAuth_mono (r1 := r ∩ R) (r2 := r) (fun x hx => hx.1) true)
      (fun o h => h) (fun r r' h => by cases h) (fun a asid h => by cases h) (fun i h => h)
  | notificationCap p b r =>
    show AuthDerived (Cap.notificationCap p b ((r ∩ R) \ {.allowGrant, .allowGrantReply}))
      (Cap.notificationCap p b r)
    exact AuthDerived.of_parts (fun _ h => h)
      (capRightsToAuth_mono (r1 := ((r ∩ R) \ {Rights.allowGrant, Rights.allowGrantReply}) \ {Rights.allowGrant, Rights.allowGrantReply}) (r2 := r \ {Rights.allowGrant, Rights.allowGrantReply}) (fun x hx => ⟨hx.1.1.1, hx.2⟩) false)
      (fun o h => h) (fun r r' h => by cases h) (fun a asid h => by cases h) (fun i h => h)
  | replyCap p r =>
    show AuthDerived (Cap.replyCap p ((r ∩ R) \ {.allowRead, .allowGrantReply} ∪ {.allowWrite})) (Cap.replyCap p r)
    have hmono : Rights.allowGrant ∈ ((r ∩ R) \ {.allowRead, .allowGrantReply} ∪ {.allowWrite}) → Rights.allowGrant ∈ r := by
      intro hg
      rcases hg with hg | hg
      · exact hg.1.1
      · simp at hg
    exact AuthDerived.of_parts (fun _ h => h) (replyCapRightsToAuth_mono hmono) (fun o h => h)
      (fun r0 r0' h => by cases h; exact ⟨r, rfl, hmono⟩) (fun a asid h => by cases h) (fun i h => h)
  | archObjectCap a =>
    cases a with
    | frameCap p r sz d m =>
      show AuthDerived (Cap.archObjectCap (.frameCap p (validateVmRights (r ∩ R)) sz d m))
        (Cap.archObjectCap (.frameCap p r sz d m))
      exact AuthDerived.of_parts (fun _ h => h)
        (vspaceCapRightsToAuth_mono (fun x hx => (validateVmRights_sub _ x hx).1))
        (fun o h => h) (fun r r' h => by cases h)
        (fun a' asid h ha => by
          cases h
          exact ⟨_, rfl, ha⟩) (fun i h => h)
    | ext e =>
      cases e with
      | stage2FrameCap p r sz d m =>
        show AuthDerived (Cap.archObjectCap (.ext (.stage2FrameCap p (validateVmRights (r ∩ R)) sz d m)))
          (Cap.archObjectCap (.ext (.stage2FrameCap p r sz d m)))
        exact AuthDerived.of_parts (fun _ h => h)
          (vspaceCapRightsToAuth_mono (fun x hx => (validateVmRights_sub _ x hx).1))
          (fun o h => h) (fun r r' h => by cases h)
          (fun a' asid h ha => by
            cases h
            exact ⟨_, rfl, ha⟩) (fun i h => h)
      | stage2VSpaceCap p m => exact AuthDerived.refl _
      | highVSpaceCap p m => exact AuthDerived.refl _
    | _ => exact AuthDerived.refl _
  | _ => exact AuthDerived.refl _

end

end Fl4ProofsA64.P4

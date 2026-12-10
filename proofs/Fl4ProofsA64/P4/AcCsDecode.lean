/-
P4 (DESIGN.md §9), S2a, AArch64: **the authority checks of `decodeCnodeInvocation`**: `lookupSlotForCnodeOp` from a CNode
cap of the subject's label returns a slot of an object of the subject's label (l4v
`lookup_slot_for_cnode_op_authorised`).

Premise: the root cap is a CNode cap whose object has the subject's label. No other premises.
-/
import Fl4ProofsA64.P4.AcCsDerive2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem handleE_ok_mem {ε ε' α : Type} {σ : State Z} {m : NonDetE (State Z) ε α} {h : ε → NonDetE (State Z) ε' α}
    {a : α} {s' : State Z} (hy : (Except.ok a, s') ∈ ((NonDetE.handleE m h : NonDetE (State Z) ε' α) σ).1) :
    (Except.ok a, s') ∈ (m σ).1 ∨ ∃ e s0, (Except.error e, s0) ∈ (m σ).1 ∧ (Except.ok a, s') ∈ ((h e) s0).1 := by
  unfold NonDetE.handleE at hy
  obtain ⟨⟨r, s0⟩, hr, h2⟩ := bind_mem hy
  cases r with
  | ok b =>
    have : (Except.ok a, s') = (Except.ok b, s0) := h2
    simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact Or.inl hr
  | error e => exact Or.inr ⟨e, s0, hr, h2⟩

/-- **`lookupSlotForCnodeOp` stays in the subject's objects.** -/
theorem lookupSlotForCnodeOp_owned {σ : State Z} (hp : PasRefined aag σ) {isSource : Bool} {croot : Cap} {ptr : CapRef}
    {depth : Nat} {slot : CslotPtr} {s' : State Z}
    (hc : ∃ o r g, croot = .cnodeCap o r g ∧ aag.objAbs o = aag.subject)
    (h : (Except.ok slot, s') ∈ ((lookupSlotForCnodeOp isSource croot ptr depth : SEMonad Z CslotPtr) σ).1) :
    s' = σ ∧ aag.objAbs slot.1 = aag.subject := by
  obtain ⟨o, r, g, rfl, ho⟩ := hc
  unfold lookupSlotForCnodeOp at h
  simp only [isCnodeCap, if_true] at h
  rcases bindE_mem h with ⟨a1, s1, h1, h2⟩ | ⟨e, s1, _, h2⟩
  · obtain ⟨-, e1⟩ := whenE_throw_ok h1
    subst e1
    unfold lookupErrorOnFailure at h2
    rcases handleE_ok_mem h2 with h3 | ⟨e, s0, h3, h4⟩
    · rcases bindE_mem h3 with ⟨pb, s2, h4, h5⟩ | ⟨e, s2, _, h5⟩
      · have e4 := returnOkE_mem h4
        simp at e4
        obtain ⟨rfl, rfl⟩ := e4
        rcases bindE_mem h5 with ⟨⟨sl, rem⟩, s6, h6, h7⟩ | ⟨e, s6, _, h7⟩
        · obtain ⟨hs6, hown⟩ := resolveAddressBits'_owned hp _ (.cnodeCap o r g) _ le_rfl ⟨o, r, g, rfl, ho⟩
            (Except.ok (sl, rem), s6) h6 sl rem rfl
          simp only at hs6 hown
          subst hs6
          dsimp only at h7
          cases rem with
          | nil =>
            have e7 := returnOkE_mem h7
            simp at e7
            obtain ⟨rfl, rfl⟩ := e7
            exact ⟨rfl, hown⟩
          | cons x xs =>
            have := throwE_mem h7
            simp at this
        · simp at h7
      · simp at h5
    · have := throwE_mem h4
      simp at this
  · simp at h2

end

end Fl4ProofsA64.P4

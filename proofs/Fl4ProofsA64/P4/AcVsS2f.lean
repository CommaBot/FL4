/-
P4 (DESIGN.md §9), S4f, AArch64: **the Stage-2 frame cap's plain-view fall-through** (`hs2f` of `fl4ArchDecode_spec_ok`).
`fl4ArchDecodeInvocation` hands a Stage-2 frame cap to l4v's decoder as the plain `frameCap` only after the FL4 branches for
flush, map and unmap have not fired. What is left of `decode_frame_invocation` is then a get-address (`VsArchInvOk` is `True`):
a flush is excluded by the label (`isPageFlushLabel` is false), a map by `decodeFrInvMap`'s argument checks (`args.length > 2 ∧
ex.length > 0` and the label), an unmap by the label — each via `label_of_invType` (`specLabelWord` is injective on the
l4v labels it names). No premise.
-/
import Fl4ProofsA64.P4.AcVsSpec5
import Fl4ProofsA64.P3.CnodeFrontA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- An FL4 label whose l4v number names the arch label `x` is `archL x`. -/
theorem label_of_invType {l : Fl4Label} {x : ArchInvocationLabel}
    (h : invocationType (specLabelWord l) = .archInvocationLabel x) : l = .spec (.archInvocationLabel x) := by
  cases l with
  | spec L =>
    unfold specLabelWord at h
    rw [invocationType_fromEnumA] at h
    rw [h]
  | ext e =>
    have h0 : specLabelWord (.ext e) =
        BitVec.ofNat 64 (InvocationLabel.genInvocationLabel .invalidInvocation).fromEnum := by
      show (0 : Data) = _; decide
    rw [h0, invocationType_fromEnumA] at h
    cases h

theorem decodeFrInvMap_len {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFrInvMap label args cte cap ex : SEMonad Unit ArchInvocation) σ).1) :
    args.length > 2 ∧ ex.length > 0 := by
  unfold decodeFrInvMap at h
  cases cap <;> try exact (fail_no (liftE_ok h)).elim
  dsimp only at h
  by_cases hl : args.length > 2 ∧ ex.length > 0
  · exact hl
  · rw [if_neg hl] at h
    exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

/-- What the frame decoder's outcome says about the label. -/
theorem decodeFrameInvocation_labels {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Unit} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeFrameInvocation label args cte cap ex : SEMonad Unit ArchInvocation) σ).1) :
    (∃ ptr, inv = .invokePage (.pageGetAddr ptr)) ∨ (∃ t s e ps sp a, inv = .invokePage (.pageFlush t s e ps sp a)) ∨
      invocationType label = .archInvocationLabel .armPageUnmap ∨
      (invocationType label = .archInvocationLabel .armPageMap ∧
        (Except.ok inv, s') ∈ ((decodeFrInvMap label args cte cap ex : SEMonad Unit ArchInvocation) σ).1) := by
  unfold decodeFrameInvocation at h
  by_cases h1 : invocationType label = .archInvocationLabel .armPageMap
  · rw [if_pos h1] at h; exact Or.inr (Or.inr (Or.inr ⟨h1, h⟩))
  rw [if_neg h1] at h
  by_cases h2 : invocationType label = .archInvocationLabel .armPageUnmap
  · exact Or.inr (Or.inr (Or.inl h2))
  rw [if_neg h2] at h
  by_cases h3 : invocationType label = .archInvocationLabel .armPageGetAddress
  · rw [if_pos h3] at h; exact Or.inl ⟨_, (returnOk_ok h).1⟩
  rw [if_neg h3] at h
  by_cases h4 : isPageFlushLabel (invocationType label)
  · rw [if_pos h4] at h; exact Or.inr (Or.inl (decodeFrInvFlush_shape h))
  rw [if_neg h4] at h
  exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

/-- **The plain view of a Stage-2 frame cap**, after the FL4 branches did not fire, decodes to nothing the VSpace proof
needs. -/
theorem s2f_ok {σ : State Unit} {l : Fl4Label} {args : List Data} {xSlot : CapRef} {cte : CslotPtr}
    {p : ObjRef} {R : CapRights} {sz : VMPageSize} {d : Bool} {m : Option (Asid × VSpaceRef)}
    {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {s' : State Unit}
    (hc4 : ¬ (l = .spec (.archInvocationLabel .armPageMap) ∧ args.length > 2 ∧ ex.length > 0))
    (hc5 : ¬ l = .spec (.archInvocationLabel .armPageUnmap))
    (h : (Except.ok i, s') ∈ ((archDecodeInvocation (specLabelWord l) args xSlot cte (.frameCap p R sz d m) ex :
      SEMonad Unit ArchInvocation) σ).1) : VsArchInvOk aag σ i := by
  unfold archDecodeInvocation at h
  dsimp only at h
  rcases decodeFrameInvocation_labels h with ⟨q, e⟩ | ⟨t, s, en, ps, sp, a, e⟩ | hu | ⟨hm, hd⟩
  · rw [e]; trivial
  · rw [e]; trivial
  · exact absurd (label_of_invType hu) hc5
  · obtain ⟨h2, h3⟩ := decodeFrInvMap_len hd
    exact absurd ⟨label_of_invType hm, h2, h3⟩ hc4

end

end Fl4ProofsA64.P4

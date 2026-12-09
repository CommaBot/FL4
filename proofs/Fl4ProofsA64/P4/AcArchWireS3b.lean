/-
P4 (DESIGN.md §9), S3b, AArch64: **the arch invocation arm** (`perform_arch`): every non-VCPU outcome of
`fl4ArchDecodeInvocation`, decoded at `σ` and performed at `σp`, keeps `Integrity ∧ PasRefined`.

Decode facts at `σ` (`archInv_spec_vs`, `fl4ArchDecode_ext_ok`) from the entry record (`ArchEntryA`), carried to `σp`.
The VCPU outcomes are `ArchInvOk.vcpu` **[W]** (L3), and the platform width `ArchInvOk.ipa` **[P]**. New module.
-/
import Fl4ProofsA64.P4.AcExtDec2
import Fl4ProofsA64.P4.AcVsVcpu

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σp : State Unit}

theorem ExtInvOk.carry {t : ObjRef} (C : Carry t σ σp) {i : ExtVSpaceInvocation} (h : ExtInvOk aag σ i) :
    ExtInvOk aag σp i := by
  cases i with
  | map cap slot pte at_ =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2.carry_arch C, h3, h4.of_keep (vsKeep_of_carry C)⟩
  | pageUnmap k cap slot =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, by rw [C.caps]; exact h3⟩
  | tableUnmap k cap slot =>
    obtain ⟨p, t, m, e, hk, ho, hc, hal⟩ := h
    exact ⟨p, t, m, e, hk, ho, by rw [C.caps]; exact hc, hal⟩
  | assign asid pool slot =>
    obtain ⟨c, ho, hs, hpol, hm⟩ := h
    exact ⟨c, ho, by rw [C.caps]; exact hs, hpol.carry_arch C, hm.of_keep (vsKeep_of_carry C)⟩
  | flush i => trivial

theorem Fl4ArchInvOk.carry {t : ObjRef} (C : Carry t σ σp) (hcd : σp.curDomain = σ.curDomain) {inv : Fl4ArchInvocation}
    (hnv : ∀ i, inv ≠ .vcpu i) (h : Fl4ArchInvOk aag σ inv) : Fl4ArchInvOk aag σp inv := by
  cases inv with
  | spec i => exact VsArchInvOk.carry C hcd h
  | deriveSubframe iv =>
    obtain ⟨c, h1, h2, h3, h4⟩ := h
    exact ⟨c, h1, by rw [C.caps]; exact h2, h3, h4⟩
  | testAndClearAccessed f => trivial
  | extVSpace i => exact ExtInvOk.carry C h
  | vcpu i => exact absurd rfl (hnv i)

/-- **Arch invocation.** -/
theorem perform_arch (W : ArchInvOk aag) (E : ArchEntryA σ) (hp0 : PasRefined aag σ) (hp : PasRefined aag σp)
    (C : Carry σ.curThread σ σp) (hcd : σp.curDomain = σ.curDomain) (hown : aag.objAbs σ.curThread = aag.subject)
    {calling : Bool} {l : Fl4Label}
    {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap} {ex : List (Cap × CslotPtr)}
    {inv : Fl4ArchInvocation} {s' : State Unit} (H : HeldAt aag σ cte (.archObjectCap cap))
    (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hdec : (Except.ok inv, s') ∈ ((fl4ArchDecodeInvocation calling l args xSlot cte cap ex :
      SEMonad Unit Fl4ArchInvocation) σ).1)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeArchObject inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have h' : y ∈ ((fl4ArchPerformInvocation inv : PMonad Unit (List Data)) σp).1 := by
    unfold fl4PerformInvocation at h; exact h
  by_cases hv : (∃ i, inv = .vcpu i) ∨ ∃ j, inv = .spec (.invokeVCPU j)
  · exact W.vcpu σ σp calling l args xSlot cte cap ex inv s' E hp0 hp C hcd hown H hx hdec hv y h'
  obtain ⟨S, st, LS, A, ar, nA, AR, Z, Hh, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, Es, Rp, Bf, stack, κ, n, s, a, m, X⟩ := E
  have hnv : ∀ i, inv ≠ .vcpu i := fun i e => hv (Or.inl ⟨i, e⟩)
  have hroot : RootAlignedA σp := RootAlignedA.of_keep (vsKeep_of_carry C) (rootAligned_of_entry X)
  have ok : (∀ i, inv ≠ .spec i) → Fl4ArchInvOk aag σp inv := fun hns =>
    Fl4ArchInvOk.carry C hcd hnv (fl4ArchDecode_ext_ok X W.ipa hp0 H hx hns hnv hdec)
  have rest : (∀ i, inv ≠ .spec i) → Integrity aag σp y.2 ∧ PasRefined aag y.2 := fun hns =>
    fl4ArchPerform_step hp hroot (fun i e => absurd e (hnv i)) (ok hns) (fun i e => absurd e (hns _)) h'
  cases inv with
  | spec i =>
    have hj : ∀ j, i ≠ .invokeVCPU j := fun j e => hv (Or.inr ⟨j, by rw [e]⟩)
    by_cases hvs : VsInvocation i
    · exact archInv_spec_vs X W.ipa
        (fun hm => (decodeVcpuInvocation_shape hm).ok) (fun hm => (decodeVcpuSetTcb_shape hm).ok)
        hp0 hown hp C hcd H hx hdec hvs y h'
    · have t : VsArchInvOk aag σp i := by
        cases i <;> first | trivial | exact absurd trivial hvs
      exact archPerformInvocation_step hp hroot t (fun j e => absurd e (hj j)) h'
  | deriveSubframe iv => exact rest (fun i e => by cases e)
  | testAndClearAccessed f => exact rest (fun i e => by cases e)
  | extVSpace i => exact rest (fun i e => by cases e)
  | vcpu i => exact absurd rfl (hnv i)

end

end Fl4ProofsA64.P4

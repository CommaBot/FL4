/-
P4 (DESIGN.md §9), S2a, AArch64: **the CNode invocations (insert / move / rotate) keep `Integrity` and `PasRefined`**
(l4v `invoke_cnode_integrity`, `invoke_cnode_pas_refined`, for the arms other than delete / revoke /
`cancelBadgedSends`, which belong to S2f / S3).

`CnodeAuth` is l4v's `authorised_cnode_inv` for these arms: the slots are in objects of the subject's label and each cap
written is authority-derived from the cap currently in the slot it comes from (`decodeCnodeInvocation` produces such an
invocation: `P4/AcCsDecodeInv`). No other premises.
-/
import Fl4ProofsA64.P4.AcCsDeriveM

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- l4v `authorised_cnode_inv` for the insert / move / rotate arms. -/
inductive CnodeAuth (aag : PASA L) (σ : State Z) : CnodeInvocation → Prop where
  | insert (cap : Cap) (src dest : CslotPtr) : aag.objAbs src.1 = aag.subject → aag.objAbs dest.1 = aag.subject →
      (∃ sc, capsOfState σ src = some sc ∧ AuthDerived cap sc) → CnodeAuth aag σ (.insertCall cap src dest)
  | move (cap : Cap) (src dest : CslotPtr) : aag.objAbs src.1 = aag.subject → aag.objAbs dest.1 = aag.subject →
      (∃ sc, capsOfState σ src = some sc ∧ AuthDerived cap sc) → CnodeAuth aag σ (.moveCall cap src dest)
  | rotate (cap1 cap2 : Cap) (s1 s2 s3 : CslotPtr) : aag.objAbs s1.1 = aag.subject → aag.objAbs s2.1 = aag.subject →
      aag.objAbs s3.1 = aag.subject → (∃ c1, capsOfState σ s1 = some c1 ∧ AuthDerived cap1 c1) →
      (∃ c2, capsOfState σ s2 = some c2 ∧ AuthDerived cap2 c2) → s1 ≠ s2 →
      CnodeAuth aag σ (.rotateCall cap1 cap2 s1 s2 s3)

/-- **`invokeCnode` on an authorised insert / move / rotate** (module docstring). -/
theorem invokeCnode_step {σ : State Z} {i : CnodeInvocation} (hp : PasRefined aag σ) (ha : CnodeAuth aag σ i)
    {x : Except Unit Unit × State Z} (h : x ∈ ((invokeCnode i : PMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  cases ha with
  | insert cap src dest hs hd hder =>
    unfold invokeCnode withoutPreemption at h
    obtain ⟨a, s', ha', rfl⟩ := liftE_mem h
    obtain ⟨sc, hsc, hdv⟩ := hder
    exact capInsert_step hp hs hd (fun c hc => by rw [hsc] at hc; cases hc; exact hdv) ha'
  | move cap src dest hs hd hder =>
    unfold invokeCnode withoutPreemption at h
    obtain ⟨a, s', ha', rfl⟩ := liftE_mem h
    obtain ⟨I, P, -⟩ := capMove_step hp hs hd hder ha'
    exact ⟨I, P⟩
  | rotate cap1 cap2 s1 s2 s3 h1 h2 h3 hd1 hd2 hne =>
    unfold invokeCnode withoutPreemption at h
    obtain ⟨a, s', ha', rfl⟩ := liftE_mem h
    by_cases h13 : s1 = s3
    · rw [if_pos h13] at ha'
      exact capSwap_step hp h1 h2 hd1 hd2 ha'
    · rw [if_neg h13] at ha'
      obtain ⟨⟨u1, t1⟩, hy1, hy2⟩ := bind_mem ha'
      obtain ⟨I1, P1, C1⟩ := capMove_step hp h2 h3 hd2 hy1
      simp only at I1 P1 C1
      obtain ⟨c1, hc1, hdv1⟩ := hd1
      have hc1' : capsOfState t1 s1 = some c1 := by
        rw [C1 s1 hne h13]
        exact hc1
      obtain ⟨I2, P2, -⟩ := capMove_step P1 h1 h2 ⟨c1, hc1', hdv1⟩ hy2
      exact ⟨Integrity.trans I1 I2, P2⟩

end

end Fl4ProofsA64.P4

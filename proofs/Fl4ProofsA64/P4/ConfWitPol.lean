/-
P4 (DESIGN.md §9), confidentiality **the diagonal two-label policy `gD` for the C4 witnesses W3, W5, W6**: every `l → l` edge (`lo → lo` and the `hi` self-loops
`PolicyWfNI` needs), so `PolicyWfNI (wAag gD lo)` holds (domains distinct: `domainAbs _ = {lo}`). Every `WitSt` state is `PasRefined` for it. No premises.
-/
import Fl4ProofsA64.P4.ConfWitOut
import Fl4ProofsA64.P4.ConfWitEmb

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- The diagonal graph: every label has every authority over itself. -/
def gD : AuthGraph ExL := {x | x.1 = x.2.2}

theorem gD_wf : (wAag gD ExL.lo).PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals simp_all [wAag, gD]

theorem gD_policyWfNI : PolicyWfNI (wAag gD ExL.lo) where
  wfAll := fun l _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros
    all_goals simp_all [wAag, gD]
  distinct := fun _ => ⟨ExL.lo, rfl⟩
  schedMutual := fun a b h hne => absurd (show a = b from h) hne

theorem gD_hidden : ¬ (wAag gD ExL.lo).canRead (0 : ObjRef) := fun h => by
  have all : ∀ d, SubjectReads gD ExL.lo d → d = ExL.lo := fun d hd => by
    induction hd <;> simp_all [gD]
  have := all _ h
  simp [wAag] at this

/-- Every witness state is `PasRefined` for the policy `gD`. -/
theorem wit_refinedD {σ : State Unit} (S : WitSt σ) : PasRefined (wAag gD ExL.lo) σ := by
  have lab : ∀ x : ObjRef, x ≠ 0 → (wAag gD ExL.lo).objAbs x = ExL.lo := fun x hx => if_neg hx
  refine pasRefined_wit _ S gD_wf (fun i => ?_) (fun p hp => ?_) (fun _ _ _ => False) (fun x y a hx hy _ => ?_)
    (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false)
    (fun x i hx => ?_) (fun _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ => not_false)
    (fun _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ _ _ _ => not_false) (fun t x ep r pl hk hst => by
      have w := S.tcb t x hk
      rw [lab t w.1, lab r (w.2.rr ep r pl hst)])
  · show (wAag gD ExL.lo).objAbs 100 = ExL.lo; exact lab 100 (by decide)
  · show (wAag gD ExL.lo).objAbs p ∈ ({ExL.lo} : Set ExL)
    rw [lab p hp]; rfl
  · show (wAag gD ExL.lo).objAbs x = (wAag gD ExL.lo).objAbs y
    rw [lab x hx, lab y hy]
  · show (wAag gD ExL.lo).objAbs x = (wAag gD ExL.lo).irqAbs i
    rw [lab x hx]; rfl

end

end Fl4ProofsA64.P4

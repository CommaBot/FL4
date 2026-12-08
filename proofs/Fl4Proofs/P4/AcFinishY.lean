/-
P4 (DESIGN.md §9), S1 / S1b, x86: **`activateThread` integrity.** x86's `activateThread` first completes a pending yield-to
(`completeYieldTo`, the S0 delta 6 `tcbCompleteYieldToAct` / `scYieldClear` steps under `mayActivate`: `completeYieldTo_fin0`, `P4/AcFinYield`),
then `activateState` (`P4/AcActivate2`). Generic in a carried invariant `I`, which only has to survive the yield step (`hyst`; for
`I := True` it is trivial). Policy flags `mayEditReadyQueues`, `mayActivate`. **No [S] premise** (the earlier `hnoyt`, "no TCB yields",
is gone: the pending-yield arm is proved).
-/
import Fl4Proofs.P4.AcActivate2
import Fl4Proofs.P4.AcFinish
import Fl4Proofs.P4.AcFinYield

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem activateThread_ivI (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) {I : State Unit → Prop}
    (hfc : ∀ σ σ' : State Unit, I σ → FrameC σ σ' → I σ')
    (hsame : ∀ (σ : State Unit) p ko, I σ → σ.kheap p = some ko → I { σ with kheap := Function.update σ.kheap p (some ko) })
    (hup : ∀ (σ : State Unit) p (t0 t' : Tcb), I σ → σ.kheap p = some (.tcb t0) → t0.tcbState = .restart →
      (t'.tcbState = .restart ∨ t'.tcbState = .running) → t' = { t0 with tcbState := t'.tcbState, tcbArch := t'.tcbArch } →
      I { σ with kheap := Function.update σ.kheap p (some (.tcb t')) })
    (hyst : ∀ σ σ' : State Unit, I σ → YieldStep σ σ' → I σ') :
    IV aag (fun σ => PasRefined aag σ ∧ I σ) (activateThread : SMonad Unit Unit)
      (fun _ s => PasRefined aag s ∧ I s) := by
  unfold activateThread
  refine IV.bind (Q' := fun ct σ => (PasRefined aag σ ∧ I σ) ∧ ct = σ.curThread)
    (IV.gets _ fun s hs => ⟨hs, rfl⟩) fun ct => ?_
  refine IV.bind (Q' := fun yt σ => (PasRefined aag σ ∧ I σ) ∧ ∃ tcb, σ.kheap ct = some (.tcb tcb) ∧
      yt = tcb.tcbYieldTo) ?_ fun yt => ?_
  · unfold getTcbObjRef threadGet
    refine IV.bind (Q' := fun tcb σ => (PasRefined aag σ ∧ I σ) ∧ σ.kheap ct = some (.tcb tcb))
      (IV.getsThe (getTcb ct) fun σ tcb hs h => ⟨hs.1, getTcb_eq.mp h⟩) fun tcb => ?_
    exact IV.pure _ fun σ hs => ⟨hs.1, tcb, hs.2, rfl⟩
  · refine IV.bind (Q' := fun _ σ => PasRefined aag σ ∧ I σ) ?_ fun _ => ?_
    · refine IV.when' (aag := aag) (Z := Unit) _ _ (fun hc => ?_) fun s hs _ => hs.1
      intro σ hs x hx
      obtain ⟨⟨hp, hi⟩, tcb, hk, hyt⟩ := hs
      obtain ⟨sc, hsc⟩ : ∃ sc, tcb.tcbYieldTo = some sc := by
        cases h : tcb.tcbYieldTo with
        | none => exact absurd (by rw [hyt, h]) hc
        | some sc => exact ⟨sc, rfl⟩
      obtain ⟨⟨I1, P1⟩, -, hcur, hys⟩ := completeYieldTo_fin0 hm (σ := σ) (t := ct) (sc := sc) hp (Or.inr hact) (Or.inr hm)
        (fun tc' h' => by rw [hk] at h'; cases h'; exact hsc) hx
      exact ⟨I1, P1, hyst σ x.2 hi hys⟩
    · exact IV.conseq (activateState_ivI hm hact ct hfc hsame hup) (fun s hs => hs) fun _ s h => h

end

end Fl4Proofs.P4

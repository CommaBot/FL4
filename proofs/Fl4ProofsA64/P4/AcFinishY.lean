/-
P4 (DESIGN.md §9), S1 / S1b ①, AArch64: **`fl4FinishAfterSchedule` integrity**: `fl4ActivateThread` (a pending yield-to is
completed under `mayActivate`: `completeYieldToWith_fin`, the delta 6 atoms `tcbCompleteYieldToAct` / `scYieldClear`; no
yield invariant is carried any more) and `fl4VcpuCheck` (`AcFinish`: the guest check is excluded by the [S] scope `Inv0`: no
thread runs a VCPU). Keeps `PasRefined` and `Inv0`. Policy flags `mayEditReadyQueues`, `mayActivate`. New module (split off
`AcFinish`, which `AcFinYield`'s closure imports).
-/
import Fl4ProofsA64.P4.AcFinish
import Fl4ProofsA64.P4.AcFinYield

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem fl4ActivateThread_ivI (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) {I : State Unit → Prop}
    (hfc : ∀ σ σ' : State Unit, I σ → FrameC σ σ' → I σ')
    (hsame : ∀ (σ : State Unit) p ko, I σ → σ.kheap p = some ko → I { σ with kheap := Function.update σ.kheap p (some ko) })
    (hup : ∀ (σ : State Unit) p (t0 t' : Tcb), I σ → σ.kheap p = some (.tcb t0) → t0.tcbState = .restart →
      (t'.tcbState = .restart ∨ t'.tcbState = .running) → t' = { t0 with tcbState := t'.tcbState, tcbArch := t'.tcbArch } →
      I { σ with kheap := Function.update σ.kheap p (some (.tcb t')) })
    (hts : ∀ σ σ' : State Unit, I σ → YieldStep σ σ' → I σ') :
    IV aag (fun σ => PasRefined aag σ ∧ I σ) (fl4ActivateThread : SMonad Unit Unit)
      (fun _ s => PasRefined aag s ∧ I s) := by
  unfold fl4ActivateThread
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
      obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.1 (show tcb.tcbYieldTo ≠ none by rw [← hyt]; exact hc)
      have hx' : x ∈ ((completeYieldToWith fl4MaxConsumedTicks fl4TicksToUs ct : SMonad Unit Unit) σ).1 := hx
      obtain ⟨⟨hI, hP⟩, -, -, hY⟩ := completeYieldToWith_fin fl4MaxConsumedTicks fl4TicksToUs hm hp (Or.inr hact) (Or.inr hm)
        (fun tc' h' => by rw [hk] at h'; cases h'; exact hsc) hx'
      exact ⟨hI, hP, hts _ _ hi hY⟩
    · refine IV.conseq (fl4ActivateState_ivI hm hact ct hfc hsame hup) (fun s hs => hs) fun _ s h => h

end

end Fl4ProofsA64.P4

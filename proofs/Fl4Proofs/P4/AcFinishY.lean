/-
P4 (DESIGN.md §9), S1 / S1b, x86: **`activateThread` integrity** with no pending yield-to. x86's `activateThread` first completes a pending
yield-to (`completeYieldTo`); that arm is [S]-excluded here (`hnoyt`: no TCB carries a yield-to: the kernel entry states of the tops have none),
so what remains is `activateState` (`P4/AcActivate2`). Generic in a carried invariant `I`. Policy flags `mayEditReadyQueues`, `mayActivate`.
Named premise: [S] `hnoyt`.
-/
import Fl4Proofs.P4.AcActivate2
import Fl4Proofs.P4.AcFinish

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem activateThread_ivI (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) {I : State Z → Prop}
    (hfc : ∀ σ σ' : State Z, I σ → FrameC σ σ' → I σ')
    (hsame : ∀ (σ : State Z) p ko, I σ → σ.kheap p = some ko → I { σ with kheap := Function.update σ.kheap p (some ko) })
    (hup : ∀ (σ : State Z) p (t0 t' : Tcb), I σ → σ.kheap p = some (.tcb t0) → t0.tcbState = .restart →
      (t'.tcbState = .restart ∨ t'.tcbState = .running) → t' = { t0 with tcbState := t'.tcbState, tcbArch := t'.tcbArch } →
      I { σ with kheap := Function.update σ.kheap p (some (.tcb t')) })
    (hnoyt : ∀ σ : State Z, I σ → ∀ p (t : Tcb), σ.kheap p = some (.tcb t) → t.tcbYieldTo = none) :
    IV aag (fun σ => PasRefined aag σ ∧ I σ) (activateThread : SMonad Z Unit)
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
    · refine IV.when' (aag := aag) (Z := Z) _ _ (fun hc => ?_) fun s hs _ => hs.1
      intro σ hs x hx
      obtain ⟨⟨hp, hi⟩, tcb, hk, hyt⟩ := hs
      exact absurd (by rw [hyt]; exact hnoyt σ hi ct tcb hk) hc
    · exact IV.conseq (activateState_ivI hm hact ct hfc hsame hup) (fun s hs => hs) fun _ s h => h

end

end Fl4Proofs.P4

/-
P3 (AArch64, A64-P3 DelBodyA): **a finaliser hook carries the body invariant** (`FinHookKA.bodyA`, twin of
`FinHookKA.timeA`): a hook at `W` / `Wx` is one at `DelWBodyA W ct m` / `DelWBodyA Wx ct m` given the spec finaliser's
per-kind step frame `DelStepA` (`FinBodySpecA`, from states satisfying the spec predicate `Pr`, which the hook's `W`
implies: `hP`).

No named premise (`FinBodySpecA` is a hypothesis of the lemma; each kind's instance is its own lemma). New module.
-/
import Fl4ProofsA64.P3.Stage3DelFrameA
import Fl4ProofsA64.P3.DelHookKindA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- **The spec finaliser's body frame** on the caps of kind `k`: from a state with the body invariant, every outcome is a
`DelStepA` step. -/
def FinBodySpecA (Fn : FinFnA) (k : FinKindA) (ct : ObjRef) (m : McState) (Pr : State Unit → Prop) : Prop :=
  ∀ (c : capability.Cap) (ac : Cap) (d : Bool) (σ : State Unit) (x : Cap × Cap) (σ' : State Unit),
    DelBodyInvA ct m σ → Pr σ → finKindA c = some k → CapEqA c ac → (x, σ') ∈ (Fn ac d σ).1 → DelStepCA σ σ'

/-- `FinBodySpecA` with a side condition that may read the cap. -/
def FinBodySpecCA (Fn : FinFnA) (k : FinKindA) (ct : ObjRef) (m : McState)
    (Pr : State Unit → capability.Cap → Prop) : Prop :=
  ∀ (c : capability.Cap) (ac : Cap) (d : Bool) (σ : State Unit) (x : Cap × Cap) (σ' : State Unit),
    DelBodyInvA ct m σ → Pr σ c → finKindA c = some k → CapEqA c ac → (x, σ') ∈ (Fn ac d σ).1 → DelStepCA σ σ'

/-- `DelOwnA` across one hook step. -/
theorem DelOwn0A.stepA {σ σ' : State Unit} (h : DelOwn0A σ) (k : DelStepA σ σ') : DelOwn0A σ' := by
  intro y' n hy hac hni o ho
  rw [k.csc] at hy hni
  obtain ⟨y, hy0, hc⟩ := k.sc y' n hy
  rcases hc with ⟨-, e2, e3⟩ | ⟨-, hf⟩ | ⟨-, -, hn⟩
  · have hac' : scActive y = true := by
      unfold scActive at hac ⊢; rwa [← e2]
    exact fun hm => h y n hy0 hac' hni o (e3 ▸ ho) (k.rel _ hm)
  · rw [hf] at hac; cases hac
  · exact hn o ho

theorem DelOwnA.stepA {σ σ' : State Unit} (h : DelOwnA σ) (k : DelStepCA σ σ') : DelOwnA σ' :=
  ⟨h.1.stepA k, h.2.keep k.ch⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {th : TypedHeapA} {OS : Set U64} {Fn : FinFnA} {W Wx : DelWA S A} {k : FinKindA}
  {Rd Rz : S → A → State Unit → MdbGhostA → U64 → Prop}

/-- **A finaliser hook keeps the body invariant** (module docstring). -/
theorem FinHookKA.bodyA (H : FinHookKA st k ar th OS Fn W Wx Rd Rz) {ct : ObjRef} {m : McState}
    {Pr : State Unit → Prop} (hS : FinBodySpecA Fn k ct m Pr) (hP : ∀ s a σ G, W s a σ G → Pr σ) :
    FinHookKA st k ar th OS Fn (DelWBodyA W ct m) (DelWBodyA Wx ct m) Rd Rz := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  refine WP.spec_mono (H s a σ G sl c ac f D hW.1 hsl hc hk hg hac hf) ?_
  rintro r ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨hWn, hWx⟩, hRd, hRz⟩
  have k := hS c ac d σ _ σ' hW.2.1 (hP _ _ _ _ hW.1) hk hac hmem
  have st' : DelBodyInvA ct m σ' ∧ DelOwnA σ' := ⟨Fl4ProofsA64.P3.BodyOKA.stepA hW.2.1 k, hW.2.2.stepA k⟩
  exact ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨fun h => ⟨hWn h, st'⟩, fun h => ⟨hWx h, st'⟩⟩, hRd, hRz⟩

end

end

end Fl4ProofsA64.P3

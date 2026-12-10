/-
P4 (DESIGN.md §9), confidentiality **W10-S1, AArch64: the Rust-level two-run bridge** (`State Unit` ↔ `State DetExt`).

P3 refines a Rust entry to an outcome `τ` of the **nondeterministic** (`Unit`) spec (`StepPostA`); the frozen P4 confidentiality theorems
are over the **deterministic** (`DetExt`) spec, whose outcomes are, truncated, outcomes of the `Unit` one (`TS`, `ConfTruncSim`; the converse
is false in general: `selectExt` / `orChoiceE` are arbitrary choices at `Unit`). This module is the generic part of the lift:

* `ReadsEquiv.trunc`, `AffectsEquiv.trunc`: forgetting the extension keeps the equivalences (`ExtView Unit` is constant).
* `DetEmb opU opD σ P`: **every `Unit` outcome `τ` of `opU` from `σ` with `P τ` is the truncation of a `DetExt` outcome of `opD` from `emb σ`.**
  A scoped, outcome-guarded statement, not a hook over all states. `DetEmb.of_det` discharges it from `TS opD opU`, `DetAt opU σ`
  (`P3/SpecDetA`) and a non-empty `DetExt` run ([S]: no nondeterministic revoke / free-ASID choice or preemption on the path).
* `conf2_of_stepPost`: two `StepPostA` outcomes, `DetEmb` at both, and the `DetExt` two-run relation `hEV` give related `Unit` outcomes.
  `conf2_spec`: the same under two Rust runs (`WP.spec`, nested), the form of the `kCodeA` tops.

Named premises: `DetEmb` (discharged per class by `of_det`, else [J] guarded by run and outcome), `hEV` (the spec-level two-run relation,
S3), `TS`. No [W]. New module.
-/
import Fl4ProofsA64.P4.ConfWitEmb
import Fl4ProofsA64.P3.OuterEntryA
import Fl4ProofsA64.P3.SpecDetA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.OuterEntry
open Classical

noncomputable section

variable {L : Type}

/-! ### Truncation keeps the equivalences -/

theorem StatesEquivFor.trunc {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) : StatesEquivFor P Q R S (trunc s) (trunc t) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := fun _ _ => rfl
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem ReadsEquiv.trunc {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) : ReadsEquiv aag (trunc s) (trunc t) where
  states := fun d hd => StatesEquivFor.trunc (h.states d hd)
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curTime := h.curTime
  consumedTime := h.consumedTime
  domainTime := h.domainTime
  domSched := h.domSched
  curSc := h.curSc
  workUnits := rfl
  timeState := h.timeState
  lastMachineTime := h.lastMachineTime
  irqMasks := h.irqMasks
  releaseQueue := h.releaseQueue

theorem AffectsEquiv.trunc {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (trunc s) (trunc t) :=
  fun hc => StatesEquivFor.trunc (h hc)

/-! ### `DetEmb` -/

/-- **Every `Unit` outcome of `opU` from `σ` that satisfies `P` is the truncation of a `DetExt` outcome of `opD` from `emb σ`**
(module docstring). -/
def DetEmb (opU : NonDet (State Unit) Unit) (opD : NonDet (State DetExt) Unit) (σ : State Unit) (P : State Unit → Prop) : Prop :=
  ∀ τ, ((), τ) ∈ (opU σ).1 → P τ → ∃ δ, ((), δ) ∈ (opD (emb σ)).1 ∧ trunc δ = τ

theorem DetEmb.mono {opU : NonDet (State Unit) Unit} {opD : NonDet (State DetExt) Unit} {σ : State Unit} {P Q : State Unit → Prop}
    (h : DetEmb opU opD σ P) (hQ : ∀ τ, Q τ → P τ) : DetEmb opU opD σ Q :=
  fun τ hτ hq => h τ hτ (hQ τ hq)

/-- **The per-class discharge**: the truncation simulation, at most one `Unit` outcome from `σ` and a `DetExt` outcome from `emb σ`. -/
theorem DetEmb.of_det {opU : NonDet (State Unit) Unit} {opD : NonDet (State DetExt) Unit} {σ : State Unit} (P : State Unit → Prop)
    (hTS : TS opD opU) (hDet : Fl4ProofsA64.P3.Det.DetAt opU σ) (hne : ∃ δ, ((), δ) ∈ (opD (emb σ)).1) : DetEmb opU opD σ P := by
  intro τ hτ _
  obtain ⟨δ, hδ⟩ := hne
  obtain ⟨b, hb, hm⟩ := hTS (emb σ) () δ hδ
  rw [trunc_emb] at hm
  exact ⟨δ, hδ, congrArg Prod.snd (hDet _ _ hm hτ)⟩

/-! ### The two-run composition -/

section
variable {S A : Type}

/-- **Two `StepPostA` outcomes of the `Unit` spec (the two runs' ops may differ), `DetEmb` at both, and the `DetExt` two-run relation `hEV`** give related `Unit` outcomes. -/
theorem conf2_of_stepPost {R₁ R₂ : S → A → State Unit → Prop} {opU₁ opU₂ : NonDet (State Unit) Unit} {opD₁ opD₂ : NonDet (State DetExt) Unit}
    {σ₁ σ₂ : State Unit} {r₁ r₂ : S × A} {P₁ P₂ : State Unit → Prop} (aag : PASA L) (l : L)
    (h₁ : StepPostA R₁ opU₁ σ₁ r₁) (h₂ : StepPostA R₂ opU₂ σ₂ r₂)
    (hP₁ : ∀ τ, R₁ r₁.1 r₁.2 τ → P₁ τ) (hP₂ : ∀ τ, R₂ r₂.1 r₂.2 τ → P₂ τ)
    (d₁ : DetEmb opU₁ opD₁ σ₁ P₁) (d₂ : DetEmb opU₂ opD₂ σ₂ P₂)
    (hEV : ∀ x ∈ (opD₁ (emb σ₁)).1, ∀ y ∈ (opD₂ (emb σ₂)).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ∃ τ₁ τ₂, ((), τ₁) ∈ (opU₁ σ₁).1 ∧ ((), τ₂) ∈ (opU₂ σ₂).1 ∧ R₁ r₁.1 r₁.2 τ₁ ∧ R₂ r₂.1 r₂.2 τ₂ ∧
      ReadsEquiv aag τ₁ τ₂ ∧ AffectsEquiv aag l τ₁ τ₂ := by
  obtain ⟨τ₁, m₁, k₁⟩ := h₁
  obtain ⟨τ₂, m₂, k₂⟩ := h₂
  obtain ⟨δ₁, e₁, t₁⟩ := d₁ τ₁ m₁ (hP₁ τ₁ k₁)
  obtain ⟨δ₂, e₂, t₂⟩ := d₂ τ₂ m₂ (hP₂ τ₂ k₂)
  obtain ⟨hr, ha⟩ := hEV _ e₁ _ e₂
  subst t₁ t₂
  exact ⟨_, _, m₁, m₂, k₁, k₂, hr.trunc, ha.trunc⟩

/-- **Two Rust runs** (`WP.spec`, nested): both end related to `Unit` outcomes that are `ReadsEquiv` and `AffectsEquiv`. -/
theorem conf2_spec {R₁ R₂ : S → A → State Unit → Prop} {opU₁ opU₂ : NonDet (State Unit) Unit} {opD₁ opD₂ : NonDet (State DetExt) Unit}
    {σ₁ σ₂ : State Unit} {c₁ c₂ : Result (S × A)} {P₁ P₂ : State Unit → Prop} (aag : PASA L) (l : L)
    (h₁ : c₁ ⦃ out => StepPostA R₁ opU₁ σ₁ out ⦄) (h₂ : c₂ ⦃ out => StepPostA R₂ opU₂ σ₂ out ⦄)
    (hP₁ : ∀ (r : S × A) τ, R₁ r.1 r.2 τ → P₁ τ) (hP₂ : ∀ (r : S × A) τ, R₂ r.1 r.2 τ → P₂ τ)
    (d₁ : DetEmb opU₁ opD₁ σ₁ P₁) (d₂ : DetEmb opU₂ opD₂ σ₂ P₂)
    (hEV : ∀ x ∈ (opD₁ (emb σ₁)).1, ∀ y ∈ (opD₂ (emb σ₂)).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    WP.spec c₁ fun o₁ : S × A => WP.spec c₂ fun o₂ : S × A => ∃ τ₁ τ₂, ((), τ₁) ∈ (opU₁ σ₁).1 ∧ ((), τ₂) ∈ (opU₂ σ₂).1 ∧ R₁ o₁.1 o₁.2 τ₁ ∧ R₂ o₂.1 o₂.2 τ₂ ∧
      ReadsEquiv aag τ₁ τ₂ ∧ AffectsEquiv aag l τ₁ τ₂ :=
  WP.spec_mono h₁ fun o₁ k₁ => WP.spec_mono h₂ fun o₂ k₂ =>
    conf2_of_stepPost aag l k₁ k₂ (hP₁ o₁) (hP₂ o₂) d₁ d₂ hEV

end

end

end Fl4ProofsA64.P4

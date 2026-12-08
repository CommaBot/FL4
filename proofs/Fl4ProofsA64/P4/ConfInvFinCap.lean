/-
P4 (DESIGN.md §9), confidentiality **C4, the arms of `finaliseCap`** (the `[W] fc` premise of `RdCtx` split by cap shape).

The finaliser's outcome is a function of `(cap, final)` alone for every arm that writes nothing: null, Untyped, domain, SchedControl, IRQ control, CNode (a Zombie when final, else Null), Zombie
(asserts `final`), and every non-final reply / endpoint / notification / thread / scheduling-context / IRQ-handler cap (`finaliseCap_pure`). The remaining arms are the **final** reply, endpoint,
notification, thread, scheduling-context and IRQ-handler caps (the scheduler loops `cancelAllIpc`/`cancelAllSignals`, `suspend`, SC unbinding, `deletingIrqHandler`) and the arch caps:
they stay the named premise `[W] FcArms` (the same cut as `AcFinArms`'s `FinRest`/`ArchFinOk`). `RdCtx.fc` is then a theorem (`fc_of_arms`).
-/
import Fl4ProofsA64.P4.ConfInvRecDel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem when_false_bindD {α : Type} {m : SMonad DetExt Unit} {c : Prop} [Decidable c] (hc : ¬ c)
    {f : Unit → SMonad DetExt α} {σ : State DetExt} {x : α × State DetExt}
    (h : x ∈ ((NonDet.when c m >>= f) σ).1) : x ∈ (f () σ).1 := by
  obtain ⟨y, hy, h1⟩ := bind_mem h
  unfold NonDet.when at hy
  rw [if_neg hc] at hy
  have e : y = ((), σ) := hy
  subst e
  exact h1

theorem liftM_when_falseD {α : Type} {m : SMonad DetExt Unit} {c : Prop} [Decidable c] (hc : ¬ c) {g : Unit → α}
    {σ : State DetExt} {x : α × State DetExt} (h : x ∈ (NonDet.liftM g (NonDet.when c m) σ).1) : x = (g (), σ) :=
  pure_mem (when_false_bindD (f := fun u => Pure.pure (g u)) hc h)

/-- The caps whose **final** arm writes (module docstring); the arch caps are in this class for every `final`. -/
def ArmCap : Cap → Prop
  | .replyCap _ _ => True
  | .endpointCap _ _ _ => True
  | .notificationCap _ _ _ => True
  | .threadCap _ => True
  | .schedContextCap _ _ => True
  | .irqHandlerCap _ => True
  | _ => False

def ArchCapP : Cap → Prop
  | .archObjectCap _ => True
  | _ => False

/-- The caps whose finalisation (at this finality) is not a pure function of `(cap, final)`. -/
def ImpureFin (cap : Cap) (fin : Bool) : Prop := (fin = true ∧ ArmCap cap) ∨ ArchCapP cap

/-- **The pure arms**: the outcome is `(v, σ)` for a `v` depending on `(cap, final)` only. -/
theorem finaliseCap_pure {cap : Cap} {fin : Bool} (h : ¬ ImpureFin cap fin) :
    ∃ v : Cap × Cap, ∀ (σ : State DetExt) (x : (Cap × Cap) × State DetExt), x ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) σ).1 → x = (v, σ) := by
  cases cap with
  | nullCap => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | untypedCap d p b f => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | domainCap => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | schedControlCap => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | irqControlCap => exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | cnodeCap r bits g => exact ⟨((if fin then Cap.zombie r (some bits) (2 ^ bits) else Cap.nullCap), .nullCap), fun σ x hx => pure_mem hx⟩
  | zombie r b n =>
    refine ⟨(.zombie r b n, .nullCap), fun σ x hx => ?_⟩
    obtain ⟨y, hy, h2⟩ := bind_mem hx
    have e : y.2 = σ := by rw [hy.2]
    rw [e] at h2
    exact pure_mem h2
  | replyCap r rr =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    exact ⟨(.nullCap, .nullCap), fun σ x hx => liftM_when_falseD (by simp) hx⟩
  | endpointCap r b g =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    exact ⟨(.nullCap, .nullCap), fun σ x hx => liftM_when_falseD (by simp) hx⟩
  | notificationCap r b g =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    exact ⟨(.nullCap, .nullCap), fun σ x hx => liftM_when_falseD (by simp) hx⟩
  | threadCap r =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    refine ⟨(.nullCap, .nullCap), fun σ x hx => ?_⟩
    unfold finaliseCap at hx
    have h1 := when_false_bindD (by simp) hx
    have h2 := when_false_bindD (by simp) h1
    have h3 := when_false_bindD (by simp) h2
    have h4 := when_false_bindD (by simp) h3
    exact pure_mem h4
  | schedContextCap sc n =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    refine ⟨(.nullCap, .nullCap), fun σ x hx => ?_⟩
    unfold finaliseCap at hx
    have h1 := when_false_bindD (by simp) hx
    have h2 := when_false_bindD (by simp) h1
    have h3 := when_false_bindD (by simp) h2
    have h4 := when_false_bindD (by simp) h3
    have h5 := when_false_bindD (by simp) h4
    exact pure_mem h5
  | irqHandlerCap irq =>
    have hfin : fin = false := by
      cases fin
      · rfl
      · exact absurd (Or.inl ⟨rfl, trivial⟩) h
    subst hfin
    exact ⟨(.nullCap, .nullCap), fun σ x hx => pure_mem hx⟩
  | archObjectCap a => exact absurd (Or.inr trivial) h

/-- **`[W] FcArms`**: the impure arms of `finaliseCap` respect the equivalence. -/
structure FcArms (aag : PASA L) (l : L) (K : State DetExt → Prop) : Prop where
  arm : ∀ (s t : State DetExt) (cap : Cap) (fin : Bool) (slot : CslotPtr), ImpureFin cap fin → ReadsEquiv aag s t → AffectsEquiv aag l s t →
    PasRefined aag s → PasRefined aag t → K s → K t → aag.objAbs slot.1 = aag.subject → capsOfState s slot = some cap →
    ∀ x ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) s).1, ∀ y ∈ ((finaliseCap cap fin : SMonad DetExt (Cap × Cap)) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

/-- `RdCtx.fc` for the plain `finaliseCap`, from the pure arms and `[W] FcArms`. -/
theorem fc_of_arms {aag : PASA L} {l : L} {K : State DetExt → Prop} (hA : FcArms aag l K) :
    ∀ (s t : State DetExt) (cap : Cap) (fin : Bool) (slot : CslotPtr), ReadsEquiv aag s t → AffectsEquiv aag l s t → PasRefined aag s →
    PasRefined aag t → K s → K t → aag.objAbs slot.1 = aag.subject → capsOfState s slot = some cap →
    ∀ x ∈ (finaliseCap cap fin s).1, ∀ y ∈ (finaliseCap cap fin t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro s t cap fin slot hI hAf ps pt ks kt hown hcap x hx y hy
  by_cases himp : ImpureFin cap fin
  · exact hA.arm s t cap fin slot himp hI hAf ps pt ks kt hown hcap x hx y hy
  · obtain ⟨v, hv⟩ := finaliseCap_pure himp
    have ex := hv s x hx
    have ey := hv t y hy
    subst ex ey
    exact ⟨rfl, hI, hAf⟩

end

end Fl4ProofsA64.P4

/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8): **a Hoare-style layer over the spec scheduler computations** and the
facts of `schedulable` that F8 (`P3/Stage3SchedValidA`) uses.

* **`HT P m Q`**: from every state satisfying `P`, every outcome `(a, σ')` of `m` satisfies `Q a σ'`. Closed under
  `bind`, consequence, `pure`, `gets`, `modify`, `when`, `unless'`, `ite`, `assert`, `assertOpt`, `threadGet`
  (`HT.bind`, ...). Unlike `PresR` the pre-condition is a state predicate, which F8's enqueue steps need (the enqueued
  thread is `schedulable` at that point).
* **`ActTcbA σ t`**: `t`'s TCB has a bound SC that is active (`ScActiveAtA`).
* **`schedulable_actA`**: `schedulable t σ = true` gives `ActTcbA σ t`, `t ∉ releaseQueue` and a runnable state.

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SchedValidA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.SpecFrameCalcA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-- **Hoare triple over a spec computation** (module docstring). -/
def HT {α : Type} (P : State Unit → Prop) (m : SMonad Unit α) (Q : α → State Unit → Prop) : Prop :=
  ∀ σ, P σ → ∀ r ∈ (m σ).1, Q r.1 r.2

namespace HT
variable {α β : Type} {P P' : State Unit → Prop} {Q Q' : α → State Unit → Prop}

theorem mono {m : SMonad Unit α} (h : HT P m Q) (hp : ∀ σ, P' σ → P σ) (hq : ∀ a σ, Q a σ → Q' a σ) :
    HT P' m Q' := fun σ hσ r hr => hq _ _ (h σ (hp σ hσ) r hr)

theorem bind {m : SMonad Unit α} {f : α → SMonad Unit β} {R : β → State Unit → Prop}
    (h1 : HT P m Q) (h2 : ∀ a, HT (Q a) (f a) R) : HT P (m >>= f) R := fun σ hσ r hr => by
  obtain ⟨y, hy, hr'⟩ := mem_bindA.1 hr
  exact h2 y.1 y.2 (h1 σ hσ y hy) r hr'

theorem pure (a : α) (h : ∀ σ, P σ → Q a σ) : HT P (Pure.pure a : SMonad Unit α) Q := fun σ hσ r hr => by
  have e : r = (a, σ) := hr
  rw [e]; exact h σ hσ

theorem pure' (a : α) (h : ∀ σ, P σ → Q a σ) : HT P (NonDet.pure a : SMonad Unit α) Q := fun σ hσ r hr => by
  have e : r = (a, σ) := hr
  rw [e]; exact h σ hσ

theorem gets (f : State Unit → α) (h : ∀ σ, P σ → Q (f σ) σ) : HT P (NonDet.gets f : SMonad Unit α) Q :=
  fun σ hσ r hr => by
    have e : r = (f σ, σ) := hr
    rw [e]; exact h σ hσ

theorem modify (f : State Unit → State Unit) {Q : Unit → State Unit → Prop} (h : ∀ σ, P σ → Q () (f σ)) :
    HT P (NonDet.modify f : SMonad Unit Unit) Q := fun σ hσ r hr => by
  have e : r = ((), f σ) := hr
  rw [e]; exact h σ hσ

theorem assert {c : Prop} {Q : Unit → State Unit → Prop} (h : c → ∀ σ, P σ → Q () σ) :
    HT P (NonDet.assert c : SMonad Unit Unit) Q := fun σ hσ r hr => by
  obtain ⟨hc, e⟩ := hr
  rw [e]; exact h hc σ hσ

theorem assertOpt (o : Option α) (h : ∀ a, o = some a → ∀ σ, P σ → Q a σ) :
    HT P (NonDet.assertOpt o : SMonad Unit α) Q := fun σ hσ r hr => by
  cases o with
  | none => exact absurd hr (Set.notMem_empty _)
  | some a =>
    have e : r = (a, σ) := hr
    rw [e]; exact h a rfl σ hσ

theorem getsThe (f : State Unit → Option α) (h : ∀ σ, P σ → ∀ a, f σ = some a → Q a σ) :
    HT P (NonDet.getsThe f : SMonad Unit α) Q := fun σ hσ r hr => by
  change r ∈ (NonDet.assertOpt (f σ) σ).1 at hr
  cases hf : f σ with
  | none => rw [hf] at hr; exact absurd hr (Set.notMem_empty _)
  | some a =>
    rw [hf] at hr
    have e : r = (a, σ) := hr
    rw [e]; exact h σ hσ a hf

theorem when {c : Prop} {d : Decidable c} {m : SMonad Unit Unit} {Q : Unit → State Unit → Prop}
    (hm : c → HT P m Q) (hn : ¬ c → ∀ σ, P σ → Q () σ) : HT P (@NonDet.when (State Unit) c d m) Q := by
  unfold NonDet.when
  by_cases hc : c
  · simp only [hc, if_true]; exact hm hc
  · simp only [hc, if_false]; exact pure' _ (hn hc)

theorem unless' {c : Prop} {d : Decidable c} {m : SMonad Unit Unit} {Q : Unit → State Unit → Prop}
    (hm : ¬ c → HT P m Q) (hn : c → ∀ σ, P σ → Q () σ) : HT P (@NonDet.unless (State Unit) c d m) Q := by
  unfold NonDet.unless
  by_cases hc : c
  · simp only [hc, if_true]; exact pure' _ (hn hc)
  · simp only [hc, if_false]; exact hm hc

theorem ite {c : Prop} {d : Decidable c} {a b : SMonad Unit α} (ha : c → HT P a Q) (hb : ¬ c → HT P b Q) :
    HT P (@ite _ c d a b) Q := by
  by_cases hc : c
  · simp only [hc, if_true]; exact ha hc
  · simp only [hc, if_false]; exact hb hc

theorem threadGet (f : Tcb → α) (t : ObjRef)
    (h : ∀ σ, P σ → ∀ x, σ.kheap t = some (.tcb x) → Q (f x) σ) : HT P (threadGet (Z := Unit) f t) Q :=
  fun σ hσ r hr => by
    unfold Fl4SpecA64.threadGet at hr
    obtain ⟨y, hy, hr'⟩ := mem_bindA.1 hr
    change y ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 at hy
    cases hg : getTcb (Z := Unit) t σ with
    | none => rw [hg] at hy; exact absurd hy (Set.notMem_empty _)
    | some x =>
      rw [hg] at hy
      have ey : y = (x, σ) := hy
      subst ey
      have e : r = (f x, σ) := hr'
      rw [e]; exact h σ hσ x (getTcb_kheapA hg)

end HT

/-- `t`'s TCB has a bound, active SC. -/
def ActTcbA (σ : State Unit) (t : ObjRef) : Prop :=
  ∃ x sc, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some sc ∧ ScActiveAtA σ sc

/-- **`schedulable` gives an active SC, release-queue absence and a runnable state.** -/
theorem schedulable_actA {σ : State Unit} {t : ObjRef} (h : schedulable t σ = true) :
    ActTcbA σ t ∧ t ∉ σ.releaseQueue ∧ ∃ x, σ.kheap t = some (.tcb x) ∧ runnable x.tcbState = true := by
  unfold schedulable at h
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  rcases hk : σ.kheap t with _ | ko
  · simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, hk] at h1
  · cases ko with
    | tcb x =>
      simp only [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, tcbOf, hk] at h1 h2
      rcases hs : x.tcbSchedContext with _ | sc
      · simp [optPred, optMap, optMapSome, tcbsOf, tcbsOfKh, tcbOf, scsOf, scsOfKh, scOf, hk, hs] at h2
      · rcases hk2 : σ.kheap sc with _ | ko2
        · simp [optPred, optMap, optMapSome, tcbsOf, tcbsOfKh, tcbOf, scsOf, scsOfKh, scOf, hk, hs, hk2] at h2
        · cases ko2 with
          | schedContext y n =>
            have e : scsOf σ sc = some y := by unfold scsOf scsOfKh optMap; rw [hk2]; rfl
            simp only [hs, e] at h2
            exact ⟨⟨x, sc, hk, hs, y, n, hk2, h2⟩, h3, x, rfl, h1⟩
          | _ => simp [optPred, optMap, optMapSome, tcbsOf, tcbsOfKh, tcbOf, scsOf, scsOfKh, scOf, hk, hs, hk2] at h2
    | _ => simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, tcbOf, hk] at h1

end

end Fl4ProofsA64.P3.Sched

/-
P4 (DESIGN.md §9), confidentiality **C3, the single-outcome interface** (`of_outcome`): the shape every C2/C3 `reads_respects`
lemma has, stated once.

A computation with **one outcome** on the states of its precondition (`(f s).1 = {(rv s, step s)}`, which the P3 `*_eq` lemmas
and `nd_bind_one` compute) is `ReadsRespects` when (1) the returned value `rv` is equal in two related states and (2) the state
function `step` preserves `ReadsEquiv` and `AffectsEquiv`. Everything then reduces to the **frame lemmas** of `step`
(`ConfFrame`: `write_same`, `write_unobs`; later stages add memory, queues, scheduler) and the observed/unobserved split.

C3a/C3b/C3c executors: state your computation's outcome as an equation, then apply `ReadsRespects.of_outcome`.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L Z : Type} [ExtView Z]

/-- `ReadsRespects` of a single-outcome computation. `rv` is its result and `step` its state change on the precondition `P`. -/
theorem ReadsRespects.of_outcome {α : Type} (aag : PASA L) (l : L) {P : State Z → Prop} {f : NonDet (State Z) α}
    (rv : State Z → α) (step : State Z → State Z)
    (hout : ∀ s, P s → (f s).1 = {(rv s, step s)})
    (hrv : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → P s → P t → rv s = rv t)
    (hstep : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → P s → P t →
      ReadsEquiv aag (step s) (step t) ∧ AffectsEquiv aag l (step s) (step t)) :
    ReadsRespects aag l P f := by
  intro s t hI hA hs ht x hx y hy
  rw [hout s hs] at hx
  rw [hout t ht] at hy
  have hx' := Set.mem_singleton_iff.mp hx
  have hy' := Set.mem_singleton_iff.mp hy
  subst hx' hy'
  exact ⟨hrv s t hI hA hs ht, hstep s t hI hA hs ht⟩

/-- `of_outcome` for a computation that returns `()`, the common case of a state change. -/
theorem ReadsRespects.of_outcome_unit (aag : PASA L) (l : L) {P : State Z → Prop} {f : NonDet (State Z) Unit}
    (step : State Z → State Z) (hout : ∀ s, P s → (f s).1 = {((), step s)})
    (hstep : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → P s → P t →
      ReadsEquiv aag (step s) (step t) ∧ AffectsEquiv aag l (step s) (step t)) :
    ReadsRespects aag l P f :=
  ReadsRespects.of_outcome aag l (fun _ => ()) step hout (fun _ _ _ _ _ _ => rfl) hstep

/-- A step that writes one non-architecture object, chosen by `obj` from the state, at `p`: kept when the object is observed
(then `obj` is the same in both runs: it is a function of observed state) or unobserved. `hobs` says the function `obj` agrees on
related states when `p` is observed. -/
theorem writeStep_equiv (aag : PASA L) (l : L) (p : ObjRef) (obj : State Z → KernelObject)
    (hna : ∀ s, NonArch (obj s))
    (hobs : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → (aag.canRead p ∨ aag.canAffect l p) → obj s = obj t)
    (s t : State Z) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) :
    ReadsEquiv aag (updK s p (obj s)) (updK t p (obj t)) ∧ AffectsEquiv aag l (updK s p (obj s)) (updK t p (obj t)) := by
  by_cases h : aag.canRead p ∨ aag.canAffect l p
  · have e := hobs s t hI hA h
    rw [← e]
    exact ⟨hI.write_same p (hna s), hA.write_same p (hna s)⟩
  · push_neg at h
    exact ⟨hI.write_unobs (hna s) (hna t) h.1, hA.write_unobs (hna s) (hna t) h.2⟩

end

end Fl4ProofsA64.P4

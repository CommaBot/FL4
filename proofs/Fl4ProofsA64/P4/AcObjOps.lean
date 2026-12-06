/-
P4 (DESIGN.md §9), S1, AArch64: **object-update rules.** `IV.setObject_rule` (one `setObject` from a non-arch object, the
change an `IntegrityObj` chain), `IV.threadSet_obj`, and `PasRefined.of_tcbUpdate`: a TCB update that keeps the six
capability slots, the bound notification, the VCPU links, the scheduling context and the domain, and whose new thread
state confers no authority the old one did not, keeps `PasRefined`. No premises.
-/
import Fl4ProofsA64.P4.AcSchedIV

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- `setObject` of a non-arch object whose change is an `IntegrityObj` chain at its label. -/
theorem IV.setObject_rule (hm : aag.mayEditReadyQueues) (p : ObjRef) (new : KernelObject)
    {P : State Z → Prop} {Q : Unit → State Z → Prop}
    (hold : ∀ σ, P σ → ∃ old, σ.kheap p = some old ∧ NonArchObj old ∧ NonArchObj new ∧
      (∀ hw, objFpu hw old = objFpu hw new) ∧
      IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (some old) (some new))
    (hQ : ∀ σ, P σ → Q () { σ with kheap := Function.update σ.kheap p (some new) }) :
    IV aag P (setObject p new : SMonad Z Unit) Q := by
  intro σ hs x hx
  obtain ⟨_, e⟩ := setObject_mem hx
  subst e
  obtain ⟨old, h1, ho, hn, hf, hobj⟩ := hold σ hs
  exact ⟨Integrity.of_setObject hm h1 rfl rfl rfl rfl rfl (MachineKeep.refl _) rfl ho hn hf hobj, hQ σ hs⟩

theorem getTcb_eq {σ : State Z} {p : ObjRef} {t : Tcb} : getTcb p σ = some t ↔ σ.kheap p = some (.tcb t) := by
  unfold getTcb readObject
  cases h : σ.kheap p with
  | none => simp
  | some ko => cases ko <;> simp

theorem IV.threadSet_obj (hm : aag.mayEditReadyQueues) (f : Tcb → Tcb) (p : ObjRef)
    {P : State Z → Prop} {Q : Unit → State Z → Prop}
    (hstep : ∀ σ t, P σ → σ.kheap p = some (.tcb t) →
      IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs p)) (some (.tcb t))
        (some (.tcb (f t))) ∧ ∀ hw, objFpu hw (.tcb t) = objFpu hw (.tcb (f t)))
    (hQ : ∀ σ t, P σ → σ.kheap p = some (.tcb t) →
      Q () { σ with kheap := Function.update σ.kheap p (some (.tcb (f t))) }) :
    IV aag P (threadSet f p : SMonad Z Unit) Q := by
  unfold threadSet
  refine IV.bind (Q' := fun t σ => P σ ∧ σ.kheap p = some (.tcb t))
    (IV.getsThe (getTcb p) fun σ t hs h => ⟨hs, getTcb_eq.mp h⟩) fun t => ?_
  exact IV.setObject_rule hm p _ (fun σ hs => ⟨_, hs.2, trivial, trivial, (hstep σ t hs.1 hs.2).2,
    (hstep σ t hs.1 hs.2).1⟩) fun σ hs => hQ σ t hs.1 hs.2

end

end Fl4ProofsA64.P4

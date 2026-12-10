/-
P4 (DESIGN.md §9), S1, AArch64: **read-only operations in history triples.** `IsRO m`: `m` leaves the state alone (the
heap readers: `getObject`, `getTcb`-based reads, `getSchedContext`, `getNotification`, `threadGet`, …), as a type class
with the usual instances. `IVH.ofIV`: a relative step with a machine-state keep extends a history triple; `IVH.ofRO` is
the read-only instance. No premises.
-/
import Fl4ProofsA64.P4.AcSignal4

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- Every outcome of `m` leaves the state unchanged. -/
class IsRO {α : Type} (m : SMonad Z α) : Prop where
  ro : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ

section
variable {α β : Type}

instance roPure (a : α) : IsRO (Pure.pure a : SMonad Z α) :=
  ⟨fun σ x hx => by have : x = (a, σ) := hx; rw [this]⟩
instance roPure' (a : α) : IsRO (NonDet.pure a : SMonad Z α) :=
  ⟨fun σ x hx => by have : x = (a, σ) := hx; rw [this]⟩
instance roGets (f : State Z → α) : IsRO (NonDet.gets f : SMonad Z α) :=
  ⟨fun σ x hx => by have : x = (f σ, σ) := hx; rw [this]⟩
instance roGetsThe (f : State Z → Option α) : IsRO (NonDet.getsThe f : SMonad Z α) :=
  ⟨fun σ x hx => by
    unfold NonDet.getsThe at hx
    cases hf : f σ with
    | none => simp [hf, NonDet.assertOpt, NonDet.fail] at hx
    | some a =>
      simp only [hf, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hx
      rw [hx]⟩
instance roFail : IsRO (NonDet.fail : SMonad Z α) := ⟨fun σ x hx => absurd hx (by simp [NonDet.fail])⟩
instance roAssert (P : Prop) : IsRO (NonDet.assert P : SMonad Z Unit) :=
  ⟨fun σ x hx => by obtain ⟨_, rfl⟩ := hx; rfl⟩
instance roAssertOpt (o : Option α) : IsRO (NonDet.assertOpt o : SMonad Z α) :=
  ⟨fun σ x hx => by
    cases o with
    | none => simp [NonDet.assertOpt, NonDet.fail] at hx
    | some a => have : x = (a, σ) := hx; rw [this]⟩
instance roBind (m : SMonad Z α) (f : α → SMonad Z β) [h1 : IsRO m] [h2 : ∀ a, IsRO (f a)] : IsRO (m >>= f) :=
  ⟨fun σ x hx => by
    obtain ⟨y, hy, hx'⟩ := hx
    have e1 := h1.ro σ y hy
    have e2 := (h2 y.1).ro y.2 x hx'
    rw [e2, e1]⟩
instance roIte (c : Prop) (d : Decidable c) (m1 m2 : SMonad Z α) [h1 : IsRO m1] [h2 : IsRO m2] :
    IsRO (@_root_.ite _ c d m1 m2) :=
  ⟨fun σ x hx => by
    by_cases hc : c
    · letI := d; rw [if_pos hc] at hx; exact h1.ro σ x hx
    · letI := d; rw [if_neg hc] at hx; exact h2.ro σ x hx⟩
instance roWhen (c : Prop) (d : Decidable c) (m : SMonad Z Unit) [h : IsRO m] : IsRO (@NonDet.when _ c d m) :=
  ⟨fun σ x hx => by
    unfold NonDet.when at hx
    by_cases hc : c
    · letI := d; rw [if_pos hc] at hx; exact h.ro σ x hx
    · letI := d; rw [if_neg hc] at hx
      have : x = ((), σ) := hx
      rw [this]⟩
end

/-- A relative step plus a machine-state keep extends a history triple. -/
theorem IVH.ofIV {σ0 : State Z} {α : Type} {m : SMonad Z α} {P' : State Z → Prop} {Q' : α → State Z → Prop}
    (hIV : IV aag P' m Q') (hmach : ∀ σ x, P' σ → x ∈ (m σ).1 → MachineKeep σ.machineState x.2.machineState)
    {P : State Z → Prop} {Q : α → State Z → Prop} (hP : ∀ σ, P σ → Hold aag σ0 σ ∧ P' σ)
    (hQ : ∀ σ x, P σ → x ∈ (m σ).1 → Q' x.1 x.2 → Q x.1 x.2) : IVH aag σ0 P m Q := by
  intro σ hs x hx
  obtain ⟨hh, hp'⟩ := hP σ hs
  obtain ⟨hi, hq⟩ := hIV σ hp' x hx
  exact ⟨⟨Integrity.trans hh.int hi, hh.mach.trans (hmach σ x hp' hx)⟩, hQ σ x hs hx hq⟩

/-- A read-only operation: the state is unchanged. -/
theorem IVH.ofRO {σ0 : State Z} {α : Type} (m : SMonad Z α) [h : IsRO m] {P : State Z → Prop}
    {Q : α → State Z → Prop} (hP : ∀ σ, P σ → Hold aag σ0 σ)
    (hQ : ∀ σ x, P σ → x ∈ (m σ).1 → Q x.1 σ) : IVH aag σ0 P m Q := by
  intro σ hs x hx
  have e := h.ro σ x hx
  refine ⟨?_, ?_⟩
  · rw [e]; exact hP σ hs
  · have := hQ σ x hs hx
    rw [e]; exact this

instance (p : ObjRef) : IsRO (getObject p : SMonad Z KernelObject) := by unfold getObject; infer_instance
instance {α : Type} (f : Tcb → α) (p : ObjRef) : IsRO (threadGet f p : SMonad Z α) := by
  unfold threadGet; infer_instance
instance (f : Tcb → Option ObjRef) (p : ObjRef) : IsRO (getTcbObjRef f p : SMonad Z (Option ObjRef)) := by
  unfold getTcbObjRef; infer_instance
instance (p : ObjRef) : IsRO (getSchedContext p : SMonad Z SchedContext) := ⟨by
  intro σ x hx
  unfold getSchedContext at hx
  obtain ⟨⟨ko, s1⟩, hy, hx'⟩ := hx
  have e1 : s1 = σ := (inferInstance : IsRO (getObject (Z := Z) p)).ro σ _ hy
  subst e1
  cases ko
  case schedContext sc n =>
    have : x = (sc, s1) := hx'
    rw [this]
  all_goals simp [NonDet.fail] at hx'⟩
instance (f : SchedContext → Option ObjRef) (p : ObjRef) : IsRO (getScObjRef f p : SMonad Z (Option ObjRef)) := by
  unfold getScObjRef; infer_instance

end

end Fl4ProofsA64.P4

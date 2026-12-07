/-
P4 (DESIGN.md §9), confidentiality **C3i, CSpace lookups: the simulation combinators** (the base of l4v's `lookup_*_reads_respects`).

A CSpace lookup reads the state and returns it unchanged. `NdSim m s s'` says that `m` behaves identically in the two states `s`, `s'`:
the same failure, the same results, the state kept in both (`m` is read-only) and every result of one run is a result of the other.
This is stronger than l4v's `equiv_valid_2` for a read-only computation and needs no relational bind: the proof of a lookup is a chain
of `NdSim` combinators, the leaves being the reads (`getCap`) which agree because the two states agree on the slot's object.

* `NdSim.pure/fail/assert/assertOpt/bind`, `NdSim.getsThe`; for the exception monad `NdSimE` with `bind`, `returnOk`, `throwError`,
  `whenE`, `liftE`;
* `NdSim.ofGetObject`, `NdSim.ofGetCap`: the same object at the slot's object address in both states (`σ.kheap p = σ'.kheap p`) gives the
  same `getCap`.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.AcCsLookup
import Fl4ProofsA64.P4.ConfFrame

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

section
variable {S α β : Type}

/-- `m` behaves the same in `s` and `s'`, and keeps the state. -/
def NdSim (m : NonDet S α) (s s' : S) : Prop :=
  ((m s).2 ↔ (m s').2) ∧ (∀ x ∈ (m s).1, x.2 = s ∧ (x.1, s') ∈ (m s').1) ∧ (∀ x ∈ (m s').1, x.2 = s' ∧ (x.1, s) ∈ (m s).1)

theorem NdSim.pure (a : α) (s s' : S) : NdSim (NonDet.pure a) s s' := by
  refine ⟨Iff.rfl, fun x hx => ?_, fun x hx => ?_⟩
  · obtain rfl : x = (a, s) := hx
    exact ⟨rfl, rfl⟩
  · obtain rfl : x = (a, s') := hx
    exact ⟨rfl, rfl⟩

theorem NdSim.fail (s s' : S) : NdSim (NonDet.fail : NonDet S α) s s' :=
  ⟨Iff.rfl, fun x hx => absurd hx (Set.notMem_empty _), fun x hx => absurd hx (Set.notMem_empty _)⟩

theorem NdSim.assert (P : Prop) (s s' : S) : NdSim (NonDet.assert P : NonDet S Unit) s s' := by
  refine ⟨Iff.rfl, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hP, rfl⟩ : P ∧ x = ((), s) := hx
    exact ⟨rfl, hP, rfl⟩
  · obtain ⟨hP, rfl⟩ : P ∧ x = ((), s') := hx
    exact ⟨rfl, hP, rfl⟩

theorem NdSim.assertOpt (o : Option α) (s s' : S) : NdSim (NonDet.assertOpt o : NonDet S α) s s' := by
  cases o with
  | none => exact NdSim.fail s s'
  | some a => exact NdSim.pure a s s'

theorem NdSim.getsThe {f : S → Option α} {s s' : S} (h : f s = f s') : NdSim (NonDet.getsThe f) s s' := by
  have e : ∀ t, NonDet.getsThe f t = NonDet.assertOpt (f t) t := fun _ => rfl
  show NdSim (fun t => NonDet.assertOpt (f t) t) s s'
  cases hf : f s with
  | none =>
    have hf' : f s' = none := h ▸ hf
    simp only [NdSim, hf, hf', NonDet.assertOpt, NonDet.fail]
    exact ⟨by first | trivial | exact Iff.rfl, fun x hx => absurd hx (Set.notMem_empty _), fun x hx => absurd hx (Set.notMem_empty _)⟩
  | some a =>
    have hf' : f s' = some a := h ▸ hf
    simp only [NdSim, hf, hf', NonDet.assertOpt, NonDet.pure]
    refine ⟨by first | trivial | exact Iff.rfl, fun x hx => ?_, fun x hx => ?_⟩
    · obtain rfl : x = (a, s) := hx
      exact ⟨rfl, rfl⟩
    · obtain rfl : x = (a, s') := hx
      exact ⟨rfl, rfl⟩

theorem NdSim.bind {m : NonDet S α} {f : α → NonDet S β} {s s' : S} (hm : NdSim m s s')
    (hf : ∀ a, (a, s) ∈ (m s).1 → NdSim (f a) s s') : NdSim (m >>= f) s s' := by
  obtain ⟨hF, hM, hM'⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · show ((m s).2 ∨ ∃ x ∈ (m s).1, (f x.1 x.2).2) ↔ ((m s').2 ∨ ∃ x ∈ (m s').1, (f x.1 x.2).2)
    constructor
    · rintro (h | ⟨⟨a, t⟩, hx, hf'⟩)
      · exact Or.inl (hF.1 h)
      · obtain ⟨rfl, hx'⟩ := hM _ hx
        exact Or.inr ⟨(a, s'), hx', ((hf a hx).1).1 hf'⟩
    · rintro (h | ⟨⟨a, t⟩, hx, hf'⟩)
      · exact Or.inl (hF.2 h)
      · obtain ⟨rfl, hx'⟩ := hM' _ hx
        exact Or.inr ⟨(a, s), hx', ((hf a hx').1).2 hf'⟩
  · intro r hr
    obtain ⟨⟨a, t⟩, hx, hr'⟩ := (hr : ∃ x ∈ (m s).1, r ∈ (f x.1 x.2).1)
    obtain ⟨rfl, hx'⟩ := hM _ hx
    obtain ⟨e1, e2⟩ := (hf a hx).2.1 r hr'
    exact ⟨e1, ⟨(a, s'), hx', e2⟩⟩
  · intro r hr
    obtain ⟨⟨a, t⟩, hx, hr'⟩ := (hr : ∃ x ∈ (m s').1, r ∈ (f x.1 x.2).1)
    obtain ⟨rfl, hx'⟩ := hM' _ hx
    obtain ⟨e1, e2⟩ := (hf a hx').2.2 r hr'
    exact ⟨e1, ⟨(a, s), hx', e2⟩⟩

end


/-! ### The exception monad -/

section
variable {S ε α β : Type}

/-- The exception-monad version: the `Except` results behave the same. -/
def NdSimE (m : NonDetE S ε α) (s s' : S) : Prop := NdSim (ExceptT.run m) s s'

theorem NdSimE.returnOk (a : α) (s s' : S) : NdSimE (NonDetE.returnOk a : NonDetE S ε α) s s' := NdSim.pure _ s s'

theorem NdSimE.throwError (e : ε) (s s' : S) : NdSimE (NonDetE.throwError e : NonDetE S ε α) s s' := NdSim.pure _ s s'

theorem NdSimE.bind {m : NonDetE S ε α} {f : α → NonDetE S ε β} {s s' : S} (hm : NdSimE m s s')
    (hf : ∀ a, (Except.ok a, s) ∈ ((ExceptT.run m) s).1 → NdSimE (f a) s s') : NdSimE (m >>= f) s s' := by
  show NdSim (ExceptT.run m >>= ExceptT.bindCont f) s s'
  refine NdSim.bind hm (fun r hr => ?_)
  cases r with
  | error e => exact NdSim.pure _ s s'
  | ok a => exact hf a hr

theorem NdSimE.liftE {m : NonDet S α} {s s' : S} (hm : NdSim m s s') : NdSimE (NonDetE.liftE m : NonDetE S ε α) s s' := by
  show NdSim (m >>= fun a => NonDet.pure (Except.ok a)) s s'
  exact NdSim.bind hm (fun a _ => NdSim.pure _ s s')

theorem NdSimE.whenE {P : Prop} [Decidable P] {m : NonDetE S ε Unit} {s s' : S} (h : P → NdSimE m s s') :
    NdSimE (NonDetE.whenE P m) s s' := by
  unfold NonDetE.whenE
  by_cases hP : P
  · rw [if_pos hP]; exact h hP
  · rw [if_neg hP]; exact NdSim.pure _ s s'

theorem NdSimE.dite {P : Prop} [Decidable P] {m : P → NonDetE S ε α} {m' : ¬ P → NonDetE S ε α} {s s' : S}
    (h : ∀ hP, NdSimE (m hP) s s') (h' : ∀ hP, NdSimE (m' hP) s s') : NdSimE (if hP : P then m hP else m' hP) s s' := by
  by_cases hP : P
  · rw [dif_pos hP]; exact h hP
  · rw [dif_neg hP]; exact h' hP

theorem NdSimE.ite {P : Prop} [Decidable P] {m m' : NonDetE S ε α} {s s' : S}
    (h : P → NdSimE m s s') (h' : ¬ P → NdSimE m' s s') : NdSimE (if P then m else m') s s' := by
  by_cases hP : P
  · rw [if_pos hP]; exact h hP
  · rw [if_neg hP]; exact h' hP

end

/-! ### Reads of the heap -/

variable {Z : Type}

theorem NdSim.ofGetObject {s s' : State Unit} (p : ObjRef) (h : s.kheap p = s'.kheap p) :
    NdSim (getObject p : SMonad Unit KernelObject) s s' := by
  unfold getObject NonDet.getsThe readObject
  exact NdSim.getsThe (f := fun t : State Unit => t.kheap p) h

theorem NdSim.ofGetCap {s s' : State Unit} (slot : CslotPtr) (h : s.kheap slot.1 = s'.kheap slot.1) :
    NdSim (getCap slot : SMonad Unit Cap) s s' := by
  obtain ⟨oref, cref⟩ := slot
  unfold getCap
  refine NdSim.bind (NdSim.ofGetObject oref h) (fun obj _ => ?_)
  cases obj <;> dsimp only <;> first
    | exact NdSim.bind (NdSim.assert _ s s') (fun _ _ => NdSim.bind (NdSim.pure _ s s') (fun _ _ => NdSim.assertOpt _ s s'))
    | exact NdSim.bind (NdSim.pure _ s s') (fun _ _ => NdSim.assertOpt _ s s')
    | exact NdSim.bind (NdSim.fail s s') (fun _ _ => NdSim.assertOpt _ s s')

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), confidentiality **C3i, CSpace lookups: the simulation combinators** (the base of l4v's `lookup_*_reads_respects`).

A CSpace lookup reads the state and returns it unchanged. `NdSim m s s'` says that `m` behaves identically in the two states `s`, `s'`:
the same failure, the same results, the state kept in both (`m` is read-only) and every result of one run is a result of the other.
`NdSim` also includes **determinism** (`NdDet`: at most one result, one when `m` does not fail), so it does not apply to nondeterministic reads
such as `select`.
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

/-- `m` is deterministic at `s`: at most one result, and one when it does not fail. -/
def NdDet (m : NonDet S α) (s : S) : Prop := (m s).1.Subsingleton ∧ (¬ (m s).2 → (m s).1.Nonempty)

/-- `m` behaves the same in `s` and `s'`, keeps the state, and is deterministic in both. -/
def NdSim (m : NonDet S α) (s s' : S) : Prop :=
  ((m s).2 ↔ (m s').2) ∧ (∀ x ∈ (m s).1, x.2 = s ∧ (x.1, s') ∈ (m s').1) ∧ (∀ x ∈ (m s').1, x.2 = s' ∧ (x.1, s) ∈ (m s).1) ∧
    NdDet m s ∧ NdDet m s'

theorem NdDet.pure (a : α) (s : S) : NdDet (NonDet.pure a) s := ⟨Set.subsingleton_singleton, fun _ => Set.singleton_nonempty _⟩

theorem NdDet.fail (s : S) : NdDet (NonDet.fail : NonDet S α) s :=
  ⟨Set.subsingleton_empty, fun h => absurd trivial h⟩

theorem NdDet.assert (P : Prop) (s : S) : NdDet (NonDet.assert P : NonDet S Unit) s := by
  refine ⟨fun x hx y hy => ?_, fun h => ?_⟩
  · obtain ⟨_, rfl⟩ : P ∧ x = ((), s) := hx
    obtain ⟨_, rfl⟩ : P ∧ y = ((), s) := hy
    rfl
  · exact ⟨((), s), not_not.mp h, rfl⟩

theorem NdDet.assertOpt (o : Option α) (s : S) : NdDet (NonDet.assertOpt o : NonDet S α) s := by
  cases o with
  | none => exact NdDet.fail s
  | some a => exact NdDet.pure a s

theorem NdDet.bind {m : NonDet S α} {f : α → NonDet S β} {s : S} (hm : NdDet m s)
    (hf : ∀ z ∈ (m s).1, NdDet (f z.1) z.2) : NdDet (m >>= f) s := by
  refine ⟨fun x hx y hy => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hx'⟩ := (hx : ∃ z ∈ (m s).1, x ∈ (f z.1 z.2).1)
    obtain ⟨z', hz', hy'⟩ := (hy : ∃ z ∈ (m s).1, y ∈ (f z.1 z.2).1)
    have e : z = z' := hm.1 hz hz'
    subst e
    exact (hf z hz).1 hx' hy'
  · have h' : ¬ (m s).2 ∧ ∀ z ∈ (m s).1, ¬ (f z.1 z.2).2 := by
      refine ⟨fun h1 => h (Or.inl h1), fun z hz h2 => h (Or.inr ⟨z, hz, h2⟩)⟩
    obtain ⟨z, hz⟩ := hm.2 h'.1
    obtain ⟨y, hy⟩ := (hf z hz).2 (h'.2 z hz)
    exact ⟨y, ⟨z, hz, hy⟩⟩

theorem NdSim.pure (a : α) (s s' : S) : NdSim (NonDet.pure a) s s' := by
  refine ⟨Iff.rfl, fun x hx => ?_, fun x hx => ?_, NdDet.pure a s, NdDet.pure a s'⟩
  · obtain rfl : x = (a, s) := hx
    exact ⟨rfl, rfl⟩
  · obtain rfl : x = (a, s') := hx
    exact ⟨rfl, rfl⟩

theorem NdSim.fail (s s' : S) : NdSim (NonDet.fail : NonDet S α) s s' :=
  ⟨Iff.rfl, fun x hx => absurd hx (Set.notMem_empty _), fun x hx => absurd hx (Set.notMem_empty _), NdDet.fail s, NdDet.fail s'⟩

theorem NdSim.assert (P : Prop) (s s' : S) : NdSim (NonDet.assert P : NonDet S Unit) s s' := by
  refine ⟨Iff.rfl, fun x hx => ?_, fun x hx => ?_, NdDet.assert P s, NdDet.assert P s'⟩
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
  cases hf : f s with
  | none =>
    have hf' : f s' = none := h ▸ hf
    have e1 : NonDet.getsThe f s = NonDet.fail s := by rw [e, hf]; rfl
    have e2 : NonDet.getsThe f s' = NonDet.fail s' := by rw [e, hf']; rfl
    unfold NdSim NdDet
    rw [e1, e2]
    exact ⟨Iff.rfl, fun x hx => absurd hx (Set.notMem_empty _), fun x hx => absurd hx (Set.notMem_empty _),
      NdDet.fail s, NdDet.fail s'⟩
  | some a =>
    have hf' : f s' = some a := h ▸ hf
    have e1 : NonDet.getsThe f s = NonDet.pure a s := by rw [e, hf]; rfl
    have e2 : NonDet.getsThe f s' = NonDet.pure a s' := by rw [e, hf']; rfl
    have hp := NdSim.pure a s s'
    unfold NdSim NdDet at hp ⊢
    rw [e1, e2]
    exact hp

theorem NdSim.bind {m : NonDet S α} {f : α → NonDet S β} {s s' : S} (hm : NdSim m s s')
    (hf : ∀ a, (a, s) ∈ (m s).1 → NdSim (f a) s s') : NdSim (m >>= f) s s' := by
  obtain ⟨hF, hM, hM', hD, hD'⟩ := hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨e1, e2⟩ := (hf a hx').2.2.1 r hr'
    exact ⟨e1, ⟨(a, s), hx', e2⟩⟩
  · refine NdDet.bind hD (fun z hz => ?_)
    obtain ⟨a, t⟩ := z
    obtain rfl : t = s := (hM _ hz).1
    exact (hf a hz).2.2.2.1
  · refine NdDet.bind hD' (fun z hz => ?_)
    obtain ⟨a, t⟩ := z
    obtain rfl : t = s' := (hM' _ hz).1
    exact (hf a (hM' _ hz).2).2.2.2.2

/-- `NdSim` at a state and itself, and no failure: one outcome. -/
theorem NdSim.one {S α : Type} {m : NonDet S α} {s : S} (h : NdSim m s s) (hnf : ¬ (m s).2) : ∃ a, m s = ({(a, s)}, False) := by
  obtain ⟨-, hM, -, hD, -⟩ := h
  obtain ⟨x, hx⟩ := hD.2 hnf
  have hx2 : x.2 = s := (hM x hx).1
  have hx' : x = (x.1, s) := Prod.ext rfl hx2
  refine ⟨x.1, Prod.ext ?_ ?_⟩
  · ext y
    constructor
    · intro hy
      have := hD.1 hy hx
      rw [this, hx']; rfl
    · intro hy
      have : y = (x.1, s) := hy
      rw [this, ← hx']; exact hx
  · exact propext ⟨fun h => absurd h hnf, False.elim⟩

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

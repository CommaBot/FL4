/-
P4 (DESIGN.md §9), confidentiality **W10-S3a, AArch64: the interrupt entry at the pair** (`ConfEntryWitA`).

**Transport (`Nt`).** A program `m : ∀ Z, SMonad Z α` that never touches the extension runs at `DetExt` exactly as at `Unit` with the
extension carried along: `Nt mU mD` says the outcomes of `mD s` are the outcomes of `mU (trunc s)` with `s.exst` re-attached (`withExt`).
`Nt` is closed under `pure`, `bind`, `gets`, `modify`, `assert`, `fail`, `ite` and `whileLoop`, and holds of the state accessors by `rfl`;
so `DetEmb` of such an entry is immediate, and the `DetExt` two-run relation `hEV` is the `Unit` one on the outcomes.

Named premises: none yet. New module.
-/
import Fl4ProofsA64.P4.ConfEntryWitA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- Re-attach the extension `e` to a `Unit` state. -/
def withExt (e : DetExt) (τ : State Unit) : State DetExt := State.mk τ.toAbstractState e

theorem trunc_withExt (e : DetExt) (τ : State Unit) : trunc (withExt e τ) = τ := by cases τ; rfl

theorem withExt_trunc (s : State DetExt) : withExt s.exst (trunc s) = s := by cases s; rfl

/-- **`mD` is `mU` with the extension carried along.** -/
def Nt {α : Type} (mU : NonDet (State Unit) α) (mD : NonDet (State DetExt) α) : Prop :=
  ∀ (s : State DetExt) y, y ∈ (mD s).1 ↔ ∃ x ∈ (mU (trunc s)).1, y = (x.1, withExt s.exst x.2)

theorem Nt.pure {α : Type} (a : α) : Nt (NonDet.pure a : NonDet (State Unit) α) (NonDet.pure a) := by
  intro s y
  constructor
  · intro h; exact ⟨(a, trunc s), rfl, by rw [Set.mem_singleton_iff.1 h, withExt_trunc]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff.1 hx, withExt_trunc]; exact rfl

theorem Nt.bind {α β : Type} {mU : NonDet (State Unit) α} {mD : NonDet (State DetExt) α}
    {fU : α → NonDet (State Unit) β} {fD : α → NonDet (State DetExt) β} (hm : Nt mU mD) (hf : ∀ a, Nt (fU a) (fD a)) :
    Nt (NonDet.bind mU fU) (NonDet.bind mD fD) := by
  intro s y
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨x', hx', rfl⟩ := (hm s x).1 hx
    obtain ⟨z, hz, rfl⟩ := (hf x'.1 _ y).1 hy
    exact ⟨z, ⟨x', hx', by rw [trunc_withExt] at hz; exact hz⟩, rfl⟩
  · rintro ⟨z, ⟨x', hx', hz⟩, rfl⟩
    exact ⟨(x'.1, withExt s.exst x'.2), (hm s _).2 ⟨x', hx', rfl⟩, (hf x'.1 _ _).2 ⟨z, by rw [trunc_withExt]; exact hz, rfl⟩⟩

theorem Nt.gets {α : Type} {fU : State Unit → α} {fD : State DetExt → α} (h : ∀ s, fD s = fU (trunc s)) :
    Nt (NonDet.gets fU) (NonDet.gets fD) := by
  intro s y
  constructor
  · intro hy; exact ⟨(fU (trunc s), trunc s), rfl, by rw [Set.mem_singleton_iff.1 hy, h, withExt_trunc]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff.1 hx, withExt_trunc]; exact congrArg (fun a => (a, s)) (h s).symm

theorem Nt.modify {fU : State Unit → State Unit} {fD : State DetExt → State DetExt}
    (h : ∀ s, fD s = withExt s.exst (fU (trunc s))) : Nt (NonDet.modify fU) (NonDet.modify fD) := by
  intro s y
  constructor
  · intro hy; exact ⟨((), fU (trunc s)), rfl, by rw [Set.mem_singleton_iff.1 hy, h]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff.1 hx]; exact congrArg (fun a => ((), a)) (h s).symm

theorem Nt.assert (P : Prop) : Nt (NonDet.assert P : NonDet (State Unit) Unit) (NonDet.assert P) := by
  intro s y
  constructor
  · rintro ⟨hP, rfl⟩; exact ⟨((), trunc s), ⟨hP, rfl⟩, by rw [withExt_trunc]⟩
  · rintro ⟨x, ⟨hP, rfl⟩, rfl⟩; exact ⟨hP, by rw [withExt_trunc]⟩

theorem Nt.fail {α : Type} : Nt (NonDet.fail : NonDet (State Unit) α) NonDet.fail := by
  intro s y; constructor
  · intro h; exact h.elim
  · rintro ⟨x, hx, -⟩; exact hx.elim

theorem Nt.ite {α : Type} (c : Prop) [Decidable c] {aU bU : NonDet (State Unit) α} {aD bD : NonDet (State DetExt) α}
    (ha : Nt aU aD) (hb : Nt bU bD) : Nt (if c then aU else bU) (if c then aD else bD) := by
  by_cases h : c <;> simp [h, ha, hb]

end

end Fl4ProofsA64.P4

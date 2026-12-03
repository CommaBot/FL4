/-
P3 (aarch64, A64-P3 Untyped, full-record post): **`capTy` after a creation.** Old caps keep their heap object, the
source stays an untyped, and a new Endpoint, Notification, Reply or SchedContext cap points at a fresh heap object of
that kind (`hnew`, from the grown heap at the assembly).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullCapA
import Fl4ProofsA64.P3.Stage3FieldsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem ut_iteKindA {α : Type} {c : Prop} [Decidable c] {x y z : α} (h : (if c then x else y) = z) :
    (c ∧ x = z) ∨ (¬ c ∧ y = z) := by
  by_cases g : c
  · exact Or.inl ⟨g, (ite_eq_left g).symm.trans h⟩
  · exact Or.inr ⟨g, (ite_eq_right g).symm.trans h⟩

/-- The heap object a new cap of type `n` must find at its base. -/
theorem utNewCap_kindA {H' : Heap} {n : Nat} {base us : U64} {dev : Bool}
    (h2 : n = 2 → H' base = some .ep) (h3 : n = 3 → H' base = some .ntfn) (h6 : n = 6 → H' base = some .reply)
    (h5 : n = 5 → H' base = some (.sc us.val)) : CapKindA H' (newCapA n base us dev) := by
  have key : ∀ c, newCapA n base us dev = c →
      (∀ q b x y z w, c = .Endpoint q b x y z w → n = 2 ∧ q = base) ∧
      (∀ q b x y, c = .Notification q b x y → n = 3 ∧ q = base) ∧
      (∀ q g, c = .Reply q g → n = 6 ∧ q = base) ∧
      (∀ q sz, c = .SchedContext q sz → n = 5 ∧ q = base ∧ sz = us) ∧
      (∀ cpu, c ≠ .SchedControl cpu) := by
    intro c h
    unfold newCapA at h
    repeat
      rcases ut_iteKindA h with ⟨e, h⟩ | ⟨-, h⟩
      · subst h
        refine ⟨fun _ _ _ _ _ _ k => ?_, fun _ _ _ _ k => ?_, fun _ _ k => ?_, fun _ _ k => ?_, fun _ k => ?_⟩
        all_goals first
          | (cases k; done)
          | (cases k; exact ⟨e, rfl⟩)
          | (cases k; exact ⟨e, rfl, rfl⟩)
    subst h
    refine ⟨fun _ _ _ _ _ _ k => ?_, fun _ _ _ _ k => ?_, fun _ _ k => ?_, fun _ _ k => ?_, fun _ k => ?_⟩ <;> cases k
  obtain ⟨k2, k3, k6, k5, kc⟩ := key _ rfl
  refine ⟨fun q b x y z w e => ?_, fun q b x y e => ?_, fun q g e => ?_, fun q sz e => ?_,
    fun cpu e => absurd e (kc cpu)⟩
  · obtain ⟨a, rfl⟩ := k2 q b x y z w e
    exact h2 a
  · obtain ⟨a, rfl⟩ := k3 q b x y e
    exact h3 a
  · obtain ⟨a, rfl⟩ := k6 q g e
    exact h6 a
  · obtain ⟨a, rfl, rfl⟩ := k5 q sz e
    exact h5 a

theorem utRt_capTyA {H H' : Heap} {OS OS' : Set U64} {s s' : S} {x p sb nt us aligned : U64} {win : Nat}
    (h : CapTyA st H OS s) (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win)
    (hH : ∀ q k, H q = some k → H' q = some k)
    (hnew : ∀ j < win, CapKindA H' (newCapA nt.val (bjA aligned (zA nt.val us) j) us false)) :
    CapTyA st H' OS' s' := by
  intro u hu
  rcases F u hu with ⟨uo, k⟩ | ⟨-, f, k⟩ | ⟨j, hj, k⟩ | k
  · rw [k]
    obtain ⟨a, b, c, d, f⟩ := h u uo
    exact ⟨fun q b' x' y z w e => hH _ _ (a q b' x' y z w e), fun q b' x' y e => hH _ _ (b q b' x' y e),
      fun q g e => hH _ _ (c q g e), fun q sz e => hH _ _ (d q sz e), f⟩
  · rw [k]
    exact ⟨(fun _ _ _ _ _ _ e => by cases e), (fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e),
      (fun _ _ e => by cases e), (fun _ e => by cases e)⟩
  · rw [k]
    exact hnew j hj
  · rw [k]
    exact ⟨(fun _ _ _ _ _ _ e => by cases e), (fun _ _ _ _ e => by cases e), (fun _ _ e => by cases e),
      (fun _ _ e => by cases e), (fun _ e => by cases e)⟩

end

end Fl4ProofsA64.P3

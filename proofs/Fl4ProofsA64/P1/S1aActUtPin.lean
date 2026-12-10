import Fl4ProofsA64.P1.S1aR2RetypeEnd

/-!
P1 (aarch64, Wave 33 slot 4, pin 1): **what a Retype's creation record says when the end state is known.**

`UtArgs` abstracts the register reads, so a creation record `S1aRtIn` has an unknown `new_type`. These two lemmas recover it from the end state:

* **`S1aRtIn.heap1_fresh`**: from a RAM Untyped with free index `0` no heap object lies in the region, so the kept heap `H1` is `H` (also when the decode's `reset` flag is `true`: the reset drops nothing).
* **`S1aRtIn.endpointOf`**: a slot that was `Null` at the start and holds an Endpoint cap at the end was written by the creation, so `new_type = 2` and the grown heap has an `ep` object at the cap's pointer.

Premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **The kept heap of a Retype from a RAM Untyped with free index `0` is the start heap.** -/
theorem S1aRtIn.heap1_fresh
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hfi : fi = 0#u64) (hd : dev = false) : H1 = H := by
  rcases E.reset with same | ⟨-, -, low, high⟩
  · exact same
  funext x
  cases e1 : H1 x with
  | some k => exact (E.creation.sub x k e1).symm
  | none =>
    cases e : H x with
    | none => rfl
    | some k =>
      rcases E.kept.kept x k e with h | ⟨a, b⟩
      · rw [e1] at h; cases h
      · have source := E.sourceCap
        rw [hd, hfi] at source
        have valid := E.sys.sys.stz.1.2.2.1 slot E.place.src p sb 0#u64 source x k e
        have := Nat.two_pow_pos k.bits
        have zero : (0#u64 : U64).val = 0 := rfl
        omega

/-- Only type number `2` makes an Endpoint cap, at the object's base. -/
theorem newCapA_endpoint {n : Nat} {base us e badge : U64} {dev a b c d : Bool}
    (h : newCapA n base us dev = .Endpoint e badge a b c d) : n = 2 ∧ e = base := by
  unfold newCapA at h
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : n = 1
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : n = 2
  · rw [ite_eq_left h2] at h
    injection h with he
    exact ⟨h2, he.symm⟩
  rw [ite_eq_right h2] at h
  have ne : ∀ (P : Prop) [Decidable P] (x y : capability.Cap), x ≠ .Endpoint e badge a b c d →
      y ≠ .Endpoint e badge a b c d → (if P then x else y) ≠ .Endpoint e badge a b c d := by
    intro P _ x y hx hy
    split
    · exact hx
    · exact hy
  refine absurd h ?_
  repeat' (first | apply ne | (intro g; cases g))

/-- **A `Null` slot that ends holding an Endpoint cap was written by the creation**: `new_type = 2` and the object is in the grown heap. -/
theorem S1aRtIn.endpointOf
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hd : dev = false) {x e badge : U64} {a b c d : Bool} (hx : x ∈ OS) (hoff : x.val + 32 ≤ lo ∨ hi ≤ x.val)
    (hnull : capA st s x = .Null) (hcap : capA st q x = .Endpoint e badge a b c d) :
    nt.val = 2 ∧ H' e = some .ep := by
  have member : x ∈ s1aRtSlots OS1 dev nt us aligned win := Or.inl (E.creation.kin x hx hoff)
  rcases E.capAt member hcap (by simp) (by intros; simp) with ⟨-, -, old⟩ | ⟨j, hj, -, new⟩
  · rw [hnull] at old; cases old
  · obtain ⟨two, base⟩ := newCapA_endpoint new.symm
    refine ⟨two, ?_⟩
    rw [base]
    exact E.creation.hn hd j hj .ep (by rw [two]; rfl)

end Fl4ProofsA64.P1.W7.R.ST

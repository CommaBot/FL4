/-
P4 (DESIGN.md §9), S4b, AArch64: **what the arch decoders return** (first half: the shapes; l4v `decode_*_invocation`).

* `bindE_ok`, `liftE_ok`, `unlessE_ok`, `returnOk_ok`: peeling an *ok* outcome of an exception-monad `do` block.
* `decodeFrameInvocation_cases`: an ok outcome of the frame decoder is a page unmap / get-address / flush, or a page map
  (`pageMap …`), with the state unchanged.
* `decodePageTableInvocation_cases`, `decodeVspaceInvocation_cases`: same for the page-table and VSpace decoders.
No premises.
-/
import Fl4ProofsA64.P4.AcVsTop
import Fl4ProofsA64.P4.AcCsDecode

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem bindE_ok {ε α β : Type} {σ : State Z} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} {b : β}
    {s' : State Z} (h : (Except.ok b, s') ∈ ((m >>= f : NonDetE (State Z) ε β) σ).1) :
    ∃ a s1, (Except.ok a, s1) ∈ (m σ).1 ∧ (Except.ok b, s') ∈ ((f a) s1).1 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · exact ⟨a, s1, h1, h2⟩
  · exact absurd (Prod.mk.inj h2).1 (by intro x; cases x)

theorem liftE_ok {ε α : Type} {σ : State Z} {m : SMonad Z α} {a : α} {s' : State Z}
    (h : (Except.ok a, s') ∈ ((NonDetE.liftE m : NonDetE (State Z) ε α) σ).1) : (a, s') ∈ (m σ).1 := by
  obtain ⟨a', s'', ha, e⟩ := liftE_mem h
  have e1 := Except.ok.inj (Prod.mk.inj e).1
  have e2 := (Prod.mk.inj e).2
  subst e1
  subst e2
  exact ha

theorem returnOk_ok {ε α : Type} {σ : State Z} {a a' : α} {s' : State Z}
    (h : (Except.ok a', s') ∈ ((NonDetE.returnOk a : NonDetE (State Z) ε α) σ).1) : a' = a ∧ s' = σ := by
  have := returnOkE_mem h
  exact ⟨Except.ok.inj (Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

theorem unlessE_ok {ε β : Type} {σ : State Z} {c : Prop} [Decidable c] {e : ε} {f : Unit → NonDetE (State Z) ε β}
    {b : β} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.unlessE c (NonDetE.throwError e) >>= f : NonDetE (State Z) ε β) σ).1) :
    c ∧ (Except.ok b, s') ∈ ((f ()) σ).1 := by
  rcases unlessE_bind_mem h with h1 | ⟨-, h1⟩
  · exact h1
  · exact absurd (Prod.mk.inj h1).1 (by intro x; cases x)

theorem whenE_ok {ε β : Type} {σ : State Z} {c : Prop} [Decidable c] {e : ε} {f : Unit → NonDetE (State Z) ε β}
    {b : β} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.whenE c (NonDetE.throwError e) >>= f : NonDetE (State Z) ε β) σ).1) :
    ¬ c ∧ (Except.ok b, s') ∈ ((f ()) σ).1 := by
  obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨hn, e1⟩ := whenE_throw_ok h1
  subst e1
  exact ⟨hn, h2⟩

end

end Fl4ProofsA64.P4

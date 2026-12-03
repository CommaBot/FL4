/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **`J7A`'s user-frame set shrunk to its aligned words.** A64
P1's creation tops take `hal : ∀ b ∈ Ub, Aligned b`, which `J7A`'s existential `Ub` does not give. Every clause that
mentions `Ub` is a statement about its members, so it holds at `{b ∈ Ub | Aligned b}`: no record edit is needed.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.Stage3J7A
import Fl4ProofsA64.P1.S1aRtV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The aligned words of a set. -/
def utAlUbA (Ub : Set U64) : Set U64 := {b | b ∈ Ub ∧ Aligned b}

theorem utAlUb_alA (Ub : Set U64) : ∀ b ∈ utAlUbA Ub, Aligned b := fun _ h => h.2

theorem utAlUb_vrA {Ω Sg Scs OS Vc Ub Pt : Set U64} {Z : U64 → Nat} {kb : U64}
    (h : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) : VrOK Ω Sg Scs Z OS Vc (utAlUbA Ub) kb Pt :=
  h.ofUb fun b hb v => h.ub b v hb.1

theorem utAlUb_colA {H : Heap} {Cs OS Vc Ub : Set U64} {s : S} (h : S1aArmCol st H Cs OS Vc Ub s) :
    S1aArmCol st H Cs OS Vc (utAlUbA Ub) s :=
  { case := h.case
    kb := ⟨h.kb.ks, h.kb.ksIn, h.kb.slotKs, fun b hb => h.kb.ksU b hb.1, h.kb.hT⟩
    nt := fun b hb => h.nt b hb.1
    pool := fun i ne b hb => h.pool i ne b hb.1
    vh := h.vh }

theorem utAlUb_capA {H : Heap} {OS Ub : Set U64} {s : S} (h : S1aCapCol st H OS Ub s) :
    S1aCapCol st H OS (utAlUbA Ub) s :=
  ⟨fun b hb => h.uf b hb.1, h.uo, h.fo⟩

end

end Fl4ProofsA64.P3

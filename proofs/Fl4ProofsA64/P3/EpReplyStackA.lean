/-
P3 (AArch64): IPC's reply NEXT and PREV words, with an abstract name for each SC.

The stack is newest first. The scheduler relates the SC's REPLY word to its head.
IPC relates the reply words and the abstract reply's SC reference. Detached replies
may remain linked to other detached replies after a cut. No named premises.
-/
import Fl4ProofsA64.P3.EpRelA
import Fl4ProofsA64.P1.QueueCancel

open Aeneas Aeneas.Std

namespace Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P1 Fl4SpecA64

/-- The reply words of one stack, from the head towards older callers. -/
def ReplyStackWordsA (mem : U64 → U64) (sc : U64) (rs : List U64) : Prop :=
  ∀ i (hi : i < rs.length),
    mem (rPrevA rs[i]) = rs.getD (i + 1) 0#u64 ∧
    mem (rNextA rs[i]) = (match i with | 0 => sc ||| 1#u64 | j + 1 => rs.getD j 0#u64)

/-- Reply links and their interpretation against the spec's scheduler stacks. -/
structure ReplyStackRelA (mem : U64 → U64) (R C : Set U64) (σ : State Unit)
    (scRef : U64 → ObjRef) (stack : U64 → List U64) : Prop where
  stackRel : ∀ sc ∈ C, (∃ x n, σ.kheap (scRef sc) = some (.schedContext x n) ∧
      x.scReplies = (stack sc).map specPtr) ∧
    (∀ r ∈ stack sc, r ∈ R) ∧ (stack sc).Nodup ∧ ReplyStackWordsA mem sc (stack sc)
  unique : ∀ sc ∈ C, ∀ sc' ∈ C, ∀ r ∈ stack sc, r ∈ stack sc' → sc = sc'
  owner : ∀ r ∈ R, ∀ x, σ.kheap (specPtr r) = some (.reply x) → ∀ p,
    x.replySc = some p ↔ ∃ sc ∈ C, scRef sc = p ∧ (stack sc).head? = some r
  detached : ∀ r ∈ R, (∀ sc ∈ C, r ∉ stack sc) →
    headBit (mem (rNextA r)) = false ∧
    (mem (rNextA r) ≠ 0#u64 → mem (rNextA r) ∈ R ∧ (∀ sc ∈ C, mem (rNextA r) ∉ stack sc) ∧
      mem (rPrevA (mem (rNextA r))) = r) ∧
    (mem (rPrevA r) ≠ 0#u64 → mem (rPrevA r) ∈ R ∧ (∀ sc ∈ C, mem (rPrevA r) ∉ stack sc) ∧
      mem (rNextA (mem (rPrevA r))) = r)

end Fl4ProofsA64.P3.Endp

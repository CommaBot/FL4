/-
P1 (aarch64): the R2 invariant and pending predicate of the deletion loops (A64-S1A gen 41).

`S1aDelM` is R2 with `Hr` read off the live HighVSpace capabilities; `S1aDelPn s x` is the same over the
slots other than `x` (`LoopMP.Pn`: slot `x` has been finalised and `empty_slot` comes next). The lemmas here
are the loop steps that do not depend on the finalised capability. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Del
import Fl4ProofsA64.P1.S1aR2Slots

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n x : U64} {s r : S}

/-- R2 with the HighVSpace set read off the slots. -/
def S1aDelM (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Pp Tb Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop :=
  S1aR2 st H OS Pt Pp Tb (HvRt st OS s) Te Kt Lv Re bits n s

/-- R2 over the slots other than the finalised slot `x`. -/
def S1aDelPn (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Pp Tb Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s : S) (x : U64) : Prop :=
  S1aDelM st H (OS \ {x}) Pt Pp Tb Te Kt Lv Re bits n s

theorem S1aR2.toDelM (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) :
    S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s := by
  unfold S1aDelM
  rwa [← h.highRoots]

/-- A slot whose capability R2 does not read may be left out. -/
theorem S1aDelM.drop (h : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s) (unread : ¬ S1aR2Reads (capA st s x)) :
    S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x :=
  (S1aR2.congrSlots (O' := OS \ {x}) h (fun _ hy _ => hy.1)
    (fun y hy reads => ⟨y, ⟨hy, fun same => unread (Set.mem_singleton_iff.1 same ▸ reads)⟩, rfl⟩)).toDelM

/-- The capability at a slot is the same, or R2 reads neither the old nor the new one. -/
def S1aCapSame (st : machine.Store S) [L : LawfulStore st] (s r : S) (y : U64) : Prop :=
  capA st r y = capA st s y ∨ (¬ S1aR2Reads (capA st s y) ∧ ¬ S1aR2Reads (capA st r y))

/-- A post keeping the VSpace words and every capability R2 reads keeps `M`. -/
theorem S1aDelM.keep (h : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s)
    (base : L.ksb r = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s r) (caps : ∀ y ∈ OS, S1aCapSame st s r y) :
    S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n r := by
  have same : ∀ y ∈ {y | y ∈ OS ∧ capA st r y = capA st s y}, capA st r y = capA st s y := fun _ hy => hy.2
  have unchanged {y : U64} (hy : y ∈ OS) (ne : capA st r y ≠ capA st s y) :
      ¬ S1aR2Reads (capA st s y) ∧ ¬ S1aR2Reads (capA st r y) := (caps y hy).resolve_left ne
  have narrow := (S1aR2.congrSlots (O' := {y | y ∈ OS ∧ capA st r y = capA st s y}) h (fun _ hy _ => hy.1)
    (fun y hy reads => ⟨y, ⟨hy, by_contra fun ne => (unchanged hy ne).1 reads⟩, rfl⟩)).toDelM
  have moved : S1aDelM st H {y | y ∈ OS ∧ capA st r y = capA st s y} Pt Pp Tb Te Kt Lv Re bits n r :=
    (S1aR2.permute narrow base mem id (fun _ hy => hy) same (fun _ _ _ _ e => e)
      (fun y hy => ⟨y, hy, rfl⟩)).toDelM
  exact (S1aR2.congrSlots (O' := OS) moved
    (fun y hy reads => ⟨hy, by_contra fun ne => (unchanged hy ne).2 reads⟩) (fun y hy _ => ⟨y, hy.1, rfl⟩)).toDelM

/-- Once the pending slot holds a capability R2 does not read, `M` holds again. -/
theorem S1aDelPn.restore (h : S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x)
    (base : L.ksb r = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s r)
    (other : ∀ y ∈ OS, y ≠ x → S1aCapSame st s r y) (unread : ¬ S1aR2Reads (capA st r x)) :
    S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n r := by
  have kept : S1aDelM st H (OS \ {x}) Pt Pp Tb Te Kt Lv Re bits n r :=
    S1aDelM.keep h base mem (fun y hy => other y hy.1 hy.2)
  exact (S1aR2.congrSlots (O' := OS) kept
    (fun y hy reads => ⟨hy, fun same => unread (Set.mem_singleton_iff.1 same ▸ reads)⟩)
    (fun y hy _ => ⟨y, hy.1, rfl⟩)).toDelM

/-- `cap_swap_for_delete` keeps `M`. -/
theorem S1aDelM.swap (h : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s) {p y : U64} (hp : p ∈ OS) (hy : y ∈ OS)
    (base : L.ksb r = L.ksb s) (mem : VsKeep st (L.ksb s) Pt s r)
    (first : capA st r p = capA st s y) (second : capA st r y = capA st s p)
    (other : ∀ z ∈ OS, z ≠ p → z ≠ y → capA st r z = capA st s z) :
    S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n r := by
  refine (S1aR2.permute h base mem (Equiv.swap p y) (fun z hz => ?_) (fun z hz => ?_)
    (fun _ _ _ _ same => (Equiv.swap p y).injective same) (fun z hz => ?_)).toDelM
  · rw [Equiv.swap_apply_def]
    split
    · exact hy
    split
    · exact hp
    exact hz
  · rw [Equiv.swap_apply_def]
    split
    · rename_i e; rw [e]; exact first
    split
    · rename_i e; rw [e]; exact second
    rename_i a b
    exact other z hz a b
  · refine ⟨Equiv.swap p y z, ?_, Equiv.swap_apply_self p y z⟩
    rw [Equiv.swap_apply_def]
    split
    · exact hy
    split
    · exact hp
    exact hz

end Fl4ProofsA64.P1.W7.R.ST

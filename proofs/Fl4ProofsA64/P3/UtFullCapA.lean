/-
P3 (aarch64, A64-P3 Untyped, full-record post, part C): **the cap-form fields after a creation** whose clauses only
read `OS` caps: `utBlk`, `zombieBnd`, `zombieTcb`, `zombieNoVcpu`.

`UtSlotsA` says where each cap of the grown slot set comes from. The old TCBs' VCPU words and the heap's growth are
hypotheses here, discharged at the assembly.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullSchedA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Where a cap of the grown slot set comes from**: an old slot kept, the source untyped, a new object's cap, or
null. -/
def UtSlotsA (st : machine.Store S) [LawfulStore st] (OS OS' : Set U64) (s s' : S) (x p sb nt us aligned : U64)
    (win : Nat) : Prop :=
  ∀ u ∈ OS', (u ∈ OS ∧ capA st s' u = capA st s u) ∨ (u = x ∧ ∃ fi, capA st s' u = .Untyped p sb fi false) ∨
    (∃ j < win, capA st s' u = newCapA nt.val (bjA aligned (zA nt.val us) j) us false) ∨ capA st s' u = .Null

private theorem ut_iteCapA {α : Type} {c : Prop} [Decidable c] {x y z : α} (h : (if c then x else y) = z) :
    (c ∧ x = z) ∨ (¬ c ∧ y = z) := by
  by_cases g : c
  · exact Or.inl ⟨g, (ite_eq_left g).symm.trans h⟩
  · exact Or.inr ⟨g, (ite_eq_right g).symm.trans h⟩

theorem utNewCap_notZombieA (n : Nat) (b us : U64) (d : Bool) (p t k : U64) :
    newCapA n b us d ≠ .Zombie p t k := by
  intro h
  unfold newCapA at h
  repeat
    rcases ut_iteCapA h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
  cases h

theorem utNewCap_untypedA {n : Nat} {b us q bits fi : U64} {d d' : Bool}
    (h : newCapA n b us d = .Untyped q bits fi d') : n = 0 ∧ bits = us := by
  unfold newCapA at h
  repeat
    rcases ut_iteCapA h with ⟨e, h⟩ | ⟨-, h⟩
    · first
        | (cases h; exact ⟨e, rfl⟩)
        | cases h
  cases h

variable {OS OS' : Set U64} {s s' : S} {x p sb nt us aligned : U64} {win : Nat}

/-- A zombie of the grown slot set is an old one. -/
theorem utRt_oldZombieA (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win) {u q t k : U64} (hu : u ∈ OS')
    (h : capA st s' u = .Zombie q t k) : u ∈ OS ∧ capA st s u = .Zombie q t k := by
  rcases F u hu with ⟨a, e⟩ | ⟨-, fi, e⟩ | ⟨j, -, e⟩ | e
  · exact ⟨a, e.symm.trans h⟩
  · rw [e] at h; cases h
  · exact absurd (e.symm.trans h) (utNewCap_notZombieA _ _ _ _ _ _ _)
  · rw [e] at h; cases h

theorem utRt_zombieBndA (h : UtZombieA st OS s) (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win) :
    UtZombieA st OS' s' := by
  intro y hy q t k e
  obtain ⟨a, b⟩ := utRt_oldZombieA F hy e
  exact h y a q t k b

theorem utRt_zombieTcbA {H H' : Heap} (h : ZombieTcbTA st H OS s)
    (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win) (hH : ∀ t ∈ H.tcbs, t ∈ H'.tcbs) :
    ZombieTcbTA st H' OS' s' := by
  intro u hu q k e
  obtain ⟨a, b⟩ := utRt_oldZombieA F hu e
  exact hH q (h u a q k b)

theorem utRt_zombieNoVcpuA {H : Heap} (h : ZombieTcbNoVcpuA st OS s) (hz : ZombieTcbTA st H OS s)
    (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win)
    (hm : ∀ t ∈ H.tcbs, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)) : ZombieTcbNoVcpuA st OS' s' := by
  intro u hu q k e
  obtain ⟨a, b⟩ := utRt_oldZombieA F hu e
  rw [hm q (hz u a q k b)]
  exact h u a q k b

/-- `hs`: the source is an `OS` untyped; `hus`: the decode's size check on a new untyped. -/
theorem utRt_utBlkA (h : UtBlk39A st OS s) (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win)
    {fi : U64} (hx : x ∈ OS) (hs : capA st s x = .Untyped p sb fi false) (hus : nt.val = 0 → us.val ≤ 39) :
    UtBlk39A st OS' s' := by
  intro u hu q b f d e
  rcases F u hu with ⟨a, k⟩ | ⟨-, f', k⟩ | ⟨j, -, k⟩ | k
  · exact h u a q b f d (k.symm.trans e)
  · rw [k] at e
    cases e
    exact h x hx _ _ _ _ hs
  · obtain ⟨h0, rfl⟩ := utNewCap_untypedA (k.symm.trans e)
    exact hus h0
  · rw [k] at e; cases e

end

end Fl4ProofsA64.P3

/-
P3 (aarch64, A64-P3 Untyped, full-record post, part C): **the cap-form fields after a creation** whose clauses only
read `OS` caps: `utBlk`, `zombieBnd`, `zombieTcb`, `zombieNoVcpu`; and the free-part clauses `specFree`, `specZero` (the free parts only
shrink, `utRt_freeShrinkA`).

`UtSlotsA` says where each cap of the grown slot set comes from. The old TCBs' VCPU words and the heap's growth are
hypotheses here, discharged at the assembly.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullSchedA
import Fl4ProofsA64.P3.UtRtVsA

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
    (h : newCapA n b us d = .Untyped q bits fi d') : n = 0 ∧ q = b ∧ bits = us ∧ fi = 0#u64 ∧ d' = d := by
  unfold newCapA at h
  repeat
    rcases ut_iteCapA h with ⟨e, h⟩ | ⟨-, h⟩
    · first
        | (cases h; exact ⟨e, rfl, rfl, rfl, rfl⟩)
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
  · obtain ⟨h0, -, rfl, -, -⟩ := utNewCap_untypedA (k.symm.trans e)
    exact hus h0
  · rw [k] at e; cases e

/-- **The free parts only shrink**: a free address after the creation was free before, and lies in the window only if
the new objects are untypeds. `hoth`: no other untyped's free part meets the window (`pool_utOther`). -/
theorem utRt_freeShrinkA (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win)
    (W : UtWinZA nt aligned (zA nt.val us) win) {fi nfi : U64} (hx : x ∈ OS)
    (hc : capA st s x = .Untyped p sb fi false) (hc' : capA st s' x = .Untyped p sb nfi false)
    (h1 : p.val + fi.val ≤ aligned.val) (h2 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + nfi.val)
    (h3 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d → ∀ a, q.val + f.val ≤ a →
      a < q.val + 2 ^ b.val → ¬ (aligned.val ≤ a ∧ a < aligned.val + win * 2 ^ (zA nt.val us).val))
    {dev : Bool → Prop} {a : Nat} (h : UtFreeA st OS' s' dev a) :
    UtFreeA st OS s dev a ∧
      (aligned.val ≤ a → a < aligned.val + win * 2 ^ (zA nt.val us).val → nt.val = 0) := by
  obtain ⟨u, hu, q, b, f, d, e, hd, a1, a2⟩ := h
  rcases F u hu with ⟨uo, k⟩ | ⟨ux, f', k⟩ | ⟨j, hj, k⟩ | k
  · have e0 := k.symm.trans e
    refine ⟨⟨u, uo, q, b, f, d, e0, hd, a1, a2⟩, fun w1 w2 => ?_⟩
    by_cases ux : u = x
    · subst ux
      have g := hc.symm.trans (k.symm.trans hc')
      simp only [capability.Cap.Untyped.injEq] at g
      have := congrArg UScalar.val g.2.2.1
      omega
    · exact absurd ⟨w1, w2⟩ (hoth u uo ux q b f d e0 a a1 a2)
  · subst ux
    have g := hc'.symm.trans e
    simp only [capability.Cap.Untyped.injEq] at g
    obtain ⟨g1, g2, g3, g4⟩ := g
    rw [← g1, ← g3] at a1
    rw [← g1, ← g2] at a2
    rw [← g4] at hd
    refine ⟨⟨u, hx, p, sb, fi, false, hc, hd, by omega, a2⟩, fun w1 w2 => ?_⟩
    omega
  · obtain ⟨h0, eq, eb, ef, ed⟩ := utNewCap_untypedA (k.symm.trans e)
    have inw := utBase_inA W (b := bjA aligned (zA nt.val us) j) ⟨j, hj, rfl⟩
    have ez : zA nt.val us = us := by rw [h0]; rfl
    have f0 : f.val = 0 := by rw [ef]; rfl
    rw [eq, f0] at a1
    rw [eq, eb] at a2
    rw [ed] at hd
    simp only [ez] at inw h1 h2 h3 a1 a2 ⊢
    exact ⟨⟨x, hx, p, sb, fi, false, hc, hd, by omega, by omega⟩, fun _ _ => h0⟩
  · rw [k] at e; cases e

/-- `hum`: the creation keeps zero bytes zero. -/
theorem utRt_specZeroA {σ σ' : State Unit} (h : SpecZeroFreeA st OS s σ)
    (shrink : ∀ a, UtFreeA st OS' s' (fun d => d = false) a → UtFreeA st OS s (fun d => d = false) a)
    (hum : ∀ a, σ.machineState.underlyingMemory a = 0 → σ'.machineState.underlyingMemory a = 0) :
    SpecZeroFreeA st OS' s' σ' :=
  fun a ha => hum a (h a (shrink _ ha))

/-- `hk`: the spec creates no object outside the window, and none at all for new untypeds; `hcdt` / `horig`: a new CDT
link or original bit names no free address. -/
theorem utRt_specFreeA {σ σ' : State Unit} (h : SpecFreeA st OS s σ)
    (shrink : ∀ a, UtFreeA st OS' s' (fun _ => True) a → UtFreeA st OS s (fun _ => True) a ∧
      (aligned.val ≤ a → a < aligned.val + win * 2 ^ (zA nt.val us).val → nt.val = 0))
    (hk : ∀ q : U64, σ.kheap (specPtr q) = none →
      (aligned.val ≤ q.val → q.val < aligned.val + win * 2 ^ (zA nt.val us).val → nt.val = 0) →
      σ'.kheap (specPtr q) = none)
    (hcdt : ∀ c d, σ'.cdt c = some d → σ.cdt c = some d ∨
      ∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → c.1 ≠ specPtr q ∧ d.1 ≠ specPtr q)
    (horig : ∀ c, σ'.isOriginalCap c = true → σ.isOriginalCap c = true ∨
      ∀ q : U64, UtFreeA st OS s (fun _ => True) q.val → c.1 ≠ specPtr q) :
    SpecFreeA st OS' s' σ' := by
  refine ⟨fun q hq => ?_, fun c d e q hq => ?_, fun c e q hq => ?_⟩
  · obtain ⟨old, w⟩ := shrink _ hq
    exact hk q (h.heap q old) w
  · rcases hcdt c d e with g | g
    · exact h.cdt c d g q (shrink _ hq).1
    · exact g q (shrink _ hq).1
  · rcases horig c e with g | g
    · exact h.orig c g q (shrink _ hq).1
    · exact g q (shrink _ hq).1

end

end Fl4ProofsA64.P3

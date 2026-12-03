/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **`objAlloc` and `idleAnchor` after a RAM creation**, and
`ptH` / `tabInj`. The split of the joint objects into old ones and new ones in the window, and `hoth` (every other
untyped is off the window or holds the source's region below its watermark: `utRt_hothA`) are hypotheses, discharged at the
assembly.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullTabA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z Z' : XSetsA} {H H' : Heap} {OS OS' : Set U64} {s s' : S} {x p sb nt us aligned : U64} {win : Nat}

theorem utRt_objAllocA (h : ObjAllocA (st := st) Z H OS s)
    (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win) (W : UtWinZA nt aligned (zA nt.val us) win)
    {fi nfi : U64} (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (hc' : capA st s' x = .Untyped p sb nfi false) (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + nfi.val)
    (h3 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    -- old joint objects, or new ones in the window (none for new untypeds)
    (hobj : ∀ q bytes, JointObjectA Z' H' q bytes → JointObjectA Z H q bytes ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + bytes ≤ aligned.val + win * 2 ^ (zA nt.val us).val))
    (hoth : ∀ u ∈ OS, u ≠ x → ∀ q b f d, capA st s u = .Untyped q b f d →
      (q.val + 2 ^ b.val ≤ aligned.val ∨ aligned.val + win * 2 ^ (zA nt.val us).val ≤ q.val) ∨
        (q.val ≤ p.val ∧ p.val + 2 ^ sb.val ≤ q.val + f.val)) :
    ObjAllocA (st := st) Z' H' OS' s' := by
  intro o bytes ho u hu q b f d e
  rcases F u hu with ⟨uo, k⟩ | ⟨ux, f', k⟩ | ⟨j, hj, k⟩ | k
  · have e0 := k.symm.trans e
    by_cases uxe : u = x
    · subst uxe
      have g1 := hc.symm.trans e0
      have g2 := hc'.symm.trans e
      simp only [capability.Cap.Untyped.injEq] at g1 g2
      have v1 := congrArg UScalar.val g1.2.2.1
      have v2 := congrArg UScalar.val g2.2.2.1
      have v3 := congrArg UScalar.val (hc.symm.trans (k.symm.trans hc') |> (capability.Cap.Untyped.injEq ..).mp).2.2.1
      rw [← g2.1, ← g2.2.1]
      rcases hobj o bytes ho with old | ⟨-, a1, a2⟩
      · have := h o bytes old u uo p sb fi false hc
        omega
      · omega
    · rcases hobj o bytes ho with old | ⟨-, a1, a2⟩
      · exact h o bytes old u uo q b f d e0
      · rcases hoth u uo uxe q b f d e0 with (g | g) | g <;> omega
  · subst ux
    have g := hc'.symm.trans e
    simp only [capability.Cap.Untyped.injEq] at g
    obtain ⟨g1, g2, g3, -⟩ := g
    rw [← g1, ← g2, ← g3]
    rcases hobj o bytes ho with old | ⟨-, a1, a2⟩
    · have := h o bytes old u hx p sb fi false hc
      omega
    · omega
  · obtain ⟨h0, eq, eb, -, -⟩ := utNewCap_untypedA (k.symm.trans e)
    have inw := utBase_inA W (b := bjA aligned (zA nt.val us) j) ⟨j, hj, rfl⟩
    have ez : zA nt.val us = us := by rw [h0]; rfl
    simp only [ez] at inw eq h3
    rw [eq, eb]
    rcases hobj o bytes ho with old | ⟨ne, -, -⟩
    · have := h o bytes old x hx p sb fi false hc
      have f0 : fi.val ≤ aligned.val - p.val := by omega
      rcases this with g | g | ⟨g1, g2⟩
      · omega
      · omega
      · omega
    · exact absurd h0 ne
  · rw [k] at e; cases e

theorem utRt_idleAnchorA (h : IdleAnchorOffA (st := st) OS s)
    (F : UtSlotsA st OS OS' s s' x p sb nt us aligned win) (W : UtWinZA nt aligned (zA nt.val us) win)
    {fi : U64} (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) (hlo : p.val ≤ aligned.val)
    (h3 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val) :
    IdleAnchorOffA (st := st) OS' s' := by
  intro u hu q b f d e
  rcases F u hu with ⟨uo, k⟩ | ⟨-, f', k⟩ | ⟨j, hj, k⟩ | k
  · exact h u uo q b f d (k.symm.trans e)
  · have g := k.symm.trans e
    simp only [capability.Cap.Untyped.injEq] at g
    rw [← g.1, ← g.2.1]
    exact h x hx p sb fi false hc
  · obtain ⟨h0, eq, eb, -, -⟩ := utNewCap_untypedA (k.symm.trans e)
    have inw := utBase_inA W (b := bjA aligned (zA nt.val us) j) ⟨j, hj, rfl⟩
    have ez : zA nt.val us = us := by rw [h0]; rfl
    simp only [ez] at inw eq h3
    rw [eq, eb]
    rcases h x hx p sb fi false hc with g | g <;> omega
  · rw [k] at e; cases e

/-- `hn`: a new pool or Stage-1 page lies in an `other` object of the grown heap. -/
theorem utRt_ptHA {P P' : Set U64} (h : PtHA H P) (hH : ∀ q k, H q = some k → H' q = some k)
    (hn : ∀ r ∈ P', r ∈ P ∨ ∃ q z, H' q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 4096 ≤ q.val + 2 ^ z) :
    PtHA H' P' := by
  intro r hr
  rcases hn r hr with old | new
  · obtain ⟨q, z, e, a, b⟩ := h r old
    exact ⟨q, z, hH _ _ e, a, b⟩
  · exact new

theorem utRt_tabInjA {σ σ' : State Unit}
    (h : ∀ i j r, σ.archState.armAsidTable i = some r → σ.archState.armAsidTable j = some r → i = j)
    (hA : σ'.archState.armAsidTable = σ.archState.armAsidTable) :
    ∀ i j r, σ'.archState.armAsidTable i = some r → σ'.archState.armAsidTable j = some r → i = j := by
  rw [hA]; exact h

/-- `hp` / `hr`: a new table page, VCPU or two-page root lies in an `other` object of the grown heap. -/
theorem utRt_setsInHA (h : SetsInHA Z H) (hH : ∀ q k, H q = some k → H' q = some k)
    (hp : ∀ r ∈ Z'.Pp ∪ Z'.S1 ∪ Z'.T2 ∪ Z'.V, r ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V ∨
      ∃ q z, H' q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 4096 ≤ q.val + 2 ^ z)
    (hr : ∀ r ∈ Z'.X ∪ Z'.Y, r ∈ Z.X ∪ Z.Y ∨
      ∃ q z, H' q = some (.other z) ∧ q.val ≤ r.val ∧ r.val + 8192 ≤ q.val + 2 ^ z) :
    SetsInHA Z' H' := by
  refine ⟨utRt_ptHA h.pages hH hp, fun r m => ?_⟩
  rcases hr r m with old | new
  · obtain ⟨q, z, e, a, b⟩ := h.roots r old
    exact ⟨q, z, hH _ _ e, a, b⟩
  · exact new

/-- `vsVc`. `hsplit`: a VSpace word of the grown sets in a VCPU of the grown sets is an old one of both (one Retype
makes one type, and the new objects are off the old ones). -/
theorem utRt_vsVcA (h : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → ¬ VcW Z.V b) (hks : L.ksb s' = L.ksb s)
    (hsplit : ∀ b, VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s) b → VcW Z'.V b →
      VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b ∧ VcW Z.V b) :
    ∀ b, VsFootA Z'.Pp Z'.S1 Z'.Y (L.ksb s') b → ¬ VcW Z'.V b := by
  intro b hb hv
  rw [hks] at hb
  obtain ⟨a, c⟩ := hsplit b hb hv
  exact h b a c

end

end Fl4ProofsA64.P3

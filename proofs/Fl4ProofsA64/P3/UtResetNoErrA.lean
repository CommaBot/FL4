/-
P3 (aarch64, A64-P3 Untyped, reset arm): **a reset that does not run the chunk loop never fails.** The spec's
`reset_untyped_cap` (`resetUntypedCap`) of a RAM untyped whose free index is zero, or whose block is below the chunk size,
has no `.error` outcome (its only failing step is the loop's `preemptionPoint`).

* `NoErrA`: a monadic program with no `.error` outcome from any state; `NoErrA.liftE`, `.returnOk`, `.bind`.
* `utReset_noErrA`: `resetUntypedCap` has no `.error` outcome from `σ` when the slot holds `untypedCap false pu sz fi` and
  `sz < resetChunkBits ∨ fi = 0`.

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtResetLoopA
import Fl4ProofsA64.P3.FinDefsA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- A program of the preemptible monad with no `.error` outcome from any state. -/
def NoErrA {α : Type} (m : PMonad Unit α) : Prop := ∀ (σ σ' : State Unit) (e : Unit), (.error e, σ') ∉ (m.run σ).1

theorem mem_bindE_err_invA {α β : Type} {m : PMonad Unit α} {f : α → PMonad Unit β} {σ σ' : State Unit} {e : Unit}
    (h : (.error e, σ') ∈ ((m >>= f).run σ).1) :
    (.error e, σ') ∈ (m.run σ).1 ∨ ∃ a τ, (.ok a, τ) ∈ (m.run σ).1 ∧ (.error e, σ') ∈ ((f a).run τ).1 := by
  rw [ExceptT.run_bind] at h
  obtain ⟨⟨r, τ⟩, h1, h2⟩ := mem_bindA.1 h
  cases r with
  | error e' =>
    have h3 := Set.mem_singleton_iff.mp h2
    obtain ⟨h4, h5⟩ := Prod.mk.inj h3
    cases h4
    cases h5
    exact Or.inl h1
  | ok a => exact Or.inr ⟨a, τ, h1, h2⟩

theorem NoErrA.liftE {α : Type} (m : NonDet (State Unit) α) : NoErrA (NonDetE.liftE m : PMonad Unit α) := by
  intro σ σ' e h
  rw [liftE_runD] at h
  obtain ⟨x, -, hx⟩ := mem_bindA.1 h
  have h3 := Set.mem_singleton_iff.mp hx
  obtain ⟨h4, -⟩ := Prod.mk.inj h3
  cases h4

theorem NoErrA.returnOk {α : Type} (a : α) : NoErrA ((NonDetE.returnOk a : PMonad Unit α)) := by
  intro σ σ' e h
  rw [run_returnOkD] at h
  have h3 := Set.mem_singleton_iff.mp h
  obtain ⟨h4, -⟩ := Prod.mk.inj h3
  cases h4

theorem mem_returnOk_invA {α : Type} {a a' : α} {σ τ : State Unit}
    (h : (.ok a', τ) ∈ (((NonDetE.returnOk a : PMonad Unit α)).run σ).1) : a' = a ∧ τ = σ := by
  rw [run_returnOkD] at h
  have h3 := Set.mem_singleton_iff.mp h
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  exact ⟨Except.ok.inj h4, h5⟩

theorem mem_liftE_invA {α : Type} {m : NonDet (State Unit) α} {a : α} {σ τ : State Unit}
    (h : (.ok a, τ) ∈ ((NonDetE.liftE m : PMonad Unit α).run σ).1) : (a, τ) ∈ (m σ).1 := by
  rw [liftE_runD] at h
  obtain ⟨x, hx, h2⟩ := mem_bindA.1 h
  have h3 := Set.mem_singleton_iff.mp h2
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  have h6 := Except.ok.inj h4
  subst h6
  subst h5
  exact hx

/-- **A reset without the chunk loop never fails** (module docstring). -/
theorem utReset_noErrA {sl : CslotPtr} {σ σ3 : State Unit} {pu : Word} {sz fi : Nat}
    (hg : (.untypedCap false pu sz fi, σ) ∈ (getCap (Z := Unit) sl σ).1)
    (hS : sz < resetChunkBits ∨ fi = 0) :
    (.error (), σ3) ∉ ((resetUntypedCap (Z := Unit) sl).run σ).1 := by
  intro h
  unfold resetUntypedCap at h
  rcases mem_bindE_err_invA h with h1 | ⟨cap, τ, h1, h2⟩
  · exact NoErrA.liftE _ σ σ3 () h1
  · have hc := mem_liftE_invA h1
    rw [getCap_singleA hg] at hc
    obtain ⟨hc1, hc2⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hc)
    subst hc1
    subst hc2
    rcases mem_bindE_err_invA h2 with h3 | ⟨a1, τ1, h3, h4⟩
    · exact NoErrA.returnOk _ _ _ () h3
    · obtain ⟨e1, e2⟩ := mem_returnOk_invA h3
      subst e2
      rw [e1] at h4
      rcases mem_bindE_err_invA h4 with h5 | ⟨a2, τ2, h5, h6⟩
      · exact NoErrA.returnOk _ _ _ () h5
      · obtain ⟨e1, e2⟩ := mem_returnOk_invA h5
        subst e2
        rw [e1] at h6
        by_cases hf : fi = 0
        · rw [ite_eq_left (show freeIndexOf (.untypedCap false pu sz fi) = 0 from hf)] at h6
          exact NoErrA.returnOk _ _ _ () h6
        · have hs : sz < resetChunkBits := hS.resolve_right hf
          rw [ite_eq_right (show ¬ freeIndexOf (.untypedCap false pu sz fi) = 0 from hf)] at h6
          rcases mem_bindE_err_invA h6 with h7 | ⟨a3, τ3, h7, h8⟩
          · exact NoErrA.liftE _ _ _ () h7
          · rcases mem_bindE_err_invA h8 with h9 | ⟨a4, τ4, h9, h10⟩
            · exact NoErrA.returnOk _ _ _ () h9
            · obtain ⟨e1, e2⟩ := mem_returnOk_invA h9
              subst e2
              rw [e1] at h10
              have hc : isDeviceUntypedCap (.untypedCap false pu sz fi) = true ∨
                  bitsOf (.untypedCap false pu sz fi) < resetChunkBits := Or.inr hs
              rw [if_pos hc] at h10
              rcases mem_bindE_err_invA h10 with h11 | ⟨a5, τ5, h11, h12⟩
              · exact NoErrA.liftE _ _ _ () h11
              · exact NoErrA.liftE _ _ _ () h12

end

end Fl4ProofsA64.P3

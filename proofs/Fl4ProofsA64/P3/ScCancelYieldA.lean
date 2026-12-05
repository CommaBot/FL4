/-
P3 (AArch64): `schedcontext::cancel_yield_to` refines l4v `sched_context_cancel_yield_to`.

**`cancel_yield_to_refinesA`**: with the reciprocal yield relation `YieldRelA`, FL4's
`cancel_yield_to t` (clear the SC's `YIELD_FROM` then the TCB's `YIELD_TO`, when set) refines
`schedContextCancelYieldTo (specPtr t)`: one outcome, `SchedSRA`, `StEqA`, `McpRelA`,
`YieldRelA` and `SSzA` after (`yield_pair_wordsA` with `link := false`), the TCB's state, SC and
registers unchanged, the writes in `MWrA` or the TCB's yield word.

No named premise.
-/
import Fl4ProofsA64.P3.ScYieldCompleteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section
local notation "wa" => core.num.U64.wrapping_add

private theorem yieldCancel_eqCA {σ : State Unit} {p q : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap q = some (.tcb x)) (hs : σ.kheap p = some (.schedContext y n))
    (ht : x.tcbYieldTo = some p) :
    schedContextCancelYieldTo (Z := Unit) q σ = ({((), yieldPairStA σ p q x y n false)}, False) := by
  have hne : q ≠ p := fun e => by rw [e, hs] at hk; cases hk
  unfold schedContextCancelYieldTo getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), ht]
  change (updateSchedContext p _ >>= _) σ = _
  rw [nd_bind_oneSc (updateSchedContext_eqA hs _)]
  exact threadSet_eqSc _ (by rwa [updKSc_kheap, Function.update_of_ne hne])

private theorem yieldCancel_noneCA {σ : State Unit} {q : ObjRef} {x : Tcb}
    (hk : σ.kheap q = some (.tcb x)) (ht : x.tcbYieldTo = none) :
    schedContextCancelYieldTo (Z := Unit) q σ = ({((), σ)}, False) := by
  unfold schedContextCancelYieldTo getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), ht]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`cancel_yield_to` refines `sched_context_cancel_yield_to`** (module docstring). -/
theorem cancel_yield_to_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {t : U64} (ht : t ∈ Z.T) :
    schedcontext.cancel_yield_to st s t ⦃ s' => ∃ σ',
      schedContextCancelYieldTo (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧ McpRelA Z.T m (L.mem s') σ' ∧
      YieldRelA Z.T Z.C m (L.mem s') σ' ∧ SSzA σ σ' ∧
      σ'.curThread = σ.curThread ∧ σ'.releaseQueue = σ.releaseQueue ∧
      σ'.readyQueues = σ.readyQueues ∧ σ'.schedulerAction = σ.schedulerAction ∧
      (∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ'.kheap u = some (.tcb x') ∧
        x' = { x with tcbYieldTo := x'.tcbYieldTo }) ∧
      (∀ u o, σ.kheap u = some o → (∀ y n, o ≠ .schedContext y n) → (∀ x, o ≠ .tcb x) →
        σ'.kheap u = some o) ∧
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ b = yieldA t) ⦄ := by
  have ht0 : t ≠ 0#u64 := fun e => (H.core.tcbs t ht).ne0 (by rw [e]; rfl)
  obtain ⟨x, hx, hxt⟩ := Y.tcb t ht
  unfold schedcontext.cancel_yield_to
  rw [eq_of_spec_fd (obj.Tcb.is_null.spec t), bind_ok, decide_eq_false ht0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Tcb.yield_to.spec s t), bind_ok]
  by_cases h0 : L.mem s (yieldA t) = 0#u64
  · rw [h0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have hn : x.tcbYieldTo = none := by rw [hxt, h0]; simp [optScA]
    refine ⟨σ, yieldCancel_noneCA hx hn, H, hst, M, Y, SSzA.refl σ, rfl, rfl, rfl, rfl,
      fun u x hu => ⟨x, hu, (by cases x; rfl : x = { x with tcbYieldTo := x.tcbYieldTo })⟩, fun _ _ h _ _ => h, WritesIn.refl _ _⟩
  · obtain ⟨hc, y, n, hy, hyf⟩ := Y.toSc t ht h0
    let sc := L.mem s (yieldA t)
    have hcn := hC0 sc hc
    have hyt : x.tcbYieldTo = some (scNameA m sc) := by
      rw [hxt]; simp [optScA, h0, sc, scNameA_eq]
    rw [if_pos (bne_iff_ne.2 h0)]
    rw [eq_of_spec_fd (obj.Sc.set_yield_from.spec s sc _), bind_ok,
      eq_of_spec_fd (obj.Tcb.set_yield_to.spec _ t _), WP.spec_ok]
    obtain ⟨H3, S3, M3, Y3, hz3, W3⟩ := yield_pair_wordsA H hst M Y hc ht hC0 hx hy (Or.inl ⟨rfl, hyf⟩) false
    have hne : specPtr t ≠ scNameA m sc := fun e => by rw [e, hy] at hx; cases hx
    refine ⟨yieldPairStA σ (scNameA m sc) (specPtr t) x y n false, yieldCancel_eqCA hx hy hyt,
      H3, S3, M3, Y3, hz3, rfl, rfl, rfl, rfl, ?_, ?_, W3⟩
    · intro u x' hu
      by_cases e : u = specPtr t
      · subst u
        rw [hx] at hu
        cases hu
        refine ⟨{ x with tcbYieldTo := none }, ?_, rfl⟩
        simp [yieldPairStA, updKSc_kheap]
      · have ep : u ≠ scNameA m sc := fun he => by rw [he, hy] at hu; cases hu
        refine ⟨x', ?_, (by cases x'; rfl : x' = { x' with tcbYieldTo := x'.tcbYieldTo })⟩
        simp only [yieldPairStA, updKSc_kheap, Function.update_of_ne e, Function.update_of_ne ep]
        exact hu
    · intro u o hu h1 h2
      have e : u ≠ specPtr t := fun he => by rw [he, hx] at hu; cases hu; exact h2 x rfl
      have ep : u ≠ scNameA m sc := fun he => by rw [he, hy] at hu; cases hu; exact h1 y n rfl
      simp only [yieldPairStA, updKSc_kheap, Function.update_of_ne e, Function.update_of_ne ep]
      exact hu

end
end
end Fl4ProofsA64.P3.Sched

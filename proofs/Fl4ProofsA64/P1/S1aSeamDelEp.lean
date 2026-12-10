import Fl4ProofsA64.P1.QueueDelete

/-!
P1 (aarch64, Wave 36 slot 3): **deleting a slot that holds a null or endpoint cap cannot be preempted.**

`cdt.delete.noPreempt_nullOrEp`: `cdt::delete` (exposed) of such a slot returns `Ok`. The finalisation loop ends in its first
round: a null slot at once; an endpoint cap because `finalise_cap` leaves `(Null, Null)` (cancelling the waiters when the cap is
final, a walk without a preemption point) and a null remainder is removable, so `preemption_point` is never reached.
Then `empty_slot` runs. Only totality is used; no invariant. What is written is given by the existing `cdt.delete` lemmas.

Premises: [P] `P0.ArchTotal`; the slot's cap is `NullOrEp H`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

/-- **`finalise_slot_immediate` of a null or endpoint cap returns `Ok` with nothing to clean up.** -/
theorem cdt.finalise_slot_immediate.nullOrEp_ok (hA : P0.ArchTotal ar) (s : S) (a : A) (slot : obj.Slot) (H : Heap)
    (h : obj.Slot.cap st slot s ⦃ c => NullOrEp H c ⦄) :
    cdt.finalise_slot_immediate st ar s a slot ⦃ r _ _ => ∃ v, r = core.result.Result.Ok v ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have fuel0 : 0 < layout.WALK_FUEL.val := by
    simp [layout.WALK_FUEL, core.num.U64.MAX, U64.rMax]
  unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := fun x => x.1 = s ∧ x.2.1 = a ∧ 0 < x.2.2.val)
  · rintro ⟨s1, a1, f⟩ ⟨e1, e2, hf⟩
    simp only at e1 e2 hf
    subst e1 e2
    dsimp only
    unfold cdt.finalise_slot_immediate_loop.body
    have pos : f > 0#u64 := by scalar_tac
    rw [if_pos pos]
    step as ⟨fuel1, _⟩
    refine WP.spec_bind h fun c hc => ?_
    rcases hc with rfl | ⟨ep, b0, b1, b2, b3, b4, rfl, -⟩
    · simp only [capability.Cap.is_null, bind_ok, if_true, WP.spec_ok]
      exact ⟨_, rfl⟩
    · simp only [capability.Cap.is_null, bind_ok, Bool.false_eq_true, ite_false]
      refine WP.spec_bind (P0.cdt.is_final_capability_with_cap.p0 st s1 slot (.Endpoint ep b0 b1 b2 b3 b4) hS)
        fun fin _ => ?_
      unfold objects.finalise_cap
      simp only [bind_ok]
      refine WP.spec_bind (Pₘ := fun r => r.1 = (capability.Cap.Null, capability.Cap.Null)) ?_ ?_
      · unfold objects.finalise_cap_object
        dsimp only
        split
        · exact WP.spec_bind (P0.endpoint.cancel_all_ipc.p0 st s1 ep hS) fun s2 _ => (WP.spec_ok _).2 rfl
        · exact (WP.spec_ok _).2 rfl
      · rintro ⟨⟨rem, cl⟩, s2, a2⟩ e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only [uncurry_apply_pair, WP.uncurry'_pair, cdt.cap_removable, bind_ok, if_true, WP.spec_ok]
        exact ⟨_, rfl⟩
  · exact ⟨rfl, rfl, fuel0⟩

/-- **`cdt::delete` (exposed) of a null or endpoint cap is not preempted: it returns `Ok`** (module docstring). -/
theorem cdt.delete.noPreempt_nullOrEp (hA : P0.ArchTotal ar) (s : S) (a : A) (slot : obj.Slot) (H : Heap)
    (h : obj.Slot.cap st slot s ⦃ c => NullOrEp H c ⦄) :
    cdt.delete st ar s a slot true ⦃ r _ _ => r = core.result.Result.Ok () ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.delete
  simp only [if_true]
  refine WP.spec_bind (cdt.finalise_slot_immediate.nullOrEp_ok hA s a slot H h) ?_
  rintro ⟨r, s1, a1⟩ hr
  simp only [uncurry_apply_pair, WP.uncurry'_pair] at hr ⊢
  obtain ⟨v, rfl⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine WP.spec_bind (P0.cdt.empty_slot.p0 st ar s1 a1 slot v.cleanup hS hA) ?_
  rintro ⟨s2, a2⟩ -
  simp only [uncurry_apply_pair, WP.uncurry'_pair, WP.spec_ok]

end

end Fl4ProofsA64.P1

/-
P3 (AArch64): endpoint finalisation at TCB slot replacement.
[J] The operation is run on the finality decision from the current typed
slot and CDT relations. Each waiter has its live Reply correspondence.
[S] Waiters of a final endpoint are local at cancellation.
-/
import Fl4ProofsA64.P3.TcbInvokeSlotA
import Fl4ProofsA64.P3.EpCancelAllA
import Fl4ProofsA64.P3.DelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
variable {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}

private theorem finaliseEndpoint_specA (p badge : U64) (send recv grant grantReply final : Bool) :
    fl4FinaliseCap (Z := Unit) (absCapA (.Endpoint p badge send recv grant grantReply)) final =
      Fl4Spec.NonDet.liftM (fun _ => (Cap.nullCap, Cap.nullCap))
        (Fl4Spec.NonDet.when final (cancelAllIpc (Z := Unit) (specPtr p))) := rfl

/-- Both endpoint branches of the actual slot finaliser. The final branch
runs the local `cancelAllIpc` refinement, including live receive replies. -/
theorem tcbSlotFinaliseEndpointA {s : S} {a : A} {σ : State Unit} {p badge : U64}
    {send recv grant grantReply final : Bool} (hO : Endp.SchedOpsEA st T E R Bf SR)
    (hP : Endp.EPlaced T E R Bf) (he : p ∈ E)
    (hR : Endp.EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hrep : final = true → ∀ z, σ.kheap (specPtr p) = some (.endpoint z) →
      ∀ t ∈ z.epQueue, Endp.RepOKA σ t)
    (hon : final = true → ∀ z, σ.kheap (specPtr p) = some (.endpoint z) →
      ∀ t ∈ T, specPtr t ∈ z.epQueue → L.mem s (affA t) = L.cpu s)
    (exposed : Bool) :
    objects.finalise_cap st ar s a (.Endpoint p badge send recv grant grantReply) final exposed ⦃ r =>
      r.1 = (.Null, .Null) ∧ r.2.2 = a ∧ ∃ σ',
        ((Cap.nullCap, Cap.nullCap), σ') ∈
          (fl4FinaliseCap (Z := Unit) (absCapA (.Endpoint p badge send recv grant grantReply)) final σ).1 ∧
        Endp.EpStateRel T E R Bf (L.mem r.2.1) σ' ∧ SR r.2.1 σ' ⦄ := by
  cases final
  · simp only [objects.finalise_cap, objects.finalise_cap_object, bind_ok, uncurry_apply_pair,
      Bool.false_eq_true, ite_false, WP.spec_ok]
    refine ⟨trivial, trivial, σ, ?_, hR, hSR⟩
    rw [finaliseEndpoint_specA]
    exact mem_bind_ndD (x := ((), σ)) rfl rfl
  · simp only [objects.finalise_cap, objects.finalise_cap_object, bind_ok, uncurry_apply_pair, ite_true]
    refine WP.spec_bind (Endp.cancel_all_rel hO hP s σ hR hSR he (hrep rfl) (hon rfl)) ?_
    rintro s' ⟨_, σ', hm, hR', hSR'⟩
    refine (WP.spec_ok _).2 ⟨rfl, rfl, σ', ?_, hR', hSR'⟩
    rw [finaliseEndpoint_specA]
    change ((Cap.nullCap, Cap.nullCap), σ') ∈
      ((cancelAllIpc (Z := Unit) (specPtr p) >>= fun _ =>
        Fl4Spec.NonDet.pure (Cap.nullCap, Cap.nullCap)) σ).1
    exact mem_bind_ndD hm rfl

end
end Fl4ProofsA64.P3

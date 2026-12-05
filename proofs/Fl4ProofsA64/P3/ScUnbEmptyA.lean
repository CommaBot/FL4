/-
P3 (AArch64): the empty-binding arm of SC unbind-all.
Ports the zero TCB case of x86 `ScUnbind.unbind_all_tcbs_refines`.
-/
import Fl4ProofsA64.P3.ScUnbRepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

theorem schedContextUnbindAllTcbs_noneA {σ : Fl4SpecA64.State Unit} {N : Fl4SpecA64.ObjRef}
    {xs : Fl4SpecA64.SchedContext} {ns : Nat} (hk : σ.kheap N = some (.schedContext xs ns))
    (ht : xs.scTcb = none) :
    Fl4SpecA64.schedContextUnbindAllTcbs (Z := Unit) N σ = ({((), σ)}, False) := by
  unfold Fl4SpecA64.schedContextUnbindAllTcbs
  rw [nd_bind_oneSc (getSchedContext_eqA hk), ht]
  unfold Fl4Spec.NonDet.when
  rw [if_neg (by simp)]
  rfl

/-- The zero TCB word avoids both stalling and unbinding. -/
theorem sc_unbind_all_tcbs_emptyA {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (a : A) {sc : U64} (hc : sc ∈ Z.C)
    (ht : L.mem s (scTcbA sc) = 0#u64) :
    schedcontext.unbind_all_tcbs st ar s a sc ⦃ r => r = (s, a) ∧
      Fl4SpecA64.schedContextUnbindAllTcbs (Z := Unit) (scNameA m sc) σ = ({((), σ)}, False) ∧
      SchedSRA st Z m κ r.1 σ ∧ MFrA (st := st) Z m s r.1 σ σ ⦄ := by
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hc
  have hnone : x.scTcb = none := by
    rw [← optRefS_zero, ← ht, scTcbA_eqSc]
    exact hx.tcb
  unfold schedcontext.unbind_all_tcbs
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  rw [ht]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  exact ⟨trivial, schedContextUnbindAllTcbs_noneA hk hnone, H, MFrA.refl Z m s σ⟩

end

end Fl4ProofsA64.P3.Sched

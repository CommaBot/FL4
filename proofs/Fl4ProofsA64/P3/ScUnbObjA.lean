/-
P3 (AArch64): SchedContext UnbindObject, successful local thread arm.
Ports the thread branch of x86 `ScDecodeSc.unbind_tcb_invoke`.
The abstract decoder reads a related thread cap. The execution lemma starts
after the caller restart and uses the existing TCB-unbind relation.
-/
import Fl4ProofsA64.P3.ScUnbAllA
import Fl4ProofsA64.P3.LookupA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section Spec
open Fl4SpecA64 Fl4Spec

theorem decodeUnbindObject_threadA {σ : State Unit} {sc t : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap sc = some (.schedContext x n)) (ht : x.scTcb = some t) (hcur : t ≠ σ.curThread)
    (rest : List Cap) :
    (decodeSchedContextUnbindObject (Z := Unit) sc (.threadCap t :: rest)).run σ =
      ({(.ok (.invokeSchedContextUnbindObject sc (.threadCap t)), σ)}, False) := by
  unfold decodeSchedContextUnbindObject
  simp only [List.length_cons, Nat.succ_ne_zero, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA,
    List.head?_cons, the_someA]
  rw [run_bind_okA (run_liftEA (getScTcb_eqSc hk))]
  rw [ht]
  simp only [ne_eq, not_true_eq_false, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA]
  have hget : NonDet.gets (fun s : State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
  rw [run_bind_okA (run_liftEA hget)]
  simp [NonDetE.whenE, hcur, NonDetE.returnOk]

end Spec

theorem sc_unbind_object_threadA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {sc t : U64} (hsc : sc ∈ Z.C) (h0 : sc ≠ 0#u64) (ht : t ∈ Z.T) (hb : L.mem s (scTcbA sc) = t)
    (hs : L.mem s (scA t) = sc) (hon : L.mem s (affA t) = L.cpu s) :
    schedcontext.unbind_tcb st s sc ⦃ s' => ∃ σ' Q' R',
      Fl4SpecA64.invokeSchedContext (Z := Unit)
        (.invokeSchedContextUnbindObject (scNameA m sc) (.threadCap (specPtr t))) σ = ({([], σ')}, False) ∧
      SchedSRA st { Z with Q := Q', R := R' } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  refine WP.spec_mono (sc_unbind_tcb_localA H hst hsc h0 ht hb hs hon) ?_
  rintro s' ⟨σ', Q', R', hu, H', F⟩
  refine ⟨σ', Q', R', ?_, H', F⟩
  change (do
    Fl4SpecA64.schedContextUnbindTcb (Z := Unit) (scNameA m sc)
    pure ([] : List Fl4SpecA64.Data)) σ = _
  rw [nd_bind_oneSc hu]
  rfl

end

end Fl4ProofsA64.P3.Sched

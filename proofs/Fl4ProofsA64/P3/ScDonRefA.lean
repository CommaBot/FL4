/-
P3 (aarch64, A64-P3-MCS gen 5): **the donation step of `maybe_donate_sched_context`, local case** (ruling 23:14Z
gen-5 item 3, first part; x86 `P3/ScDonateRef`'s `donSt` / `donate_refines`, the program and spec computations).

* **`donate_localA`**: FL4's `schedcontext::donate sc t` of an SC bound to no TCB (`SC.TCB = 0`) writes the SC's
  `TCB` word and `t`'s `SC` word and nothing else when `t`'s affinity is the SC's core after the writes (`hmig`:
  `migrate_tcb` is the zero-side-effect no-op of `smp.rs:14–15`, ruling 23:14Z item 1).
* **`donStA`** / **`donate_specA`** (x86 `donSt`, the spec half of `donate_refines`): l4v `sched_context_donate` of
  an SC bound to no TCB has the single outcome binding the SC and the thread.
* `threadSet_eqSc`, `set_sc_specSc`, `set_tcb_specSc`: accessors.

The relation after the donation and `sched_context_resume` (x86 `ScResume`, `ScRelease`'s `postpone`) is gen 6:
`SchedSRA.rd` does not hold between the two steps (the donated SC may be unreleased until `resume` postpones it).

No named premise. Hypotheses: `htw0` (the case selector: the SC is bound to no TCB), `hmig` (the local case).
-/
import Fl4ProofsA64.P3.ScTailA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section Spec
open Fl4SpecA64
variable {σ : State Unit}

theorem threadSet_eqSc {t : ObjRef} {x : Tcb} (f : Tcb → Tcb) (hk : σ.kheap t = some (.tcb x)) :
    threadSet (Z := Unit) f t σ = ({((), updKSc σ t (.tcb (f x)))}, False) := by
  unfold threadSet
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) by
    simp [Fl4Spec.NonDet.getsThe, getTcb, readObject, hk, Fl4Spec.NonDet.assertOpt]; rfl)]
  exact setObject_eqSc hk rfl

/-- The spec's state after `sched_context_donate` of an SC bound to no TCB (x86 `donSt`). -/
def donStA (σ : State Unit) (sc t : ObjRef) (xs : SchedContext) (ns : Nat) (xt : Tcb) : State Unit :=
  updKSc (updKSc σ sc (.schedContext { xs with scTcb := some t } ns)) t (.tcb { xt with tcbSchedContext := some sc })

/-- **`sched_context_donate` of an SC bound to no TCB** (x86 `donate_refines`, spec half). -/
theorem donate_specA {sc t : ObjRef} {xs : SchedContext} {ns : Nat} {xt : Tcb}
    (hks : σ.kheap sc = some (.schedContext xs ns)) (hkt : σ.kheap t = some (.tcb xt)) (h0 : xs.scTcb = none) :
    schedContextDonate (Z := Unit) sc t σ = ({((), donStA σ sc t xs ns xt)}, False) := by
  have hst : sc ≠ t := by intro e; rw [e, hkt] at hks; cases hks
  have hg : getScObjRef (Z := Unit) SchedContext.scTcb sc σ = ({(xs.scTcb, σ)}, False) := by
    unfold getScObjRef; rw [nd_bind_oneSc (getSchedContext_eqA hks)]; rfl
  have hkt1 : (updKSc σ sc (.schedContext { xs with scTcb := some t } ns)).kheap t = some (.tcb xt) := by
    simp [updKSc, Ne.symm hst, hkt]
  unfold schedContextDonate
  rw [nd_bind_oneSc hg, h0]
  simp only [Fl4Spec.NonDet.when, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.pure (σ := State Unit) () σ = ({((), σ)}, False) from rfl)]
  show (updateSchedContext sc _ >>= _) σ = _
  rw [nd_bind_oneSc (updateSchedContext_eqA hks _)]
  rw [show scTcbUpdate (fun _ => some t) xs = { xs with scTcb := some t } from rfl]
  show threadSet _ t _ = _
  rw [threadSet_eqSc _ hkt1]
  rfl

end Spec

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem set_sc_specSc (s : S) (t : obj.Tcb) (v : U64) :
    obj.Tcb.set_sc st t s v ⦃ s' => s' = L.wr s (scA t) v ⦄ := by
  unfold obj.Tcb.set_sc; step*; simp_all [scA]

theorem set_tcb_specSc (s : S) (sc : obj.Sc) (v : U64) :
    obj.Sc.set_tcb st sc s v ⦃ s' => s' = L.wr s (scTcbA sc) v ⦄ := by
  unfold obj.Sc.set_tcb; step*; simp_all [scTcbA]

/-- **`donate` of an SC bound to no TCB, local case** (module docstring; x86 `donate_refines`, program half). -/
theorem donate_localA (s : S) (a : A) (sc t : U64) (htw0 : L.mem s (scTcbA sc) = 0#u64)
    (hmig : L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (affA t) =
      L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (scCoreA sc)) :
    schedcontext.donate st ar s a sc t ⦃ r => r = (L.wr (L.wr s (scTcbA sc) t) (scA t) sc, a) ⦄ := by
  unfold schedcontext.donate
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  rw [htw0]
  refine WP.spec_bind (obj.Tcb.is_null.spec _) ?_
  rintro b rfl
  simp only [eq_self_iff_true, decide_true, ↓reduceIte, bind_ok]
  refine WP.spec_bind (set_tcb_specSc s sc t) ?_
  rintro s2 rfl
  refine WP.spec_bind (set_sc_specSc _ t sc) ?_
  rintro s3 rfl
  refine WP.spec_bind (obj.Sc.cpu.spec _ sc) ?_
  rintro cpu rfl
  unfold smp.migrate_tcb
  refine WP.spec_bind (obj.Tcb.affinity.spec _ t) ?_
  rintro i rfl
  rw [hmig]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]

end

end

end Fl4ProofsA64.P3.Sched

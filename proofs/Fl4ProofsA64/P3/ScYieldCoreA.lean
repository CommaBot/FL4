/-
P3 (AArch64): the core guard in FL4's YieldTo.
Where the SC is on another core, FL4 requeues its TCB and returns immediately.
The ported l4v `schedContextYieldTo` has a priority test at this point and no
core guard. The x86 proof `ScJointYield` uses the single-core relation.
-/
import Fl4ProofsA64.P3.ScDonA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

/-- The schedulable remote-core case returns false before reading either priority. -/
theorem yield_switches_remoteA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (s : S) (sc ct : U64) (h : sched.is_schedulable st s (L.mem s (scTcbA sc)) = ok true)
    (hcore : L.mem s (scCoreA sc) ≠ L.cpu s) :
    schedcontext.yield_switches st s sc ct = (do
      let s1 ← sched.dequeue st s (L.mem s (scTcbA sc))
      let s2 ← sched.enqueue st s1 (L.mem s (scTcbA sc))
      ok (false, s2)) := by
  unfold schedcontext.yield_switches
  rw [eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s sc), bind_ok, h, bind_ok]
  simp only [↓reduceIte]
  rw [eq_of_spec_fd (obj.Sc.cpu.spec (L := L) s sc), bind_ok, L.cur_cpu_eq s, bind_ok]
  rw [if_pos (bne_iff_ne.2 hcore)]

noncomputable section
open Fl4SpecA64 Fl4Spec

/-- With no previous yielder, a completed resume and a schedulable target
of at least the current priority, the l4v branch installs the yield pair.
No affinity is tested in this branch. -/
theorem schedContextYieldTo_waitA {σ σ' : State Unit} {sc t : ObjRef} {x x' : SchedContext} {n n' : Nat}
    (hk : σ.kheap sc = some (.schedContext x n)) (hy : x.scYieldFrom = none)
    (hr : schedContextResume (Z := Unit) sc σ = ({((), σ')}, False))
    (hk' : σ'.kheap sc = some (.schedContext x' n')) (hb : x'.scTcb = some t)
    (hready : schedulable t σ' = true) {xt xc : Tcb}
    (hkt : σ'.kheap t = some (.tcb xt)) (hkc : σ'.kheap σ'.curThread = some (.tcb xc))
    (hprio : ¬ xt.tcbPriority < xc.tcbPriority) :
    schedContextYieldTo (Z := Unit) sc σ = (do
      setTcbObjRef tcbYieldToUpdate σ'.curThread (some sc)
      setScObjRef scYieldFromUpdate sc (some σ'.curThread)
      tcbSchedAction tcbSchedDequeue t
      tcbSchedAction tcbSchedEnqueue σ'.curThread
      tcbSchedAction tcbSchedEnqueue t
      rescheduleRequired
      pure ([] : List Data)) σ' := by
  have hf : getScObjRef (Z := Unit) SchedContext.scYieldFrom sc σ = ({(none, σ)}, False) := by
    unfold getScObjRef
    rw [nd_bind_oneSc (getSchedContext_eqA hk), hy]
    rfl
  unfold schedContextYieldTo
  rw [nd_bind_oneSc hf, NonDet.when, if_neg (by simp)]
  rw [nd_bind_oneSc (show NonDet.pure (σ := State Unit) () σ = ({((), σ)}, False) from rfl),
    nd_bind_oneSc hr]
  rw [nd_bind_assocSc, nd_bind_oneSc (getScTcb_eqSc hk'), hb, nd_bind_assocSc]
  have ha : NonDet.assertOpt (σ := State Unit) (some t) σ' = ({(t, σ')}, False) := rfl
  rw [nd_bind_oneSc ha, nd_bind_assocSc, nd_gets_bindSc, if_pos hready]
  repeat rw [nd_bind_assocSc]
  rw [nd_gets_bindSc, nd_bind_assocSc, nd_bind_oneSc (threadGet_eqSc _ hkt),
    nd_bind_assocSc, nd_bind_oneSc (threadGet_eqSc _ hkc), if_neg hprio]
  have assoc {α β γ : Type} (f : NonDet (State Unit) α) (g : α → NonDet (State Unit) β)
      (h : β → NonDet (State Unit) γ) : (f >>= g) >>= h = f >>= fun x => g x >>= h :=
    funext (nd_bind_assocSc f g h)
  have pureBind {α β : Type} (x : α) (f : α → NonDet (State Unit) β) : (pure x >>= f) = f x :=
    funext (nd_pure_bindSc x f)
  simp only [assoc, pureBind, Bool.false_eq_true, ↓reduceIte]

end

end Fl4ProofsA64.P3.Sched

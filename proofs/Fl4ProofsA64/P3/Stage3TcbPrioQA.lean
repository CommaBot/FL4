/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **TCB SetPriority of a runnable thread that is queued or current**
(arm 4): FL4's `set_priority` is `dequeue; set_prio; enqueue; reschedule_required` and the spec's `setPriority` is
`tcbSchedDequeue; thread_set_priority; tcbSchedEnqueue; reschedule_required`.

* **`setPriority_queuedA`**: the concrete equation (the three runnable state words, queued or current).
* **`setPriority_queuedSpecA`**: the spec equation, and `fl4InvokeTcb` of a `threadControlSched` priority.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioPlainA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem setPriority_queuedA {s sd se sr : S} {t p : U64} {y : Tcb}
    (hSt : (L.mem s (stA t)).val = tsCodeA y.tcbState) (hrun : runnable y.tcbState = true)
    (hqc : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 ∨ t = L.curW s)
    (ed : sched.dequeue st s t = ok sd) (ee : sched.enqueue st (L.wr sd (prioA t) p) t = ok se)
    (er : sched.reschedule_required st se = ok sr) : sched.set_priority st s t p = ok sr := by
  have hw : (L.mem s (stA t)) = sched.TS_RUNNING ∨ (L.mem s (stA t)) = sched.TS_RESTART ∨
      (L.mem s (stA t)) = sched.TS_RUNNING_VM := by
    revert hSt hrun
    cases hs : y.tcbState with
    | running => intro hSt _; exact Or.inl (UScalar.eq_of_val_eq (by simpa [tsCodeA, sched.TS_RUNNING] using hSt))
    | restart => intro hSt _; exact Or.inr (Or.inl (UScalar.eq_of_val_eq (by simpa [tsCodeA, sched.TS_RESTART] using hSt)))
    | ext e => cases e; intro hSt _; exact Or.inr (Or.inr (UScalar.eq_of_val_eq (by simpa [tsCodeA, sched.TS_RUNNING_VM] using hSt)))
    | _ => intro _ h; simp [runnable] at h
  have hsp : obj.Tcb.set_prio st t sd p = ok (L.wr sd (prioA t) p) := eq_of_spec_fd (obj.Tcb.set_prio.spec sd t p)
  have hq : sched.queued st s t = ok (decide ((L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64)) :=
    eq_of_spec_fd (Fl4ProofsA64.P1.sched.queued.spec (L := L) s t)
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have key : (do
      let b ← sched.queued st s t
      if b then do
        let s1 ← sched.dequeue st s t
        let s2 ← obj.Tcb.set_prio st t s1 p
        let s3 ← sched.enqueue st s2 t
        sched.reschedule_required st s3
      else do
        let t1 ← sched.cur_thread st s
        let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t1
        if b1 then do
          let s1 ← sched.dequeue st s t
          let s2 ← obj.Tcb.set_prio st t s1 p
          let s3 ← sched.enqueue st s2 t
          sched.reschedule_required st s3
        else obj.Tcb.set_prio st t s p) = ok sr := by
    rw [hq, bind_ok]
    by_cases h : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64
    · rw [if_pos (decide_eq_true h)]
      simp only [ed, hsp, ee, er, bind_ok]
    · have hc : t = L.curW s := hqc.resolve_left h
      have hne : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t (L.curW s) = ok true := by
        unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; simp [hc]
      rw [if_neg (by simp [h]), hct, bind_ok, hne, bind_ok, if_pos rfl]
      simp only [ed, hsp, ee, er, bind_ok]
  rw [sched.set_priority, eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.state.spec s t), bind_ok]
  rcases hw with h | h | h <;> rw [h] <;>
    simp (config := {decide := true}) only [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM,
      sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_NTFN, ite_false, ite_true] <;>
    exact key

end

/-- The spec's `set_priority` of a runnable thread that is queued or current. -/
theorem setPriority_queuedSpecA {σ σd σp σe σr : State Unit} {t : ObjRef} {x : Tcb} (prio : Priority)
    (hk : σ.kheap t = some (.tcb x)) (hrun : runnable x.tcbState = true)
    (hqc : t ∈ σ.readyQueues x.tcbDomain x.tcbPriority ∨ t = σ.curThread)
    (d : tcbSchedAction (Z := Unit) tcbSchedDequeue t σ = ({((), σd)}, False))
    (kd : σd.kheap = σ.kheap)
    (hp : σp = updKSc σd t (.tcb {x with tcbPriority := prio}))
    (e : tcbSchedAction (Z := Unit) tcbSchedEnqueue t σp = ({((), σe)}, False))
    (r : rescheduleRequired (Z := Unit) σe = ({((), σr)}, False)) :
    setPriority t prio σ = ({((), σr)}, False) := by
  have hGet := Notif.getThreadState_eq hk
  have hd : threadGet (Z := Unit) Tcb.tcbDomain t σ = ({(x.tcbDomain, σ)}, False) := threadGet_eqSc _ hk
  have hpr : threadGet (Z := Unit) Tcb.tcbPriority t σ = ({(x.tcbPriority, σ)}, False) := threadGet_eqSc _ hk
  have hkd : σd.kheap t = some (.tcb x) := by rw [kd]; exact hk
  have hSet : threadSetPriority (Z := Unit) t prio σd = ({((), σp)}, False) := by
    rw [hp]; exact threadSet_eqSc (fun y => {y with tcbPriority := prio}) hkd
  unfold setPriority
  rw [nd_bind_oneSc hGet, if_pos hrun, nd_bind_oneSc hd, nd_bind_oneSc hpr,
    nd_bind_oneSc (show getTcbQueue (Z := Unit) x.tcbDomain x.tcbPriority σ =
      ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) from by
        unfold getTcbQueue
        exact nd_bind_oneSc (m := Fl4Spec.NonDet.gets _) rfl _),
    nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ =
      ({(σ.curThread, σ)}, False) from rfl), if_pos hqc, nd_bind_oneSc d, nd_bind_oneSc hSet, nd_bind_oneSc e]
  exact r

/-- `fl4InvokeTcb` of a `threadControlSched` priority change is `set_priority`. -/
theorem fl4InvokeTcb_setPriorityA {σ σr : State Unit} {t auth : ObjRef} {slot : CslotPtr} (prio : Priority)
    (hSet : setPriority t prio σ = ({((), σr)}, False)) :
    (fl4InvokeTcb (.threadControlSched t slot none none (some (prio, auth)) none)).run σ =
      ({(.ok [], σr)}, False) := by
  simp only [fl4InvokeTcb, fl4InstallTcbCap, Fl4Spec.NonDet.maybeM]
  rw [run_bind_okD (run_returnOkD () σ),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl),
    run_bind_okD (run_liftE_stD hSet),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl)]
  rfl

end

end Fl4ProofsA64.P3

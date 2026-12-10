import Fl4ProofsA64.P1.S1aActIdleTmz

/-!
P1 (aarch64, Wave 33 slot 2): **`NoVm` ("no thread is in `TS_RUNNING_VM`") through `set_thread_state`.**

* **`NoVm.wrState`**: writing a thread's `STATE` word to a value other than `TS_RUNNING_VM` keeps `NoVm`.
* **`sched.set_action.noVm`**, **`sched.schedule_tcb.noVm`**, **`sched.set_thread_state.noVm`**: `set_thread_state` (a `STATE` write, then `schedule_tcb`'s `set_action`) to a
  value other than `TS_RUNNING_VM` keeps `NoVm`.

Named premises: none. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}

/-- **Writing a `STATE` word to a value other than `TS_RUNNING_VM` keeps `NoVm`.** -/
theorem NoVm.wrState {s : S} {t v : U64} (hT : TcbPlaced T) (ht : t ∈ T) (hv : v ≠ sched.TS_RUNNING_VM)
    (h : NoVm st T s) : NoVm st T (L.wr s (stA t) v) := fun y hy => by
  have alt : Aligned (stA t) := by rw [stA_eq]; exact field_aligned (hT t ht) (by simp) (by simp)
  have aly : Aligned (stA y) := by rw [stA_eq]; exact field_aligned (hT y hy) (by simp) (by simp)
  by_cases e : y = t
  · subst e; rw [L.mem_wr_same aly]; exact hv
  · have ne : stA t ≠ stA y := fun e' => e (by
      have := congrArg UScalar.val e'
      rw [stA_eq, stA_eq, tcb_wadd_val (hT t ht) (by simp), tcb_wadd_val (hT y hy) (by simp)] at this
      exact UScalar.eq_of_val_eq (by omega : y.val = t.val))
    rw [L.mem_wr_ne alt aly (fun e' => ne (UScalar.eq_of_val_eq e'))]
    exact h y hy

/-- **`set_action` keeps `NoVm`.** -/
theorem sched.set_action.noVm (s : S) (v : U64) (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hv : NoVm st T s) :
    sched.set_action st s v ⦃ s' => NoVm st T s' ⦄ :=
  WP.spec_mono (sched.set_action.spec s v) fun s' e => by
    subst e
    exact NoVm.ofWrites hT (writesIn_wr (nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val])))
      (fun y hy e => node_ne_field hN (by rw [act_val]; omega) hy (hT y hy) (K := 3328#u64) (by simp)
        (by rw [stA_eq] at e; exact e.symm)) hv

/-- **`schedule_tcb` keeps `NoVm`** (its only write is `set_action`). -/
theorem sched.schedule_tcb.noVm (s : S) (t : obj.Tcb) (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s))
    (hv : NoVm st T s) : sched.schedule_tcb st s t ⦃ s' => NoVm st T s' ⦄ := by
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, e1⟩
  step with tcb_eq.blk as ⟨b, eb⟩
  split
  · step with sched.action.spec as ⟨i, ei⟩
    split
    · step with sched.is_schedulable.spec' as ⟨b1, eb1⟩
      split
      · exact (WP.spec_ok _).2 hv
      · exact sched.set_action.noVm s _ hT hN hv
    · exact (WP.spec_ok _).2 hv
  · exact (WP.spec_ok _).2 hv

/-- **`set_thread_state` to a value other than `TS_RUNNING_VM` keeps `NoVm`.** -/
theorem sched.set_thread_state.noVm {X : Set U64} (s : S) (t : obj.Tcb) (v : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hv : v ≠ sched.TS_RUNNING_VM) (hn : NoVm st T s) :
    sched.set_thread_state st s t v ⦃ s' => NoVm st T s' ⦄ := by
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) fun s1 e1 => ?_
  subst e1
  have hN : NodePlaced st T s (L.cpu s) := h.nodes _ h.cur
  have n1 : NoVm st T (L.wr s (stA t) v) := NoVm.wrState h.tcbs ht hv hn
  exact sched.schedule_tcb.noVm _ t h.tcbs (by rw [LawfulStore.cpu_wr]; exact hN.ksb (L.ksb_wr _ _ _)) n1

end
end Fl4ProofsA64.P1

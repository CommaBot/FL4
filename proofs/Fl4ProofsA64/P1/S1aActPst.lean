import Fl4ProofsA64.P1.S1aActPrim2

/-!
P1 (aarch64, A64-P1 Wave-26 slot 4): **`SchedAct` through `possible_switch_to`, with the weaker side condition**.

`sched.possible_switch_to.schedAct` (`S1aActPrim2`) asks `cur ≠ t`. The wake-up paths only have it at the resume action with a
non-idle current thread (that is where `SchedAct` speaks about the current thread): after an earlier `reschedule_required` the current
thread may itself sit in the release queue and be the one released.

* **`sched.possible_switch_to.schedAct'`**: `cur ≠ t` is asked only when `action = 0` and `idle ≠ cur`.
* **`pst_side_of_ne`**: the old premise `cur ≠ t` implies the new one.

Cases at `cur = t`: at `action = 0` the premise makes `cur` the idle thread, which `possible_switch_to` keeps (`.sch`), so the conclusion
holds vacuously. At `action ≠ 0` the three branches leave a nonzero action.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64}

/-- The premise of `sched.possible_switch_to.schedAct` implies that of `.schedAct'`. -/
theorem pst_side_of_ne {s : S} {t : U64} (hne : L.curW s ≠ t) :
    L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → L.curW s ≠ t :=
  fun _ _ => hne

/-- **`possible_switch_to` keeps `SchedAct`**; the woken thread need differ from the current one only at the resume action with a
non-idle current thread. -/
theorem sched.possible_switch_to.schedAct' (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hrun : Runnable (L.mem s (stA t))) (hta : L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Ac)
    (hs : SchedAct st s) (hne : L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → L.curW s ≠ t) :
    sched.possible_switch_to st s t ⦃ s' => SchedAct st s' ⦄ := by
  by_cases hc : L.curW s = t
  swap
  · exact sched.possible_switch_to.schedAct s t Q R h hB hS ht hrun hta hs hc
  by_cases ha : L.actionW s = 0#u64
  · refine WP.spec_mono (sched.possible_switch_to.sch s t Q R h hB hS ht hrun hta) fun s' h' => ?_
    intro _ hn
    rw [h'.1.fr.idle, h'.2.1] at hn
    exact absurd hc (hne ha hn)
  unfold sched.possible_switch_to
  step with obj.Tcb.sc.spec as ⟨i, i_post⟩
  split
  · exact (WP.spec_ok _).2 hs
  rename_i hi0
  have hbd : L.mem s (scA t) ≠ 0#u64 := by rw [← i_post]; exact hi0
  step with sched.in_release_queue.spec as ⟨b, b_post⟩
  split
  · exact (WP.spec_ok _).2 hs
  rename_i hb
  have hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 :=
    not_not.1 (fun hc => hb (by rw [b_post]; exact decide_eq_true hc))
  unfold sched.cur_domain
  step with obj.ks_get.spec as ⟨i1, _⟩
  step with obj.Tcb.domain.spec as ⟨i2, _⟩
  split
  · exact sched.enqueue.schedAct s t Q R h hS ht hs (fun _ => ha)
  step with obj.Tcb.affinity.spec as ⟨i3, _⟩
  step with LawfulStore.cur_cpu_spec as ⟨i4, _⟩
  split
  · exact sched.enqueue.schedAct s t Q R h hS ht hs (fun _ => ha)
  step with sched.action.spec as ⟨i5, _⟩
  split
  · refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s Q R h hB hS)
      (sched.reschedule_required.schedAct s Q R h hB hS)) ?_
    rintro s1 ⟨⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, ea1, -, -⟩, hs1⟩
    exact sched.enqueue.schedAct s1 t Q1 R1 h1 (hS.fr f1) ht hs1 (fun _ => by rw [ea1]; decide)
  · refine WP.spec_mono (sched.set_action.sch s t Q R h hB hS (Or.inr (Or.inr ht))
      (fun _ => ⟨hrun, fun c hc => h.notR ht hr0 hc⟩) (fun _ => hbd)
      (fun e => absurd (e ▸ ht) (notT_small h.tcbs (by simp))) (fun _ => hta hbd)) fun s' h' => ?_
    intro h0
    have e0 : t = 0#u64 := h'.2.1.symm.trans h0
    rw [e0] at ht
    exact absurd ht (notT_small h.tcbs (by simp))

end

end Fl4ProofsA64.P1

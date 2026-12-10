import Fl4ProofsA64.P1.S1aActIdlePrim2
import Fl4ProofsA64.P1.QueueSwitch

/-!
P1 (aarch64, Wave 32 slot 2): **`IdleInv` through `release_enqueue`, `postpone`, `possible_switch_to`, `switch_to_thread` and a write outside every object** (fourth leaf
of the idle invariant's price; the analogue of `S1aActPrim2`).

* **`IdleInv.wrOut`**: a write of a word outside every TCB and node (`OutsideObjs`: `Ω` words, the SC objects, the endpoints, the kernel-state block below the nodes)
  keeps `IdleInv`; so does every step whose footprint is such words.
* **`sched.release_enqueue.idleInv`**, **`sched.postpone.idleInv`** (`dequeue`; `release_enqueue`; `set_reprogram_on`), **`sched.possible_switch_to.idleInv`** (its three
  branches are `enqueue t`, `reschedule_required; enqueue t`, `set_action t`): for `t ≠ idle` (for `possible_switch_to`: `t` runnable, which gives it by `IdleInv`).
* **`sched.switch_to_thread.idleInv0`**: `dequeue t`, then the `CUR_THREAD` write, for `t ≠ idle`: `IdleInv0` is kept; `IdleCsc` is the business of `schedule`'s
  `switch_sched_context` (S1aActIdleInv).

**Not here** (needs `QueueSchedule`'s `sched.schedule.midF` made predicate-parametric, a middle-file change): `sched.schedule` as a whole; `awaken` (`timer::fire`:
the idle thread must not be in a timer tree), `choose_thread` / `next_domain`.
No premise besides `t ≠ idle`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
variable {A : Type _} {ar : machine.Arch A}

/-- **A write outside every TCB and every node keeps `IdleInv`** (module docstring). -/
theorem IdleInv.wrOut {s : S} {b v : U64} (hT : TcbPlaced T) (hN : NodePlaced st T s (L.cpu s)) (hcs : L.cpu s ∈ Cs)
    (hidT : L.idleW s ∈ T) (hI : IdleInv st s) (hb : OutsideObjs st T Cs s b) : IdleInv st (L.wr s b v) := by
  have w := writesIn_wr (st := st) (s := s) (v := v) hb.1
  have hn : ∀ o : U64, o.val < 4288 → ¬ (L.nodeAt s (L.cpu s) o = b) := fun o ho e => by
    have hv := nodeAt_val hN ho
    rw [e] at hv
    rcases hb.2.2 _ hcs with h | h <;> omega
  have hf : ∀ K : U64, K.val < 4096 → ¬ (core.num.U64.wrapping_add (L.idleW s) K = b) := fun K hK e => by
    have hv := congrArg UScalar.val e
    rw [field_val (hT _ hidT) hK] at hv
    have := hb.2.1 _ hidT
    omega
  refine hI.of_writesIn w
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8])) (hn _ (by rw [idle8]; omega))
    (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0])) (hn _ (by rw [curth0]; omega))
    (nodeAt_aligned hN (by rw [curSc24]; omega) (by rw [curSc24])) (hn _ (by rw [curSc24]; omega))
    (by rw [stA_eq]; exact field_aligned (hT _ hidT) (by simp) (by simp)) (by rw [stA_eq]; exact hf _ (by simp))
    (field_aligned (hT _ hidT) (K := 3592#u64) (by simp) (by simp)) (hf 3592#u64 (by simp))
    (field_aligned (hT _ hidT) (K := 3464#u64) (by simp) (by simp)) (hf 3464#u64 (by simp))

/-- **`release_enqueue` keeps `IdleInv`** (for `t ≠ idle`). -/
theorem sched.release_enqueue.idleInv (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (hI : IdleInv st s) (hne : L.idleW s ≠ t) :
    sched.release_enqueue st s t ⦃ s' => IdleInv st s' ⦄ := by
  have hc := h.aff t ht
  refine WP.spec_mono (sched.release_enqueue.foot s t _ h.tcbs ht (h.notR ht hr0 hc) (h.nodes _ hc) (h.nodes _ h.cur)
    (h.release _ hc)) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ t :: R (L.mem s (affA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memTR hc hw
  exact IdleInv.qstep h hS hI hW hc ht prel hne hw

/-- **`postpone` keeps `IdleInv`** (`dequeue`; `release_enqueue`; `set_reprogram_on`), for the SC's thread other than the idle thread. -/
theorem sched.postpone.idleInv (s : S) (sc : obj.Sc) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : L.mem s (scTcbA sc) ∈ T)
    (hr0 : (L.mem s (inqA (L.mem s (scTcbA sc))) &&& sched.Q_RELEASE) = 0#u64)
    (hcore : OutsideObjs st T Cs s (scCoreA sc)) (hcs : L.mem s (scCoreA sc) ∈ Cs) (hI : IdleInv st s)
    (hne : L.idleW s ≠ L.mem s (scTcbA sc)) : sched.postpone st s sc ⦃ s' => IdleInv st s' ⦄ := by
  unfold sched.postpone
  step with obj.Sc.tcb.spec as ⟨t, t_post⟩
  subst t_post
  set t := L.mem s (scTcbA sc) with ht_def
  have hT := h.tcbs
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hN := h.nodes _ hc
  have hN' := h.nodes _ h.cur
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.dequeue.inv s t Q R h ht)
    (sched.dequeue.foot s t _ hT ht hp hN hN' ((h.ready _ hc).1.rel _ hp) (h.queued t ht).1))
    (sched.dequeue.idleInv s t Q R h hS ht hI hne)) ?_
  rintro s1 ⟨⟨h1, hw1, -⟩, hI1⟩
  have hW1 : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  obtain ⟨f1, -, ea1, ec1, ei1⟩ := qfoot_keep h hS hW1 hc ht p128 hw1
  have hS1 := hS.fr f1
  have core1 : L.mem s1 (scCoreA sc) = L.mem s (scCoreA sc) :=
    hw1.mem_eq hcore.1 (qfoot_out hT hW1 hN hN' ht hc h.cur hcore)
  have hr1 : (L.mem s1 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hcn
    exact h.notR ht hr0 (h1.aff t ht) ((h1.released t ht).1 hcn)
  have hT1 := h1.tcbs
  have hc1 := h1.aff t ht
  have hN1 := h1.nodes _ hc1
  have hN1' := h1.nodes _ h1.cur
  refine WP.spec_bind (WP.spec_and (sched.release_enqueue.foot s1 t _ hT1 ht (h1.notR ht hr1 hc1) hN1 hN1'
    (h1.release _ hc1))
    (sched.release_enqueue.idleInv s1 t _ R h1 hS1 ht hr1 hI1 (by rw [ei1]; exact hne))) ?_
  rintro s2 ⟨⟨hw2, -⟩, hI2⟩
  have hW2 : ∀ w ∈ t :: R (L.mem s1 (affA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h1.memTR hc1 hw
  obtain ⟨-, -, -, ec2, ei2⟩ := qfoot_keep h1 hS1 hW2 hc1 ht prel hw2
  have core2 : L.mem s2 (scCoreA sc) = L.mem s (scCoreA sc) :=
    (hw2.mem_eq hcore.1 (qfoot_out hT1 hW2 hN1 hN1' ht hc1 h1.cur (hcore.ksb hw1.1))).trans core1
  step with obj.Sc.cpu.spec as ⟨cpu, cpu_post⟩
  rw [core2] at cpu_post
  subst cpu_post
  have hksb : L.ksb s2 = L.ksb s := hw2.1.trans hw1.1
  have hN2 : NodePlaced st T s2 (L.mem s (scCoreA sc)) := (h.nodes _ hcs).ksb hksb
  have hN2' : NodePlaced st T s2 (L.cpu s2) := by
    rw [hw2.2.1, hw1.2.1]; exact (h.nodes _ h.cur).ksb hksb
  exact sched.set_reprogram_on.idleInv s2 _ hT hN2' hN2 (by rw [ei2, ei1]; exact h.idleT) hI2

/-- **`possible_switch_to` keeps `IdleInv`** for a runnable thread (hence not the idle thread). -/
theorem sched.possible_switch_to.idleInv (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hrun : Runnable (L.mem s (stA t))) (hta : L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Ac)
    (hI : IdleInv st s) : sched.possible_switch_to st s t ⦃ s' => IdleInv st s' ⦄ := by
  have hne : L.idleW s ≠ t := fun e => hI.1.1 (e ▸ hrun)
  unfold sched.possible_switch_to
  step with obj.Tcb.sc.spec as ⟨i, i_post⟩
  split
  · exact (WP.spec_ok _).2 hI
  rename_i hi0
  have hbd : L.mem s (scA t) ≠ 0#u64 := by rw [← i_post]; exact hi0
  step with sched.in_release_queue.spec as ⟨b, b_post⟩
  split
  · exact (WP.spec_ok _).2 hI
  rename_i hb
  have hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 :=
    not_not.1 (fun hc => hb (by rw [b_post]; exact decide_eq_true hc))
  unfold sched.cur_domain
  step with obj.ks_get.spec as ⟨i1, _⟩
  step with obj.Tcb.domain.spec as ⟨i2, _⟩
  split
  · exact sched.enqueue.idleInv s t Q R h hS ht hI hne
  step with obj.Tcb.affinity.spec as ⟨i3, _⟩
  step with LawfulStore.cur_cpu_spec as ⟨i4, _⟩
  split
  · exact sched.enqueue.idleInv s t Q R h hS ht hI hne
  step with sched.action.spec as ⟨i5, _⟩
  split
  · refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s Q R h hB hS)
      (sched.reschedule_required.idleInv s Q R h hB hS hI)) ?_
    rintro s1 ⟨⟨⟨⟨Q1, R1, h1⟩, hB1, f1⟩, -, ec1, k1⟩, hI1⟩
    exact sched.enqueue.idleInv s1 t Q1 R1 h1 (hS.fr f1) ht hI1 (by rw [f1.idle]; exact hne)
  · exact WP.spec_mono (sched.set_action.spec s t) fun s' e => by
      subst e
      exact IdleInv.wrNode h.tcbs (h.nodes _ h.cur) (h.nodes _ h.cur) h.idleT hI (by rw [act_val]; omega) (by rw [act_val])
        (fun _ => by rw [act_val]; omega)

/-- **`switch_to_thread t` keeps `IdleInv0`** (for `t ≠ idle`; the `CUR_THREAD` write may make `IdleCsc` fail only if `t` were the idle thread). -/
theorem sched.switch_to_thread.idleInv0 (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hI : IdleInv st s) (hne : L.idleW s ≠ t) :
    sched.switch_to_thread st ar s a t ⦃ s' _ => IdleInv0 st s' ⦄ := by
  unfold sched.switch_to_thread
  refine WP.spec_bind (set_vm_root_same hA s a t) ?_
  rintro ⟨s1, a1⟩ e
  simp only [WP.uncurry'_pair] at e
  subst e
  refine WP.spec_bind (WP.spec_and (sched.dequeue.sch s1 t Q R h hB hS ht) (sched.dequeue.idleInv s1 t Q R h hS ht hI hne)) ?_
  rintro s2 ⟨⟨⟨⟨Q2, R2, h2⟩, hB2, f2⟩, ea2, ec2⟩, hI2⟩
  refine WP.spec_bind (sched.set_cur_thread.spec s2 t) ?_
  rintro s3 e3
  simp only [WP.spec_ok, WP.uncurry'_pair]
  subst e3
  exact IdleInv0.wrCur h2.tcbs (h2.nodes _ h2.cur) h2.idleT hI2.1

end

end Fl4ProofsA64.P1

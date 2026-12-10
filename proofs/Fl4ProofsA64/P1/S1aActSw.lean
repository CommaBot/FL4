import Fl4ProofsA64.P1.S1aActPrim
import Fl4ProofsA64.P1.QueueSchedule

/-!
P1 (aarch64, A64-P1 Wave-25 slot 1): **`SchedAct` established by the steps that write `curW`** (the second leaf of the invariant's price,
after `S1aActPrim`).

* **`CurFacts`**: `SchedAct` without the `act = 0` guard (`SchedAct.ofFacts`), the shape a step that chooses a new current thread leaves.
* **`wr_node_keys`**: writing one word of the current core's node keeps every thread's `IN_QUEUES` and `STATE` word and every other node
  word. Consumed by `set_cur_thread` and `set_action`.
* **`sched.dequeue.clears`**: `dequeue t` clears `t`'s `Q_QUEUED` flag, keeps its `Q_RELEASE` flag and every other `IN_QUEUES` word.
* **`sched.switch_to_thread.curFacts`**: after `switch_to_thread t` the current thread is `t` and, if it is not idle, it is runnable and in
  neither queue; needs `t` runnable and out of the release queue before (what `actOK`/`runQ`/`excl` give). **No `SchedAct` is assumed.**
* **`sched.set_action.curFacts`**: `set_action v` keeps `CurFacts` and sets the action; at `v = 0` it yields `SchedAct`.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64} {A : Type _} {ar : machine.Arch A}

variable (st) in
/-- **`SchedAct` without the `act = 0` guard** (module docstring). -/
def CurFacts (s : S) : Prop :=
  L.idleW s ≠ L.curW s →
    Runnable (L.mem s (stA (L.curW s))) ∧ (L.mem s (inqA (L.curW s)) &&& sched.Q_QUEUED) = 0#u64 ∧
      (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64

theorem SchedAct.ofFacts {s : S} (h : CurFacts st s) : SchedAct st s := fun _ hn => h hn

/-- **Writing one word of the current core's node** (module docstring). -/
theorem wr_node_keys {X : Set U64} {s s' : S} {o v : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ho : o.val < 4288) (h8 : o.val % 8 = 0)
    (hs : s' = L.wr s (L.nodeAt s (L.cpu s) o) v) :
    (∀ y ∈ T, L.mem s' (inqA y) = L.mem s (inqA y)) ∧ (∀ y ∈ T, L.mem s' (stA y) = L.mem s (stA y)) ∧
      (∀ o2 : U64, o2.val < 4288 → o2.val % 8 = 0 → o2.val ≠ o.val →
        L.mem s' (L.nodeAt s' (L.cpu s') o2) = L.mem s (L.nodeAt s (L.cpu s) o2)) ∧
      L.mem s' (L.nodeAt s' (L.cpu s') o) = v := by
  subst hs
  have hT := h.tcbs
  have hN := h.nodes _ h.cur
  have al := nodeAt_aligned hN ho h8
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun o2 h2 h28 hne => ?_, ?_⟩
  · refine L.mem_wr_ne al (field_aligned (hT y hy) (K := 3592#u64) (by simp) (by simp)) fun e => ?_
    exact node_ne_field (K := 3592#u64) hN ho hy (hT y hy) (by simp) (UScalar.eq_of_val_eq e)
  · rw [stA_eq]
    refine L.mem_wr_ne al (field_aligned (hT y hy) (K := 3328#u64) (by simp) (by simp)) fun e => ?_
    exact node_ne_field (K := 3328#u64) hN ho hy (hT y hy) (by simp) (UScalar.eq_of_val_eq e)
  · rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    refine L.mem_wr_ne al (nodeAt_aligned hN h2 h28) fun e => ?_
    rw [nodeAt_val hN ho, nodeAt_val hN h2] at e
    omega
  · rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    exact L.mem_wr_same al

/-- **`set_action` keeps `CurFacts`** and sets the action. -/
theorem sched.set_action.curFacts {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (v : U64)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hs : CurFacts st s) :
    sched.set_action st s v ⦃ s' => CurFacts st s' ∧ L.actionW s' = v ⦄ := by
  refine WP.spec_mono (sched.set_action.spec s v) fun s' e => ?_
  obtain ⟨hi, hst, hn, hv⟩ := wr_node_keys h (o := layout.node.SCHED_ACTION) (by rw [act_val]; omega) (by rw [act_val]) e
  have ec : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; exact hn _ (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0, act_val]; omega)
  have ei : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW; exact hn _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8, act_val]; omega)
  refine ⟨fun hne => ?_, hv⟩
  rw [ei, ec] at hne
  rw [ec, hi _ (show L.curW s ∈ T from h.curT), hst _ (show L.curW s ∈ T from h.curT)]
  exact hs hne

/-- **`set_action 0` after `CurFacts` gives `SchedAct`.** -/
theorem sched.set_action.schedAct0 {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hs : CurFacts st s) :
    sched.set_action st s 0#u64 ⦃ s' => SchedAct st s' ⦄ :=
  WP.spec_mono (sched.set_action.curFacts s 0#u64 h hs) fun _ r => SchedAct.ofFacts r.1

/-- **`dequeue t` clears `t`'s `Q_QUEUED`, keeps its `Q_RELEASE` and every other `IN_QUEUES` word.** -/
theorem sched.dequeue.clears (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) :
    sched.dequeue st s t ⦃ s' => (∀ y ∈ T, L.mem s' (stA y) = L.mem s (stA y)) ∧ L.idleW s' = L.idleW s ∧
      (L.mem s' (inqA t) &&& sched.Q_QUEUED) = 0#u64 ∧
      (L.mem s' (inqA t) &&& sched.Q_RELEASE) = (L.mem s (inqA t) &&& sched.Q_RELEASE) ∧
      (∀ y ∈ T, y ≠ t → L.mem s' (inqA y) = L.mem s (inqA y)) ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.dequeue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (h.queued t ht).1) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  obtain ⟨f, hi, ea, ec, ei⟩ := qfoot_keep h hS hW hc ht p128 hw
  refine ⟨f.st, ei, ?_, ?_, hi⟩
  · rw [hinq]; split_ifs with e
    · exact andn_qq_qq _
    · exact not_not.1 e
  · rw [hinq]; split_ifs with e
    · exact andn_qq_qr _
    · rfl

/-- **After `switch_to_thread t` the current thread is `t`, and (if not idle) runnable and in no queue**, given that `t` was runnable and
out of the release queue. No `SchedAct` is assumed. -/
theorem sched.switch_to_thread.curFacts (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) (ht : t ∈ T)
    (hrun : Runnable (L.mem s (stA t))) (hnr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    sched.switch_to_thread st ar s a t ⦃ s' _ => CurFacts st s' ∧ L.curW s' = t ∧ L.idleW s' = L.idleW s ⦄ := by
  unfold sched.switch_to_thread
  refine WP.spec_bind (set_vm_root_same hA s a t) ?_
  rintro ⟨s1, a1⟩ e
  simp only [WP.uncurry'_pair] at e
  subst e
  refine WP.spec_bind (WP.spec_and (sched.dequeue.sch s1 t Q R h hB hS ht) (sched.dequeue.clears s1 t Q R h hS ht)) ?_
  rintro s2 ⟨⟨⟨⟨Q2, R2, h2⟩, hB2, f2⟩, ea2, ec2⟩, hst2, ei2, hq2, hr2, hi2⟩
  refine WP.spec_bind (sched.set_cur_thread.spec s2 t) ?_
  rintro s3 e3
  simp only [WP.spec_ok, WP.uncurry'_pair]
  obtain ⟨hi3, hst3, hn3, hv3⟩ := wr_node_keys h2 (o := layout.node.CUR_THREAD) (by rw [curth0]; omega) (by rw [curth0]) e3
  have ec : L.curW s3 = t := by unfold LawfulStore.curW; exact hv3
  have ei : L.idleW s3 = L.idleW s2 := by
    unfold LawfulStore.idleW; exact hn3 _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8, curth0]; omega)
  refine ⟨fun _ => ?_, ec, ei.trans ei2⟩
  rw [ec, hi3 _ ht, hst3 _ ht, hst2 _ ht, hr2, hnr]
  exact ⟨hrun, hq2, rfl⟩

end

end Fl4ProofsA64.P1

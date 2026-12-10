import Fl4ProofsA64.P1.S1aActIdleInv

/-!
P1 (aarch64, Wave 32 slot 2): **`IdleInv` through the queue primitives** (the second leaf of the idle invariant's price, after `S1aActIdleInv`; the
analogue of `S1aActPrim` for `SchedAct`).

* **`IdleInv.qstep`**: a queue operation on `t` (`qfoot_keep`'s footprint, which keeps `Fr`, the action, the current and the idle thread and every other
  thread's `IN_QUEUES` word) keeps `IdleInv` **when `t` is not the idle thread** (and the footprint's node offsets avoid `IDLE_SC`, 32).
* **`dequeue`, `release_remove`, `enqueue`, `append` keep `IdleInv`** for `t ≠ idle` (no other hypothesis than the primitive's own `.sch` lemma takes).

**The side condition `t ≠ idle`** is taken as a hypothesis everywhere. It follows from `IdleInv` itself where `t` is queued or runnable (the idle thread is
in no queue and not runnable, so a thread taken from a queue or one that is runnable is not idle), and from `BoundInv.idleNB` where `t` is blocked.
The table of where it comes from for the composite steps is in the report of the wave (S1aActIdleSrc).

No premise besides `t ≠ idle`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}

/-- **A queue operation on a thread other than the idle thread keeps `IdleInv`** (module docstring). -/
theorem IdleInv.qstep {X : Set U64} {s s' : S} {W : List U64} {c t : U64} {P : Nat → Prop}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hS : SgOK st Ω Sg s) (hI : IdleInv st s)
    (hW : ∀ w ∈ W, w ∈ T) (hc : c ∈ Cs) (ht : t ∈ T)
    (hP : ∀ o, P o → o ≠ 0 ∧ o ≠ 8 ∧ o ≠ 16 ∧ o ≠ 24 ∧ o ≠ 88 ∧ o ≠ 104 ∧ o ≠ 112) (hP32 : ∀ o, P o → o ≠ 32)
    (hne : L.idleW s ≠ t) (hw : WritesIn st s s' (L.QFoot s W c P t)) : IdleInv st s' := by
  obtain ⟨f, hi, ea, ec, ei⟩ := qfoot_keep h hS hW hc ht hP hw
  have hidT : L.idleW s ∈ T := h.idleT
  have n32 : L.mem s' (L.nodeA s' layout.node.IDLE_SC) = L.mem s (L.nodeA s layout.node.IDLE_SC) := by
    unfold LawfulStore.nodeA
    rw [hw.2.1]
    exact node_qfoot h.tcbs hW (h.nodes c hc) (h.nodes _ h.cur) ht hw (h.nodes _ h.cur) (by simp [layout.node.IDLE_SC])
      (by simp [layout.node.IDLE_SC]) (fun _ hpo => by have := hP32 _ hpo; simpa [layout.node.IDLE_SC] using this)
      (fun _ => by simp [layout.node.IDLE_SC])
  obtain ⟨⟨hr, hq, hrl, hn⟩, hcs⟩ := hI
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ei, f.st _ hidT]; exact hr
  · rw [ei, hi _ hidT hne]; exact hq
  · rw [ei, hi _ hidT hne]; exact hrl
  · rw [ei, f.sc _ hidT, n32]; exact hn
  · intro hid
    rw [ei, ec] at hid
    rw [f.csc, ei, f.sc _ hidT]
    exact hcs hid

theorem p32_128 : ∀ o : Nat, 136 ≤ o → o ≠ 32 := fun o h => by omega
theorem p32_rel : ∀ o : Nat, RelOffs o → o ≠ 32 := fun o h => by unfold RelOffs at h; omega

/-- **`dequeue` keeps `IdleInv`** (for `t ≠ idle`). -/
theorem sched.dequeue.idleInv (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hI : IdleInv st s) (hne : L.idleW s ≠ t) :
    sched.dequeue st s t ⦃ s' => IdleInv st s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.dequeue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (h.queued t ht).1) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  exact IdleInv.qstep h hS hI hW hc ht p128 p32_128 hne hw

/-- **`release_remove` keeps `IdleInv`** (for `t ≠ idle`). -/
theorem sched.release_remove.idleInv (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hI : IdleInv st s) (hne : L.idleW s ≠ t) :
    sched.release_remove st s t ⦃ s' => IdleInv st s' ⦄ := by
  have hc := h.aff t ht
  refine WP.spec_mono (sched.release_remove.foot s t _ h.tcbs ht (h.nodes _ hc) (h.nodes _ h.cur) (h.release _ hc)
    (h.released t ht).1) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ R (L.mem s (affA t)), w ∈ T := fun w hw => h.memTR hc hw
  exact IdleInv.qstep h hS hI hW hc ht prel p32_rel hne hw

/-- **`enqueue` keeps `IdleInv`** (for `t ≠ idle`). -/
theorem sched.enqueue.idleInv (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hI : IdleInv st s) (hne : L.idleW s ≠ t) :
    sched.enqueue st s t ⦃ s' => IdleInv st s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.enqueue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ ht h0 hc hp)) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ t :: Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memT hc hp hw
  exact IdleInv.qstep h hS hI hW hc ht p128 p32_128 hne hw

/-- **`append` keeps `IdleInv`** (for `t ≠ idle`). -/
theorem sched.append.idleInv (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hI : IdleInv st s) (hne : L.idleW s ≠ t) :
    sched.append st s t ⦃ s' => IdleInv st s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.append.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ ht h0 hc hp)) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ t :: Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memT hc hp hw
  exact IdleInv.qstep h hS hI hW hc ht p128 p32_128 hne hw

end

end Fl4ProofsA64.P1

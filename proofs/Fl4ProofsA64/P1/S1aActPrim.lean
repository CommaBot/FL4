import Fl4ProofsA64.P1.S1aActKey

/-!
P1 (aarch64, A64-P1 Wave-25 slot 1): **`SchedAct` through the scheduler primitives** (the first leaf of the invariant's price,
`S1aActKey`).

Each lemma has the form `SchedAct s → <primitive> ⦃ s' => SchedAct s' ⦄`, with the hypotheses the primitive's own `.sch` lemma
(`QueueSchedStep`) already takes, less the ones `SchedAct` does not need (`BoundInv`, SC facts):

* **`SchedAct.qstep`**: the common core. A queue operation on `t` keeps the state words of `T` (`Fr.st`), the action, the current and the
  idle thread, and every other thread's `IN_QUEUES` word; so `SchedAct` is kept unless `t` is the current thread, where the two flags of
  `t` are the case to settle.
* **`dequeue`, `release_remove`**: unconditional (the flag cleared is already clear when `SchedAct` speaks of the current thread).
* **`enqueue`, `append`**: need `cur = t → action ≠ 0` (the edge hypothesis; a caller must discharge it).
* **`reschedule_required`**: unconditional, the action becomes `1`.

**Not done here**: `possible_switch_to` (at `t = cur`, `action = 0` its first branch is `enqueue t` when
`domain t ≠ cur_domain ∨ affinity t ≠ cpu`; `SchedQueuesInvX` has `aff : affA t ∈ Cs` but neither `affA cur = cpu` nor a domain fact,
so the branch cannot be excluded: the invariant needs those two facts first), `release_enqueue`, `postpone`, `schedule_tcb`,
`set_thread_state`, `set_action`.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}

/-- **The common core** (module docstring). `hq` settles the current thread when it is the operated thread; it is given the old facts. -/
theorem SchedAct.qstep {s s' : S} {t : U64} (h : SchedAct st s) (hcT : L.curW s ∈ T) (f : Fr st T Sg s s')
    (hi : ∀ y ∈ T, y ≠ t → L.mem s' (inqA y) = L.mem s (inqA y)) (ea : L.actionW s' = L.actionW s)
    (ec : L.curW s' = L.curW s)
    (hq : L.curW s = t → L.actionW s = 0#u64 → L.idleW s ≠ L.curW s →
      (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 → (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 →
      (L.mem s' (inqA t) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s' (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    SchedAct st s' := by
  intro h0 hn
  rw [ea] at h0
  rw [f.idle, ec] at hn
  rw [ec]
  obtain ⟨hr, hq0, hr0⟩ := h h0 hn
  refine ⟨by rw [f.st _ hcT]; exact hr, ?_⟩
  by_cases e : L.curW s = t
  · have := hq e h0 hn (by rw [← e]; exact hq0) (by rw [← e]; exact hr0)
    rw [e]; exact this
  · rw [hi _ hcT e]; exact ⟨hq0, hr0⟩

/-- **`dequeue` keeps `SchedAct`.** -/
theorem sched.dequeue.schedAct (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hs : SchedAct st s) :
    sched.dequeue st s t ⦃ s' => SchedAct st s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.dequeue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (h.queued t ht).1) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  obtain ⟨f, hi, ea, ec, ei⟩ := qfoot_keep h hS hW hc ht p128 hw
  refine hs.qstep h.curT f hi ea ec fun e _ _ hq hr => ?_
  subst e
  rw [hinq, if_neg fun hc => hc hq]
  exact ⟨hq, hr⟩

/-- **`release_remove` keeps `SchedAct`.** -/
theorem sched.release_remove.schedAct (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hs : SchedAct st s) :
    sched.release_remove st s t ⦃ s' => SchedAct st s' ⦄ := by
  have hc := h.aff t ht
  refine WP.spec_mono (sched.release_remove.foot s t _ h.tcbs ht (h.nodes _ hc) (h.nodes _ h.cur) (h.release _ hc)
    (h.released t ht).1) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ R (L.mem s (affA t)), w ∈ T := fun w hw => h.memTR hc hw
  obtain ⟨f, hi, ea, ec, ei⟩ := qfoot_keep h hS hW hc ht prel hw
  refine hs.qstep h.curT f hi ea ec fun e _ _ hq hr => ?_
  subst e
  rw [hinq, if_neg fun hc => hc hr]
  exact ⟨hq, hr⟩

/-- **`enqueue` keeps `SchedAct`, if the operated thread is not current at the resume action.** -/
theorem sched.enqueue.schedAct (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hs : SchedAct st s)
    (hcur : L.curW s = t → L.actionW s ≠ 0#u64) :
    sched.enqueue st s t ⦃ s' => SchedAct st s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.enqueue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ ht h0 hc hp)) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ t :: Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memT hc hp hw
  obtain ⟨f, hi, ea, ec, ei⟩ := qfoot_keep h hS hW hc ht p128 hw
  exact hs.qstep h.curT f hi ea ec fun e h0 _ _ _ => absurd h0 (hcur e)

/-- **`append` keeps `SchedAct`, if the operated thread is not current at the resume action.** -/
theorem sched.append.schedAct (s : S) (t : obj.Tcb) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hS : SgOK st Ω Sg s) (ht : t ∈ T) (hs : SchedAct st s)
    (hcur : L.curW s = t → L.actionW s ≠ 0#u64) :
    sched.append st s t ⦃ s' => SchedAct st s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.append.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ ht h0 hc hp)) ?_
  rintro s' ⟨hw, hinq⟩
  have hW : ∀ w ∈ t :: Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memT hc hp hw
  obtain ⟨f, hi, ea, ec, ei⟩ := qfoot_keep h hS hW hc ht p128 hw
  exact hs.qstep h.curT f hi ea ec fun e h0 _ _ _ => absurd h0 (hcur e)

/-- **`reschedule_required` keeps `SchedAct`** (the action becomes `1`). -/
theorem sched.reschedule_required.schedAct (s : S) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    {Ac : Set U64} (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s) :
    sched.reschedule_required st s ⦃ s' => SchedAct st s' ⦄ :=
  WP.spec_mono (sched.reschedule_required.sch s Q R h hB hS) fun _ hr h0 _ => by
    rw [hr.2.1] at h0; exact absurd h0 (by decide)

end

end Fl4ProofsA64.P1

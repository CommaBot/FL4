import Fl4ProofsA64.P1.S1aActKey
import Fl4ProofsA64.P1.QueueBlock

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

**Also here**: `schedule_tcb` (given the two facts it is about to need) and `set_thread_state` (`wr_state_keys` + `schedule_tcb`).

**Not done here** (`S1aActPrim2`, slot 4): `possible_switch_to` (at `t = cur`, `action = 0` its first branch is `enqueue t` when
`domain t ≠ cur_domain ∨ affinity t ≠ cpu`; `SchedQueuesInvX` has `aff : affA t ∈ Cs` but neither `affA cur = cpu` nor a domain fact,
so the branch cannot be excluded: the invariant needs those two facts first), `release_enqueue`, `postpone`; also `set_action`.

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

/-- The action word after writing `SCHED_ACTION`. -/
theorem actionW_wr_act {s : S} {v : U64} (hN : NodePlaced st T s (L.cpu s)) :
    L.actionW (L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) v) = v := by
  unfold LawfulStore.actionW
  rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  exact L.mem_wr_same (nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val]))

/-- **`schedule_tcb` keeps `SchedAct`** from the two facts it is about to need: at the resume action the current thread's flags are
clear (`hq`), and it is runnable unless it is the operated thread (`hr`). The operated thread, if current, is either made `choose-new`
(the action leaves `0`) or is schedulable, hence runnable. -/
theorem sched.schedule_tcb.schedAct (s : S) (t : obj.Tcb) (hN : NodePlaced st T s (L.cpu s))
    (hq : L.actionW s = 0#u64 → L.idleW s ≠ L.curW s →
      (L.mem s (inqA (L.curW s)) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64)
    (hr : L.actionW s = 0#u64 → L.idleW s ≠ L.curW s → t ≠ L.curW s → Runnable (L.mem s (stA (L.curW s)))) :
    sched.schedule_tcb st s t ⦃ s' => SchedAct st s' ⦄ := by
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, e1⟩
  step with tcb_eq.blk as ⟨b, eb⟩
  have e1' : t1 = L.curW s := e1
  split
  · rename_i hbt
    have ht1 : t = t1 := of_decide_eq_true (by rw [← eb]; exact hbt)
    step with sched.action.spec as ⟨i, ei⟩
    split
    · step with sched.is_schedulable.spec' as ⟨b1, eb1⟩
      split
      · rename_i hb1
        refine (WP.spec_ok _).2 ?_
        intro h0 hn
        have hrun := (eb1 hb1).1
        exact ⟨by rw [ht1, e1'] at hrun; exact hrun, hq h0 hn⟩
      · refine WP.spec_mono (sched.set_action.spec s _) fun s' e => ?_
        subst e
        intro h0 _
        rw [actionW_wr_act hN, choose_val] at h0
        exact absurd h0 (by decide)
    · rename_i hne
      refine (WP.spec_ok _).2 ?_
      intro h0 _
      exact absurd (by simp [ei, h0, resume_val]) hne
  · rename_i hb
    refine (WP.spec_ok _).2 ?_
    intro h0 hn
    have hf : b = false := by simpa using hb
    have : t ≠ L.curW s := by
      intro e
      rw [hf, e1', e] at eb
      simp at eb
    exact ⟨hr h0 hn this, hq h0 hn⟩

/-- **Writing a thread's state word** keeps the action, the current and the idle thread, every `IN_QUEUES` word and every other
thread's state word. -/
theorem wr_state_keys {X : Set U64} {s : S} {t v : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) :
    L.actionW (L.wr s (stA t) v) = L.actionW s ∧ L.curW (L.wr s (stA t) v) = L.curW s ∧
      L.idleW (L.wr s (stA t) v) = L.idleW s ∧ (∀ y ∈ T, L.mem (L.wr s (stA t) v) (inqA y) = L.mem s (inqA y)) ∧
      (∀ y ∈ T, y ≠ t → L.mem (L.wr s (stA t) v) (stA y) = L.mem s (stA y)) ∧ L.mem (L.wr s (stA t) v) (stA t) = v := by
  have hT := h.tcbs
  have al : Aligned (stA t) := by rw [stA_eq]; exact field_aligned (hT t ht) (by simp) (by simp)
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s (stA t) v) (L.nodeAt (L.wr s (stA t) v) (L.cpu (L.wr s (stA t) v)) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    refine L.mem_wr_ne al (nodeAt_aligned (h.nodes _ h.cur) ho h8) fun e => ?_
    have := node_ne_field (K := 3328#u64) (h.nodes _ h.cur) ho ht (hT t ht) (by simp)
    rw [← stA_eq] at this
    exact this (UScalar.eq_of_val_eq e).symm
  refine ⟨?_, ?_, ?_, fun y hy => ?_, fun y hy hne => ?_, L.mem_wr_same al⟩
  · unfold LawfulStore.actionW; exact nd _ (by rw [act_val]; omega) (by rw [act_val])
  · unfold LawfulStore.curW; exact nd _ (by rw [curth0]; omega) (by rw [curth0])
  · unfold LawfulStore.idleW; exact nd _ (by rw [idle8]; omega) (by rw [idle8])
  · refine L.mem_wr_ne al (field_aligned (hT y hy) (K := 3592#u64) (by simp) (by simp)) fun e => ?_
    have := field_ne (K1 := 3328#u64) (K2 := 3592#u64) (hT t ht) (hT y hy) (by simp) (by simp) (fun _ => by simp)
    rw [← stA_eq] at this
    exact this (UScalar.eq_of_val_eq e)
  · refine L.mem_wr_ne al (by rw [stA_eq]; exact field_aligned (hT y hy) (by simp) (by simp)) fun e => ?_
    have := field_ne (K1 := 3328#u64) (K2 := 3328#u64) (hT t ht) (hT y hy) (by simp) (by simp) (fun e => absurd e.symm hne)
    rw [← stA_eq, ← stA_eq] at this
    exact this (UScalar.eq_of_val_eq e)

/-- **`set_thread_state` keeps `SchedAct`** (the state write, then `schedule_tcb`: a current thread made non-runnable leaves the
resume action). -/
theorem sched.set_thread_state.schedAct {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (t : obj.Tcb)
    (v : U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hs : SchedAct st s) :
    sched.set_thread_state st s t v ⦃ s' => SchedAct st s' ⦄ := by
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) fun s1 e1 => ?_
  subst e1
  obtain ⟨ea, ec, ei, hinq, hst, -⟩ := wr_state_keys h ht
  refine sched.schedule_tcb.schedAct _ t
    (by rw [LawfulStore.cpu_wr]; exact (h.nodes _ h.cur).ksb (L.ksb_wr _ _ _)) (fun h0 hn => ?_) (fun h0 hn htc => ?_)
  · rw [ea] at h0; rw [ei, ec] at hn; rw [ec, hinq _ (show L.curW s ∈ T from h.curT)]; exact (hs h0 hn).2
  · rw [ea] at h0; rw [ei, ec] at hn; rw [ec] at htc ⊢; rw [hst _ (show L.curW s ∈ T from h.curT) htc.symm]; exact (hs h0 hn).1

end

end Fl4ProofsA64.P1

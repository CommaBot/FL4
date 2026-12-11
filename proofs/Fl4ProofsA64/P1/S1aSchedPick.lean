import Fl4ProofsA64.P1.S1aActSw
import Fl4ProofsA64.P1.QueueChoose

/-!
P1 (aarch64, Wave 36 slot 5): **`choose_thread` picks the head of the best ready queue, with the explicit queues afterwards.**

`S1aActSw` (`choose_thread.curFacts`) says `CurFacts` and the queue invariant survive `choose_thread`; `choose_thread_pick` (`QueueChoose`) says which thread it reads. Neither says that the *current thread afterwards* is that thread, nor what the queues are.

* **`sched.switch_to_thread.invQ`**: `switch_to_thread t` leaves the queue invariant with the **explicit** queues (`t` erased from its queue if it was queued: `dequeue.inv`) and `curW = t`.
* **`sched.choose_thread.picks`**: with a non-empty L1 word, `choose_thread` makes `p`, the highest priority with a non-empty queue, `Q (cpu) p`'s head the current thread (`curW s' = (Q cpu p).headD 0`), keeps the idle thread and `CurFacts`, and the queue invariant holds, with the same release queues `R`, for `Q` updated at `(cpu, p)` by erasing the head.
* **`sched.choose_thread.via` / `.eq_switch`**: from a non-empty queue `p0` no lower queue beats, `choose_thread` *is* `switch_to_thread` of that queue's head (the equation, under `P0.ArchTotal`; `via` carries any postcondition).
* **`sched.choose_thread.picks_at`**: the same from any `p0` that holds a non-empty queue no lower queue beats (no L1 premise: the bitmap invariant gives it).

Premises: [P] `P0.ArchTotal`; the queue, bound-thread and `SgOK` invariants at `s`. Not covered: the idle branch (L1 word `0`), `NUM_DOMAINS > 1` (the extracted code is specialised). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

theorem spec_ex_pick {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) : ∃ v, m = ok v ∧ P v := by
  revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Ac : Set U64} {A : Type _} {ar : machine.Arch A}

/-- **`switch_to_thread` with the explicit queues** (module docstring). -/
theorem sched.switch_to_thread.invQ (hA : P0.ArchTotal ar) (s : S) (a : A) (t : obj.Tcb)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T) :
    sched.switch_to_thread st ar s a t ⦃ s' _ =>
      SchedQueuesInv st T Cs Ω H s'
        (if (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64
         then Function.update Q (L.mem s (affA t)) (Function.update (Q (L.mem s (affA t))) (L.mem s (prioA t))
           ((Q (L.mem s (affA t)) (L.mem s (prioA t))).erase t)) else Q) R ∧
      L.curW s' = t ⦄ := by
  unfold sched.switch_to_thread
  refine WP.spec_bind (set_vm_root_same hA s a t) ?_
  rintro ⟨s1, a1⟩ e
  simp only [WP.uncurry'_pair] at e
  subst e
  refine WP.spec_bind (sched.dequeue.inv s1 t Q R h ht) ?_
  intro s2 h2
  step with sched.set_cur_thread.spec as ⟨s3, s3_post⟩
  subst s3_post
  refine ⟨inv_set_cur h2 ht, ?_⟩
  unfold LawfulStore.curW
  simp only [LawfulStore.cpu_wr, nodeAt_wr]
  exact L.mem_wr_same (nodeAt_aligned (h2.nodes _ h2.cur) (by rw [curth_val]; omega) (by rw [curth_val]))

/-- **`choose_thread` picks the head of the best ready queue** (module docstring). -/
theorem sched.choose_thread.picks (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s)
    (hne : L.l1W s (L.cpu s) ≠ 0#u64) :
    sched.choose_thread st ar s a ⦃ s' _ =>
      ∃ p : U64, p.val < 256 ∧ Q (L.cpu s) p ≠ [] ∧
        (∀ p' : U64, p'.val < 256 → Q (L.cpu s) p' ≠ [] → p'.val ≤ p.val) ∧
        L.curW s' = (Q (L.cpu s) p).headD 0#u64 ∧ L.idleW s' = L.idleW s ∧ CurFacts st s' ∧
        SchedQueuesInv st T Cs Ω H s'
          (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) p
            ((Q (L.cpu s) p).erase ((Q (L.cpu s) p).headD 0#u64)))) R ⦄ := by
  unfold sched.choose_thread
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [ite_cond_eq_false _ _ (by simp)]
  simp only [bind_ok]
  step with LawfulStore.cur_cpu_spec as ⟨cpu, cpu_post⟩
  subst cpu_post
  unfold sched.bitmap_dom
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [ite_cond_eq_false _ _ (by simp)]
  simp only [bind_ok]
  step with l1_off_zero as ⟨i1, i1_post⟩
  subst i1_post
  step with obj.node_get.spec as ⟨i2, i2_post⟩
  split
  · refine WP.spec_bind (sched.highest_prio.spec s 0#u64 _ (h.nodes _ h.cur) (h.ready _ h.cur).2 hne) ?_
    rintro p ⟨hp, hpne, hmax⟩
    step with sched.rq_head_off.spec as ⟨off, off_post, off_post1⟩
    step with sched.q_get.spec as ⟨q, q_post⟩
    have hq : q = L.rqQ s (L.cpu s) p := by rw [q_post, off_post1, off_post]; rfl
    have hrel := (h.ready _ h.cur).1.rel p hp
    have hhd : q.head = (Q (L.cpu s) p).headD 0#u64 := by rw [hq, hrel.head]
    have hmem : q.head ∈ Q (L.cpu s) p := by rw [hhd]; exact headD_mem hpne _
    have htT : q.head ∈ T := hrel.mem _ hmem
    obtain ⟨e1, e2⟩ := h.inQ _ h.cur p hp _ hmem
    have hnr : (L.mem s (inqA q.head) &&& sched.Q_RELEASE) = 0#u64 := by
      by_contra hn
      exact h.excl _ htT (by rw [e1, e2]; exact hmem) ((h.released _ htT).1 hn)
    have hqq : (L.mem s (inqA q.head) &&& sched.Q_QUEUED) ≠ 0#u64 :=
      (h.queued _ htT).2 (by rw [e1, e2]; exact hmem)
    refine WP.spec_mono (WP.spec_and
      (sched.switch_to_thread.curFacts hA s a q.head Q R h hB hS htT (h.runQ _ h.cur p hp _ hmem) hnr)
      (sched.switch_to_thread.invQ hA s a q.head Q R h htT)) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨⟨cf, ec, ei⟩, hinv, -⟩ := hr
    refine ⟨p, hp, hpne, hmax, by rw [ec, hhd], ei, cf, ?_⟩
    rw [if_pos hqq, e1, e2, hhd] at hinv
    exact hinv
  · rename_i hz
    exfalso
    apply hne
    rw [show L.l1W s (L.cpu s) = i2 from i2_post.symm]
    have hz' : i2.val = 0 := by simpa using hz
    exact UScalar.eq_of_val_eq (by simpa using hz')

/-- **`choose_thread` through `switch_to_thread` of the best queue's head, for any postcondition** (`choose_thread.eq_switch` is its equation). -/
theorem sched.choose_thread.via (s : S) (a : A) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) {p0 : U64} (hp0 : p0.val < 256) (hq : Q (L.cpu s) p0 ≠ [])
    (hmax : ∀ p' : U64, p'.val < 256 → Q (L.cpu s) p' ≠ [] → p'.val ≤ p0.val) {P : S × A → Prop}
    (hsw : sched.switch_to_thread st ar s a ((Q (L.cpu s) p0).headD 0#u64) ⦃ r => P r ⦄) :
    sched.choose_thread st ar s a ⦃ r => P r ⦄ := by
  have hRQ := (h.ready _ h.cur).2
  have hb2 := (hRQ.l2 p0 hp0).2 hq
  have hw2 : L.l2W s (L.cpu s) (p0.val / 64) ≠ 0#u64 := (ne_zero_iff_bit _).2 ⟨_, by omega, hb2⟩
  have hb1 := (hRQ.l1 (p0.val / 64) (by omega)).2 ⟨by omega, hw2⟩
  have hne : L.l1W s (L.cpu s) ≠ 0#u64 := (ne_zero_iff_bit _).2 ⟨_, by omega, hb1⟩
  unfold sched.choose_thread
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [ite_cond_eq_false _ _ (by simp)]
  simp only [bind_ok]
  step with LawfulStore.cur_cpu_spec as ⟨cpu, cpu_post⟩
  subst cpu_post
  unfold sched.bitmap_dom
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [ite_cond_eq_false _ _ (by simp)]
  simp only [bind_ok]
  step with l1_off_zero as ⟨i1, i1_post⟩
  subst i1_post
  step with obj.node_get.spec as ⟨i2, i2_post⟩
  split
  · refine WP.spec_bind (sched.highest_prio.spec s 0#u64 _ (h.nodes _ h.cur) (h.ready _ h.cur).2 hne) ?_
    rintro p ⟨hp, hpne, hmax'⟩
    have e : p = p0 := UScalar.eq_of_val_eq (le_antisymm (hmax p hp hpne) (hmax' p0 hp0 hq))
    subst e
    step with sched.rq_head_off.spec as ⟨off, off_post, off_post1⟩
    step with sched.q_get.spec as ⟨q, q_post⟩
    have hq' : q = L.rqQ s (L.cpu s) p := by rw [q_post, off_post1, off_post]; rfl
    have hhd : q.head = (Q (L.cpu s) p).headD 0#u64 := by rw [hq', ((h.ready _ h.cur).1.rel p hp).head]
    rw [hhd]; exact hsw
  · rename_i hz
    exfalso
    apply hne
    rw [show L.l1W s (L.cpu s) = i2 from i2_post.symm]
    have hz' : i2.val = 0 := by simpa using hz
    exact UScalar.eq_of_val_eq (by simpa using hz')

/-- **`choose_thread` is `switch_to_thread` of the head of the best non-empty queue** (module docstring). -/
theorem sched.choose_thread.eq_switch (hA : P0.ArchTotal ar) (s : S) (a : A) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) {p0 : U64} (hp0 : p0.val < 256)
    (hq : Q (L.cpu s) p0 ≠ [])
    (hmax : ∀ p' : U64, p'.val < 256 → Q (L.cpu s) p' ≠ [] → p'.val ≤ p0.val) :
    sched.choose_thread st ar s a = sched.switch_to_thread st ar s a ((Q (L.cpu s) p0).headD 0#u64) := by
  have htT : (Q (L.cpu s) p0).headD 0#u64 ∈ T := ((h.ready _ h.cur).1.rel p0 hp0).mem _ (headD_mem hq _)
  obtain ⟨r, er, -⟩ := spec_ex_pick (sched.switch_to_thread.invQ hA s a _ Q R h htT)
  obtain ⟨v, ev, hv⟩ := spec_ex_pick (sched.choose_thread.via s a Q R h hp0 hq hmax (P := fun x => x = r)
    (by rw [er]; exact (WP.spec_ok _).2 rfl))
  rw [ev, er, hv]

/-- **`choose_thread` from a non-empty queue no lower queue beats** (module docstring). -/
theorem sched.choose_thread.picks_at (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SgOK st Ω Sg s)
    {p0 : U64} (hp0 : p0.val < 256) (hq : Q (L.cpu s) p0 ≠ [])
    (hmax : ∀ p' : U64, p'.val < 256 → Q (L.cpu s) p' ≠ [] → p'.val ≤ p0.val) :
    sched.choose_thread st ar s a ⦃ s' _ =>
      L.curW s' = (Q (L.cpu s) p0).headD 0#u64 ∧ L.idleW s' = L.idleW s ∧ CurFacts st s' ∧
        SchedQueuesInv st T Cs Ω H s'
          (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) p0
            ((Q (L.cpu s) p0).erase ((Q (L.cpu s) p0).headD 0#u64)))) R ⦄ := by
  have hRQ := (h.ready _ h.cur).2
  have hb2 := (hRQ.l2 p0 hp0).2 hq
  have hw2 : L.l2W s (L.cpu s) (p0.val / 64) ≠ 0#u64 := (ne_zero_iff_bit _).2 ⟨_, by omega, hb2⟩
  have hb1 := (hRQ.l1 (p0.val / 64) (by omega)).2 ⟨by omega, hw2⟩
  have hne : L.l1W s (L.cpu s) ≠ 0#u64 := (ne_zero_iff_bit _).2 ⟨_, by omega, hb1⟩
  refine WP.spec_mono (sched.choose_thread.picks hA s a Q R h hB hS hne) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨p, hp, hpne, hpmax, ec, ei, cf, hinv⟩ := hr
  have e : p = p0 := UScalar.eq_of_val_eq (le_antisymm (hmax p hp hpne) (hpmax p0 hp0 hq))
  subst e
  exact ⟨ec, ei, cf, hinv⟩

end

end Fl4ProofsA64.P1

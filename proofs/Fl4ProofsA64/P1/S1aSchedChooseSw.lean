import Fl4ProofsA64.P1.S1aSchedAppendPick
import Fl4ProofsA64.P1.S1aSchedSwitchVal

/-!
P1 (aarch64, Wave 36 slot 3): **`schedule` in choose-new that switches to another thread on another round-robin SC** (after a root `Yield`).

The action is choose-new, the current thread `r` has already been appended behind `t` (`Q cpu 255 = [t, r]`) and nothing of its
budget is left to charge (`CONSUMED = 0`). Then `schedule` (`sched.schedule.chooseSwitchV`): `enqueue r` does nothing (`r` is queued),
`choose_thread` takes `t`, `switch_sched_context` moves from `r`'s SC `osc` to `t`'s SC `tsc` (`switch_sched_context.diff` with `c = 0`,
so every SC word keeps its value), `REPROGRAM` is set, `set_next_interrupt` arms the timer, `REPROGRAM` is cleared and pending IPIs are sent.

Exit: `t` is current on `tsc`, the queue is `[r]`, the action resume-current, `CONSUMED = REPROGRAM = 0`; no word of `Ω` changes, and
the write set `ChooseSwitchW` is the two threads' scheduler links, `t`'s `IN_QUEUES` and node words of the current core
(`ChooseSwitchW.keep_field` reads off the other thread fields). The entry value of `REPROGRAM` is not used. The arch state is not described.

Premises: [P] `P0.ArchTotal`; the queue invariant at `s`; plain facts about words of `s`; `osc`'s `SCq` and `tsc`'s `SCin`. No [S].
Not covered: a non-zero `CONSUMED`, sporadic SCs, a due timer or release. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {A : Type _} {ar : machine.Arch A}

/-- The node offsets of the current core written on this path. -/
def ChooseSwitchOff (o : Nat) : Prop :=
  o = 0 ∨ o = 16 ∨ o = 24 ∨ o = 40 ∨ o = 56 ∨ o = 80 ∨ o = 120 ∨ o = 128 ∨ 136 ≤ o

/-- The words `schedule` writes on this path (module docstring). -/
def ChooseSwitchW (st : machine.Store S) [L : LawfulStore st] (s : S) (r t b : U64) : Prop :=
  LinkOf .Sched [t, r] b ∨ b = inqA t ∨ L.NodeOf s (L.cpu s) ChooseSwitchOff b

theorem ChooseSwitchW.keep_field {s s' : S} {r t : U64} (w : WritesIn st s s' (ChooseSwitchW st s r t))
    (hT : TcbPlaced T) (hr : r ∈ T) (ht : t ∈ T) (hN : NodePlaced st T s (L.cpu s)) {y K : U64} (hy : y ∈ T)
    (hK : K.val < 4096) (hK8 : K.val % 8 = 0)
    (hKl : K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) (hKq : K.val ≠ 3592) :
    L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
  have hmem : ∀ x ∈ [t, r], x ∈ T := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have n := qfoot_field (L := L) (s := s) (W := [t, r]) (c := L.cpu s) (P := ChooseSwitchOff) (t := t) hT hmem hN hN ht hy
    hK hK8 hKl (fun _ => hKq)
  refine w.mem_eq (field_aligned (hT y hy) hK hK8) ?_
  rintro (hb | hb | hb)
  · exact n (Or.inl hb)
  · exact n (Or.inr (Or.inr (Or.inl hb)))
  · exact n (Or.inr (Or.inl hb))

theorem ChooseSwitchW.keep_omega {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S} {r t : U64}
    (w : WritesIn st s s' (ChooseSwitchW st s r t)) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hr : r ∈ T) (ht : t ∈ T)
    {b : U64} (hb : b ∈ Ω) : L.mem s' b = L.mem s b := by
  have ho := h.omega b hb
  have hN := h.nodes _ h.cur
  have hmem : ∀ x ∈ [t, r], x ∈ T := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  refine w.mem_eq ho.1 ?_
  rintro (⟨x, hx, e | e⟩ | e | ⟨o, -, hlt, -, e⟩)
  · have := nextA_inside (h.tcbs x (hmem x hx)) .Sched; have := ho.2.1 x (hmem x hx); rw [e] at this; omega
  · have := prevA_inside (h.tcbs x (hmem x hx)) .Sched; have := ho.2.1 x (hmem x hx); rw [e] at this; omega
  · have := ho.2.1 t ht; rw [e, inqA_val (h.tcbs t ht)] at this; omega
  · have := ho.2.2 _ h.cur; rw [e, nodeAt_val hN hlt] at this; omega

/-- A node word outside the written offsets is kept. -/
theorem node_keep_of {x y s : S} {P : Nat → Prop} (w : WritesIn st x y (L.NodeOf s (L.cpu s) P))
    (hN : NodePlaced st T s (L.cpu s)) {o : U64} (ho : o.val < 4288) (h8 : o.val % 8 = 0) (hn : ¬ P o.val) :
    L.mem y (L.nodeAt s (L.cpu s) o) = L.mem x (L.nodeAt s (L.cpu s) o) :=
  w.mem_eq (nodeAt_aligned hN ho h8) fun ⟨_, hp, hlt, _, e⟩ => nodeAt_ne hN ho hlt (fun h => hn (h ▸ hp)) e

set_option maxHeartbeats 1000000 in
/-- **`schedule` in choose-new, taking `t`**, the old thread `r` either appended behind `t` and runnable (it stays queued) or not runnable and not in
the queue (it blocked); `l` is what is left of the queue.  `chooseSwitchV` is the first case. -/
theorem sched.schedule.chooseSwitchG (hA : P0.ArchTotal ar) (s : S) (a : A) {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {r t osc tsc hi ti : U64} {l : List U64} {zo zt : Nat}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hq : Q (L.cpu s) 255#u64 = t :: l)
    (hold : (l = [r] ∧ Runnable (L.mem s (stA r)) ∧ L.mem s (inqA r) = sched.Q_QUEUED) ∨ (l = [] ∧ ¬ Runnable (L.mem s (stA r))))
    -- the core
    (htm : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) = 0#u64)
    (hdt : L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hact : L.actionW s = sched.ACTION_CHOOSE_NEW) (hcur : L.curW s = r)
    (hcsc : L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = osc)
    (hcons : L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED) = 0#u64)
    (hidle : L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_SC) ≠ osc)
    -- the two threads
    (hrsc : L.mem s (scA r) = osc) (hosc0 : osc ≠ 0#u64)
    (htinq : L.mem s (inqA t) = sched.Q_QUEUED)
    (htsc : L.mem s (scA t) = tsc) (hne : tsc ≠ osc)
    (hpt : L.mem s (prioA t) = 255#u64) (hat : L.mem s (affA t) = L.cpu s)
    -- the two SCs
    (hscq : SCq st s Ω osc zo) (hactive : L.rmax s osc ≠ 0#u64) (hrr : L.rperiod s osc = 0#u64)
    (hhi : L.rhead s osc = hi) (hti : L.rtail s osc = ti) (hdist : hi ≠ ti)
    (htin : SCin st s Ω tsc zt) (htr : L.rperiod s tsc = 0#u64) :
    sched.schedule st ar s a ⦃ s' _ =>
      L.curW s' = t ∧ L.actionW s' = 0#u64 ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 l)) R ∧
      L.mem s' (inqA t) = 0#u64 ∧ L.mem s' (inqA r) = L.mem s (inqA r) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = tsc ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = 0#u64 ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED) = 0#u64 ∧
      L.mem s' (core.num.U64.wrapping_add osc layout.sc.CONSUMED) =
        L.mem s (core.num.U64.wrapping_add osc layout.sc.CONSUMED) ∧
      L.mem s' (raA osc hi) = L.mem s (raA osc hi) ∧ L.mem s' (raA osc ti) = L.mem s (raA osc ti) ∧
      (∀ b ∈ Ω, L.mem s' b = L.mem s b) ∧
      WritesIn st s s' (ChooseSwitchW st s r t) ⦄ := by
  have hrT : r ∈ T := hcur ▸ h.curT
  have h255 : (255#u64 : U64).val = 255 := by decide
  have htT : t ∈ T := ((h.ready _ h.cur).1.rel 255#u64 (by rw [h255]; omega)).mem t (by rw [hq]; simp)
  have sub : ∀ x ∈ t :: l, x ∈ [t, r] := fun x hx => by
    rcases hold with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hx
    · exact List.mem_cons.2 (Or.inl (List.mem_singleton.1 hx))
  have tne : t ≠ r := fun e => hne (by rw [← htsc, ← hrsc, e])
  have hN := h.nodes _ h.cur
  have qrel : (sched.Q_QUEUED &&& sched.Q_RELEASE) = 0#u64 := by unfold sched.Q_QUEUED sched.Q_RELEASE; rfl
  have qne : (sched.Q_QUEUED &&& sched.Q_QUEUED) ≠ 0#u64 := by simp [sched.Q_QUEUED]
  have qclr : (sched.Q_QUEUED &&& ~~~sched.Q_QUEUED) = 0#u64 := by unfold sched.Q_QUEUED; rfl
  have res0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by simp [sched.ACTION_RESUME_CURRENT]
  have csv : layout.node.CUR_SC.val = 24 := by simp [layout.node.CUR_SC]
  have rpv : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have cnv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have idv : layout.node.IDLE_SC.val = 32 := by simp [layout.node.IDLE_SC]
  have arv : layout.node.ARMED.val = 80 := by simp [layout.node.ARMED]
  have ipi : layout.node.IPI_PENDING.val = 120 := by simp [layout.node.IPI_PENDING]
  have iph : layout.node.IPI_PENDING_HI.val = 128 := by simp [layout.node.IPI_PENDING_HI]
  -- the words of `osc`
  have wf := hscq.1 hactive
  have inΩ := hscq.2.1
  have cwΩ : core.num.U64.wrapping_add osc layout.sc.CONSUMED ∈ Ω := inΩ _ hscq.2.2.1.2 hscq.2.2.1.1
  obtain ⟨h8o, -, -⟩ := wf.bounds
  obtain ⟨-, -, -, -, -, hin⟩ := wf.inside
  have raΩ : ∀ i : U64, i.val < (L.rmax s osc).val → raA osc i ∈ Ω := by
    intro i hi'
    obtain ⟨-, e2, e3⟩ := hin i hi'
    exact inΩ _ (by unfold Aligned; rw [e2]; omega) ⟨by omega, by omega⟩
  have hiΩ : raA osc hi ∈ Ω := raΩ hi (hhi ▸ wf.head_lt)
  have tiΩ : raA osc ti ∈ Ω := raΩ ti (hti ▸ wf.tail_lt)
  -- `awaken`, `enqueue r` (already queued) and the choice
  have haw : sched.awaken st ar s a = ok (s, a) := by
    unfold sched.awaken
    rw [timer_fire_none ar s a (Or.inl htm)]
    simp only [bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
    rw [awaken_loop_none s _ (Or.inl hrh)]
    simp only [bind_ok, bind_tc_ok]
  have eact : sched.action st s = ok sched.ACTION_CHOOSE_NEW :=
    eq_of_spec_fd (WP.spec_mono (sched.action.spec s) fun _ e => e.trans hact)
  have eenq : ∃ b, sched.is_schedulable st s r = ok b ∧ (if b = true then sched.enqueue st s r else ok s) = ok s := by
    rcases hold with ⟨-, hrrun, hrinq⟩ | ⟨-, hstop⟩
    · refine ⟨true, eq_of_spec_fd (W7.R.ST.sched.is_schedulable.true_of s r hrrun (by rw [hrsc]; exact hosc0) (by rw [hrinq]; exact qrel)
        (by rw [hrsc]; exact hactive)), ?_⟩
      unfold sched.enqueue
      have eqd : sched.queued st s r = ok true :=
        eq_of_spec_fd (WP.spec_mono (sched.queued.spec s r) fun _ e => by rw [e, hrinq]; exact decide_eq_true qne)
      rw [eqd]; simp only [bind_ok, ↓reduceIte]
    · refine ⟨false, ?_, by simp⟩
      obtain ⟨b, eb, hb⟩ := spec_ex_rr (sched.is_runnable.spec (L := L) s r)
      have hb' : b = false := by rw [hb]; exact decide_eq_false hstop
      unfold sched.is_schedulable
      rw [eb, bind_ok, hb']
      rfl
  obtain ⟨wr, ewr, eenq⟩ := eenq
  have edt : sched.domain_time st s = ok (L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME)) := by
    unfold sched.domain_time
    exact eq_of_spec_fd (obj.ks_get.spec s _)
  have hQ : Q (L.cpu s) 255#u64 ≠ [] := by rw [hq]; simp
  have echoose : sched.choose_thread st ar s a = sched.switch_to_thread st ar s a t := by
    rw [sched.choose_thread.eq_switch hA s a Q R h (p0 := 255#u64) (by rw [h255]; omega) hQ
      (fun p' hp' _ => by rw [h255]; omega), hq]
    rfl
  have c1 : (sched.ACTION_CHOOSE_NEW != sched.ACTION_RESUME_CURRENT) = true := by
    rw [choose_val, res0]; decide
  unfold sched.schedule
  rw [haw]
  simp only [bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  rw [check_domain_time_one]
  simp only [bind_ok]
  rw [eact]
  simp only [bind_ok, c1, ↓reduceIte, cur_thread_ok, hcur, ewr]
  rw [eenq]
  simp only [bind_ok]
  unfold sched.schedule_choose_new_thread
  simp only [edt, bind_ok, if_neg hdt, echoose]
  -- `switch_to_thread t`
  have hct := h.aff t htT
  have hpr := h.prio t htT
  have hsw : sched.switch_to_thread st ar s a t ⦃ s2 _ => ∃ s1,
      SchedQueuesInv st T Cs Ω H s1 (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 l)) R ∧
      WritesIn st s s1 (L.QFootS s (t :: l) (L.cpu s) (136 ≤ ·) t) ∧ L.mem s1 (inqA t) = 0#u64 ∧
      s2 = L.wr s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) t ⦄ := by
    unfold sched.switch_to_thread
    refine WP.spec_bind (set_vm_root_same hA s a t) ?_
    rintro ⟨s0, a1⟩ e
    simp only [WP.uncurry'_pair] at e
    subst s0
    refine WP.spec_bind (WP.spec_and (sched.dequeue.inv s t Q R h htT)
      (sched.dequeue.footS s t _ h.tcbs htT hpr (h.nodes _ hct) hN ((h.ready _ hct).1.rel _ hpr) (h.queued t htT).1)) ?_
    rintro s1 ⟨h1, w1, i1⟩
    rw [htinq, if_pos qne, hat, hpt, hq] at h1
    simp only [List.erase_cons_head] at h1
    rw [hat, hpt, hq] at w1
    rw [htinq, if_pos qne, qclr] at i1
    step with sched.set_cur_thread.spec as ⟨s2, e2⟩
    try simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨s1, h1, w1, i1, e2⟩
  refine WP.spec_bind hsw ?_
  rintro ⟨s2, a1⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨s1, h1, w1, i1, e2⟩ := hh
  try dsimp only
  have m1 : ∀ x ∈ t :: l, x ∈ T := by
    intro x hx
    have hx' := sub x hx
    simp at hx'; rcases hx' with rfl | rfl <;> assumption
  have W1 : WritesIn st s s1 (ChooseSwitchW st s r t) := w1.mono fun b hb => by
    rcases hb with hb | ⟨o, ho, h1', h2', e⟩ | e | ⟨hn, -⟩
    · obtain ⟨x, hx, e⟩ := hb
      exact Or.inl ⟨x, sub x hx, e⟩
    · exact Or.inr (Or.inr ⟨o, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ho))))))), h1', h2', e⟩)
    · exact Or.inr (Or.inl e)
    · exact absurd rfl hn
  have ir1 : L.mem s1 (inqA r) = L.mem s (inqA r) :=
    inq_qfoot h.tcbs m1 hN hN htT (w1.mono fun _ hb => hb.toQFoot) hrT tne.symm
  have node1 : ∀ o : U64, o.val < 136 → o.val % 8 = 0 →
      L.mem s1 (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    have ho' : o.val < 4288 := by omega
    refine w1.mem_eq (nodeAt_aligned hN ho' h8) ?_
    rintro (⟨x, hx, e | e⟩ | ⟨o', hp, hlt, -, e⟩ | e | ⟨hn, -⟩)
    · exact nodeAt_ne_nextA hN ho' (m1 x hx) (h.tcbs x (m1 x hx)) _ e
    · exact nodeAt_ne_prevA hN ho' (m1 x hx) (h.tcbs x (m1 x hx)) _ e
    · exact nodeAt_ne hN ho' hlt (by omega) e
    · exact inqA_ne_nodeAt hN ho' htT (h.tcbs t htT) e.symm
    · exact hn rfl
  have h2 := inv_set_cur h1 htT
  rw [← e2] at h2
  step with sched.set_action.spec as ⟨s3, e3⟩
  have p3 := inv_set_action h2 (v := sched.ACTION_RESUME_CURRENT) (Or.inl res0)
    (fun hm => absurd (h2.tcbs _ hm).ne0 (by rw [res0]; simp))
  rw [← e3] at p3
  obtain ⟨h3, act3⟩ := p3
  have k1 : L.ksb s1 = L.ksb s := W1.1
  have c1' : L.cpu s1 = L.cpu s := W1.2.1
  have en2 : s2 = L.wr s1 (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) t := by rw [e2, c1', nodeAt_of_ksb k1]
  have k2 : L.ksb s2 = L.ksb s := by rw [en2]; simp [k1]
  have c2 : L.cpu s2 = L.cpu s := by rw [en2]; simp [c1']
  have en3 : s3 = L.wr s2 (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) sched.ACTION_RESUME_CURRENT := by
    rw [e3, c2, nodeAt_of_ksb k2]
  have al0 := nodeAt_aligned hN (off := layout.node.CUR_THREAD) (by rw [curth0]; omega) (by rw [curth0])
  have al16 := nodeAt_aligned hN (off := layout.node.SCHED_ACTION) (by rw [act_val]; omega) (by rw [act_val])
  have w13 : WritesIn st s1 s3 (L.NodeOf s (L.cpu s) (fun o => o = 0 ∨ o = 16)) := by
    have a : WritesIn st s1 s2 (· = L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) := by rw [en2]; exact writesIn_wr al0
    have b : WritesIn st s2 s3 (· = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by rw [en3]; exact writesIn_wr al16
    refine (a.trans b).mono fun x hx => ?_
    rcases hx with hx | hx
    · exact ⟨_, Or.inl curth0, by rw [curth0]; omega, by rw [curth0], hx⟩
    · exact ⟨_, Or.inr act_val, by rw [act_val]; omega, by rw [act_val], hx⟩
  have W3 : WritesIn st s s3 (ChooseSwitchW st s r t) := (W1.trans w13).mono fun b hb => by
    rcases hb with hb | ⟨o, ho, h1', h2', e⟩
    · exact hb
    · exact Or.inr (Or.inr ⟨o, by unfold ChooseSwitchOff; omega, h1', h2', e⟩)
  have om3 : ∀ b ∈ Ω, L.mem s3 b = L.mem s b := fun b hb => ChooseSwitchW.keep_omega W3 h hrT htT hb
  have node3 : ∀ o : U64, o.val < 136 → o.val % 8 = 0 → o.val ≠ 0 → o.val ≠ 16 →
      L.mem s3 (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 n0 n16 =>
    (node_keep_of w13 hN (by omega) h8 (by omega)).trans (node1 o ho h8)
  have nA3 : ∀ o, L.nodeA s3 o = L.nodeAt s (L.cpu s) o := fun o => by
    unfold LawfulStore.nodeA; rw [W3.2.1, nodeAt_of_ksb W3.1]
  have cur3 : L.mem s3 (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = t := by
    have b : WritesIn st s2 s3 (L.NodeOf s (L.cpu s) (· = 16)) := by
      rw [en3]; exact (writesIn_wr al16).mono fun x hx => ⟨_, act_val, by rw [act_val]; omega, by rw [act_val], hx⟩
    rw [node_keep_of b hN (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega), en2]
    exact L.mem_wr_same al0
  have fld3 : L.mem s3 (scA t) = tsc :=
    (ChooseSwitchW.keep_field W3 h.tcbs hrT htT hN htT (by simp) (by simp) (by simp) (by simp)).trans htsc
  have inq3 : ∀ y ∈ T, L.mem s3 (inqA y) = L.mem s1 (inqA y) := by
    intro y hy
    refine w13.mem_eq (inqA_aligned (h.tcbs y hy)) ?_
    rintro ⟨o, -, hlt, -, e⟩
    exact inqA_ne_nodeAt hN hlt hy (h.tcbs y hy) e
  -- `switch_sched_context` from `osc` to `tsc`
  have maxΩ : maxA osc ∈ Ω := inΩ _ hscq.2.2.2.2 hscq.2.2.2.1
  have rmax3 : L.rmax s3 osc = L.rmax s osc := om3 _ maxΩ
  have wf3 : RefillsWF st s3 osc zo := wf.agree fun b hb hi' => om3 b (inΩ b hb hi')
  have scq3 : SCq st s3 Ω osc zo := ⟨fun _ => wf3, hscq.2⟩
  have tin3 : SCin st s3 Ω tsc zt := htin.agree om3
  have hdrΩ : ∀ {sc : U64} {z : Nat}, RefillsWF st s sc z → (∀ b, Aligned b → InSC sc z b → b ∈ Ω) →
      periodA sc ∈ Ω ∧ headA sc ∈ Ω ∧ tailA sc ∈ Ω := by
    intro sc z w m
    obtain ⟨h8, -, -⟩ := w.bounds
    obtain ⟨hsz, ep, -, eh, et, -⟩ := w.inside
    exact ⟨m _ (by unfold Aligned; rw [ep]; omega) ⟨by omega, by omega⟩,
      m _ (by unfold Aligned; rw [eh]; omega) ⟨by omega, by omega⟩,
      m _ (by unfold Aligned; rw [et]; omega) ⟨by omega, by omega⟩⟩
  have ho := hdrΩ wf inΩ
  have htt := hdrΩ htin.1 htin.2
  have hN3 : NodePlaced st T s3 (L.cpu s3) := h3.nodes _ h3.cur
  refine WP.spec_bind (sched.switch_sched_context.diff (ar := ar) (T := T) (Ω := Ω) (Cs := Cs) s3 a1 (zo := zo) (zt := zt)
    (osc := osc) (tsc := tsc) (c := 0#u64) (hi := hi) (ti := ti) h3.cur hN3 h3.omega
    (by rw [nA3]; exact (node3 _ (by rw [csv]; omega) (by rw [csv]) (by rw [csv]; omega) (by rw [csv]; omega)).trans hcsc)
    scq3 (by rw [rmax3]; exact hactive) (by rw [nA3, cur3]; exact fld3) hne tin3
    ((om3 _ htt.1).trans htr)
    (by rw [nA3, node3 _ (by rw [idv]; omega) (by rw [idv]) (by rw [idv]; omega) (by rw [idv]; omega)]; exact hidle)
    ((om3 _ ho.1).trans hrr)
    (by rw [nA3]; exact (node3 _ (by rw [cnv]; omega) (by rw [cnv]) (by rw [cnv]; omega) (by rw [cnv]; omega)).trans hcons)
    ((om3 _ ho.2.1).trans hhi) ((om3 _ ho.2.2).trans hti) hdist) ?_
  rintro ⟨s4, a4⟩ hp
  simp only [WP.uncurry'_pair] at hp ⊢
  obtain ⟨-, cs4, rp4, cn4, v1, v2, v3, w34⟩ := hp
  simp only [nA3] at cs4 rp4 cn4 w34
  have add0 : ∀ x : U64, core.num.U64.wrapping_add x 0#u64 = x := fun x => by
    apply UScalar.eq_of_val_eq
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
  have sub0 : ∀ x : U64, core.num.U64.wrapping_sub x 0#u64 = x := fun x => by
    apply UScalar.eq_of_val_eq
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
  rw [add0] at v1 v3
  rw [sub0] at v2
  -- the SC words keep their values, so only node words change
  have n34 : WritesIn st s3 s4 (L.NodeOf s (L.cpu s) (fun o => o = 24 ∨ o = 56 ∨ o = 40)) := by
    refine ⟨w34.1, w34.2.1, fun b hb hn => ?_⟩
    by_cases x1 : b = core.num.U64.wrapping_add osc layout.sc.CONSUMED
    · rw [x1]; exact v1
    by_cases x2 : b = raA osc hi
    · rw [x2]; exact v2
    by_cases x3 : b = raA osc ti
    · rw [x3]; exact v3
    refine w34.mem_eq hb ?_
    rintro (e | e | e | e | e | e)
    · exact hn ⟨_, Or.inl csv, by rw [csv]; omega, by rw [csv], e⟩
    · exact hn ⟨_, Or.inr (Or.inl rpv), by rw [rpv]; omega, by rw [rpv], e⟩
    · exact hn ⟨_, Or.inr (Or.inr cnv), by rw [cnv]; omega, by rw [cnv], e⟩
    · exact x1 e
    · exact x2 e
    · exact x3 e
  have k4 : L.ksb s4 = L.ksb s := n34.1.trans W3.1
  have c4 : L.cpu s4 = L.cpu s := n34.2.1.trans W3.2.1
  have free : ∀ {x y : S} {P : Nat → Prop}, L.ksb x = L.ksb s → WritesIn st x y (L.NodeOf s (L.cpu s) P) →
      (∀ o, P o → LowFree o) → WritesIn st x y (L.Free x Ω Cs) := by
    intro x y P hk w hP
    refine w.mono fun b ⟨o, hp, _, _, e⟩ => Or.inr ⟨_, h.cur, o, hP _ hp, by rw [e, nodeAt_of_ksb hk]⟩
  have h4 := inv_of_free h3 (free W3.1 n34 (fun o ho => by unfold LowFree; omega))
  -- arm the timer, clear `REPROGRAM`
  have rpg : obj.node_get st s4 (L.cpu s4) layout.node.REPROGRAM = ok 1#u64 :=
    eq_of_spec_fd (WP.spec_mono (obj.node_get.spec s4 _ _) fun _ e => by rw [e, c4, nodeAt_of_ksb k4]; exact rp4)
  have one0 : ((1#u64 : U64) != 0#u64) = true := by decide
  try dsimp only
  simp only [Aeneas.Std.uncurry_apply_pair, L.cur_cpu_eq, bind_ok, rpg, one0, ↓reduceIte]
  refine WP.spec_bind (Pₘ := fun p => WritesIn st s4 p.1 (L.NodeOf s (L.cpu s) (fun o => o = 80 ∨ o = 56)) ∧
    L.mem p.1 (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = 0#u64) ?_ ?_
  · refine WP.spec_bind (sched.set_next_interrupt.fp (T := T) hA s4 a4 (B := (· = L.nodeAt s4 (L.cpu s4) layout.node.ARMED))
      (h4.nodes _ h4.cur) rfl) ?_
    rintro ⟨s5, a5⟩ w5
    simp only [WP.uncurry'_pair] at w5 ⊢
    have k5 : L.ksb s5 = L.ksb s := w5.1.trans k4
    step with obj.node_set.spec as ⟨s6, e6⟩
    try simp only [WP.spec_ok, WP.uncurry'_pair]
    have al56 := nodeAt_aligned hN (off := layout.node.REPROGRAM) (by rw [rpv]; omega) (by rw [rpv])
    have en6 : s6 = L.wr s5 (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 0#u64 := by rw [e6, c4, nodeAt_of_ksb k5]
    refine ⟨?_, by rw [en6]; exact L.mem_wr_same al56⟩
    have a : WritesIn st s5 s6 (· = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) := by rw [en6]; exact writesIn_wr al56
    refine (w5.trans a).mono fun b hb => ?_
    rcases hb with hb | hb
    · exact ⟨_, Or.inl arv, by rw [arv]; omega, by rw [arv], by rw [hb, c4, nodeAt_of_ksb k4]⟩
    · exact ⟨_, Or.inr rpv, by rw [rpv]; omega, by rw [rpv], hb⟩
  rintro ⟨s6, a6⟩ ⟨w46, rp6⟩
  simp only [WP.uncurry'_pair] at w46 rp6 ⊢
  have k6 : L.ksb s6 = L.ksb s := w46.1.trans k4
  have c6 : L.cpu s6 = L.cpu s := w46.2.1.trans c4
  have h6 := inv_of_free h4 (free k4 w46 (fun o ho => by unfold LowFree; omega))
  refine WP.spec_mono (smp.send_pending.two hA s6 a6 (h6.nodes _ h6.cur)) fun p hp => ?_
  obtain ⟨s7, a7⟩ := p
  simp only [WP.uncurry'_pair] at hp ⊢
  have w67 : WritesIn st s6 s7 (L.NodeOf s (L.cpu s) (fun o => o = 120 ∨ o = 128)) := by
    rcases hp with rfl | ⟨m, wa, wb⟩
    · exact WritesIn.refl _ _
    · refine (wa.trans wb).mono fun b hb => ?_
      rcases hb with hb | hb
      · exact ⟨_, Or.inl ipi, by rw [ipi]; omega, by rw [ipi], by rw [hb, c6, nodeAt_of_ksb k6]⟩
      · exact ⟨_, Or.inr iph, by rw [iph]; omega, by rw [iph],
          by rw [hb, wa.2.1, c6, nodeAt_of_ksb (wa.1.trans k6)]⟩
  have h7 := inv_of_free h6 (free k6 w67 (fun o ho => by unfold LowFree; omega))
  have n37 : WritesIn st s3 s7
      (L.NodeOf s (L.cpu s) (fun o => o = 24 ∨ o = 56 ∨ o = 40 ∨ o = 80 ∨ o = 120 ∨ o = 128)) := by
    refine (n34.trans (w46.trans w67)).mono fun b hb => ?_
    rcases hb with ⟨o, ho, x⟩ | ⟨o, ho, x⟩ | ⟨o, ho, x⟩ <;> exact ⟨o, by omega, x⟩
  have W7 : WritesIn st s s7 (ChooseSwitchW st s r t) := (W3.trans n37).mono fun b hb => by
    rcases hb with hb | ⟨o, ho, h1', h2', e⟩
    · exact hb
    · exact Or.inr (Or.inr ⟨o, by unfold ChooseSwitchOff; omega, h1', h2', e⟩)
  have om7 : ∀ b ∈ Ω, L.mem s7 b = L.mem s b := fun b hb => ChooseSwitchW.keep_omega W7 h hrT htT hb
  have inq7 : ∀ y ∈ T, L.mem s7 (inqA y) = L.mem s1 (inqA y) := by
    intro y hy
    refine (n37.mem_eq (inqA_aligned (h.tcbs y hy)) ?_).trans (inq3 y hy)
    rintro ⟨o, -, hlt, -, e⟩
    exact inqA_ne_nodeAt hN hlt hy (h.tcbs y hy) e
  have low : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → ¬ (o.val = 24 ∨ o.val = 56 ∨ o.val = 40 ∨ o.val = 80 ∨
      o.val = 120 ∨ o.val = 128) → L.mem s7 (L.nodeAt s (L.cpu s) o) = L.mem s3 (L.nodeAt s (L.cpu s) o) :=
    fun o ho h8 hn => node_keep_of n37 hN ho h8 hn
  have after4 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val = 24 ∨ o.val = 40 →
      L.mem s7 (L.nodeAt s (L.cpu s) o) = L.mem s4 (L.nodeAt s (L.cpu s) o) := fun o ho h8 hv =>
    (node_keep_of w67 hN ho h8 (by omega)).trans (node_keep_of w46 hN ho h8 (by omega))
  refine ⟨?_, ?_, h7, (inq7 t htT).trans i1, (inq7 r hrT).trans ir1, ?_, ?_, ?_, om7 _ cwΩ, om7 _ hiΩ, om7 _ tiΩ,
    om7, W7⟩
  · unfold LawfulStore.curW
    rw [W7.2.1, nodeAt_of_ksb W7.1, low _ (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega)]
    exact cur3
  · unfold LawfulStore.actionW
    rw [W7.2.1, nodeAt_of_ksb W7.1, low _ (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega),
      ← nodeAt_of_ksb W3.1, ← W3.2.1]
    exact act3.trans res0
  · rw [after4 _ (by rw [csv]; omega) (by rw [csv]) (Or.inl csv)]; exact cs4
  · rw [node_keep_of w67 hN (by rw [rpv]; omega) (by rw [rpv]) (by rw [rpv]; omega)]; exact rp6
  · rw [after4 _ (by rw [cnv]; omega) (by rw [cnv]) (Or.inr cnv)]; exact cn4

set_option maxHeartbeats 1000000 in
/-- **`schedule` in choose-new, switching to `t` on another SC** (module docstring). -/
theorem sched.schedule.chooseSwitchV (hA : P0.ArchTotal ar) (s : S) (a : A) {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {r t osc tsc hi ti : U64} {zo zt : Nat}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hq : Q (L.cpu s) 255#u64 = [t, r])
    -- the core
    (htm : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) = 0#u64)
    (hdt : L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hact : L.actionW s = sched.ACTION_CHOOSE_NEW) (hcur : L.curW s = r)
    (hcsc : L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = osc)
    (hcons : L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED) = 0#u64)
    (hidle : L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_SC) ≠ osc)
    -- the two threads
    (hrrun : Runnable (L.mem s (stA r))) (hrsc : L.mem s (scA r) = osc) (hosc0 : osc ≠ 0#u64)
    (hrinq : L.mem s (inqA r) = sched.Q_QUEUED) (htinq : L.mem s (inqA t) = sched.Q_QUEUED)
    (htsc : L.mem s (scA t) = tsc) (hne : tsc ≠ osc)
    (hpt : L.mem s (prioA t) = 255#u64) (hat : L.mem s (affA t) = L.cpu s)
    -- the two SCs
    (hscq : SCq st s Ω osc zo) (hactive : L.rmax s osc ≠ 0#u64) (hrr : L.rperiod s osc = 0#u64)
    (hhi : L.rhead s osc = hi) (hti : L.rtail s osc = ti) (hdist : hi ≠ ti)
    (htin : SCin st s Ω tsc zt) (htr : L.rperiod s tsc = 0#u64) :
    sched.schedule st ar s a ⦃ s' _ =>
      L.curW s' = t ∧ L.actionW s' = 0#u64 ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 [r])) R ∧
      L.mem s' (inqA t) = 0#u64 ∧ L.mem s' (inqA r) = sched.Q_QUEUED ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = tsc ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = 0#u64 ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED) = 0#u64 ∧
      L.mem s' (core.num.U64.wrapping_add osc layout.sc.CONSUMED) =
        L.mem s (core.num.U64.wrapping_add osc layout.sc.CONSUMED) ∧
      L.mem s' (raA osc hi) = L.mem s (raA osc hi) ∧ L.mem s' (raA osc ti) = L.mem s (raA osc ti) ∧
      (∀ b ∈ Ω, L.mem s' b = L.mem s b) ∧
      WritesIn st s s' (ChooseSwitchW st s r t) ⦄ := by
  refine WP.spec_mono (sched.schedule.chooseSwitchG (T := T) (Cs := Cs) (Ω := Ω) (H := H) (zo := zo) (zt := zt) (l := [r]) hA s a h hq
    (Or.inl ⟨rfl, hrrun, hrinq⟩) htm hrh hdt hact hcur hcsc hcons hidle hrsc hosc0 htinq htsc hne hpt hat hscq hactive hrr hhi hti
    hdist htin htr) fun p hp => ?_
  obtain ⟨s', a'⟩ := p
  simp only [WP.uncurry'_pair] at hp ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hp
  exact ⟨c1, c2, c3, c4, c5.trans hrinq, c6⟩

end

end Fl4ProofsA64.P1

import Fl4ProofsA64.P1.S1aSchedAppendPick

/-!
P1 (aarch64, Wave 36 slot 3): **`restart` of an inactive thread that can run at once only names it as the next thread.**

`t` is `Inactive`, unqueued, bound to an active non-sporadic SC that is ready and sufficient, in the current domain and on this core,
and the scheduler action is resume-current. Then `restart t` (`sched.restart.resumeV`) writes exactly three words: it clears `t`'s
fault type, sets its state to `Restart` (`resumeWr`), and `possible_switch_to` sets the action to `t`. Nothing is queued
(the queues `Q`, `R` are unchanged) and no `REPROGRAM`, SC or timer word is written, so `sched.schedule.appendPickV`
(`S1aSchedAppendPick`) can take its node-word premises from the state before `restart`.

Premises: the queue invariant at `s`; plain facts about words of `s`; the SC words read lie in `Ω`. `hready` and `hsuff` are plain
hypotheses about the state after the two TCB writes; they are to be supplied by the witness state of the later main-line steps
(a round-robin SC: head refill `time ≤ CUR_TIME`, `amount ≥ MIN_BUDGET`). No [S].
Not covered: sporadic SCs, postponement, other domains or cores. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {A : Type _} {ar : machine.Arch A}

/-- The state after `restart`'s two TCB writes: the fault type cleared and the state set to `Restart`. -/
def resumeWr (st : machine.Store S) [L : LawfulStore st] (s : S) (t : U64) : S :=
  L.wr (L.wr s (faultA t) fl4_abi.consts.fault.NullFault) (stA t) sched.TS_RESTART

/-- **`restart` of an inactive thread that can run at once** (module docstring). -/
theorem sched.restart.resumeV (s : S) (a : A) {t sc : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T) (tne : t ≠ L.curW s)
    (hst : L.mem s (stA t) = sched.TS_INACTIVE) (hinq : L.mem s (inqA t) = 0#u64)
    (hsc : L.mem s (scA t) = sc) (hsc0 : sc ≠ 0#u64) (hbound : L.mem s (scTcbA sc) = t)
    (hactive : L.mem s (maxA sc) ≠ 0#u64) (hnsp : L.mem s (sporA sc) = 0#u64)
    (hΩ : scTcbA sc ∈ Ω ∧ maxA sc ∈ Ω ∧ sporA sc ∈ Ω)
    (hready : sporadic.ready st (resumeWr st s t) sc = ok true)
    (hsuff : sporadic.sufficient st ar (resumeWr st s t) a sc 0#u64 = ok true)
    (hdom : L.mem s (domA t) = L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (haff : L.mem s (affA t) = L.cpu s) (hres : L.actionW s = 0#u64) :
    sched.restart st ar s a t ⦃ s' a' => a' = a ∧
      s' = L.wr (resumeWr st s t) (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) t ∧
      SchedQueuesInv st T Cs Ω H s' Q R ∧
      WritesIn st s s' (fun b => b = faultA t ∨ b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      L.actionW s' = t ∧ L.mem s' (stA t) = sched.TS_RESTART ⦄ := by
  have hta := h.tcbs t ht
  have hN := h.nodes _ h.cur
  have af : Aligned (faultA t) := field_aligned hta (K := 3376#u64) (by simp) (by simp)
  have as_ : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  -- what the two TCB writes keep
  generalize e1 : L.wr s (faultA t) fl4_abi.consts.fault.NullFault = s1
  have w1 : WritesIn st s s1 (· = faultA t) := by rw [← e1]; exact writesIn_wr af
  have e2 : resumeWr st s t = L.wr s1 (stA t) sched.TS_RESTART := by unfold resumeWr; rw [e1]
  rw [e2] at hready hsuff ⊢
  generalize e3 : L.wr s1 (stA t) sched.TS_RESTART = s2 at hready hsuff ⊢
  have w2 : WritesIn st s s2 (fun b => b = faultA t ∨ b = stA t) := by
    rw [← e3]; exact w1.trans (writesIn_wr as_)
  have fld : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3376 → K.val ≠ 3328 →
      L.mem s2 (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
    intro y hy K hK hK8 n1 n2
    have hya := h.tcbs y hy
    refine w2.mem_eq (field_aligned hya hK hK8) ?_
    rintro (e | e) <;> have ev := congrArg UScalar.val e
    · rw [show faultA t = core.num.U64.wrapping_add t 3376#u64 from rfl, field_val hya hK,
        field_val hta (by simp)] at ev
      have := hta.align; have := hya.align; simp at ev; omega
    · rw [stA_eq, field_val hya hK, field_val hta (by simp)] at ev
      have := hta.align; have := hya.align; simp at ev; omega
  have out : ∀ b, Aligned b → (∀ K : U64, K.val < 4096 → (core.num.U64.wrapping_add t K).val ≠ b.val) →
      L.mem s2 b = L.mem s b := by
    intro b hb hn
    refine w2.mem_eq hb ?_
    rintro (e | e)
    · exact hn 3376#u64 (by simp) (by rw [e]; rfl)
    · exact hn 3328#u64 (by simp) (by rw [e, stA_eq])
  have om : ∀ b ∈ Ω, L.mem s2 b = L.mem s b := fun b hb =>
    out b (h.omega b hb).1 fun K hK => out_ne_field (h.omega b hb) ht hta hK
  have node : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s2 (L.cpu s2) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    rw [w2.2.1, nodeAt_of_ksb w2.1]
    exact out _ (nodeAt_aligned hN ho h8) fun K hK e =>
      node_ne_field hN ho ht hta hK (UScalar.eq_of_val_eq e).symm
  have st2 : L.mem s2 (stA t) = sched.TS_RESTART := by rw [← e3]; exact L.mem_wr_same as_
  have st1 : L.mem s1 (stA t) = sched.TS_INACTIVE := by
    rw [← hst, ← e1]
    refine L.mem_wr_ne af as_ fun e => ?_
    rw [show faultA t = core.num.U64.wrapping_add t 3376#u64 from rfl, stA_eq, field_val hta (by simp),
      field_val hta (by simp)] at e
    simp at e
  have sc2 : L.mem s2 (scA t) = sc := (fld t ht _ (by simp) (by simp) (by simp) (by simp)).trans hsc
  have inq2 : L.mem s2 (inqA t) = 0#u64 := (fld t ht _ (by simp) (by simp) (by simp) (by simp)).trans hinq
  have aff2 : L.mem s2 (affA t) = L.cpu s := (fld t ht _ (by simp) (by simp) (by simp) (by simp)).trans haff
  have dom2 : L.mem s2 (domA t) = L.mem s (domA t) := fld t ht _ (by simp) (by simp) (by simp) (by simp)
  have cdom : L.mem s2 (core.num.U64.wrapping_add (L.ksb s2) layout.ks.CUR_DOMAIN) = L.mem s2 (domA t) := by
    have d : layout.ks.CUR_DOMAIN.val < 4096 := by simp [layout.ks.CUR_DOMAIN]
    have d8 : layout.ks.CUR_DOMAIN.val % 8 = 0 := by simp [layout.ks.CUR_DOMAIN]
    rw [dom2, hdom, w2.1]
    refine out _ (ks_aligned h (by omega) d8) fun K hK e => ?_
    rw [field_val hta hK, ks_val h (by omega)] at e
    have := h.ksOut t ht; omega
  have cur2 : L.curW s2 = L.curW s := node _ (by rw [curth0]; omega) (by rw [curth0])
  have act2 : L.actionW s2 = 0#u64 := (node _ (by rw [act_val]; omega) (by rw [act_val])).trans hres
  have r0 : (0#u64 &&& sched.Q_RELEASE) = 0#u64 := by simp [sched.Q_RELEASE]
  have run : Runnable sched.TS_RESTART := runnable_restart
  have esc : obj.Tcb.sc st t s2 = ok sc := eq_of_spec_fd (WP.spec_mono (obj.Tcb.sc.spec s2 t) fun _ e => e.trans sc2)
  have esch : sched.is_schedulable st s2 t = ok true :=
    eq_of_spec_fd (W7.R.ST.sched.is_schedulable.true_of s2 t (by rw [st2]; exact run) (by rw [sc2]; exact hsc0)
      (by rw [inq2]; exact r0) (by
        rw [sc2]; unfold LawfulStore.rmax; rw [om _ hΩ.2.1]; exact hactive))
  have enull : obj.Sc.is_null sc = ok false :=
    eq_of_spec_fd (WP.spec_mono (obj.Sc.is_null.spec sc) fun _ e => e.trans (decide_eq_false hsc0))
  -- `cancel_ipc` of an inactive thread only clears the fault
  have estop : sched.is_stopped st s t = ok true := by
    unfold sched.is_stopped
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.state.spec s t) fun _ e => e.trans hst)]
    simp only [bind_ok, ↓reduceIte]
  have ecancel : ipc.cancel_ipc st ar s a t = ok (s1, a) := by
    have ecl : faults.clear_fault st s t = ok s1 := by
      unfold faults.clear_fault
      exact eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_fault_type.spec s t _) fun _ e => e.trans e1)
    unfold ipc.cancel_ipc
    rw [ecl, bind_ok, eq_of_spec_fd (WP.spec_mono (obj.Tcb.state.spec s1 t) fun _ e => e.trans st1), bind_ok]
    simp [sched.TS_INACTIVE, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN,
      sched.TS_BLOCKED_ON_REPLY]
  have eset : sched.set_thread_state st s1 t sched.TS_RESTART = ok s2 := by
    unfold sched.set_thread_state sched.schedule_tcb
    rw [eq_of_spec_fd (WP.spec_mono (obj.Tcb.set_state.spec s1 t _) fun _ e => e.trans e3), bind_ok,
      cur_thread_ok, bind_ok]
    have : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t (L.curW s2) = ok false := by
      unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; rw [cur2]; simp [tne]
    rw [this]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  have espor : sporadic.sc_sporadic st s2 sc = ok false := by
    unfold sporadic.sc_sporadic
    rw [enull]
    have : obj.Sc.sporadic st sc s2 = ok 0#u64 := by
      unfold obj.Sc.sporadic
      simp only [lift, bind_ok]
      refine eq_of_spec_fd (WP.spec_mono (L.read_spec s2 _) fun _ e => ?_)
      rw [e, show core.num.U64.wrapping_add sc layout.sc.SPORADIC = sporA sc from rfl, om _ hΩ.2.2, hnsp]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, this, bne_self_eq_false]
  have eres : schedcontext.resume st ar s2 a sc = ok (s2, a) := by
    unfold schedcontext.resume
    have etcb : obj.Sc.tcb st sc s2 = ok t :=
      eq_of_spec_fd (WP.spec_mono (obj.Sc.tcb.spec s2 sc) fun _ e => by rw [e, om _ hΩ.1, hbound])
    have tn : obj.Tcb.is_null t = ok false :=
      eq_of_spec_fd (WP.spec_mono (obj.Tcb.is_null.spec t) fun _ e =>
        e.trans (decide_eq_false fun e => hta.ne0 (by rw [e]; rfl)))
    simp only [enull, etcb, tn, esch, hready, hsuff, bind_ok, Bool.false_eq_true, ↓reduceIte]
  have eact : sched.set_action st s2 t = ok (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) t) :=
    eq_of_spec_fd (sched.set_action.spec s2 t)
  have epst : sched.possible_switch_to st s2 t = ok (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) t) := by
    unfold sched.possible_switch_to
    have erq : sched.in_release_queue st s2 t = ok false :=
      eq_of_spec_fd (WP.spec_mono (sched.in_release_queue.spec s2 t) fun _ e => by
        rw [e, inq2]; exact decide_eq_false (fun n => n r0))
    have ecd : sched.cur_domain st s2 = ok (L.mem s2 (domA t)) := by
      unfold sched.cur_domain
      exact eq_of_spec_fd (WP.spec_mono (obj.ks_get.spec s2 _) fun _ e => e.trans cdom)
    have ed : obj.Tcb.domain st t s2 = ok (L.mem s2 (domA t)) := eq_of_spec_fd (obj.Tcb.domain.spec s2 t)
    have ea : obj.Tcb.affinity st t s2 = ok (L.cpu s2) :=
      eq_of_spec_fd (WP.spec_mono (obj.Tcb.affinity.spec s2 t) fun _ e => by rw [e, aff2, w2.2.1])
    have eac : sched.action st s2 = ok 0#u64 := eq_of_spec_fd (WP.spec_mono (sched.action.spec s2) fun _ e => e.trans act2)
    have res0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by simp [sched.ACTION_RESUME_CURRENT]
    simp only [esc, erq, ecd, ed, ea, eac, eact, res0, L.cur_cpu_eq, bind_ok, hsc0, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
  have erun : sched.restart st ar s a t = ok (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION) t, a) := by
    unfold sched.restart
    simp only [estop, ecancel, eset, esc, espor, eres, esch, epst, bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte]
  rw [erun]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  have en : L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    rw [w2.2.1, nodeAt_of_ksb w2.1]
  -- the invariant through the three writes
  have h1 : SchedQueuesInv st T Cs Ω H s1 Q R := by
    rw [← e1]; exact inv_wr_field h ht (K := 3376#u64) (by simp) (by simp) (by simp)
  have h2 : SchedQueuesInv st T Cs Ω H s2 Q R := by
    have nb : ¬ Blocked (L.mem s1 (stA t)) := by
      rw [st1]; simp [Blocked, sched.TS_INACTIVE, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV,
        sched.TS_BLOCKED_ON_NTFN, sched.TS_BLOCKED_ON_REPLY]
    rw [← e3]
    exact (inv_set_state h1 ht not_blocked_restart (Or.inr nb)
      ⟨fun _ _ _ _ _ => run, fun _ _ _ => run, fun _ => run⟩).congrX empty_congr
  have h3 := inv_set_action h2 (v := t) (Or.inr (Or.inr ht)) (fun _ => ⟨by rw [st2]; exact run, fun c hc hm => by
    have ec : L.mem s2 (affA t) = c := h2.inR c hc t hm
    have := (h2.released t ht).2 (by rw [ec]; exact hm)
    rw [inq2] at this; exact this r0⟩)
  have al := nodeAt_aligned (h2.nodes _ h2.cur) (off := layout.node.SCHED_ACTION) (by rw [act_val]; omega) (by rw [act_val])
  refine ⟨trivial, by rw [en], h3.1, ?_, h3.2, ?_⟩
  · refine (w2.trans (writesIn_wr (v := t) al)).mono fun b hb => ?_
    rcases hb with (hb | hb) | hb
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (hb.trans en))
  · refine (L.mem_wr_ne al as_ fun e => ?_).trans st2
    rw [stA_eq] at e
    exact node_ne_field (h2.nodes _ h2.cur) (by rw [act_val]; omega) ht hta (by simp) (UScalar.eq_of_val_eq e)

end

end Fl4ProofsA64.P1

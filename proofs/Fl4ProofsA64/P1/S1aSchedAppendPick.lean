import Fl4ProofsA64.P1.S1aSchedPick
import Fl4ProofsA64.P1.FastSched
import Fl4ProofsA64.P1.S1aActRunExh

/-!
P1 (aarch64, Wave 36 slot 3): **`schedule` with an equal-priority candidate: the current thread runs on, the candidate is queued.**

The scheduler action names a thread `t` of the current thread `r`'s priority (255). `schedule` prepends `r` to its ready queue, appends `t`,
sets the action to choose-new and chooses the head, which is `r`; so `r` stays current and the queue at `(cpu, 255)` is `[t]`
(`sched.schedule.appendPickV`). The SC does not change and `REPROGRAM` is clear, so the tail only stores the current SC over itself and
sends pending IPIs.

The exit also carries the write set `AppendPickW`: the two threads' scheduler links and `IN_QUEUES` words, and of the current core's
node block only `CUR_THREAD`, `SCHED_ACTION`, the IPI pair and the ready-queue area (offsets from 136). `AppendPickW.keep_node`,
`AppendPickW.keep_field` and `AppendPickW.keep_domTime` read off what is unchanged (`CUR_SC`, `CONSUMED`, `REPROGRAM`, `IDLE_THREAD`,
thread states and priorities, the domain time).

`switch_sched_context_sameSc` is the general-store form of "switching to the current SC with `REPROGRAM` clear".

Premises: [P] `P0.ArchTotal`; the queue invariant at `s`; plain facts about words of `s` (no timer, no release head, domain time non-zero,
`REPROGRAM` clear, the two threads runnable, unqueued, priority 255, on this core; `r` bound to the active current SC). No [S].
`REPROGRAM = 0` at the entry of this `schedule` is for the caller: on the `restart` path of `S1aSchedResumeQ` (no postpone) none of
`restart`, `schedcontext.resume` or `possible_switch_to` writes it; the syscall entry before them is not covered here.
Not covered: the other `schedule` branches, SC change. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {A : Type _} {ar : machine.Arch A}

/-- The words `schedule` writes on this path (module docstring). -/
def AppendPickW (st : machine.Store S) [L : LawfulStore st] (s : S) (r t b : U64) : Prop :=
  LinkOf .Sched [r, t] b ∨ b = inqA r ∨ b = inqA t ∨
    L.NodeOf s (L.cpu s) (fun o => o = 0 ∨ o = 16 ∨ o = 120 ∨ o = 128 ∨ 136 ≤ o) b

theorem AppendPickW.keep_node {s s' : S} {r t : U64} (w : WritesIn st s s' (AppendPickW st s r t))
    (hT : TcbPlaced T) (hr : r ∈ T) (ht : t ∈ T) (hN : NodePlaced st T s (L.cpu s)) {o : U64} (ho : o.val < 136)
    (h8 : o.val % 8 = 0) (hne : o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 120 ∧ o.val ≠ 128) :
    L.mem s' (L.nodeAt s (L.cpu s) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
  have ho' : o.val < 4288 := by omega
  have hmem : ∀ x ∈ [r, t], x ∈ T := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  refine w.mem_eq (nodeAt_aligned hN ho' h8) ?_
  rintro (⟨x, hx, e | e⟩ | e | e | ⟨o', hp, hlt, -, e⟩)
  · exact nodeAt_ne_nextA hN ho' (hmem x hx) (hT x (hmem x hx)) _ e
  · exact nodeAt_ne_prevA hN ho' (hmem x hx) (hT x (hmem x hx)) _ e
  · exact inqA_ne_nodeAt hN ho' hr (hT r hr) e.symm
  · exact inqA_ne_nodeAt hN ho' ht (hT t ht) e.symm
  · exact nodeAt_ne hN ho' hlt (by omega) e

theorem AppendPickW.keep_field {s s' : S} {r t : U64} (w : WritesIn st s s' (AppendPickW st s r t))
    (hT : TcbPlaced T) (hr : r ∈ T) (ht : t ∈ T) (hN : NodePlaced st T s (L.cpu s)) {y K : U64} (hy : y ∈ T)
    (hK : K.val < 4096) (hK8 : K.val % 8 = 0)
    (hKl : K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) (hKq : K.val ≠ 3592) :
    L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K) := by
  have hmem : ∀ x ∈ [r, t], x ∈ T := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  let P : Nat → Prop := fun o => o = 0 ∨ o = 16 ∨ o = 120 ∨ o = 128 ∨ 136 ≤ o
  have n1 := qfoot_field (L := L) (s := s) (W := [r, t]) (c := L.cpu s) (P := P) (t := r) hT hmem hN hN hr hy
    hK hK8 hKl (fun _ => hKq)
  have n2 := qfoot_field (L := L) (s := s) (W := [r, t]) (c := L.cpu s) (P := P) (t := t) hT hmem hN hN ht hy
    hK hK8 hKl (fun _ => hKq)
  refine w.mem_eq (field_aligned (hT y hy) hK hK8) ?_
  rintro (hb | hb | hb | hb)
  · exact n1 (Or.inl hb)
  · exact n1 (Or.inr (Or.inr (Or.inl hb)))
  · exact n2 (Or.inr (Or.inr (Or.inl hb)))
  · exact n1 (Or.inr (Or.inl hb))

theorem AppendPickW.keep_domTime {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S} {r t : U64}
    (w : WritesIn st s s' (AppendPickW st s r t)) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hr : r ∈ T) (ht : t ∈ T) :
    L.mem s' (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) =
      L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) := by
  have d : layout.ks.DOMAIN_TIME.val = 16 := by simp [layout.ks.DOMAIN_TIME]
  have hv := ks_val h (o := layout.ks.DOMAIN_TIME) (by rw [d]; omega)
  have hmem : ∀ x ∈ [r, t], x ∈ T := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hN := h.nodes _ h.cur
  refine w.mem_eq (ks_aligned h (by rw [d]; omega) (by rw [d])) ?_
  rintro (⟨x, hx, e | e⟩ | e | e | ⟨o, -, hlt, -, e⟩) <;> have ev := congrArg UScalar.val e <;> rw [hv, d] at ev
  · have := nextA_inside (h.tcbs x (hmem x hx)) .Sched; have := h.ksOut x (hmem x hx); omega
  · have := prevA_inside (h.tcbs x (hmem x hx)) .Sched; have := h.ksOut x (hmem x hx); omega
  · rw [inqA_val (h.tcbs r hr)] at ev; have := h.ksOut r hr; omega
  · rw [inqA_val (h.tcbs t ht)] at ev; have := h.ksOut t ht; omega
  · rw [nodeAt_val hN hlt] at ev; simp only [LawfulStore.nodeBase] at ev; omega

/-- **Switching to the SC that is already current, with `REPROGRAM` clear**, only stores `CUR_SC` over itself. -/
theorem switch_sched_context_sameSc (s : S) (a : A) {sc : U64}
    (hcur : L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = sc) (hsc : L.mem s (scA (L.curW s)) = sc)
    (hrep : L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = 0#u64) :
    sched.switch_sched_context st ar s a = ok (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_SC) sc, a) := by
  have e1 : obj.Tcb.sc st (L.curW s) s = ok sc :=
    eq_of_spec_fd (WP.spec_mono (obj.Tcb.sc.spec s _) fun _ h => h.trans hsc)
  have e2 : sched.cur_sc st s = ok sc :=
    eq_of_spec_fd (WP.spec_mono (sched.cur_sc.spec s) fun _ h => h.trans hcur)
  have hne : core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc sc sc = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    simp [obj.Sc.Insts.CoreCmpPartialEqSc.eq]
  have e3 : obj.node_get st s (L.cpu s) layout.node.REPROGRAM = ok 0#u64 :=
    eq_of_spec_fd (WP.spec_mono (obj.node_get.spec s _ _) fun _ h => h.trans hrep)
  unfold sched.switch_sched_context
  rw [cur_thread_ok, bind_ok, e1, bind_ok, e2, bind_ok, hne, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, L.cur_cpu_eq, e3, bne_self_eq_false]
  rw [eq_of_spec_fd (obj.node_set.spec (L := L) s _ _ _)]
  simp only [bind_ok]

set_option maxHeartbeats 1000000 in
/-- **`schedule` with an equal-priority candidate** (module docstring). -/
theorem sched.schedule.appendPickV (hA : P0.ArchTotal ar) (s : S) (a : A) {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {r t sc : U64} (h : SchedQueuesInv st T Cs Ω H s Q R)
    (htm : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) = 0#u64)
    (hdt : L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hrep : L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = 0#u64)
    (hcur : L.curW s = r) (hnidle : r ≠ L.idleW s) (hrrun : Runnable (L.mem s (stA r)))
    (hrinq : L.mem s (inqA r) = 0#u64) (hrsc : L.mem s (scA r) = sc) (hsc0 : sc ≠ 0#u64)
    (hactive : L.mem s (maxA sc) ≠ 0#u64) (hcsc : L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = sc)
    (hact : L.actionW s = t) (htT : t ∈ T) (tne : t ≠ r) (htrun : Runnable (L.mem s (stA t)))
    (htinq : L.mem s (inqA t) = 0#u64)
    (hpr : L.mem s (prioA r) = 255#u64) (hpt : L.mem s (prioA t) = 255#u64)
    (har : L.mem s (affA r) = L.cpu s) (hat : L.mem s (affA t) = L.cpu s) (hq : Q (L.cpu s) 255#u64 = []) :
    sched.schedule st ar s a ⦃ s' _ =>
      L.curW s' = r ∧ L.actionW s' = 0#u64 ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 [t])) R ∧
      L.mem s' (inqA t) = sched.Q_QUEUED ∧ L.mem s' (inqA r) = 0#u64 ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = sc ∧
      WritesIn st s s' (AppendPickW st s r t) ⦄ := by
  have hrT : r ∈ T := hcur ▸ h.curT
  have hN := h.nodes _ h.cur
  have h255 : (255#u64 : U64).val = 255 := by decide
  have q0 : (0#u64 &&& sched.Q_QUEUED) = 0#u64 := by simp [sched.Q_QUEUED]
  have r0 : (0#u64 &&& sched.Q_RELEASE) = 0#u64 := by simp [sched.Q_RELEASE]
  have qor : (0#u64 ||| sched.Q_QUEUED) = sched.Q_QUEUED := by simp [sched.Q_QUEUED]
  have qne : (sched.Q_QUEUED &&& sched.Q_QUEUED) ≠ 0#u64 := by simp [sched.Q_QUEUED]
  have qclr : (sched.Q_QUEUED &&& ~~~sched.Q_QUEUED) = 0#u64 := by unfold sched.Q_QUEUED; rfl
  -- composing and building writes inside `AppendPickW`
  have step : ∀ {x y : S}, WritesIn st s x (AppendPickW st s r t) → WritesIn st x y (AppendPickW st s r t) →
      WritesIn st s y (AppendPickW st s r t) := fun p q => (p.trans q).mono fun _ hb => hb.elim id id
  have toW : ∀ {x : S} {W : List U64} {u : U64}, L.ksb x = L.ksb s → (∀ w ∈ W, w = r ∨ w = t) → (u = r ∨ u = t) →
      L.cpu x = L.cpu s → ∀ b, L.QFootS x W (L.cpu s) (136 ≤ ·) u b → AppendPickW st s r t b := by
    intro x W u hk hW hu hc b hb
    rcases hb with ⟨w, hw, e⟩ | ⟨o, ho, h1, h2, e⟩ | e | ⟨hne, -⟩
    · refine Or.inl ⟨w, ?_, e⟩
      rcases hW w hw with rfl | rfl <;> simp
    · exact Or.inr (Or.inr (Or.inr ⟨o, Or.inr (Or.inr (Or.inr (Or.inr ho))), h1, h2, by rw [e, nodeAt_of_ksb hk]⟩))
    · rcases hu with rfl | rfl
      exacts [Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e))]
    · exact absurd hc.symm hne
  have nodeW : ∀ (x : S) (o v : U64), L.ksb x = L.ksb s → L.cpu x = L.cpu s →
      (o.val = 0 ∨ o.val = 16 ∨ o.val = 120 ∨ o.val = 128 ∨ 136 ≤ o.val) → o.val < 4288 → o.val % 8 = 0 →
      WritesIn st x (L.wr x (L.nodeAt x (L.cpu x) o) v) (AppendPickW st s r t) := by
    intro x o v hk hc hp ho h8
    rw [hc, nodeAt_of_ksb hk]
    exact (writesIn_wr (nodeAt_aligned hN ho h8)).mono fun b hb => Or.inr (Or.inr (Or.inr ⟨o, hp, ho, h8, hb⟩))
  have fld : ∀ {x : S}, WritesIn st s x (AppendPickW st s r t) → ∀ y ∈ T,
      L.mem x (prioA y) = L.mem s (prioA y) ∧ L.mem x (affA y) = L.mem s (affA y) ∧
      L.mem x (stA y) = L.mem s (stA y) ∧ L.mem x (scA y) = L.mem s (scA y) := fun w y hy =>
    ⟨AppendPickW.keep_field w h.tcbs hrT htT hN hy (by simp) (by simp) (by simp) (by simp),
     AppendPickW.keep_field w h.tcbs hrT htT hN hy (by simp) (by simp) (by simp) (by simp),
     by rw [stA_eq]; exact AppendPickW.keep_field w h.tcbs hrT htT hN hy (by simp) (by simp) (by simp) (by simp),
     AppendPickW.keep_field w h.tcbs hrT htT hN hy (by simp) (by simp) (by simp) (by simp)⟩
  have ht0 : t ≠ 0#u64 := fun e => (h.tcbs t htT).ne0 (by rw [e]; rfl)
  have ht1 : t ≠ sched.ACTION_CHOOSE_NEW := fun e => by
    have := (h.tcbs t htT).align; rw [e, choose_val] at this; exact absurd this (by decide)
  have haw : sched.awaken st ar s a = ok (s, a) := by
    unfold sched.awaken
    rw [timer_fire_none ar s a (Or.inl htm)]
    simp only [bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
    rw [awaken_loop_none s _ (Or.inl hrh)]
    simp only [bind_ok, bind_tc_ok]
  have eact : sched.action st s = ok t := eq_of_spec_fd (WP.spec_mono (sched.action.spec s) fun _ e => e.trans hact)
  have esch : sched.is_schedulable st s r = ok true :=
    eq_of_spec_fd (W7.R.ST.sched.is_schedulable.true_of s r hrrun (by rw [hrsc]; exact hsc0) (by rw [hrinq]; exact r0)
      (by rw [hrsc]; exact hactive))
  have c0 : (t != sched.ACTION_RESUME_CURRENT) = true := by simp [sched.ACTION_RESUME_CURRENT, ht0]
  unfold sched.schedule
  rw [haw]
  simp only [bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  rw [check_domain_time_one]
  simp only [bind_ok]
  rw [eact]
  simp only [bind_ok, c0, ↓reduceIte]
  refine WP.spec_bind (Pₘ := fun p => SchedQueuesInv st T Cs Ω H p.1
      (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 [t])) R ∧
    WritesIn st s p.1 (AppendPickW st s r t) ∧ L.curW p.1 = r ∧ L.mem p.1 (inqA r) = 0#u64 ∧
    L.mem p.1 (inqA t) = sched.Q_QUEUED) ?_ ?_
  · rw [cur_thread_ok, hcur]
    simp only [bind_ok]
    rw [esch]
    simp only [bind_ok, ↓reduceIte]
    -- `enqueue r`
    have hcr := h.aff r hrT
    have hpr' := h.prio r hrT
    refine WP.spec_bind (WP.spec_and
      (sched.enqueue.inv s r Q R h hrT (fun _ => by rw [hrinq]; exact r0) (fun _ => hrrun))
      (sched.enqueue.footS s r _ h.tcbs hrT hpr' (h.nodes _ hcr) hN ((h.ready _ hcr).1.rel _ hpr')
        (fun h0 => h.notQ hrT h0 hcr hpr'))) ?_
    rintro s1 ⟨h1, w1, i1⟩
    rw [hrinq, if_neg (not_not.2 q0), har, hpr, hq] at h1
    rw [har, hpr, hq] at w1
    rw [hrinq, if_neg (not_not.2 q0), qor] at i1
    have W1 : WritesIn st s s1 (AppendPickW st s r t) :=
      w1.mono (toW rfl (by intro w hw; simp at hw; exact Or.inl hw) (Or.inl rfl) rfl)
    have m1 : ∀ w ∈ [r], w ∈ T := by intro w hw; simp at hw; exact hw ▸ hrT
    have it1 : L.mem s1 (inqA t) = 0#u64 :=
      (inq_qfoot h.tcbs m1 hN hN hrT (w1.mono fun _ hb => hb.toQFoot) htT tne).trans htinq
    have node1 : ∀ o : U64, o.val < 136 → o.val % 8 = 0 →
        L.mem s1 (L.nodeAt s1 (L.cpu s1) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
      intro o ho h8
      have ho' : o.val < 4288 := by omega
      rw [W1.2.1, nodeAt_of_ksb W1.1]
      refine w1.mem_eq (nodeAt_aligned hN ho' h8) ?_
      rintro (⟨w, hw, e | e⟩ | ⟨o', hp, hlt, -, e⟩ | e | ⟨hne, -⟩)
      · exact nodeAt_ne_nextA hN ho' (m1 w hw) (h.tcbs w (m1 w hw)) _ e
      · exact nodeAt_ne_prevA hN ho' (m1 w hw) (h.tcbs w (m1 w hw)) _ e
      · exact nodeAt_ne hN ho' hlt (by omega) e
      · exact inqA_ne_nodeAt hN ho' hrT (h.tcbs r hrT) e.symm
      · exact hne rfl
    have ec1 : L.curW s1 = r := (node1 _ (by rw [curth0]; omega) (by rw [curth0])).trans hcur
    have ei1 : L.idleW s1 = L.idleW s := node1 _ (by rw [idle8]; omega) (by rw [idle8])
    -- the candidate has the same priority: `append t`
    rw [if_neg ht1, cur_thread_ok, ec1]
    simp only [bind_ok]
    rw [eq_of_spec_fd (y := L.idleW s1) (sched.idle_thread.spec' s1)]
    have eeq : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq r (L.idleW s1) = ok false := by
      unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; rw [ei1]; simp [hnidle]
    have ept : obj.Tcb.prio st t s1 = ok 255#u64 :=
      eq_of_spec_fd (WP.spec_mono (obj.Tcb.prio.spec s1 t) fun _ e => e.trans ((fld W1 t htT).1.trans hpt))
    have epr : obj.Tcb.prio st r s1 = ok 255#u64 :=
      eq_of_spec_fd (WP.spec_mono (obj.Tcb.prio.spec s1 r) fun _ e => e.trans ((fld W1 r hrT).1.trans hpr))
    simp only [bind_ok, eeq, ept, epr, Bool.false_eq_true, ↓reduceIte, lt_irrefl]
    have hct := h1.aff t htT
    have hpt' := h1.prio t htT
    refine WP.spec_bind (WP.spec_and
      (sched.append.inv s1 t _ R h1 htT (fun _ => by rw [it1]; exact r0)
        (fun _ => by rw [(fld W1 t htT).2.2.1]; exact htrun))
      (sched.append.footS s1 t _ h1.tcbs htT hpt' (h1.nodes _ hct) (h1.nodes _ h1.cur) ((h1.ready _ hct).1.rel _ hpt')
        (fun h0 => h1.notQ htT h0 hct hpt'))) ?_
    rintro s2 ⟨h2, w2, i2⟩
    have a1 : L.mem s1 (affA t) = L.cpu s := (fld W1 t htT).2.1.trans hat
    have p1 : L.mem s1 (prioA t) = 255#u64 := (fld W1 t htT).1.trans hpt
    rw [it1, if_neg (not_not.2 q0), a1, p1] at h2
    simp only [Function.update_self, Function.update_idem, List.singleton_append] at h2
    rw [a1, p1] at w2
    simp only [Function.update_self] at w2
    have W2 : WritesIn st s s2 (AppendPickW st s r t) :=
      step W1 (w2.mono (toW W1.1 (by intro w hw; simp at hw; rcases hw with h | h <;> simp [h]) (Or.inr rfl) W1.2.1))
    have m2 : ∀ w ∈ [t, r], w ∈ T := by
      intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    have ir2 : L.mem s2 (inqA r) = sched.Q_QUEUED :=
      (inq_qfoot h1.tcbs m2 (by rw [← W1.2.1]; exact h1.nodes _ h1.cur) (h1.nodes _ h1.cur) htT
        (w2.mono fun _ hb => hb.toQFoot) hrT tne.symm).trans i1
    rw [it1, if_neg (not_not.2 q0), qor] at i2
    step with sched.set_action.spec as ⟨s3, e3⟩
    have h3 := (inv_set_action h2 (v := sched.ACTION_CHOOSE_NEW) (Or.inr (Or.inl choose_val))
      (fun hm => absurd (h2.tcbs _ hm).align (by rw [choose_val]; decide))).1
    rw [← e3] at h3
    have w3 : WritesIn st s2 s3 (AppendPickW st s r t) := by
      rw [e3]
      exact nodeW s2 _ _ W2.1 W2.2.1 (Or.inr (Or.inl act_val)) (by rw [act_val]; omega) (by rw [act_val])
    have W3 := step W2 w3
    have inq3 : ∀ y ∈ T, L.mem s3 (inqA y) = L.mem s2 (inqA y) := by
      intro y hy
      have hN2 := h2.nodes _ h2.cur
      have al := nodeAt_aligned hN2 (off := layout.node.SCHED_ACTION) (by rw [act_val]; omega) (by rw [act_val])
      rw [e3]
      exact L.mem_wr_ne al (inqA_aligned (h2.tcbs y hy))
        (fun e => inqA_ne_nodeAt hN2 (by rw [act_val]; omega) hy (h2.tcbs y hy) (UScalar.eq_of_val_eq e).symm)
    -- choose: the head of `(cpu, 255)` is `r`
    unfold sched.schedule_choose_new_thread
    have edt : sched.domain_time st s3 = ok (L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME)) := by
      unfold sched.domain_time
      refine eq_of_spec_fd (WP.spec_mono (obj.ks_get.spec s3 _) fun _ e => ?_)
      rw [e, W3.1]
      exact AppendPickW.keep_domTime W3 h hrT htT
    rw [edt]
    simp only [bind_ok, if_neg hdt]
    have hQ : (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 [r, t])) (L.cpu s3) 255#u64 = [r, t] := by
      rw [W3.2.1]; simp
    rw [sched.choose_thread.eq_switch hA s3 a _ R h3 (p0 := 255#u64) (by rw [h255]; omega) (by rw [hQ]; simp)
      (fun p' hp' _ => by rw [h255]; omega), hQ]
    simp only [List.headD_cons]
    unfold sched.switch_to_thread
    refine WP.spec_bind (set_vm_root_same hA s3 a r) ?_
    rintro ⟨s3', a3⟩ e
    simp only [WP.uncurry'_pair] at e
    subst e
    have ir3 : L.mem s3' (inqA r) = sched.Q_QUEUED := (inq3 r hrT).trans ir2
    have a3r : L.mem s3' (affA r) = L.cpu s := (fld W3 r hrT).2.1.trans har
    have p3r : L.mem s3' (prioA r) = 255#u64 := (fld W3 r hrT).1.trans hpr
    have hcr3 := h3.aff r hrT
    have hpr3 := h3.prio r hrT
    refine WP.spec_bind (WP.spec_and (sched.dequeue.inv s3' r _ R h3 hrT)
      (sched.dequeue.footS s3' r _ h3.tcbs hrT hpr3 (h3.nodes _ hcr3) (h3.nodes _ h3.cur) ((h3.ready _ hcr3).1.rel _ hpr3)
        (h3.queued r hrT).1)) ?_
    rintro s4 ⟨h4, w4, i4⟩
    rw [ir3, if_pos qne, a3r, p3r] at h4
    simp only [Function.update_self, Function.update_idem, List.erase_cons_head] at h4
    rw [a3r, p3r] at w4
    simp only [Function.update_self] at w4
    rw [ir3, if_pos qne, qclr] at i4
    have W4 : WritesIn st s s4 (AppendPickW st s r t) :=
      step W3 (w4.mono (toW W3.1 (by intro w hw; simp at hw; exact hw) (Or.inl rfl) W3.2.1))
    have m4 : ∀ w ∈ [r, t], w ∈ T := by
      intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    have it4 : L.mem s4 (inqA t) = sched.Q_QUEUED :=
      (inq_qfoot h3.tcbs m4 (by rw [← W3.2.1]; exact h3.nodes _ h3.cur) (h3.nodes _ h3.cur) hrT
        (w4.mono fun _ hb => hb.toQFoot) htT tne).trans ((inq3 t htT).trans i2)
    step with sched.set_cur_thread.spec as ⟨s5, e5⟩
    try simp only [WP.spec_ok, WP.uncurry'_pair]
    have h5 := inv_set_cur h4 hrT
    rw [← e5] at h5
    have w5 : WritesIn st s4 s5 (AppendPickW st s r t) := by
      rw [e5]
      exact nodeW s4 _ _ W4.1 W4.2.1 (Or.inl curth0) (by rw [curth0]; omega) (by rw [curth0])
    have al := nodeAt_aligned (h4.nodes _ h4.cur) (off := layout.node.CUR_THREAD) (by rw [curth0]; omega) (by rw [curth0])
    have inq5 : ∀ y ∈ T, L.mem s5 (inqA y) = L.mem s4 (inqA y) := by
      intro y hy
      rw [e5]
      exact L.mem_wr_ne al (inqA_aligned (h4.tcbs y hy))
        (fun e => inqA_ne_nodeAt (h4.nodes _ h4.cur) (by rw [curth0]; omega) hy (h4.tcbs y hy) (UScalar.eq_of_val_eq e).symm)
    refine ⟨h5, step W4 w5, ?_, (inq5 r hrT).trans i4, (inq5 t htT).trans it4⟩
    unfold LawfulStore.curW
    rw [e5]
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact L.mem_wr_same al
  · rintro ⟨s5, a5⟩ ⟨h5, W5, ec5, ir5, it5⟩
    simp only [WP.uncurry'_pair] at h5 W5 ec5 ir5 it5 ⊢
    step with sched.set_action.spec as ⟨s6, e6⟩
    have res0 : sched.ACTION_RESUME_CURRENT = 0#u64 := by simp [sched.ACTION_RESUME_CURRENT]
    have p6 := inv_set_action h5 (v := sched.ACTION_RESUME_CURRENT) (Or.inl res0)
      (fun hm => absurd (h5.tcbs _ hm).ne0 (by rw [res0]; simp))
    rw [← e6] at p6
    obtain ⟨h6, act6⟩ := p6
    have al6 := nodeAt_aligned (h5.nodes _ h5.cur) (off := layout.node.SCHED_ACTION) (by rw [act_val]; omega) (by rw [act_val])
    have W6 : WritesIn st s s6 (AppendPickW st s r t) := step W5 (by
      rw [e6]
      exact nodeW s5 _ _ W5.1 W5.2.1 (Or.inr (Or.inl act_val)) (by rw [act_val]; omega) (by rw [act_val]))
    have ec6 : L.curW s6 = r := by
      refine Eq.trans ?_ ec5
      unfold LawfulStore.curW
      rw [e6]
      simp only [LawfulStore.cpu_wr, nodeAt_wr]
      rw [rd_node_wr_node (h5.nodes _ h5.cur) (by rw [act_val]; omega) (by rw [curth0]; omega) (by rw [act_val])
        (by rw [curth0]), if_neg (by rw [act_val, curth0]; omega)]
    have inq6 : ∀ y ∈ T, L.mem s6 (inqA y) = L.mem s5 (inqA y) := by
      intro y hy
      rw [e6]
      exact L.mem_wr_ne al6 (inqA_aligned (h5.tcbs y hy))
        (fun e => inqA_ne_nodeAt (h5.nodes _ h5.cur) (by rw [act_val]; omega) hy (h5.tcbs y hy) (UScalar.eq_of_val_eq e).symm)
    have csv : layout.node.CUR_SC.val = 24 := by simp [layout.node.CUR_SC]
    have rpv : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    have node6 : ∀ o : U64, o.val < 136 → o.val % 8 = 0 → (o.val ≠ 0 ∧ o.val ≠ 16 ∧ o.val ≠ 120 ∧ o.val ≠ 128) →
        L.mem s6 (L.nodeAt s6 (L.cpu s6) o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho h8 hne => by
      rw [W6.2.1, nodeAt_of_ksb W6.1]
      exact AppendPickW.keep_node W6 h.tcbs hrT htT hN ho h8 hne
    have cs6 : L.mem s6 (L.nodeAt s6 (L.cpu s6) layout.node.CUR_SC) = sc :=
      (node6 _ (by rw [csv]; omega) (by rw [csv]) (by rw [csv]; omega)).trans hcsc
    have rp6 : L.mem s6 (L.nodeAt s6 (L.cpu s6) layout.node.REPROGRAM) = 0#u64 :=
      (node6 _ (by rw [rpv]; omega) (by rw [rpv]) (by rw [rpv]; omega)).trans hrep
    rw [switch_sched_context_sameSc s6 a5 cs6 (by rw [ec6, (fld W6 r hrT).2.2.2]; exact hrsc) rp6]
    simp only [bind_ok, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
    -- the `CUR_SC` store writes the value already there
    generalize e7 : L.wr s6 (L.nodeAt s6 (L.cpu s6) layout.node.CUR_SC) sc = s7
    have hN6 := h6.nodes _ h6.cur
    have al7 := nodeAt_aligned hN6 (off := layout.node.CUR_SC) (by rw [csv]; omega) (by rw [csv])
    have same : ∀ b, Aligned b → L.mem s7 b = L.mem s6 b := by
      intro b hb
      rw [← e7]
      by_cases e : (L.nodeAt s6 (L.cpu s6) layout.node.CUR_SC).val = b.val
      · rw [← UScalar.eq_of_val_eq e, L.mem_wr_same al7, cs6]
      · exact L.mem_wr_ne al7 hb e
    have k7 : L.ksb s7 = L.ksb s6 := by rw [← e7]; simp
    have c7 : L.cpu s7 = L.cpu s6 := by rw [← e7]; simp
    have w67 : WritesIn st s6 s7 (fun _ => False) := ⟨k7, c7, fun b hb _ => same b hb⟩
    have W7 : WritesIn st s s7 (AppendPickW st s r t) := step W6 (w67.mono fun _ hb => hb.elim)
    have h7 : SchedQueuesInv st T Cs Ω H s7 (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 [t])) R :=
      inv_of_free h6 (w67.mono fun _ hb => hb.elim)
    have rp7 : obj.node_get st s7 (L.cpu s7) layout.node.REPROGRAM = ok 0#u64 := by
      refine eq_of_spec_fd (WP.spec_mono (obj.node_get.spec s7 _ _) fun _ e => ?_)
      rw [e, c7, nodeAt_of_ksb k7, same _ (nodeAt_aligned hN6 (by rw [rpv]; omega) (by rw [rpv]))]
      exact rp6
    rw [L.cur_cpu_eq]
    simp only [bind_ok, rp7, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.uncurry_apply_pair]
    refine WP.spec_mono (smp.send_pending.two hA s7 a5 (h7.nodes _ h7.cur)) fun p hp => ?_
    obtain ⟨s8, a8⟩ := p
    simp only [WP.uncurry'_pair] at hp ⊢
    have ipi : layout.node.IPI_PENDING.val = 120 := by simp [layout.node.IPI_PENDING]
    have iph : layout.node.IPI_PENDING_HI.val = 128 := by simp [layout.node.IPI_PENDING_HI]
    have free : WritesIn st s7 s8 (fun b => ∃ o : U64, (o.val = 120 ∨ o.val = 128) ∧ b = L.nodeAt s7 (L.cpu s7) o) := by
      rcases hp with rfl | ⟨m, wa, wb⟩
      · exact WritesIn.refl _ _
      · refine (wa.trans wb).mono fun b hb => ?_
        rcases hb with hb | hb
        · exact ⟨_, Or.inl ipi, hb⟩
        · exact ⟨_, Or.inr iph, by rw [hb, wa.2.1, nodeAt_of_ksb wa.1]⟩
    have h8 : SchedQueuesInv st T Cs Ω H s8 (Function.update Q (L.cpu s) (Function.update (Q (L.cpu s)) 255#u64 [t])) R :=
      inv_of_free h7 (free.mono fun b ⟨o, ho, e⟩ => Or.inr ⟨_, h7.cur, o, by unfold LowFree; omega, e⟩)
    have W8 : WritesIn st s s8 (AppendPickW st s r t) := step W7 (free.mono fun b ⟨o, ho, e⟩ =>
      Or.inr (Or.inr (Or.inr ⟨o, by omega, by omega, by omega, by rw [e, W7.2.1, nodeAt_of_ksb W7.1]⟩)))
    have tail : ∀ o : U64, o.val < 120 → o.val % 8 = 0 →
        L.mem s8 (L.nodeAt s6 (L.cpu s6) o) = L.mem s6 (L.nodeAt s6 (L.cpu s6) o) := by
      intro o ho ho8
      have al := nodeAt_aligned hN6 (off := o) (by omega) ho8
      rw [free.mem_eq al, same _ al]
      rintro ⟨o', ho', e⟩
      rw [c7, nodeAt_of_ksb k7] at e
      exact nodeAt_ne hN6 (by omega) (by omega) (by omega) e
    have tinq : ∀ y ∈ T, L.mem s8 (inqA y) = L.mem s6 (inqA y) := by
      intro y hy
      have al := inqA_aligned (h6.tcbs y hy)
      rw [free.mem_eq al, same _ al]
      rintro ⟨o', ho', e⟩
      rw [c7, nodeAt_of_ksb k7] at e
      exact inqA_ne_nodeAt hN6 (by omega) hy (h6.tcbs y hy) e
    have e86 : L.cpu s8 = L.cpu s6 := free.2.1.trans c7
    have k86 : L.ksb s8 = L.ksb s6 := free.1.trans k7
    refine ⟨?_, ?_, h8, ?_, ?_, ?_, W8⟩
    · unfold LawfulStore.curW
      rw [e86, nodeAt_of_ksb k86, tail _ (by rw [curth0]; omega) (by rw [curth0])]
      exact ec6
    · unfold LawfulStore.actionW
      rw [e86, nodeAt_of_ksb k86, tail _ (by rw [act_val]; omega) (by rw [act_val])]
      exact act6.trans res0
    · rw [tinq t htT, inq6 t htT, it5]
    · rw [tinq r hrT, inq6 r hrT, ir5]
    · rw [← nodeAt_of_ksb W6.1, ← W6.2.1, tail _ (by rw [csv]; omega) (by rw [csv])]
      exact cs6

end

end Fl4ProofsA64.P1

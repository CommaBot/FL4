-- AArch64 port of Fl4Proofs.P2.AccessSched (proofs/scratch/a64/port.py): the x86_64 text, re-checked
-- over Fl4CoreA64. Edits beyond the renaming are marked `-- a64:`.
/-
# P2: guarded-store lemmas for the scheduler and SC callees of the local paths

Built on `P2/AccessLeaf.lean` (one-word accessors), for the per-path
obligation of `P2/PathObl.lean`: each callee `f` gets `f.guard`, the run on
`guard st R W` is the run on `st`, given that the words it may read are in `R`
and the words it may write are in `W`. Membership hypotheses are stated at the
callee's entry state, with P1's address abbreviations (`ctA`, `regA`, `rtA`,
`headA`, …); a hypothesis may cover a word a given run does not touch (the
caller's `ReadSet` must then hold it too). Shared by every local-path line.

* `bind_guard_congr`: composing along a bind (the continuation only at the
  values the real run produces); `loop_guard_congr`: along a loop (an
  invariant of the real loop states and a decreasing measure);
* registers: `obj.Tcb.reg.guard`, `obj.Tcb.set_reg.guard`;
* timestamps: `sched.update_timestamp.guard` (one domain: the node's
  `CUR_TIME` and `CONSUMED`);
* refills: `obj.Sc.r_time.guard`, `r_amount`, `sporadic.get`, `head`,
  `capacity`, `sufficient` (`RdHead`: the SC's head index and head refill);
* checks: `sched.in_release_queue.guard`, `sched.queued.guard`,
  `sched.is_cur_domain_expired.guard` (one domain: no access),
  `fastpath.schedulable_here.guard` (a64: and `guard_far`, a handler homed elsewhere), `sched.highest_prio.guard`,
  `sched.is_highest_prio.guard` (the node's bitmap words),
  `sporadic.cur_time.guard`, `sporadic.ready.guard`;
* `switch_to` helpers: `sched.set_cur_thread.guard`, `sched.set_reprogram.guard`,
  `sporadic.sc_constant_bandwidth.guard`, `sporadic.is_round_robin.guard`,
  `vspace.kernel_root.guard`, a64: AArch64's own `smp.send_pending.guard` (two `IPI_PENDING` words) and
  `vspace.set_kernel_vm_root.guard`;
* a64, AArch64's own: `vcpu.bound.guard` (the handler's `VCPU` word), `obj.Ep.state.guard`;
* a64, read values (x86_64 `P1/FastFaultInv.lean`'s, on AArch64): `cde_one`, `cur_domain_ok`, `is_null_ok`,
  `tcb_sc_ok`, `ready_ok`, `td_ok`, `aff_ok`, `dom_ok`, `inrel_ok`, `queued_ok`, `HereF`, **`here_facts`**
  (an accepted `schedulable_here s d` checked `d`'s `AFFINITY` is this core).

No premises.
-/
import Fl4ProofsA64.P2.GuardGE  -- a64: x86_64 AccessLeaf + FastVmDecline + FastRRFoot
import Fl4ProofsA64.P1.LocalVcpuKeep  -- a64: ctA / cnA / regA / node_get_ok (x86_64 FastVmDecline / FastRRFoot)
open Aeneas Aeneas.Std Result

/-! ## a64: read values and what an accepted `schedulable_here` checked (x86_64 `P1/FastFaultInv.lean`) -/

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

theorem cur_domain_ok (s : S) :
    sched.cur_domain st s = ok (L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN)) := by
  unfold sched.cur_domain obj.ks_get; simp only [L.ks_base_eq, bind_ok, lift, L.read_eq]

theorem cde_one (s : S) : sched.is_cur_domain_expired st s = ok false := by
  unfold sched.is_cur_domain_expired; rw [if_neg num_domains_one]

theorem is_null_ok (t : U64) : obj.Tcb.is_null t = ok (decide (t = 0#u64)) := eq_of_spec_fd (obj.Tcb.is_null.spec t)
theorem tcb_sc_ok (s : S) (t : U64) : obj.Tcb.sc st t s = ok (L.mem s (scA t)) := eq_of_spec_fd (obj.Tcb.sc.spec s t)
theorem ready_ok (s : S) (c : U64) :
    sporadic.ready st s c = ok (decide ((L.refill s c (L.rhead s c)).time ≤ L.curTime s)) :=
  eq_of_spec_fd (sporadic.ready.spec s c)
theorem td_ok (s : S) (t : U64) : obj.Tcb.timer_deadline st t s = ok (L.mem s (tdA t)) :=
  eq_of_spec_fd (obj.Tcb.timer_deadline.val s t)
theorem aff_ok (s : S) (t : U64) : obj.Tcb.affinity st t s = ok (L.mem s (affA t)) :=
  eq_of_spec_fd (obj.Tcb.affinity.spec s t)
theorem dom_ok (s : S) (t : U64) : obj.Tcb.domain st t s = ok (L.mem s (domA t)) :=
  eq_of_spec_fd (obj.Tcb.domain.spec s t)
theorem inrel_ok (s : S) (t : U64) :
    sched.in_release_queue st s t = ok (decide ((L.mem s (inqA t) &&& sched.Q_RELEASE) ≠ 0#u64)) :=
  eq_of_spec_fd (sched.in_release_queue.spec s t)
theorem queued_ok (s : S) (t : U64) :
    sched.queued st s t = ok (decide ((L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64)) :=
  eq_of_spec_fd (sched.queued.spec s t)

/-- **What an accepted `schedulable_here s d` checked.** -/
structure HereF (s : S) (d : U64) : Prop where
  nd : NoDue (L := L) s
  dt : L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME) ≠ 0#u64
  aff : L.mem s (affA d) = L.cpu s
  dom : L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN) = L.mem s (domA d)
  sc : L.mem s (scA d) ≠ 0#u64
  nr : (L.mem s (inqA d) &&& sched.Q_RELEASE) = 0#u64
  nq : (L.mem s (inqA d) &&& sched.Q_QUEUED) = 0#u64

theorem here_facts {s : S} {d : U64} (h : fastpath.schedulable_here st s d = ok true) : HereF (L := L) s d := by
  unfold fastpath.schedulable_here at h
  simp only [L.cur_cpu_eq, cur_time_ok, cde_one, domain_time_eq, cur_domain_ok, node_get_ok, is_null_ok,
    tcb_sc_ok, ready_ok, td_ok, aff_ok, dom_ok, inrel_ok, queued_ok, bind_ok, decide_eq_true_eq,
    Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    by_contra h0
    try push_neg at h0
    first
      | (simp [h0, ite_self] at h <;> exact absurd (ok_inj_ff h) (by decide))
      | (have h1 := Ne.symm h0
         simp [h1, ite_self] at h <;> exact absurd (ok_inj_ff h) (by decide))

end

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]

-- a64: `bind_guard_congr` is `P2/GuardBase.lean`'s (the same text).

/-- Composing along a loop: an invariant `I` of the (real) loop states, under
which the guarded body equals the real one, kept by the real body's `cont`
steps with a decreasing measure. -/
theorem loop_guard_congr {α β : Type} {body body' : α → Result (ControlFlow α β)} (I : α → Prop)
    (μ : α → Nat) (hstep : ∀ x, I x → body' x = body x ∧
      ∀ y, body x = ok (ControlFlow.cont y) → I y ∧ μ y < μ x) :
    ∀ x, I x → loop body' x = loop body x := by
  suffices H : ∀ n x, μ x = n → I x → loop body' x = loop body x from fun x hx => H _ x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    obtain ⟨he, hc⟩ := hstep x hx
    unfold loop
    rw [he]
    refine bind_guard_congr rfl fun r hr => ?_
    cases r with
    | cont y =>
      obtain ⟨hy, hlt⟩ := hc y hr
      exact ih (μ y) (hn ▸ hlt) y rfl hy
    | done z => rfl

/-! ## Registers -/

theorem obj.Tcb.reg.guard (t : obj.Tcb) (s : S) (r : U64) (h : R (regA t r)) :
    obj.Tcb.reg gS t s r = obj.Tcb.reg st t s r := by
  unfold obj.Tcb.reg
  simp only [lift, bind_ok]
  exact gst_read_of h rfl

theorem obj.Tcb.set_reg.guard (t : obj.Tcb) (s : S) (r v : U64) (h : W (regA t r)) :
    obj.Tcb.set_reg gS t s r v = obj.Tcb.set_reg st t s r v := by
  unfold obj.Tcb.set_reg
  simp only [lift, bind_ok]
  exact gst_write_of h rfl

/-! ## Refills -/

theorem obj.Sc.r_time.guard (sc : obj.Sc) (s : S) (i : U64) (h : R (rtA sc i)) :
    obj.Sc.r_time gS sc s i = obj.Sc.r_time st sc s i := by
  unfold obj.Sc.r_time
  rw [eq_ok_of_spec (obj.Sc.refill_addr.spec sc i)]
  simp only [bind_ok]
  exact gst_read h

theorem obj.Sc.r_amount.guard (sc : obj.Sc) (s : S) (i : U64) (h : R (raA sc i)) :
    obj.Sc.r_amount gS sc s i = obj.Sc.r_amount st sc s i := by
  unfold obj.Sc.r_amount
  rw [eq_ok_of_spec (obj.Sc.refill_addr.spec sc i)]
  simp only [lift, bind_ok]
  exact gst_read_of h rfl

theorem sporadic.get.guard (s : S) (sc : obj.Sc) (i : U64) (ht : R (rtA sc i)) (ha : R (raA sc i)) :
    sporadic.get gS s sc i = sporadic.get st s sc i := by
  unfold sporadic.get
  rw [obj.Sc.r_time.guard sc s i ht, obj.Sc.r_amount.guard sc s i ha]

section law
variable [L : LawfulStore st]

/-- The words `sporadic.head` reads: the SC's head index and its head refill. -/
def RdHead (R : U64 → Prop) (s : S) (sc : obj.Sc) : Prop :=
  R (headA sc) ∧ R (rtA sc (L.rhead s sc)) ∧ R (raA sc (L.rhead s sc))

theorem sporadic.head.guard (s : S) (sc : obj.Sc) (h : RdHead (L := L) R s sc) :
    sporadic.head gS s sc = sporadic.head st s sc := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold sporadic.head
  rw [obj.Sc.refill_head.guard sc s h1, eq_ok_of_spec (obj.Sc.refill_head.spec (L := L) s sc)]
  simp only [bind_ok]
  exact sporadic.get.guard s sc _ h2 h3

theorem sporadic.capacity.guard (s : S) (sc : obj.Sc) (u : U64) (h : RdHead (L := L) R s sc) :
    sporadic.capacity gS s sc u = sporadic.capacity st s sc u := by
  unfold sporadic.capacity
  rw [sporadic.head.guard s sc h]

theorem sporadic.sufficient.guard {A : Type} (ar : machine.Arch A) (s : S) (a : A) (sc : obj.Sc) (u : U64)
    (h : RdHead (L := L) R s sc) :
    sporadic.sufficient gS ar s a sc u = sporadic.sufficient st ar s a sc u := by
  unfold sporadic.sufficient
  rw [sporadic.capacity.guard s sc u h]

/-! ## Timestamps -/

/-- **`update_timestamp`** (one domain) reads and writes the node's `CUR_TIME`
and `CONSUMED`. -/
theorem sched.update_timestamp.guard {A : Type} (ar : machine.Arch A) (s : S) (a : A)
    (hr1 : R (ctA (L := L) s)) (hw1 : W (ctA (L := L) s)) (hr2 : R (cnA (L := L) s))
    (hw2 : W (cnA (L := L) s)) :
    sched.update_timestamp gS ar s a = sched.update_timestamp st ar s a := by
  unfold sched.update_timestamp
  rw [sched.cur_time.guard s hr1]
  refine bind_guard_congr rfl fun prev _ => ?_
  refine bind_guard_congr rfl fun na _ => ?_
  obtain ⟨n, a1⟩ := na
  try simp only [Aeneas.Std.uncurry_apply_pair]
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  rw [obj.node_set.guard s _ _ _ hw1, eq_ok_of_spec (obj.node_set.spec (L := L) s _ _ _)]
  simp only [bind_ok, lift]
  have e : ∀ v, L.nodeAt (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) v)
      (L.cpu (L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) v)) layout.node.CONSUMED = cnA (L := L) s := by
    intro v; rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  rw [sched.consumed.guard _ (by rw [e]; exact hr2)]
  refine bind_guard_congr rfl fun c _ => ?_
  rw [sched.set_consumed.guard _ _ (by rw [e]; exact hw2)]
  simp only [if_neg num_domains_one]

/-! ## Checks -/

theorem sched.in_release_queue.guard (s : S) (t : obj.Tcb) (h : R (inqA t)) :
    sched.in_release_queue gS s t = sched.in_release_queue st s t := by
  unfold sched.in_release_queue
  rw [obj.Tcb.in_queues.guard t s h]

theorem sched.queued.guard (s : S) (t : obj.Tcb) (h : R (inqA t)) :
    sched.queued gS s t = sched.queued st s t := by
  unfold sched.queued
  rw [obj.Tcb.in_queues.guard t s h]

theorem sched.is_cur_domain_expired.guard (s : S) :
    sched.is_cur_domain_expired gS s = sched.is_cur_domain_expired st s := by
  unfold sched.is_cur_domain_expired
  rw [if_neg num_domains_one, if_neg num_domains_one]

theorem sporadic.cur_time.guard (s : S) (h : R (ctA (L := L) s)) :
    sporadic.cur_time gS s = sporadic.cur_time st s := by
  unfold sporadic.cur_time
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  exact obj.node_get.guard s _ _ h

theorem sporadic.ready.guard (s : S) (sc : obj.Sc) (h : RdHead (L := L) R s sc) (hct : R (ctA (L := L) s)) :
    sporadic.ready gS s sc = sporadic.ready st s sc := by
  unfold sporadic.ready
  rw [sporadic.head.guard s sc h, sporadic.cur_time.guard s hct]

/-- The node's `TIMER_MIN` word. -/
abbrev tmA (s : S) : U64 := L.nodeAt s (L.cpu s) layout.node.TIMER_MIN
/-- The node's `RELEASE_HEAD` word. -/
abbrev rhA (s : S) : U64 := L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD

/-- **`schedulable_here to`** reads the node's `CUR_TIME`, `TIMER_MIN` and
`RELEASE_HEAD`, the timer-min thread's deadline, the release head's SC and its
head refill, the kernel's `DOMAIN_TIME` and `CUR_DOMAIN`, and `to`'s
affinity, domain, SC and queue flags. -/
theorem fastpath.schedulable_here.guard (s : S) (t : obj.Tcb)
    (hct : R (ctA (L := L) s)) (htm : R (tmA (L := L) s)) (hrh : R (rhA (L := L) s))
    (htd : L.mem s (tmA (L := L) s) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64))
    (hrs : L.mem s (rhA (L := L) s) ≠ 0#u64 → R (scA (L.mem s (rhA (L := L) s))) ∧
      RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s)))))
    (hdt : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (hcd : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (haf : R (affA t)) (hdo : R (core.num.U64.wrapping_add t 3432#u64)) (hsc : R (scA t))
    (hiq : R (inqA t)) :
    fastpath.schedulable_here gS s t = fastpath.schedulable_here st s t := by
  unfold fastpath.schedulable_here
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  rw [sched.cur_time.guard s hct, obj.node_get.guard s _ _ htm, obj.node_get.guard s _ _ hrh,
    sched.is_cur_domain_expired.guard (st := st) s, sched.domain_time.guard s hdt, obj.Tcb.affinity.guard t s haf,
    obj.Tcb.domain.guard t s hdo, sched.cur_domain.guard s hcd, obj.Tcb.sc.guard t s hsc,
    sched.in_release_queue.guard s t hiq, sched.queued.guard s t hiq]
  rw [node_get_ok s _ layout.node.TIMER_MIN, node_get_ok s _ layout.node.RELEASE_HEAD]
  simp only [bind_ok, is_null_ok]
  by_cases h0 : L.mem s (tmA (L := L) s) = 0#u64
  · simp only [h0, decide_true, ↓reduceIte]
    by_cases h1 : L.mem s (rhA (L := L) s) = 0#u64
    · simp only [h1, decide_true, ↓reduceIte]
    · obtain ⟨hs1, hs2⟩ := hrs h1
      rw [obj.Tcb.sc.guard _ s hs1, tcb_sc_ok s (L.mem s (rhA (L := L) s))]
      simp only [bind_ok]
      rw [sporadic.ready.guard s _ hs2 hct]
  · rw [obj.Tcb.timer_deadline.guard _ s (htd h0)]
    by_cases h1 : L.mem s (rhA (L := L) s) = 0#u64
    · simp only [h1, decide_true, ↓reduceIte]
    · obtain ⟨hs1, hs2⟩ := hrs h1
      rw [obj.Tcb.sc.guard _ s hs1, tcb_sc_ok s (L.mem s (rhA (L := L) s))]
      simp only [bind_ok]
      rw [sporadic.ready.guard s _ hs2 hct]

/-- a64: **`schedulable_here.guard` for a thread homed on another core**: the run reads its `AFFINITY` and answers
`false` before any of its domain, SC or queue words, so those need not be in `R` (the second case of x86_64
`P2/AccessVmDec.lean` `vm_here_guard`). -/
theorem fastpath.schedulable_here.guard_far (s : S) (t : obj.Tcb)
    (hct : R (ctA (L := L) s)) (htm : R (tmA (L := L) s)) (hrh : R (rhA (L := L) s))
    (htd : L.mem s (tmA (L := L) s) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64))
    (hrs : L.mem s (rhA (L := L) s) ≠ 0#u64 → R (scA (L.mem s (rhA (L := L) s))) ∧
      RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s)))))
    (hdt : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (haf : R (affA t)) (ha : L.mem s (affA t) ≠ L.cpu s) :
    fastpath.schedulable_here gS s t = fastpath.schedulable_here st s t := by
  unfold fastpath.schedulable_here
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  rw [sched.cur_time.guard s hct, obj.node_get.guard s _ _ htm, obj.node_get.guard s _ _ hrh,
    sched.is_cur_domain_expired.guard (st := st) s, sched.domain_time.guard s hdt, obj.Tcb.affinity.guard t s haf,
    aff_ok, node_get_ok s _ layout.node.TIMER_MIN, node_get_ok s _ layout.node.RELEASE_HEAD]
  simp only [bind_ok, is_null_ok, ha, ↓reduceIte]
  by_cases h0 : L.mem s (tmA (L := L) s) = 0#u64
  on_goal 1 => simp only [h0, decide_true, ↓reduceIte]
  on_goal 2 => rw [obj.Tcb.timer_deadline.guard _ s (htd h0)]
  all_goals
    by_cases h1 : L.mem s (rhA (L := L) s) = 0#u64
    · simp only [h1, decide_true, ↓reduceIte]
    · obtain ⟨hs1, hs2⟩ := hrs h1
      rw [obj.Tcb.sc.guard _ s hs1, tcb_sc_ok s (L.mem s (rhA (L := L) s))]
      simp only [bind_ok]
      rw [sporadic.ready.guard s _ hs2 hct]

/-- The node's scheduler bitmap words (one domain): `L1` and the four `L2` words. -/
def RdBitmap (R : U64 → Prop) (s : S) : Prop :=
  R (L.nodeAt s (L.cpu s) l1Off) ∧ ∀ inv : U64, inv.val < 4 → R (L.nodeAt s (L.cpu s) (w64 (144 + 8 * inv.val)))  -- a64: 136->144

theorem sched.highest_prio.guard (s : S) (dom : U64) (h : RdBitmap (L := L) R s) :
    sched.highest_prio gS s dom = sched.highest_prio st s dom := by
  obtain ⟨h1, h2⟩ := h
  unfold sched.highest_prio
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok, bitmap_dom_one]
  rw [eq_ok_of_spec l1_off_zero]
  simp only [bind_ok]
  rw [obj.node_get.guard s _ _ h1]
  refine bind_guard_congr rfl fun l1 _ => ?_
  refine bind_guard_congr rfl fun l1i _ => ?_
  simp only [lift, bind_ok]
  refine bind_guard_congr rfl fun inv hinv => ?_
  have hlt : inv.val < 4 := by
    have ha : (l1i &&& 3#u64).val ≤ 3 := by
      simp only [UScalar.val_and]; exact Nat.and_le_right
    obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.sub_spec (x := 3#u64) (y := l1i &&& 3#u64) (by scalar_tac))
    rw [hz] at hinv
    have := ok_inj_ff hinv
    subst this
    have h3 : (3#u64 : U64).val = 3 := by simp
    omega
  rw [eq_ok_of_spec (l2_off_zero inv hlt)]
  simp only [bind_ok]
  rw [obj.node_get.guard s _ _ (h2 inv hlt)]

theorem sched.is_highest_prio.guard (s : S) (dom p : U64) (h : RdBitmap (L := L) R s) :
    sched.is_highest_prio gS s dom p = sched.is_highest_prio st s dom p := by
  unfold sched.is_highest_prio
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok, bitmap_dom_one]
  rw [eq_ok_of_spec l1_off_zero]
  simp only [bind_ok]
  rw [obj.node_get.guard s _ _ h.1]
  refine bind_guard_congr rfl fun l1 _ => ?_
  split
  · rfl
  · rw [sched.highest_prio.guard s dom h]

/-! ## Small node and SC helpers of `switch_to` -/

theorem sched.set_cur_thread.guard (s : S) (t : obj.Tcb)
    (h : W (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)) :
    sched.set_cur_thread gS s t = sched.set_cur_thread st s t := by
  unfold sched.set_cur_thread
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  exact obj.node_set.guard s _ _ _ h

theorem sched.set_reprogram.guard (s : S) (h : W (L.nodeAt s (L.cpu s) layout.node.REPROGRAM)) :
    sched.set_reprogram gS s = sched.set_reprogram st s := by
  unfold sched.set_reprogram
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  exact obj.node_set.guard s _ _ _ h

theorem sporadic.sc_constant_bandwidth.guard (s : S) (sc : obj.Sc)
    (h : R (core.num.U64.wrapping_add sc layout.sc.SPORADIC)) :
    sporadic.sc_constant_bandwidth gS s sc = sporadic.sc_constant_bandwidth st s sc := by
  unfold sporadic.sc_constant_bandwidth
  rw [obj.Sc.sporadic.guard sc s h]

theorem sporadic.is_round_robin.guard (s : S) (sc : obj.Sc)
    (h : R (core.num.U64.wrapping_add sc layout.sc.PERIOD)) :
    sporadic.is_round_robin gS s sc = sporadic.is_round_robin st s sc := by
  unfold sporadic.is_round_robin
  rw [obj.Sc.period.guard sc s h]

/-- a64: AArch64's `send_pending` reads and clears the node's two words `IPI_PENDING` and `IPI_PENDING_HI`
(x86_64: one word). -/
theorem smp.send_pending.guard {A : Type} (ar : machine.Arch A) (s : S) (a : A)
    (hr : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING))
    (hrh : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI))
    (hw : W (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING))
    (hwh : W (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI)) :
    smp.send_pending gS ar s a = smp.send_pending st ar s a := by
  unfold smp.send_pending
  simp only [gst_cur_cpu, L.cur_cpu_eq, bind_ok]
  rw [obj.node_get.guard s _ _ hr, obj.node_get.guard s _ _ hrh, obj.node_set.guard s _ _ _ hw]
  refine bind_guard_congr rfl fun _ _ => ?_
  refine bind_guard_congr rfl fun _ _ => ?_
  refine bind_guard_congr rfl fun _ _ => ?_
  split
  · refine bind_guard_congr rfl fun s1 e1 => ?_
    have e : s1 = L.wr s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING) 0#u64 := (ok_inj_ff
      ((eq_of_spec_fd (obj.node_set.spec (st := st) s (L.cpu s) layout.node.IPI_PENDING 0#u64)).symm.trans e1)).symm
    subst e
    have hw1 : W (L.nodeAt (L.wr s (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING) 0#u64) (L.cpu s)
        layout.node.IPI_PENDING_HI) := by rw [nodeAt_of_ksb (L.ksb_wr _ _ _)]; exact hwh
    rw [obj.node_set.guard _ _ _ _ hw1]
  · rfl

theorem vspace.kernel_root.guard (s : S)
    (h : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.KERNEL_ROOT)) :
    vspace.kernel_root gS s = vspace.kernel_root st s := by
  unfold vspace.kernel_root
  exact obj.ks_get.guard s _ h

/-- a64: AArch64's `set_kernel_vm_root` reads only the kernel root word (the high and Stage-1 roots go to the
Arch instance). -/
theorem vspace.set_kernel_vm_root.guard {A : Type} (ar : machine.Arch A) (s : S) (a : A)
    (h : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.KERNEL_ROOT)) :
    vspace.set_kernel_vm_root gS ar s a = vspace.set_kernel_vm_root st ar s a := by
  unfold vspace.set_kernel_vm_root
  rw [vspace.kernel_root.guard s h]

/-! ## a64: AArch64's own reads -/

/-- a64: `vcpu.bound t` reads `t`'s `VCPU` word (offset 3664). -/
theorem vcpu.bound.guard (s : S) (t : obj.Tcb) (h : R (core.num.U64.wrapping_add t 3664#u64)) :
    vcpu.bound gS s t = vcpu.bound st s t := by
  unfold vcpu.bound
  rw [eq_ok_of_spec Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
  simp only [lift, bind_ok]
  rw [gst_read h]

/-- a64: `Ep.state` reads the endpoint's tail/state word. -/
theorem obj.Ep.state.guard (p : obj.Ep) (s : S) (h : R (epTSA p)) :
    obj.Ep.state gS p s = obj.Ep.state st p s := by
  unfold obj.Ep.state
  rw [obj.Ep.tail_state.guard p s h]

end law

end

end Fl4ProofsA64.P2.PathObl


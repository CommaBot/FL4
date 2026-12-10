import Fl4ProofsA64.P1.QueueSc

/-!
P1 (aarch64, Wave 36 slot 5): **the values `switch_sched_context` writes when the thread runs on a different (round-robin) scheduling context** (the SC switch of mainline step 8).

* **`sched.commit_time.rr`**: `commit_time` on the current SC `sc` (active, not the idle SC), `CONSUMED = c` (any `c`, including `0`), a round-robin SC (`PERIOD = 0`) with distinct head and tail indices `hi ≠ ti`:
  the node's `CONSUMED` becomes `0`, the SC's `CONSUMED` word `old + c` (`wrapping_add`), the head refill's amount word `old − c` (`wrapping_sub`), the tail refill's `old + c`;
  it writes only those four words (the refills' `time` words are rewritten with their own value; for `c = 0` the ring is not touched and `old − 0 = old`, `old + 0 = old`). Helper: `rrState` (the explicit state) and `rr_vals` (its values over abstract addresses).
* **`sched.switch_sched_context.diff`**: the same under `switch_sched_context` to a thread whose SC `tsc` differs from the current SC `osc`, both round-robin: `CUR_SC := tsc`, `REPROGRAM := 1`, `CONSUMED := 0`,
  `osc`'s `CONSUMED` word `old + c`, the head refill's amount `old − c`, the tail refill's `old + c`; the arch state is returned unchanged; `WritesIn` the six words `CUR_SC`, `REPROGRAM`, `CONSUMED` of the current node,
  `osc`'s `CONSUMED` word and the amount words of its head and tail refills.
  The new SC is round-robin (`PERIOD = 0`), so `unblock_check` returns at once (whether or not `sc_constant_bandwidth` holds) and no value lemma for it is needed.

Premises (word values and queue facts a witness state supplies): the current node (`CUR_SC`, `IDLE_SC`, `CONSUMED` words), the current core placed and in `Cs`, `Ω` outside the TCBs and the nodes, `osc`'s ring invariant (`SCq`, `RefillsWF`) with `REFILL_MAX ≠ 0`,
`tsc`'s `SCin` (words among `Ω`) with `PERIOD = 0`, `osc`'s `PERIOD = 0`, `head ≠ tail`. No [S].
Not covered: a new SC that is constant-bandwidth and not round-robin (needs an `unblock_check` value lemma); an old SC that is not round-robin (`budget_check`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

theorem spec_ex_rr {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) : ∃ v, m = ok v ∧ P v := by
  revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

theorem sporadic.sc_active.true' (s : S) (sc : obj.Sc) :
    sporadic.sc_active st s sc ⦃ b => L.rmax s sc ≠ 0#u64 → b = true ⦄ := by
  unfold sporadic.sc_active
  step with obj.Sc.refill_max.spec as ⟨i, i_post⟩
  intro h
  rw [i_post] at *
  simp_all
  omega

theorem sched.idle_sc.val (s : S) :
    sched.idle_sc st s ⦃ v => v = L.mem s (L.nodeA s layout.node.IDLE_SC) ⦄ := by
  unfold sched.idle_sc; step*; simp_all [LawfulStore.nodeA]

theorem obj.Sc.consumed.val (s : S) (sc : obj.Sc) :
    obj.Sc.consumed st sc s ⦃ v => v = L.mem s (core.num.U64.wrapping_add sc layout.sc.CONSUMED) ⦄ := by
  unfold obj.Sc.consumed; step*; simp_all

theorem sched.consumed.val (s : S) :
    sched.consumed st s ⦃ v => v = L.mem s (L.nodeA s layout.node.CONSUMED) ⦄ := by
  unfold sched.consumed; step*; simp_all [LawfulStore.nodeA]

/-- The state of `commit_time.rr`: both refill words rewritten, the SC's `CONSUMED` word and the node's `CONSUMED` word. -/
def rrState (st : machine.Store S) [L : LawfulStore st] (s : S) (r1 r2 r3 r4 cw nc c : U64) : S :=
  let s4 := L.wr (L.wr s r1 (L.mem s r1)) r2 (core.num.U64.wrapping_sub (L.mem s r2) c)
  let s5 := L.wr (L.wr s4 r3 (L.mem s4 r3)) r4 (core.num.U64.wrapping_add (L.mem s4 r4) c)
  L.wr (L.wr s5 cw (core.num.U64.wrapping_add (L.mem s5 cw) c)) nc 0#u64

theorem rr_vals (s : S) {r1 r2 r3 r4 cw nc c : U64} (a1 : Aligned r1) (a2 : Aligned r2) (a3 : Aligned r3)
    (a4 : Aligned r4) (acw : Aligned cw) (hcons : Aligned nc) (n13 : r1 ≠ r3) (n14 : r1 ≠ r4)
    (n23 : r2 ≠ r3) (n24 : r2 ≠ r4) (d1 : cw ≠ r1) (d2 : cw ≠ r2) (d3 : cw ≠ r3) (d4 : cw ≠ r4)
    (m2 : nc ≠ r2) (m4 : nc ≠ r4) (m5 : nc ≠ cw) :
    WritesIn st s (rrState st s r1 r2 r3 r4 cw nc c) (fun b => b = nc ∨ b = cw ∨ b = r2 ∨ b = r4) ∧
      L.mem (rrState st s r1 r2 r3 r4 cw nc c) nc = 0#u64 ∧
      L.mem (rrState st s r1 r2 r3 r4 cw nc c) cw = core.num.U64.wrapping_add (L.mem s cw) c ∧
      L.mem (rrState st s r1 r2 r3 r4 cw nc c) r2 = core.num.U64.wrapping_sub (L.mem s r2) c ∧
      L.mem (rrState st s r1 r2 r3 r4 cw nc c) r4 = core.num.U64.wrapping_add (L.mem s r4) c := by
  have mn : ∀ {z : S} {x b v : U64}, Aligned x → Aligned b → x ≠ b → L.mem (L.wr z x v) b = L.mem z b :=
    fun hx hb h => L.mem_wr_ne hx hb (fun e => h (UScalar.eq_of_val_eq e))
  have ms : ∀ {z : S} {x v : U64}, Aligned x → L.mem (L.wr z x v) x = v := fun hx => L.mem_wr_same hx
  refine ⟨⟨by simp [rrState, L.ksb_wr], by simp [rrState, L.cpu_wr], fun b hb hn => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [not_or] at hn
    obtain ⟨h1, h2, h3, h4⟩ := hn
    simp only [rrState]
    rw [mn hcons hb (fun e => h1 e.symm), mn acw hb (fun e => h2 e.symm), mn a4 hb (fun e => h4 e.symm)]
    by_cases e2 : r3 = b
    · subst e2
      rw [ms a3, mn a2 a3 n23, mn a1 a3 n13]
    · rw [mn a3 hb e2, mn a2 hb (fun e => h3 e.symm)]
      by_cases e1 : r1 = b
      · subst e1; rw [ms a1]
      · rw [mn a1 hb e1]
  · simp only [rrState]; rw [ms hcons]
  · simp only [rrState]
    rw [mn hcons acw m5, ms acw, mn a4 acw (Ne.symm d4), mn a3 acw (Ne.symm d3), mn a2 acw (Ne.symm d2),
      mn a1 acw (Ne.symm d1)]
  · simp only [rrState]
    rw [mn hcons a2 m2, mn acw a2 d2, mn a4 a2 (Ne.symm n24), mn a3 a2 (Ne.symm n23), ms a2]
  · simp only [rrState]
    rw [mn hcons a4 m4, mn acw a4 d4, ms a4, mn a2 a4 n24, mn a1 a4 n14]

/-- **`commit_time` on a round-robin current SC** (module docstring). -/
theorem sched.commit_time.rr {A : Type _} {ar : machine.Arch A} (s : S) (a : A) {sc : obj.Sc} {sb : Nat}
    {c hi ti : U64} (hW : RefillsWF st s sc sb) (hcur : L.mem s (L.nodeA s layout.node.CUR_SC) = sc)
    (hidle : L.mem s (L.nodeA s layout.node.IDLE_SC) ≠ sc) (hrr : L.rperiod s sc = 0#u64)
    (hc : L.mem s (L.nodeA s layout.node.CONSUMED) = c)
    (hhi : L.rhead s sc = hi) (hti : L.rtail s sc = ti) (hdist : hi ≠ ti)
    (hcons : Aligned (L.nodeA s layout.node.CONSUMED)) (hconsO : Outside (L.nodeA s layout.node.CONSUMED) sc sb) :
    sched.commit_time st ar s a ⦃ s' =>
      WritesIn st s s' (fun b => b = L.nodeA s layout.node.CONSUMED ∨
        b = core.num.U64.wrapping_add sc layout.sc.CONSUMED ∨ b = raA sc hi ∨ b = raA sc ti) ∧
      L.mem s' (L.nodeA s layout.node.CONSUMED) = 0#u64 ∧
      L.mem s' (core.num.U64.wrapping_add sc layout.sc.CONSUMED) =
        core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add sc layout.sc.CONSUMED)) c ∧
      L.mem s' (raA sc hi) = core.num.U64.wrapping_sub (L.mem s (raA sc hi)) c ∧
      L.mem s' (raA sc ti) = core.num.U64.wrapping_add (L.mem s (raA sc ti)) c ⦄ := by
  have h2 := hW.min_le; simp at h2
  have hm0 : L.rmax s sc ≠ 0#u64 := fun h => by have := congrArg UScalar.val h; simp at this; omega
  obtain ⟨h8, hm, hfit⟩ := hW.bounds
  have hhl := hW.head_lt
  have htl := hW.tail_lt
  rw [hhi] at hhl
  rw [hti] at htl
  have hne : hi.val ≠ ti.val := fun h => hdist (UScalar.eq_of_val_eq h)
  unfold sched.commit_time
  step with sched.cur_sc.spec as ⟨c0, c0_post⟩
  rw [hcur] at c0_post
  subst c0_post
  step with sporadic.sc_active.true' as ⟨b, b_post⟩
  rw [b_post hm0]
  simp only [↓reduceIte]
  step with sched.idle_sc.val as ⟨s2, s2_post⟩
  step with sc_ne.spec' as ⟨b1, b1_post⟩
  rw [(b1_post).2 (by rw [s2_post]; exact fun h => hidle h.symm)]
  simp only [↓reduceIte]
  step with sched.consumed.val as ⟨c1, c1_post⟩
  rw [hc] at c1_post
  subst c1_post
  by_cases hcp : 0 < c1.val
  · have hg : c1 > 0#u64 := by
      show (0#u64 : U64).val < c1.val
      simpa using hcp
    rw [if_pos hg]
    step with sporadic.is_round_robin.spec as ⟨b2, b2_post⟩
    rw [hrr] at b2_post
    simp only [decide_true] at b2_post
    subst b2_post
    simp only [↓reduceIte]
    step with obj.Sc.refill_head.spec as ⟨hi', hi'_post⟩
    step with obj.Sc.refill_tail.spec as ⟨ti', ti'_post⟩
    step with sporadic.get.spec as ⟨hh, hh_post⟩
    step as ⟨i, i_post⟩
    step with sporadic.put.spec as ⟨s4, s4_post⟩
    step with sporadic.get.spec as ⟨tt, tt_post⟩
    step as ⟨i1, i1_post⟩
    step with sporadic.put.spec as ⟨s5, s5_post⟩
    step with obj.Sc.consumed.val as ⟨i2, i2_post⟩
    step as ⟨used, used_post⟩
    step with obj.Sc.set_consumed.spec as ⟨s6, s6_post⟩
    step with sched.set_consumed.spec as ⟨s7, s7_post⟩
    have e1 : hi' = hi := hi'_post.trans hhi
    have e2 : ti' = ti := ti'_post.trans hti
    subst e1 e2
    have nv : ∀ {x y : U64}, x.val ≠ y.val → x ≠ y := fun h e => h (congrArg UScalar.val e)
    have cwv : (core.num.U64.wrapping_add c0 layout.sc.CONSUMED).val = c0.val + 8 := by
      simp [layout.sc.CONSUMED, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    have a1 : Aligned (rtA c0 hi') := by addr
    have a2 : Aligned (raA c0 hi') := by addr
    have a3 : Aligned (rtA c0 ti') := by addr
    have a4 : Aligned (raA c0 ti') := by addr
    have acw : Aligned (core.num.U64.wrapping_add c0 layout.sc.CONSUMED) := by unfold Aligned; rw [cwv]; omega
    have n12 : rtA c0 hi' ≠ raA c0 hi' := nv (by addr)
    have n13 : rtA c0 hi' ≠ rtA c0 ti' := nv (by addr)
    have n14 : rtA c0 hi' ≠ raA c0 ti' := nv (by addr)
    have n23 : raA c0 hi' ≠ rtA c0 ti' := nv (by addr)
    have n24 : raA c0 hi' ≠ raA c0 ti' := nv (by addr)
    have n34 : rtA c0 ti' ≠ raA c0 ti' := nv (by addr)
    have d1 : core.num.U64.wrapping_add c0 layout.sc.CONSUMED ≠ rtA c0 hi' := nv (by rw [cwv]; addr)
    have d2 : core.num.U64.wrapping_add c0 layout.sc.CONSUMED ≠ raA c0 hi' := nv (by rw [cwv]; addr)
    have d3 : core.num.U64.wrapping_add c0 layout.sc.CONSUMED ≠ rtA c0 ti' := nv (by rw [cwv]; addr)
    have d4 : core.num.U64.wrapping_add c0 layout.sc.CONSUMED ≠ raA c0 ti' := nv (by rw [cwv]; addr)
    have hnc : L.nodeA s6 layout.node.CONSUMED = L.nodeA s layout.node.CONSUMED := by
      subst s6_post s5_post s4_post
      simp [LawfulStore.nodeA, LawfulStore.nodeAt, LawfulStore.putS, L.ksb_wr, L.cpu_wr]
    rw [hnc] at s7_post
    subst s7_post s6_post s5_post s4_post hh_post tt_post i_post i1_post i2_post used_post
    have m1 : L.nodeA s layout.node.CONSUMED ≠ rtA c0 hi' := nv (by unfold Outside at hconsO; addr)
    have m2 : L.nodeA s layout.node.CONSUMED ≠ raA c0 hi' := nv (by unfold Outside at hconsO; addr)
    have m3 : L.nodeA s layout.node.CONSUMED ≠ rtA c0 ti' := nv (by unfold Outside at hconsO; addr)
    have m4 : L.nodeA s layout.node.CONSUMED ≠ raA c0 ti' := nv (by unfold Outside at hconsO; addr)
    have m5 : L.nodeA s layout.node.CONSUMED ≠ core.num.U64.wrapping_add c0 layout.sc.CONSUMED :=
      nv (by unfold Outside at hconsO; rw [cwv]; omega)
    exact rr_vals s a1 a2 a3 a4 acw hcons n13 n14 n23 n24 d1 d2 d3 d4 m2 m4 m5
  · have hc0 : c1 = 0#u64 := UScalar.eq_of_val_eq (by simp; omega)
    have hg : ¬ c1 > 0#u64 := fun hh => hcp (by have h' : (0#u64 : U64).val < c1.val := hh; simpa using h')
    rw [if_neg hg, bind_ok]
    step with obj.Sc.consumed.val as ⟨i2, i2_post⟩
    step as ⟨used, used_post⟩
    step with obj.Sc.set_consumed.spec as ⟨s6, s6_post⟩
    step with sched.set_consumed.spec as ⟨s7, s7_post⟩
    have hnc : L.nodeA s6 layout.node.CONSUMED = L.nodeA s layout.node.CONSUMED := by
      subst s6_post; simp [LawfulStore.nodeA, LawfulStore.nodeAt, L.ksb_wr, L.cpu_wr]
    rw [hnc] at s7_post
    subst s7_post s6_post used_post i2_post
    have nv : ∀ {x y : U64}, x.val ≠ y.val → x ≠ y := fun h e => h (congrArg UScalar.val e)
    have cwv : (core.num.U64.wrapping_add c0 layout.sc.CONSUMED).val = c0.val + 8 := by
      simp [layout.sc.CONSUMED, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    have acw : Aligned (core.num.U64.wrapping_add c0 layout.sc.CONSUMED) := by unfold Aligned; rw [cwv]; omega
    have aA : Aligned (raA c0 hi) := by addr
    have aB : Aligned (raA c0 ti) := by addr
    have mc : L.nodeA s layout.node.CONSUMED ≠ core.num.U64.wrapping_add c0 layout.sc.CONSUMED :=
      nv (by unfold Outside at hconsO; rw [cwv]; omega)
    have mA : L.nodeA s layout.node.CONSUMED ≠ raA c0 hi := nv (by unfold Outside at hconsO; addr)
    have mB : L.nodeA s layout.node.CONSUMED ≠ raA c0 ti := nv (by unfold Outside at hconsO; addr)
    have dA : core.num.U64.wrapping_add c0 layout.sc.CONSUMED ≠ raA c0 hi := nv (by rw [cwv]; addr)
    have dB : core.num.U64.wrapping_add c0 layout.sc.CONSUMED ≠ raA c0 ti := nv (by rw [cwv]; addr)
    have w0 : ∀ x : U64, core.num.U64.wrapping_sub x c1 = x := fun x => by
      subst hc0; apply UScalar.eq_of_val_eq
      simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
    have w1 : ∀ x : U64, core.num.U64.wrapping_add x c1 = x := fun x => by
      subst hc0; apply UScalar.eq_of_val_eq
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    refine ⟨⟨by simp [L.ksb_wr], by simp [L.cpu_wr], fun b hb hn => ?_⟩, L.mem_wr_same hcons, ?_, ?_, ?_⟩
    · simp only [not_or] at hn
      obtain ⟨h1, h2, -, -⟩ := hn
      rw [L.mem_wr_ne hcons hb (fun e => h1 (UScalar.eq_of_val_eq e).symm),
        L.mem_wr_ne acw hb (fun e => h2 (UScalar.eq_of_val_eq e).symm)]
    · rw [L.mem_wr_ne hcons acw (fun e => mc (UScalar.eq_of_val_eq e)), L.mem_wr_same acw]
    · rw [L.mem_wr_ne hcons aA (fun e => mA (UScalar.eq_of_val_eq e)),
        L.mem_wr_ne acw aA (fun e => dA (UScalar.eq_of_val_eq e)), w0]
    · rw [L.mem_wr_ne hcons aB (fun e => mB (UScalar.eq_of_val_eq e)),
        L.mem_wr_ne acw aB (fun e => dB (UScalar.eq_of_val_eq e)), w1]

theorem u64_ne_of_val {x y : U64} (h : x.val ≠ y.val) : x ≠ y := fun e => h (congrArg UScalar.val e)

/-- **`switch_sched_context` onto a different, round-robin SC from a round-robin current SC** (module docstring). -/
theorem sched.switch_sched_context.diff {A : Type _} {ar : machine.Arch A} {T Ω Cs : Set U64} (s : S) (a : A)
    {zo zt : Nat} {osc tsc c hi ti : U64} (hcur : L.cpu s ∈ Cs) (hN : NodePlaced st T s (L.cpu s))
    (homega : ∀ x ∈ Ω, OutsideObjs st T Cs s x) (hosc : L.mem s (L.nodeA s layout.node.CUR_SC) = osc)
    (hq : SCq st s Ω osc zo) (hact : L.rmax s osc ≠ 0#u64)
    (htsc : L.mem s (scA (L.mem s (L.nodeA s layout.node.CUR_THREAD))) = tsc) (hne : tsc ≠ osc)
    (ht : SCin st s Ω tsc zt) (htr : L.rperiod s tsc = 0#u64)
    (hidle : L.mem s (L.nodeA s layout.node.IDLE_SC) ≠ osc) (hrr : L.rperiod s osc = 0#u64)
    (hc : L.mem s (L.nodeA s layout.node.CONSUMED) = c)
    (hhi : L.rhead s osc = hi) (hti : L.rtail s osc = ti) (hdist : hi ≠ ti) :
    sched.switch_sched_context st ar s a ⦃ s' a' => a' = a ∧
      L.mem s' (L.nodeA s layout.node.CUR_SC) = tsc ∧ L.mem s' (L.nodeA s layout.node.REPROGRAM) = 1#u64 ∧
      L.mem s' (L.nodeA s layout.node.CONSUMED) = 0#u64 ∧
      L.mem s' (core.num.U64.wrapping_add osc layout.sc.CONSUMED) =
        core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add osc layout.sc.CONSUMED)) c ∧
      L.mem s' (raA osc hi) = core.num.U64.wrapping_sub (L.mem s (raA osc hi)) c ∧
      L.mem s' (raA osc ti) = core.num.U64.wrapping_add (L.mem s (raA osc ti)) c ∧
      WritesIn st s s' (fun b => b = L.nodeA s layout.node.CUR_SC ∨ b = L.nodeA s layout.node.REPROGRAM ∨
        b = L.nodeA s layout.node.CONSUMED ∨ b = core.num.U64.wrapping_add osc layout.sc.CONSUMED ∨
        b = raA osc hi ∨ b = raA osc ti) ⦄ := by
  obtain ⟨hqW, hqS, -, -⟩ := hq
  have hW := hqW hact
  obtain ⟨h8, hm, hfit⟩ := hW.bounds
  have hhl := hW.head_lt
  have htl := hW.tail_lt
  have h2 := hW.min_le; simp at h2
  rw [hhi] at hhl
  rw [hti] at htl
  have hne' : hi.val ≠ ti.val := fun h => hdist (UScalar.eq_of_val_eq h)
  have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have cs : layout.node.CUR_SC.val = 24 := by simp [layout.node.CUR_SC]
  have cn : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have ids : layout.node.IDLE_SC.val = 32 := by simp [layout.node.IDLE_SC]
  have cwv : (core.num.U64.wrapping_add osc layout.sc.CONSUMED).val = osc.val + 8 := by
    simp [layout.sc.CONSUMED, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have alN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeA s o) := fun o ho h8 => nodeAt_aligned hN ho h8
  have nO : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Outside (L.nodeA s o) osc zo :=
    fun o ho h8 => node_out_place hqS homega hcur hN ho h8
  have nOt : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Outside (L.nodeA s o) tsc zt :=
    fun o ho h8 => ht.node_out homega hcur hN ho h8
  have nne : ∀ {o1 o2 : U64}, o1.val < 4288 → o2.val < 4288 → o1.val ≠ o2.val → L.nodeA s o1 ≠ L.nodeA s o2 :=
    fun h1 h2 h => nodeAt_ne hN h1 h2 h
  have aR := alN layout.node.REPROGRAM (by rw [rp]; omega) (by rw [rp])
  have aCS := alN layout.node.CUR_SC (by rw [cs]; omega) (by rw [cs])
  have aCN := alN layout.node.CONSUMED (by rw [cn]; omega) (by rw [cn])
  have aID := alN layout.node.IDLE_SC (by rw [ids]; omega) (by rw [ids])
  have oR := nO layout.node.REPROGRAM (by rw [rp]; omega) (by rw [rp])
  have oCN := nO layout.node.CONSUMED (by rw [cn]; omega) (by rw [cn])
  have oCS := nO layout.node.CUR_SC (by rw [cs]; omega) (by rw [cs])
  have oRt := nOt layout.node.REPROGRAM (by rw [rp]; omega) (by rw [rp])
  have nRC : L.nodeA s layout.node.REPROGRAM ≠ L.nodeA s layout.node.CUR_SC :=
    nne (by rw [rp]; omega) (by rw [cs]; omega) (by rw [rp, cs]; omega)
  have nRI : L.nodeA s layout.node.REPROGRAM ≠ L.nodeA s layout.node.IDLE_SC :=
    nne (by rw [rp]; omega) (by rw [ids]; omega) (by rw [rp, ids]; omega)
  have nRN : L.nodeA s layout.node.REPROGRAM ≠ L.nodeA s layout.node.CONSUMED :=
    nne (by rw [rp]; omega) (by rw [cn]; omega) (by rw [rp, cn]; omega)
  have nCN : L.nodeA s layout.node.CUR_SC ≠ L.nodeA s layout.node.CONSUMED :=
    nne (by rw [cs]; omega) (by rw [cn]; omega) (by rw [cs, cn]; omega)
  have nCR := nRC.symm
  have nNR := nRN.symm
  have acw : Aligned (core.num.U64.wrapping_add osc layout.sc.CONSUMED) := by unfold Aligned; rw [cwv]; omega
  have aP : Aligned (periodA osc) := by addr
  have aHd : Aligned (headA osc) := by addr
  have aTl : Aligned (tailA osc) := by addr
  have aHa : Aligned (raA osc hi) := by addr
  have aTa : Aligned (raA osc ti) := by addr
  have aPt : Aligned (periodA tsc) := by
    obtain ⟨h8t, hmt, hfitt⟩ := ht.1.bounds
    have := ht.1.min_le; simp at this
    addr
  have rR : ∀ {x : U64}, x.val ≠ (L.nodeA s layout.node.REPROGRAM).val → L.nodeA s layout.node.REPROGRAM ≠ x :=
    fun h => u64_ne_of_val (Ne.symm h)
  have nRP : L.nodeA s layout.node.REPROGRAM ≠ periodA osc := rR (by unfold Outside at oR; addr)
  have nRH : L.nodeA s layout.node.REPROGRAM ≠ headA osc := rR (by unfold Outside at oR; addr)
  have nRT : L.nodeA s layout.node.REPROGRAM ≠ tailA osc := rR (by unfold Outside at oR; addr)
  have nRW : L.nodeA s layout.node.REPROGRAM ≠ core.num.U64.wrapping_add osc layout.sc.CONSUMED :=
    rR (by unfold Outside at oR; rw [cwv]; omega)
  have nRa : L.nodeA s layout.node.REPROGRAM ≠ raA osc hi := rR (by unfold Outside at oR; addr)
  have nRb : L.nodeA s layout.node.REPROGRAM ≠ raA osc ti := rR (by unfold Outside at oR; addr)
  have nRPt : L.nodeA s layout.node.REPROGRAM ≠ periodA tsc := by
    have := Nat.two_pow_pos zt
    apply u64_ne_of_val; intro e; unfold Outside at oRt; unfold periodA at e
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, layout.sc.PERIOD] at e
    omega
  have nCa : L.nodeA s layout.node.CUR_SC ≠ raA osc hi := by
    apply u64_ne_of_val; unfold Outside at oCS; addr
  have nCb : L.nodeA s layout.node.CUR_SC ≠ raA osc ti := by
    apply u64_ne_of_val; unfold Outside at oCS; addr
  have nCW : L.nodeA s layout.node.CUR_SC ≠ core.num.U64.wrapping_add osc layout.sc.CONSUMED := by
    apply u64_ne_of_val; unfold Outside at oCS; rw [cwv]; omega
  unfold sched.switch_sched_context
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  step with obj.Tcb.sc.spec as ⟨i, i_post⟩
  step with sched.cur_sc.spec as ⟨s1, s1_post⟩
  step with sc_ne.spec' as ⟨b, b_post⟩
  have ei : i = tsc := by rw [i_post, ct_post]; exact htsc
  have es : s1 = osc := s1_post.trans hosc
  have hb : b = true := b_post.2 (by rw [ei, es]; exact hne.symm)
  rw [if_pos hb, ei]
  step with sched.set_reprogram.spec as ⟨s3, s3_post⟩
  have h3 : ∀ {b : U64}, Aligned b → L.nodeA s layout.node.REPROGRAM ≠ b → L.mem s3 b = L.mem s b :=
    fun hb h => by rw [s3_post]; exact L.mem_wr_ne aR hb (fun e => h (UScalar.eq_of_val_eq e))
  have k3 : L.ksb s3 = L.ksb s := by rw [s3_post]; exact L.ksb_wr _ _ _
  have c3 : L.cpu s3 = L.cpu s := by rw [s3_post]; exact L.cpu_wr _ _ _
  have n3 : ∀ o, L.nodeA s3 o = L.nodeA s o := fun o => by simp [LawfulStore.nodeA, LawfulStore.nodeAt, k3, c3]
  have m3R : L.mem s3 (L.nodeA s layout.node.REPROGRAM) = 1#u64 := by rw [s3_post]; exact L.mem_wr_same aR
  step with sporadic.sc_constant_bandwidth.spec as ⟨b1, _⟩
  have ub : (if b1 = true then sporadic.unblock_check st s3 tsc else ok s3) = ok s3 := by
    by_cases h : b1 = true
    · rw [if_pos h]
      unfold sporadic.unblock_check
      obtain ⟨b2, hb2, hv2⟩ := spec_ex_rr (sporadic.is_round_robin.spec (L := L) s3 tsc)
      have hp : L.rperiod s3 tsc = 0#u64 := by
        unfold LawfulStore.rperiod at htr ⊢; rw [h3 aPt nRPt]; exact htr
      rw [hb2, bind_ok, if_pos (by simp [hv2, hp])]
    · rw [if_neg h]
  rw [ub, bind_ok]
  step with LawfulStore.cur_cpu_spec as ⟨c1, c1_post⟩
  step with obj.node_get.spec as ⟨rv, rv_post⟩
  have hrv : rv = 1#u64 := by
    rw [rv_post, c1_post]
    show L.mem s3 (L.nodeA s3 layout.node.REPROGRAM) = 1#u64
    rw [n3]; exact m3R
  have hif : (rv != 0#u64) = true := by rw [hrv]; decide
  rw [if_pos hif]
  have hW3 : RefillsWF st s3 osc zo := by rw [s3_post]; exact hW.wr_out aR oR
  have hcur3 : L.mem s3 (L.nodeA s3 layout.node.CUR_SC) = osc := by rw [n3, h3 aCS nRC]; exact hosc
  have hidle3 : L.mem s3 (L.nodeA s3 layout.node.IDLE_SC) ≠ osc := by rw [n3, h3 aID nRI]; exact hidle
  have hrr3 : L.rperiod s3 osc = 0#u64 := by unfold LawfulStore.rperiod at hrr ⊢; rw [h3 aP nRP]; exact hrr
  have hc3 : L.mem s3 (L.nodeA s3 layout.node.CONSUMED) = c := by rw [n3, h3 aCN nRN]; exact hc
  have hhi3 : L.rhead s3 osc = hi := by unfold LawfulStore.rhead at hhi ⊢; rw [h3 aHd nRH]; exact hhi
  have hti3 : L.rtail s3 osc = ti := by unfold LawfulStore.rtail at hti ⊢; rw [h3 aTl nRT]; exact hti
  obtain ⟨s4, e4, w4, v1, v2, v3, v4⟩ := spec_ex_rr (sched.commit_time.rr (ar := ar) s3 a hW3 hcur3 hidle3 hrr3 hc3
    hhi3 hti3 hdist (by rw [n3]; exact aCN) (by rw [n3]; exact oCN))
  rw [e4, bind_ok]
  simp only [n3] at w4 v1
  rw [h3 acw nRW] at v2
  rw [h3 aHa nRa] at v3
  rw [h3 aTa nRb] at v4
  step with LawfulStore.cur_cpu_spec as ⟨c2, c2_post⟩
  step with obj.node_set.spec as ⟨s5, s5_post⟩
  try simp only [WP.spec_ok, WP.uncurry'_pair]
  have eC : L.nodeAt s4 c2 layout.node.CUR_SC = L.nodeA s layout.node.CUR_SC := by
    rw [c2_post, w4.2.1.trans c3, nodeAt_of_ksb (w4.1.trans k3)]; rfl
  rw [s5_post, eC]
  have mnc : ∀ {x : U64}, Aligned x → L.nodeA s layout.node.CUR_SC ≠ x →
      L.mem (L.wr s4 (L.nodeA s layout.node.CUR_SC) tsc) x = L.mem s4 x :=
    fun hx h => L.mem_wr_ne aCS hx (fun e => h (UScalar.eq_of_val_eq e))
  have w3 : WritesIn st s s3 (· = L.nodeA s layout.node.REPROGRAM) := by rw [s3_post]; exact writesIn_wr aR
  refine ⟨L.mem_wr_same aCS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mnc aR nCR, w4.2.2 _ aR (by rintro (h | h | h | h); exacts [nRN h, nRW h, nRa h, nRb h])]; exact m3R
  · rw [mnc aCN nCN]; exact v1
  · rw [mnc acw nCW]; exact v2
  · rw [mnc aHa nCa]; exact v3
  · rw [mnc aTa nCb]; exact v4
  · exact (w3.mono' fun b _ h => Or.inr (Or.inl h)).trans1 ((w4.mono' fun b _ h => by
      rcases h with h | h | h | h
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))]).trans1
      ((writesIn_wr aCS).mono' fun b _ h => Or.inl h))

end

end Fl4ProofsA64.P1

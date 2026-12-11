import Fl4ProofsA64.P1.QueueSchedCtl
import Fl4ProofsA64.P1.S1aActCfMain
import Fl4ProofsA64.P1.S1aSchedSwitchVal

/-!
P1 (aarch64, W36 slot 4): **the values `refill_new` leaves for a round-robin SC, and the null-thread `configure_flags` built on them** (the SC words of mainline step 4).

* **`rnState st s sc now budget`**: the explicit state of `refill_new sc MIN_REFILLS budget 0` (period `0`, head `0`, tail `0`, max `2`, refill `0 = (now, budget)`, then
  `maybe_add_empty_tail`: the tail moves to `1`, refill `1 = (now, 0)`); **`sporadic.refill_new.rr`**: `refill_new` ends in it, `now = CUR_TIME` (the current core's node word, read
  at `s`: it is no SC word). **`rnState_vals`**: the ring reads back: `rperiod = 0`, `rmax = 2`, `rhead = 0`, `rtail = 1`, refill `0 = (now, budget)`, refill `1 = (now, 0)`; the writes are in the SC.
* **`rnState_derived`**: the derived facts later steps read: at any state `z` with that ring (its four value facts as hypotheses, so it transports along any frame), `sporadic.ready z sc = ok (decide (now ≤ curTime z))` (`≤`, so `ready` holds when the clock
  has not moved: `now = curTime`), `sporadic.sc_active z sc = ok true`, the head amount *word* is `budget` (so `sporadic.sufficient.of_amount` gives `sufficient = ok true` once `min_budget ≤ budget`), and `head ≠ tail`.

Premises: `Placed sc sb` and `2 ≤ absMax sb`; the node's `CUR_TIME` word is outside the SC (`Outside`, as `refill_new.ordered`). No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- The state `refill_new sc MIN_REFILLS budget 0` ends in, with `now` the time it read (module docstring). -/
def rnState (st : machine.Store S) [L : LawfulStore st] (s : S) (sc : obj.Sc) (now budget : U64) : S :=
  L.putS (L.wr (L.putS (L.wr (L.wr (L.wr (L.wr s (periodA sc) 0#u64) (headA sc) 0#u64) (tailA sc) 0#u64) (maxA sc)
    sporadic.MIN_REFILLS) sc 0#u64 { time := now, amount := budget }) (tailA sc) 1#u64) sc 1#u64 { time := now, amount := 0#u64 }

variable {s : S} {sc : obj.Sc} {sb : Nat}

/-- **`refill_new` of a round-robin SC** (module docstring). -/
theorem sporadic.refill_new.rr (budget : U64) (hP : Placed sc sb) (hm : 2 ≤ absMax sb)
    (hct : Aligned (L.nodeA s layout.node.CUR_TIME) ∧ Outside (L.nodeA s layout.node.CUR_TIME) sc sb) :
    sporadic.refill_new st s sc sporadic.MIN_REFILLS budget 0#u64 ⦃ s' => s' = rnState st s sc (L.curTime s) budget ⦄ := by
  have h2 : sporadic.MIN_REFILLS.val ≤ sporadic.MIN_REFILLS.val := le_refl _
  have hm' : sporadic.MIN_REFILLS.val ≤ absMax sb := by simpa [sporadic.MIN_REFILLS] using hm
  obtain ⟨h8, hb, hfit⟩ := hP.bounds (m := 2) (le_refl 2) hm
  unfold sporadic.refill_new
  step with obj.Sc.set_period.spec as ⟨s1, s1_post⟩
  step with obj.Sc.set_refill_head.spec as ⟨s2, s2_post⟩
  step with obj.Sc.set_refill_tail.spec as ⟨s3, s3_post⟩
  step with obj.Sc.set_refill_max.spec as ⟨s4, s4_post⟩
  have hW : RefillsWF st s4 sc sb := by
    subst s4_post s3_post s2_post s1_post; exact RefillsWF.reset hP h2 hm'
  have hct4 : L.curTime s4 = L.curTime s := by
    subst s4_post s3_post s2_post s1_post
    simp only [LawfulStore.curTime, nodeA_wr]
    rw [mem_wr_inside (by addr) (by constructor <;> addr) hct, mem_wr_inside (by addr) (by constructor <;> addr) hct,
      mem_wr_inside (by addr) (by constructor <;> addr) hct, mem_wr_inside (by addr) (by constructor <;> addr) hct]
  have hh4 : L.rhead s4 sc = 0#u64 := by
    subst s4_post s3_post s2_post s1_post; rw [rhead_wr_max h8, rhead_wr_tail h8, rhead_wr_head h8]
  have ht4 : L.rtail s4 sc = 0#u64 := by
    subst s4_post s3_post s2_post s1_post; rw [rtail_wr_max h8, rtail_wr_tail h8]
  have hx4 : L.rmax s4 sc = sporadic.MIN_REFILLS := by
    subst s4_post s3_post s2_post s1_post; rw [rmax_wr_max h8]
  have hp4 : L.rperiod s4 sc = 0#u64 := by
    subst s4_post s3_post s2_post s1_post
    rw [rperiod_wr_max h8, rperiod_wr_tail h8, rperiod_wr_head h8, rperiod_wr_period h8]
  step with sporadic.cur_time.spec as ⟨now, now_post⟩
  step with sporadic.put.spec as ⟨s5, s5_post⟩
  have hi0 : sc.val + 96 + 16 * (0#u64).val + 16 ≤ 2 ^ 64 := by simp; omega
  have hi1 : sc.val + 96 + 16 * (1#u64).val + 16 ≤ 2 ^ 64 := by simp; omega
  have h5p : L.rperiod s5 sc = 0#u64 := by subst s5_post; rw [rperiod_putS h8 hi0, hp4]
  have h5h : L.rhead s5 sc = 0#u64 := by subst s5_post; rw [rhead_putS h8 hi0, hh4]
  have h5t : L.rtail s5 sc = 0#u64 := by subst s5_post; rw [rtail_putS h8 hi0, ht4]
  have h5m : L.rmax s5 sc = sporadic.MIN_REFILLS := by subst s5_post; rw [rmax_putS h8 hi0, hx4]
  have h5r : L.refill s5 sc 0#u64 = { time := L.curTime s, amount := budget } := by
    subst s5_post now_post; rw [hct4]; exact refill_putS_same h8
  unfold sporadic.maybe_add_empty_tail
  step with sporadic.is_round_robin.spec as ⟨b, hb'⟩
  have bt : b = true := by rw [hb', h5p]; simp
  rw [if_pos bt]
  step with sporadic.head.spec as ⟨r, r_post⟩
  step with sporadic.add_tail.eq
  subst s'_post
  rw [h5h, h5r] at r_post
  subst r_post
  have e1 : nextIdx (L.rmax s5 sc) (L.rtail s5 sc) = 1#u64 := by rw [h5m, h5t]; unfold nextIdx; simp [sporadic.MIN_REFILLS, core.num.U64.wrapping_sub, core.num.U64.wrapping_add] <;> decide
  rw [e1]
  have e2 : s5 = L.putS s4 sc 0#u64 { time := L.curTime s, amount := budget } := by
    rw [s5_post, now_post, hct4]
  unfold rnState
  rw [e2]
  have e3 : s4 = L.wr (L.wr (L.wr (L.wr s (periodA sc) 0#u64) (headA sc) 0#u64) (tailA sc) 0#u64) (maxA sc)
      sporadic.MIN_REFILLS := by subst s4_post s3_post s2_post s1_post; rfl
  rw [e3]

/-- The ring `rnState` leaves, read back (module docstring); `Placed` gives the alignment the refill words need. -/
theorem rnState_vals (hP : Placed sc sb) (hm : 2 ≤ absMax sb) (now budget : U64) :
    L.rperiod (rnState st s sc now budget) sc = 0#u64 ∧ L.rmax (rnState st s sc now budget) sc = 2#u64 ∧
    L.rhead (rnState st s sc now budget) sc = 0#u64 ∧ L.rtail (rnState st s sc now budget) sc = 1#u64 ∧
    L.refill (rnState st s sc now budget) sc 0#u64 = { time := now, amount := budget } ∧
    L.refill (rnState st s sc now budget) sc 1#u64 = { time := now, amount := 0#u64 } := by
  obtain ⟨h8, hb, hfit⟩ := hP.bounds (m := 2) (le_refl 2) hm
  unfold rnState
  refine ⟨?_, ?_, ?_, ?_, ?_, refill_putS_same h8⟩
  · rw [rperiod_putS h8 (by addr), rperiod_wr_tail h8, rperiod_putS h8 (by addr), rperiod_wr_max h8,
      rperiod_wr_tail h8, rperiod_wr_head h8, rperiod_wr_period h8]
  · rw [rmax_putS h8 (by addr), rmax_wr_tail h8, rmax_putS h8 (by addr), rmax_wr_max h8]; simp [sporadic.MIN_REFILLS] <;> decide
  · rw [rhead_putS h8 (by addr), rhead_wr_tail h8, rhead_putS h8 (by addr), rhead_wr_max h8,
      rhead_wr_tail h8, rhead_wr_head h8]
  · rw [rtail_putS h8 (by addr), rtail_wr_tail h8]
  · unfold LawfulStore.refill LawfulStore.putS
    congr 1
    · rw [L.mem_wr_ne (by addr) (by addr) (by addr), L.mem_wr_ne (by addr) (by addr) (by addr),
        L.mem_wr_ne (by addr) (by addr) (by addr), L.mem_wr_ne (by addr) (by addr) (by addr),
        L.mem_wr_same (by addr)]
    · rw [L.mem_wr_ne (by addr) (by addr) (by addr), L.mem_wr_ne (by addr) (by addr) (by addr),
        L.mem_wr_ne (by addr) (by addr) (by addr), L.mem_wr_same (by addr)]

/-- **Derived facts at any state `z` whose ring is `rnState`'s** (module docstring): `ready` is `decide (now ≤ curTime z)`; `sc_active` holds; the head's amount *word* is `budget`
(the form `sporadic.sufficient.of_amount` reads: `min_budget ≤ budget` then gives `sufficient z a sc 0 = ok true`); `head ≠ tail`. -/
theorem rnState_derived (z : S) (now budget : U64)
    (hr : L.rmax z sc = 2#u64) (hh : L.rhead z sc = 0#u64) (ht : L.rtail z sc = 1#u64)
    (h0 : L.refill z sc 0#u64 = { time := now, amount := budget }) :
    sporadic.ready st z sc = ok (decide (now ≤ L.curTime z)) ∧ sporadic.sc_active st z sc = ok true ∧
    L.mem z (raA sc (L.rhead z sc)) = budget ∧ L.rhead z sc ≠ L.rtail z sc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨v, ev, hv⟩ := spec_ex_rr (sporadic.ready.spec (L := L) z sc)
    rw [ev, hv, hh, h0]
  · unfold sporadic.sc_active
    obtain ⟨m, em, hm⟩ := spec_ex_rr (obj.Sc.refill_max.spec (L := L) z sc)
    rw [em]; simp [hm, hr]
  · have := congrArg sporadic.Refill.amount h0
    rw [hh]; exact this
  · rw [hh, ht]; decide

variable {A : Type _} {ar : machine.Arch A}

/-- The state a null-thread `configure_flags` with `budget = period` ends in: `rnState`, then `set_cpu`, `set_badge`, `set_sporadic` (module docstring). -/
def cfNull (st : machine.Store S) [L : LawfulStore st] (s : S) (sc : obj.Sc) (now budget cpu badge sp : U64) : S :=
  L.wr (L.wr (L.wr (rnState st s sc now budget) (scCoreA sc) cpu) (core.num.U64.wrapping_add sc layout.sc.BADGE) badge)
    (core.num.U64.wrapping_add sc layout.sc.SPORADIC) sp

/-- **`configure_flags` on an SC with no thread and `budget = period`** (mainline step 4): the arch value is kept and the state is `cfNull`, the `SPORADIC` word being `1` iff the flag bit is set. -/
theorem schedcontext.configure_flags.null (a : A) (target : obj.Sc) (cpu budget period maxr badge flags : U64)
    (hnull : L.mem s (scTcbA target) = 0#u64) (hbp : budget = period) (hP : Placed target sb) (hm : 2 ≤ absMax sb)
    (hct : Aligned (L.nodeA s layout.node.CUR_TIME) ∧ Outside (L.nodeA s layout.node.CUR_TIME) target sb) :
    schedcontext.configure_flags st ar s a target cpu budget period maxr badge flags
      ⦃ r => r.2 = a ∧ r.1 = cfNull st s target (L.curTime s) budget cpu badge
        (if flags &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64) ⦄ := by
  unfold schedcontext.configure_flags
  step with obj.Sc.tcb.spec as ⟨i, hi⟩
  step with obj.Tcb.is_null.spec as ⟨b, hb⟩
  have hb' : b = true := by rw [hb, hi, hnull]; simp
  subst hb'
  simp only [if_true, bind_ok]
  try dsimp only
  simp only [if_pos hbp]
  step with sporadic.refill_new.rr budget hP hm hct as ⟨s2, s2_post⟩
  step with obj.Sc.set_cpu.wr as ⟨s3, s3_post⟩
  try dsimp only
  step with obj.Sc.set_badge.wr as ⟨s5, s5_post⟩
  simp only [lift, bind_ok, bne_iff_ne, ne_eq]
  split
  · step with obj.Sc.set_sporadic.wr as ⟨s6, s6_post⟩
    subst s6_post s5_post s3_post s2_post
    simp_all [cfNull]
  · step with obj.Sc.set_sporadic.wr as ⟨s6, s6_post⟩
    subst s6_post s5_post s3_post s2_post
    simp_all [cfNull]

end

end Fl4ProofsA64.P1

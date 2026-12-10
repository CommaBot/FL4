import Fl4ProofsA64.P1.S1aSchedSwitchVal

/-!
P1 (aarch64, Wave 36 slot 5): **`charge_budget` on a round-robin current SC: the state its first half leaves, with the values** (the part of `handle_yield` before `end_timeslice`).

`charge_budget used` on the current SC `sc` (not the idle SC, `PERIOD = 0`, ring invariant, `head ≠ tail`) first merges the tail refill into the head (`head.amount += tail.amount`, `tail.amount := 0`), adds `used`
to the SC's `consumed` word and clears the node's `CONSUMED`; then it runs `chargeTail` (the rest: `is_schedulable`, `end_timeslice`, `reschedule_required`, `set_reprogram`).

* **`chgState`**: that state, explicitly (six writes; the two `time` words are rewritten with their own value).
* **`chg_vals`**: its values: node `CONSUMED = 0`, the SC's `consumed` word `old + used`, head amount `old_head + old_tail`, tail amount `0`; it writes only those four words (`WritesIn`).
* **`sched.charge_budget.rr_pre`**: `charge_budget` is `chargeTail` at `chgState`, for any postcondition.

Premises: word values and ring facts at the entry state. No [S]. Not covered: a non-round-robin SC (`budget_check`); `head = tail`; the tail `chargeTail` (a later leaf). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- The state `charge_budget`'s first half leaves (module docstring). -/
def chgState (st : machine.Store S) [L : LawfulStore st] (s : S) (r1 r2 r3 r4 cw nc used : U64) : S :=
  let s4 := L.wr (L.wr s r1 (L.mem s r1)) r2 (core.num.U64.wrapping_add (L.mem s r2) (L.mem s r4))
  let s5 := L.wr (L.wr s4 r3 (L.mem s r3)) r4 0#u64
  L.wr (L.wr s5 cw (core.num.U64.wrapping_add (L.mem s5 cw) used)) nc 0#u64

/-- The second half of `charge_budget`. -/
def chargeTail {A : Type _} (st : machine.Store S) (ar : machine.Arch A) (a : A) (cto : Bool) (s3 : S) :
    Result (S × A) := do
  let ct ← sched.cur_thread st s3
  let b1 ← sched.is_schedulable st s3 ct
  if b1 then
    let (s4, a1) ← sched.end_timeslice st ar s3 a cto
    let s5 ← sched.reschedule_required st s4
    let s6 ← sched.set_reprogram st s5
    ok (s6, a1)
  else ok (s3, a)

theorem chg_vals (s : S) {r1 r2 r3 r4 cw nc used : U64} (a1 : Aligned r1) (a2 : Aligned r2) (a3 : Aligned r3)
    (a4 : Aligned r4) (acw : Aligned cw) (hcons : Aligned nc) (n13 : r1 ≠ r3) (n14 : r1 ≠ r4)
    (n23 : r2 ≠ r3) (n24 : r2 ≠ r4) (d1 : cw ≠ r1) (d2 : cw ≠ r2) (d3 : cw ≠ r3) (d4 : cw ≠ r4)
    (m2 : nc ≠ r2) (m4 : nc ≠ r4) (m5 : nc ≠ cw) :
    WritesIn st s (chgState st s r1 r2 r3 r4 cw nc used) (fun b => b = nc ∨ b = cw ∨ b = r2 ∨ b = r4) ∧
      L.mem (chgState st s r1 r2 r3 r4 cw nc used) nc = 0#u64 ∧
      L.mem (chgState st s r1 r2 r3 r4 cw nc used) cw = core.num.U64.wrapping_add (L.mem s cw) used ∧
      L.mem (chgState st s r1 r2 r3 r4 cw nc used) r2 = core.num.U64.wrapping_add (L.mem s r2) (L.mem s r4) ∧
      L.mem (chgState st s r1 r2 r3 r4 cw nc used) r4 = 0#u64 := by
  have mn : ∀ {z : S} {x b v : U64}, Aligned x → Aligned b → x ≠ b → L.mem (L.wr z x v) b = L.mem z b :=
    fun hx hb h => L.mem_wr_ne hx hb (fun e => h (UScalar.eq_of_val_eq e))
  have ms : ∀ {z : S} {x v : U64}, Aligned x → L.mem (L.wr z x v) x = v := fun hx => L.mem_wr_same hx
  refine ⟨⟨by simp [chgState, L.ksb_wr], by simp [chgState, L.cpu_wr], fun b hb hn => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [not_or] at hn
    obtain ⟨h1, h2, h3, h4⟩ := hn
    simp only [chgState]
    rw [mn hcons hb (fun e => h1 e.symm), mn acw hb (fun e => h2 e.symm), mn a4 hb (fun e => h4 e.symm)]
    by_cases e2 : r3 = b
    · subst e2
      rw [ms a3]
    · rw [mn a3 hb e2, mn a2 hb (fun e => h3 e.symm)]
      by_cases e1 : r1 = b
      · subst e1; rw [ms a1]
      · rw [mn a1 hb e1]
  · simp only [chgState]; rw [ms hcons]
  · simp only [chgState]
    rw [mn hcons acw m5, ms acw, mn a4 acw (Ne.symm d4), mn a3 acw (Ne.symm d3), mn a2 acw (Ne.symm d2),
      mn a1 acw (Ne.symm d1)]
  · simp only [chgState]
    rw [mn hcons a2 m2, mn acw a2 d2, mn a4 a2 (Ne.symm n24), mn a3 a2 (Ne.symm n23), ms a2]
  · simp only [chgState]
    rw [mn hcons a4 m4, mn acw a4 d4, ms a4]

theorem sched.charge_budget.rr_pre {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (used : U64) (cto : Bool)
    {sc : obj.Sc} {sb : Nat} {hi ti : U64} (hW : RefillsWF st s sc sb)
    (hcur : L.mem s (L.nodeA s layout.node.CUR_SC) = sc) (hidle : L.mem s (L.nodeA s layout.node.IDLE_SC) ≠ sc)
    (hrr : L.rperiod s sc = 0#u64) (hhi : L.rhead s sc = hi) (hti : L.rtail s sc = ti) (hdist : hi ≠ ti)
    (hcons : Aligned (L.nodeA s layout.node.CONSUMED)) (hconsO : Outside (L.nodeA s layout.node.CONSUMED) sc sb)
    {P : S × A → Prop}
    (h : chargeTail st ar a cto (chgState st s (rtA sc hi) (raA sc hi) (rtA sc ti) (raA sc ti)
      (core.num.U64.wrapping_add sc layout.sc.CONSUMED) (L.nodeA s layout.node.CONSUMED) used) ⦃ r => P r ⦄) :
    sched.charge_budget st ar s a used cto ⦃ r => P r ⦄ := by
  have hm0 : L.rmax s sc ≠ 0#u64 := fun h0 => by
    have := hW.min_le; simp at this; have := congrArg UScalar.val h0; simp at this; omega
  unfold sched.charge_budget
  step with sched.cur_sc.spec as ⟨c0, c0_post⟩
  rw [hcur] at c0_post
  subst c0_post
  step with sched.idle_sc.val as ⟨s2, s2_post⟩
  step with sc_ne.spec' as ⟨b1, b1_post⟩
  have hb : b1 = true := b1_post.2 (by rw [s2_post]; exact fun e => hidle e.symm)
  rw [if_pos hb]
  step with sporadic.is_round_robin.spec as ⟨b2, b2_post⟩
  rw [hrr] at b2_post
  simp only [decide_true] at b2_post
  subst b2_post
  simp only [↓reduceIte]
  step with obj.Sc.refill_head.spec as ⟨hi', hi'_post⟩
  step with obj.Sc.refill_tail.spec as ⟨ti', ti'_post⟩
  step with sporadic.get.spec as ⟨hh, hh_post⟩
  step with sporadic.get.spec as ⟨tt, tt_post⟩
  step as ⟨i, i_post⟩
  step with sporadic.put.spec as ⟨s4, s4_post⟩
  step with sporadic.put.spec as ⟨s5, s5_post⟩
  step with obj.Sc.consumed.val as ⟨i2, i2_post⟩
  step as ⟨total, total_post⟩
  step with obj.Sc.set_consumed.spec as ⟨s6, s6_post⟩
  step with sched.set_consumed.spec as ⟨s7, s7_post⟩
  have hnc : L.nodeA s6 layout.node.CONSUMED = L.nodeA s layout.node.CONSUMED := by
    subst s6_post s5_post s4_post
    simp [LawfulStore.nodeA, LawfulStore.nodeAt, LawfulStore.putS, L.ksb_wr, L.cpu_wr]
  rw [hnc] at s7_post
  have e1 : hi' = hi := hi'_post.trans hhi
  have e2 : ti' = ti := ti'_post.trans hti
  subst e1 e2
  subst s7_post s6_post total_post i2_post s5_post s4_post i_post hh_post tt_post
  exact h

end

end Fl4ProofsA64.P1

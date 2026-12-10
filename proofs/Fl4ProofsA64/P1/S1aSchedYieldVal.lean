import Fl4ProofsA64.P1.S1aSchedSwitchVal
import Fl4ProofsA64.P1.S1aSchedPick

/-!
P1 (aarch64, Wave 36 slot 5): **`charge_budget` on a round-robin current SC: the state its first half leaves, with the values** (the part of `handle_yield` before `end_timeslice`).

`charge_budget used` on the current SC `sc` (not the idle SC, `PERIOD = 0`, ring invariant, `head ≠ tail`) first merges the tail refill into the head (`head.amount += tail.amount`, `tail.amount := 0`), adds `used`
to the SC's `consumed` word and clears the node's `CONSUMED`; then it runs `chargeTail` (the rest: `is_schedulable`, `end_timeslice`, `reschedule_required`, `set_reprogram`).

* **`chgState`**: that state, explicitly (six writes; the two `time` words are rewritten with their own value).
* **`chg_vals`**: its values: node `CONSUMED = 0`, the SC's `consumed` word `old + used`, head amount `old_head + old_tail`, tail amount `0`; it writes only those four words (`WritesIn`).
* **`sched.charge_budget.rr_pre`**: `charge_budget` is `chargeTail` at `chgState`, for any postcondition.
* **`chargeTail.rr_append`**: `chargeTail` (no timeout fault) at a state `x` whose current thread is schedulable and whose current SC is `ready` and `sufficient`: `end_timeslice` is `append` (the thread goes to the tail of its ready queue: explicit `Q'`), `reschedule_required` writes `ACTION := CHOOSE_NEW`
  (the action word is `RESUME_CURRENT` before), `set_reprogram` writes `REPROGRAM := 1`; the result has the arch state unchanged, the same `ksb` and core, the queue invariant with `Q'`, the same current thread, the appended thread's `IN_QUEUES` word `old ||| Q_QUEUED`,
  and the write set `QFoot` of `append` plus the `SCHED_ACTION` and `REPROGRAM` node words (every other word, SC words and the other node words included, keeps its value: `WritesIn.mem_eq`).
* **`sporadic.sufficient.of_amount`**: `sufficient … 0 = true` once the head's amount word is at least the minimum budget (instantiated at `chg_vals`'s `old_head + old_tail`).

Premises: word values and ring facts at the entry state; for the tail the queue, bound-thread and `SgOK` invariants at `x`, the thread not queued, runnable, its SC non-null and among `Ac`. No [S]. `charge_budget`'s SC words and node words other than `ACTION`/`REPROGRAM` are untouched by the tail
(the exported `WritesIn`).
Not covered: a non-round-robin SC (`budget_check`); `head = tail`; the `postpone` branch (not ready / insufficient); a timeout fault (`can_timeout_fault`); a pending `ACTION` other than `RESUME_CURRENT`. New file only.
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

section tail
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Ω Cs : Set U64} {H : Heap} {A : Type _}
  {ar : machine.Arch A}

theorem chargeTail.rr_append {Ac Sg : Set U64} (hA : P0.ArchTotal ar) (x : S) (a : A)
    {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H x Q R) (hB : BoundInv st T Ac x) (hS : SgOK st Ω Sg x)
    (hsch : sched.is_schedulable st x (L.curW x) = ok true)
    (hready : sporadic.ready st x (L.cscW x) = ok true)
    (hsuf : sporadic.sufficient st ar x a (L.cscW x) 0#u64 = ok true)
    (hnq : (L.mem x (inqA (L.curW x)) &&& sched.Q_QUEUED) = 0#u64)
    (hrun : Runnable (L.mem x (stA (L.curW x)))) (hbd : L.mem x (scA (L.curW x)) ≠ 0#u64)
    (hba : L.mem x (scA (L.curW x)) ∈ Ac) (hact0 : L.actionW x = 0#u64) :
    chargeTail st ar a false x ⦃ r => r.2 = a ∧ L.ksb r.1 = L.ksb x ∧ L.cpu r.1 = L.cpu x ∧
      L.actionW r.1 = 1#u64 ∧ L.mem r.1 (L.nodeA r.1 layout.node.REPROGRAM) = 1#u64 ∧
      SchedQueuesInv st T Cs Ω H r.1 (Function.update Q (L.mem x (affA (L.curW x)))
        (Function.update (Q (L.mem x (affA (L.curW x)))) (L.mem x (prioA (L.curW x)))
          (Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))) ++ [L.curW x]))) R ∧
      L.curW r.1 = L.curW x ∧ L.mem r.1 (inqA (L.curW x)) = (L.mem x (inqA (L.curW x)) ||| sched.Q_QUEUED) ∧
      WritesIn st x r.1 (fun b => L.QFoot x (L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))))
        (L.mem x (affA (L.curW x))) (136 ≤ ·) (L.curW x) b ∨ b = L.nodeA x layout.node.SCHED_ACTION ∨
        b = L.nodeA x layout.node.REPROGRAM) ⦄ := by
  have hct : L.curW x ∈ T := h.curT
  have hrel : (L.mem x (inqA (L.curW x)) &&& sched.Q_RELEASE) = 0#u64 := by
    obtain ⟨v, ev, pv⟩ := spec_ex_rr (sched.is_schedulable.spec (L := L) x (L.curW x))
    have e : true = v := by simpa using hsch.symm.trans ev
    exact pv e.symm
  unfold chargeTail
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have ect : ct = L.curW x := ct_post
  subst ect
  rw [hsch]
  simp only [bind_ok, ↓reduceIte]
  unfold sched.end_timeslice
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  step with sched.cur_thread.spec as ⟨ct2, ct2_post⟩
  have e1 : sc = L.cscW x := sc_post
  have e2 : ct2 = L.curW x := ct2_post
  subst e1 e2
  step with sporadic.is_round_robin.spec as ⟨rr⟩
  step with obj.Tcb.state.spec as ⟨ts, ts_post⟩
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun valid _ => ?_
  · split
    · exact WP.spec_mono (P0.faults.valid_timeout_handler.p0 st x _ L.total) fun _ _ => trivial
    · simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hready, bind_ok]
  simp only [↓reduceIte]
  rw [hsuf, bind_ok]
  simp only [↓reduceIte]
  have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  refine WP.spec_bind (Pₘ := fun p : S × A => p.2 = a ∧ L.ksb p.1 = L.ksb x ∧ L.cpu p.1 = L.cpu x ∧
    L.actionW p.1 = 0#u64 ∧ SchedQueuesInv st T Cs Ω H p.1 (Function.update Q (L.mem x (affA (L.curW x)))
      (Function.update (Q (L.mem x (affA (L.curW x)))) (L.mem x (prioA (L.curW x)))
        (Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))) ++ [L.curW x]))) R ∧
    L.curW p.1 = L.curW x ∧ L.mem p.1 (inqA (L.curW x)) = (L.mem x (inqA (L.curW x)) ||| sched.Q_QUEUED) ∧
    WritesIn st x p.1 (fun b => L.QFoot x (L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))))
      (L.mem x (affA (L.curW x))) (136 ≤ ·) (L.curW x) b)) ?_ ?_
  · have hc := h.aff _ hct
    have hp' := h.prio _ hct
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.append.inv x _ Q R h hct (fun _ => hrel) (fun _ => hrun))
      (sched.append.sch x _ Q R h hB hS hct (fun _ => hrel) (fun _ => hrun) (fun _ => hbd) (fun _ => hba)))
      (sched.append.foot x _ _ h.tcbs hct hp' (h.nodes _ hc) (h.nodes _ h.cur) ((h.ready _ hc).1.rel _ hp')
        (fun h0 => h.notQ hct h0 hc hp'))) ?_
    rintro s1 ⟨⟨hi, hp, hact, hcur', -⟩, hw, hinq⟩
    rw [if_neg (by simp [hnq])] at hi
    rw [if_neg (by simp [hnq])] at hinq
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨trivial, hp.fr.ksb, hp.fr.cpu, hact.trans hact0, hi, hcur', hinq, hw⟩
  · rintro ⟨s4, a1⟩ ⟨ha, hk4, hc4, hact4, hinv, hcur4, hinq4, hw4⟩
    simp only [WP.uncurry'_pair] at ha ⊢
    refine WP.spec_bind (sched.reschedule_required.resume s4 hact4) ?_
    intro s5 e5
    obtain ⟨hi5, ea5⟩ := inv_set_action hinv (Or.inr (Or.inl rfl)) (fun hT => absurd hT (notT_small hinv.tcbs (by simp)))
    rw [← e5] at hi5 ea5
    refine WP.spec_bind (sched.set_reprogram.spec _) ?_
    intro s6 e6
    simp only [WP.spec_ok, WP.uncurry'_pair]
    have k5 : L.ksb s5 = L.ksb s4 := by rw [e5]; exact L.ksb_wr _ _ _
    have c5 : L.cpu s5 = L.cpu s4 := by rw [e5]; exact L.cpu_wr _ _ _
    have k6 : L.ksb s6 = L.ksb s5 := by rw [e6]; exact L.ksb_wr _ _ _
    have c6 : L.cpu s6 = L.cpu s5 := by rw [e6]; exact L.cpu_wr _ _ _
    have n65 : ∀ o, L.nodeA s6 o = L.nodeA s5 o := fun o => by simp [LawfulStore.nodeA, LawfulStore.nodeAt, k6, c6]
    have aR : Aligned (L.nodeA s5 layout.node.REPROGRAM) :=
      nodeAt_aligned (hi5.nodes _ hi5.cur) (by rw [rp]; omega) (by rw [rp])
    have hA6 : L.actionW (L.wr s5 (L.nodeAt s5 (L.cpu s5) layout.node.REPROGRAM) 1#u64) = 1#u64 := by
      unfold LawfulStore.actionW
      simp only [LawfulStore.cpu_wr, nodeAt_wr]
      rw [nodeword_other hi5 hi5.cur hi5.cur (o := layout.node.REPROGRAM) (o' := layout.node.SCHED_ACTION)
        (by rw [rp]; omega) (by rw [rp]) (by rw [act_val]; omega) (by rw [act_val])
        (fun _ => by rw [rp, act_val]; omega)]
      exact ea5
    have hT := hinv.tcbs
    have aS : Aligned (L.nodeAt s4 (L.cpu s4) layout.node.SCHED_ACTION) :=
      nodeAt_aligned (hinv.nodes _ hinv.cur) (by rw [act_val]; omega) (by rw [act_val])
    have nA4 : L.nodeAt s4 (L.cpu s4) layout.node.SCHED_ACTION = L.nodeA x layout.node.SCHED_ACTION := by
      simp [LawfulStore.nodeA, LawfulStore.nodeAt, hk4, hc4]
    have nR5 : L.nodeA s5 layout.node.REPROGRAM = L.nodeA x layout.node.REPROGRAM := by
      simp [LawfulStore.nodeA, LawfulStore.nodeAt, k5, c5, hk4, hc4]
    have cur5 : L.curW s5 = L.curW s4 := by
      unfold LawfulStore.curW; rw [e5]
      simp only [LawfulStore.cpu_wr, nodeAt_wr]
      exact nodeword_other hinv hinv.cur hinv.cur (o := layout.node.SCHED_ACTION) (o' := layout.node.CUR_THREAD)
        (by rw [act_val]; omega) (by rw [act_val]) (by rw [curth0]; omega) (by rw [curth0])
        (fun _ => by rw [act_val, curth0]; omega)
    have cur6 : L.curW s6 = L.curW s5 := by
      unfold LawfulStore.curW; rw [e6]
      simp only [LawfulStore.cpu_wr, nodeAt_wr]
      exact nodeword_other hi5 hi5.cur hi5.cur (o := layout.node.REPROGRAM) (o' := layout.node.CUR_THREAD)
        (by rw [rp]; omega) (by rw [rp]) (by rw [curth0]; omega) (by rw [curth0])
        (fun _ => by rw [rp, curth0]; omega)
    have inqA' : Aligned (inqA (L.curW x)) := by
      rw [inqA_eq]; exact field_aligned (hT _ hct) (by simp) (by simp)
    have n1 : (L.nodeAt s5 (L.cpu s5) layout.node.REPROGRAM).val ≠ (inqA (L.curW x)).val := fun e => by
      rw [inqA_eq] at e
      exact node_ne_field (hi5.nodes _ hi5.cur) (by rw [rp]; omega) hct (hT _ hct) (by simp) (UScalar.eq_of_val_eq e)
    have n2 : (L.nodeAt s4 (L.cpu s4) layout.node.SCHED_ACTION).val ≠ (inqA (L.curW x)).val := fun e => by
      rw [inqA_eq] at e
      exact node_ne_field (hinv.nodes _ hinv.cur) (by rw [act_val]; omega) hct (hT _ hct) (by simp)
        (UScalar.eq_of_val_eq e)
    have hinq6 : L.mem s6 (inqA (L.curW x)) = L.mem s4 (inqA (L.curW x)) := by
      rw [e6, L.mem_wr_ne aR inqA' n1, e5, L.mem_wr_ne aS inqA' n2]
    refine ⟨ha, by rw [k6, k5]; exact hk4, by rw [c6, c5]; exact hc4, by rw [e6]; exact hA6, ?_, ?_, cur6.trans (cur5.trans hcur4), by rw [hinq6]; exact hinq4, ?_⟩
    · rw [n65, e6]; exact L.mem_wr_same aR
    · rw [e6]
      refine inv_wr_node_low hi5 hi5.cur (o := layout.node.REPROGRAM) (by rw [rp]; omega)
        ⟨by rw [rp]; omega, by rw [rp]; omega⟩ (by rw [rp]) (Or.inr (Or.inl hA6))
        (fun hT => absurd (hA6 ▸ hT) (notT_small hi5.tcbs (by simp))) ?_ ?_
      · rw [nodeword_other hi5 hi5.cur hi5.cur (o := layout.node.REPROGRAM) (o' := layout.node.CUR_THREAD)
          (by rw [rp]; omega) (by rw [rp]) (by rw [curth0]; omega) (by rw [curth0])
          (fun _ => by rw [rp, curth0]; omega)]
        exact hi5.curT
      · rw [nodeword_other hi5 hi5.cur hi5.cur (o := layout.node.REPROGRAM) (o' := layout.node.IDLE_THREAD)
          (by rw [rp]; omega) (by rw [rp]) (by rw [idle8]; omega) (by rw [idle8])
          (fun _ => by rw [rp, idle8]; omega)]
        exact hi5.idleT
    · have w3 : WritesIn st s4 s5 (· = L.nodeA x layout.node.SCHED_ACTION) := by
        rw [e5, ← nA4]; exact writesIn_wr aS
      have w6 : WritesIn st s5 s6 (· = L.nodeA x layout.node.REPROGRAM) := by
        rw [e6, ← nR5]; exact writesIn_wr aR
      exact (hw4.mono' fun b _ h => Or.inl h).trans1 ((w3.mono' fun b _ h => Or.inr (Or.inl h)).trans1
        (w6.mono' fun b _ h => Or.inr (Or.inr h)))

/-- **`sufficient … 0` is `true` once the head's amount word reaches the minimum budget** (for `chargeTail.rr_append`'s premise; the head word after `charge_budget` is `chg_vals`'s `old_head + old_tail`). -/
theorem sporadic.sufficient.of_amount (x : S) (a : A) (sc : obj.Sc) {m : U64}
    (hm : sporadic.min_budget ar a = ok m) (hge : m.val ≤ (L.mem x (raA sc (L.rhead x sc))).val) :
    sporadic.sufficient st ar x a sc 0#u64 = ok true := by
  unfold sporadic.sufficient sporadic.capacity
  obtain ⟨r, er, hr⟩ := spec_ex_rr (sporadic.head.spec (L := L) x sc)
  rw [er, bind_ok, hm]
  have hra : r.amount = L.mem x (raA sc (L.rhead x sc)) := by rw [hr]; rfl
  simp [hra, UScalar.lt_equiv] at *
  obtain ⟨i, hi, hv⟩ := spec_ex_rr (UScalar.sub_spec (x := L.mem x (raA sc (L.rhead x sc))) (y := 0#u64) (by simp))
  rw [hi, bind_ok]
  have : decide (m.val ≤ i.val) = true := by simp at hv ⊢; omega
  rw [this]

end tail

end Fl4ProofsA64.P1

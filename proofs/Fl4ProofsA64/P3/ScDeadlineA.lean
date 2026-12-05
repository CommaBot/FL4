import Fl4ProofsA64.P3.ScBudgetTopA
import Fl4ProofsA64.P3.ScArchSwA
import Fl4SpecA64.Ext.SchedTail

/-!
The local AArch64 timer decision. [J] `SniReadsA` relates the selected
TCB, refill head, and earliest local timer and release timestamps.
[P] `SniHypA` relates the architecture deadline operation, including
the physical match for logical zero.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4ProofsA64.P1

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The release queue inputs to the deadline computation. -/
structure DeadlineInputsA where
  amount : U64
  release : Option U64
  earliest : U64
  current : U64
  idle : U64

/-- [J] The values read by the concrete timer path. A nonempty release
queue supplies the exact refill timestamp of its head. -/
structure SniReadsA (s : S) (input : DeadlineInputsA) : Prop where
  current : sched.cur_thread st s = ok input.current
  idle : sched.idle_thread st s = ok input.idle
  amount : (do
    let c ← obj.Tcb.sc st input.current s
    let refill ← sporadic.head st s c
    ok refill.amount) = ok input.amount
  release : let t := L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD)
    match input.release with
    | none => t = 0#u64
    | some left => t ≠ 0#u64 ∧ sched.ready_time st s t = ok left
  earliest : timer.earliest st s = ok input.earliest

structure DeadlineViewA where
  backend : A64ReturnModeA
  logical : Time
  physical : Time

/-- [P] The platform conversion and timer compare write on the current
core, with an unchanged view of other cores. -/
structure SniHypA (ar : machine.Arch A) (timer : A → Nat → DeadlineViewA) (a : A) (core : Nat) : Prop where
  precision : ∃ ticks, ar.us_to_ticks a 1#u64 = ok ticks ∧ ticks.bv = fl4UsToTicks 1
  program : ∀ deadline, ar.set_deadline a deadline ⦃ a' =>
    (timer a' core).backend = (timer a core).backend ∧
    (timer a' core).logical = deadline.bv ∧
    (timer a' core).physical = fl4ProgrammedDeadline deadline.bv ∧
    ∀ c, c ≠ core → timer a' c = timer a c ⦄

def deadlineWordA (now amount : U64) (release : Option U64) (precision earliest : U64) : U64 :=
  let expiry := core.num.U64.wrapping_add now amount
  let expiry := match release with
    | none => expiry
    | some v => if v < expiry then v else expiry
  let deadline := core.num.U64.wrapping_sub expiry precision
  if earliest ≠ 0#u64 ∧ earliest < deadline then earliest else deadline

theorem deadlineWord_eqA (now amount : U64) (release : Option U64) (precision earliest : U64) :
    (deadlineWordA now amount release precision earliest).bv =
      fl4Deadline now.bv amount.bv none (release.map UScalar.bv) precision.bv earliest.bv := by
  have eq0 : earliest ≠ 0#u64 ↔ earliest.bv ≠ (0 : Time) :=
    not_congr ⟨fun h => congrArg UScalar.bv h, eq_of_bv⟩
  cases release with
  | none =>
    simp only [deadlineWordA, fl4Deadline, Option.map_none]
    simp only [← core.num.U64.wrapping_add_bv_eq, ← core.num.U64.wrapping_sub_bv_eq,
      ← (u64_lt_bvA _ _), ← eq0]
    split <;> rfl
  | some release =>
    simp only [deadlineWordA, fl4Deadline, Option.map_some, ← core.num.U64.wrapping_add_bv_eq,
      ← (u64_lt_bvA _ _)]
    split <;> simp_all only [← core.num.U64.wrapping_sub_bv_eq, ← eq0, ← (u64_lt_bvA _ _)] <;> split <;> rfl

private def writeTimerA (s : S) (a : A) (deadline : U64) : Result (S × A) := do
  let s1 ← obj.node_set st s (L.cpu s) layout.node.ARMED deadline
  let a1 ← ar.set_deadline a deadline
  ok (s1, a1)

private theorem timerDecisionA {s : S} {a : A} {input : DeadlineInputsA} {precision : U64}
    (h : SniReadsA (st := st) s input) (conv : ar.us_to_ticks a 1#u64 = ok precision) :
    let now := L.curTime s
    let armed := L.mem s (L.nodeAt s (L.cpu s) layout.node.ARMED)
    let deadline := deadlineWordA now input.amount input.release precision input.earliest
    sched.set_next_interrupt st ar s a =
      if now < armed ∧ (armed = deadline ∨ (armed < deadline ∧ input.current ≠ input.idle)) then ok (s, a)
      else writeTimerA (st := st) (ar := ar) s a deadline := by
  let now := L.curTime s
  let ct := input.current
  let expr := core.num.U64.wrapping_add now input.amount
  let t := L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD)
  let armed := L.mem s (L.nodeAt s (L.cpu s) layout.node.ARMED)
  let deadline := deadlineWordA now input.amount input.release precision input.earliest
  have ntime : sched.cur_time st s = ok now := by
    unfold sched.cur_time
    rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _)]
    rfl
  have amt : ∃ sc refill, obj.Tcb.sc st ct s = ok sc ∧ sporadic.head st s sc = ok refill ∧
      refill.amount = input.amount :=
    ⟨_, _, eq_of_spec_fd (obj.Tcb.sc.spec s ct), eq_of_spec_fd (sporadic.head.spec s _), by
      have he := h.amount
      rw [eq_of_spec_fd (obj.Tcb.sc.spec s ct), bind_ok, eq_of_spec_fd (sporadic.head.spec s _), bind_ok] at he
      simpa only [ok.injEq] using he⟩
  obtain ⟨sc, refill, hsc, hr, hamt⟩ := amt
  have domain : ¬ layout.NUM_DOMAINS > 1#u64 := by
    simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  have rel :
      (if decide (t = 0#u64) then ok expr else do
        let left ← sched.ready_time st s t
        if left < expr then ok left else ok expr) =
        ok (match input.release with
          | none => expr
          | some x => if x < expr then x else expr) := by
    have read := h.release
    cases e : input.release with
    | none =>
      rw [e] at read
      change t = 0#u64 at read
      rw [read]
      rfl
    | some x =>
      rw [e] at read
      change t ≠ 0#u64 ∧ sched.ready_time st s t = ok x at read
      rw [decide_eq_false read.1]
      rw [read.2]
      by_cases hlt : x < expr <;> simp only [bind_ok, hlt, if_true, if_false, Bool.false_eq_true, ↓reduceIte]
  have td (v : U64) :
      (if input.earliest != 0#u64 then if input.earliest < v then ok input.earliest else ok v else ok v) =
        ok (if input.earliest ≠ 0#u64 ∧ input.earliest < v then input.earliest else v) := by
    by_cases h0 : input.earliest = 0#u64
    · simp [h0]
    by_cases hlt : input.earliest < v <;> simp [bne_iff_ne.2 h0, h0, hlt]
  unfold sched.set_next_interrupt
  rw [ntime, bind_ok, h.current, bind_ok, hsc, bind_ok, hr, bind_ok, hamt]
  simp only [lift, bind_ok, if_neg domain]
  rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok,
    eq_of_spec_fd (obj.Tcb.is_null.spec _), bind_ok, rel, bind_ok, conv, bind_ok]
  rw [h.earliest, bind_ok, td, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok]
  change (if now < armed then
    if armed = deadline then ok (s, a)
    else if armed < deadline then do
      let idle ← sched.idle_thread st s
      let ne ← core.cmp.PartialEq.ne.trait_default obj.Tcb.Insts.CoreCmpPartialEqTcb ct idle
      if ne then ok (s, a) else writeTimerA (st := st) (ar := ar) s a deadline
    else writeTimerA (st := st) (ar := ar) s a deadline
    else writeTimerA (st := st) (ar := ar) s a deadline) =
    if now < armed ∧ (armed = deadline ∨ (armed < deadline ∧ ct ≠ input.idle)) then ok (s, a)
    else writeTimerA (st := st) (ar := ar) s a deadline
  by_cases active : now < armed
  · rw [if_pos active]
    by_cases eq : armed = deadline
    · rw [if_pos eq, if_pos ⟨active, Or.inl eq⟩]
    rw [if_neg eq]
    by_cases earlier : armed < deadline
    · rw [if_pos earlier, h.idle, bind_ok]
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
      by_cases idle : ct = input.idle
      · simp [active, eq, earlier, idle, writeTimerA]
      · simp [active, eq, earlier, idle]
    · simp [active, eq, earlier, writeTimerA]
  · simp [active, writeTimerA]

def DeadlineOutcomeA (timer : A → Nat → DeadlineViewA) (s : S) (a : A)
    (deadline : Time) (r : S × A) : Prop :=
  ∃ value : U64, value.bv = deadline ∧
    r.1 = L.wr s (L.nodeAt s (L.cpu s) layout.node.ARMED) value ∧
    (timer r.2 (L.cpu s).val).backend = (timer a (L.cpu s).val).backend ∧
    (timer r.2 (L.cpu s).val).logical = deadline ∧
    (timer r.2 (L.cpu s).val).physical = fl4ProgrammedDeadline deadline ∧
    ∀ c, c ≠ (L.cpu s).val → timer r.2 c = timer a c

/-- Keep an outstanding compare or write ARMED and the exact logical
deadline on the local core. -/
theorem set_next_interrupt_wordsA {s : S} {a : A} {input : DeadlineInputsA}
    (h : SniReadsA (st := st) s input) {timer : A → Nat → DeadlineViewA}
    (P : SniHypA ar timer a (L.cpu s).val) :
    let now := L.curTime s
    let armed := L.mem s (L.nodeAt s (L.cpu s) layout.node.ARMED)
    let d := fl4Deadline now.bv input.amount.bv none (input.release.map UScalar.bv)
      (fl4UsToTicks 1) input.earliest.bv
    sched.set_next_interrupt st ar s a ⦃ r =>
      if fl4KeepsDeadline now.bv armed.bv d (decide (input.current = input.idle)) then r = (s, a)
      else DeadlineOutcomeA (st := st) timer s a d r ⦄ := by
  obtain ⟨precision, conv, ticks⟩ := P.precision
  let now := L.curTime s
  let armed := L.mem s (L.nodeAt s (L.cpu s) layout.node.ARMED)
  let deadline := deadlineWordA now input.amount input.release precision input.earliest
  let d := fl4Deadline now.bv input.amount.bv none (input.release.map UScalar.bv)
    (fl4UsToTicks 1) input.earliest.bv
  let keep := now < armed ∧ (armed = deadline ∨ (armed < deadline ∧ input.current ≠ input.idle))
  have e : deadline.bv = d := (deadlineWord_eqA _ _ _ _ _).trans (by rw [ticks])
  have eqa : armed.bv = deadline.bv ↔ armed = deadline :=
    ⟨eq_of_bv, fun h => congrArg UScalar.bv h⟩
  have keeps : fl4KeepsDeadline now.bv armed.bv d (decide (input.current = input.idle)) ↔ keep := by
    rw [← e]
    simp only [keep, fl4KeepsDeadline, ← (u64_lt_bvA _ _), eqa, decide_eq_false_iff_not]
  change _ ⦃ r => if fl4KeepsDeadline now.bv armed.bv d _ then _ else _ ⦄
  rw [timerDecisionA h conv]
  change (if keep then ok (s, a) else writeTimerA (st := st) (ar := ar) s a deadline) ⦃ _ ⦄
  by_cases pending : keep
  · simp only [if_pos pending, WP.spec_ok, if_pos (keeps.2 pending)]
  · simp only [if_neg pending, if_neg (fun h => pending (keeps.1 h))]
    unfold writeTimerA
    refine WP.spec_bind (obj.node_set.spec s _ _ _) ?_
    intro s1 hs
    refine WP.spec_bind (P.program deadline) ?_
    intro a1 ha
    rw [WP.spec_ok]
    change DeadlineOutcomeA (st := st) timer s a d (s1, a1)
    rw [← e]
    exact ⟨deadline, rfl, hs, ha⟩

end

end Fl4ProofsA64.P3.Sched

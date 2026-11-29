/-
# P1 (AArch64): the local timer interrupt beside the serial gate (line p2a64t)

`localtimer.handle_timer_irq_local` (fl4-sync's `local_timer_irq`, a kernel timer interrupt) over
`Fl4CoreA64`. Its extracted text is the x86_64 text (`Fl4Core`), so the statements are x86_64
`P1/LocalTimer.lean`'s verbatim and the proofs are that file's, re-checked over `Fl4CoreA64`:

* `irq_local_same` (x86_64 `irq_local_same`): an accepted timer-interrupt entry ends where
  `syscall.handle_interrupt_entry` ends. After read-only checks (the plan, `current_ok`,
  `sched_quiet`, `release_due`, `round_robin_ok` / `fire_ok`) it runs the general entry's own
  `update_timestamp`, `check_budget`, `handle_interrupt` and `finish`'s three calls, in that order.
* `irq_local_decline` (x86_64 `irq_local_decline`): a declined run returned the entry state or one
  `update_timestamp` (fl4-sync then runs `handle_interrupt_entry` from it). On x86_64 the
  `update_timestamp` arm is closed by FastLocalDecline's `decl_walk` (a `repeat'` walk); here the
  walk is written out (the arms after `update_timestamp` are `release_due`, the `ok1` check and the
  accepted tail, which returns `true`).
* `irq_local_triple` (x86_64 `irq_local_triple`): the general entry's postconditions hold on the
  `true` results.

x86_64's `irq_pre_same` (from the update the general entry runs as from the entry state) needs
`update_timestamp_ok` / `utW` / `utW_twice`, not on AArch64's main yet (line p2a64's
`P1/LocalVcpuKeep.lean` carries the first two); it is left for when that lands.

No named premises.
-/
import Fl4ProofsA64.P1.FastFin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

/-- One domain (x86_64 `P1/FastVm.lean`'s `num_domains_ne_one_false`, renamed here). -/
theorem lt_num_domains_false : (layout.NUM_DOMAINS != 1#u64) = false := by
  simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]

/-- A `false` exit equal to a `false` exit: the same state and Arch value. -/
theorem lt_false_inj {S A : Type _} {x y : S} {u v : A}
    (e : (ok (false, x, u) : Result (Bool × S × A)) = ok (false, y, v)) : y = x ∧ v = u := by
  have e := ok_inj_ff e
  simp only [Prod.mk.injEq, true_and] at e
  exact ⟨e.1.symm, e.2.symm⟩

/-! ## The timer interrupt -/

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **`irq_local_same`: the timer interrupt beside the serial gate, where it
ran, is `handle_interrupt_entry`** (x86_64 `irq_local_same`). -/
theorem irq_local_same {s s' : S} {a a' : A} {irq : U64} {p : localtimer.TimerIrqPlan}
    (h : localtimer.handle_timer_irq_local st ar s a irq p = ok (true, s', a')) :
    syscall.handle_interrupt_entry st ar s a irq = ok (s', a') := by
  unfold localtimer.handle_timer_irq_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨cpu, -, h⟩ := bind_eq_ok h
  rw [lt_num_domains_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  by_cases c1 : irq > i
  · rw [if_pos c1] at h; simp at h
  rw [if_neg c1] at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  by_cases c2 : (i1 != interrupt.IRQ_TIMER) = true
  · rw [if_pos c2] at h; simp at h
  rw [if_neg c2] at h
  obtain ⟨tip, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨ct, -, h⟩ := bind_eq_ok h
  obtain ⟨csc, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨b4, -, h⟩ := bind_eq_ok h
  obtain ⟨due, -, h⟩ := bind_eq_ok h
  obtain ⟨ok1, -, h⟩ := bind_eq_ok h
  cases ok1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨x, s2, a2⟩, ecb, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨⟨s3, a3⟩, ehi, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s4, a4⟩, esc, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s5, a5⟩, eac, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  obtain ⟨⟨s6, a6⟩, evc, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold syscall.handle_interrupt_entry syscall.finish
  rw [eu]; simp only [bind_ok, uncurry_apply_pair]
  rw [ecb]; simp only [bind_ok, uncurry_apply_pair]
  rw [ehi]; simp only [bind_ok, uncurry_apply_pair]
  rw [esc]; simp only [bind_ok, uncurry_apply_pair]
  rw [eac]; simp only [bind_ok, uncurry_apply_pair]
  rw [et]; simp only [bind_ok]
  rw [evc]

set_option maxHeartbeats 4000000 in
/-- **A declined timer-interrupt entry** (x86_64 `irq_local_decline`): the
entry state, or one `update_timestamp` (fl4-sync then runs
`handle_interrupt_entry` from it). -/
theorem irq_local_decline {s s' : S} {a a' : A} {irq : U64} {p : localtimer.TimerIrqPlan}
    (h : localtimer.handle_timer_irq_local st ar s a irq p = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨ sched.update_timestamp st ar s a = ok (s', a') := by
  unfold localtimer.handle_timer_irq_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨cpu, -, h⟩ := bind_eq_ok h
  rw [lt_num_domains_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  by_cases c1 : irq > i
  · rw [if_pos c1] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg c1] at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  by_cases c2 : (i1 != interrupt.IRQ_TIMER) = true
  · rw [if_pos c2] at h; exact Or.inl (lt_false_inj h)
  rw [if_neg c2] at h
  obtain ⟨tip, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (lt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨ct, -, h⟩ := bind_eq_ok h
  obtain ⟨csc, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (lt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (lt_false_inj h)
  simp only [↓reduceIte] at h
  right
  obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  -- a64: the walk after the update, written out (x86_64: `decl_walk` / `decl_leaf`)
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  swap
  · simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := lt_false_inj h
    exact eu
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨b4, -, h⟩ := bind_eq_ok h
  obtain ⟨due, -, h⟩ := bind_eq_ok h
  obtain ⟨ok1, -, h⟩ := bind_eq_ok h
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := lt_false_inj h
    exact eu
  simp only [↓reduceIte] at h
  obtain ⟨⟨x, s2, a2⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨⟨s3, a3⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s4, a4⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s5, a5⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨s6, a6⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp at e

variable [L : LawfulStore st]

/-- **The timer-interrupt local entry where it ran: the general entry's
postconditions** (on the `true` results; x86_64 `irq_local_triple`). -/
theorem irq_local_triple (hA : P0.ArchTotal ar) {s : S} {a : A} {irq : U64} {p : localtimer.TimerIrqPlan}
    {P : S × A → Prop} (hG : syscall.handle_interrupt_entry st ar s a irq ⦃ P ⦄) :
    localtimer.handle_timer_irq_local st ar s a irq p ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := spec_ex_fd (P0.localtimer.handle_timer_irq_local.p0 st ar s a irq p L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := irq_local_same ar e
  rw [hs, WP.spec_ok] at hG
  exact hG

end

end Fl4ProofsA64.P1

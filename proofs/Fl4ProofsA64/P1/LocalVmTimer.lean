/-
# P1 (AArch64): the kernel timer's guest interrupt beside the serial gate (line a64lr)

`localvm.handle_vm_timer_irq_local` (fl4-sync's `local_vm_timer_irq`: the kernel timer interrupt while
the current thread, in `TS_RUNNING_VM`, runs its `ARMVCPURun` guest) over `Fl4CoreA64`. The statement
shapes are x86_64 `P1/LocalVmExit.lean`'s (`vm_timer_local_same` / `…_decline` / `…_triple`). Where it
declines, the general path is `syscall.handle_interrupt_entry` (crates/fl4-core/src/localvm.rs: "on x86
the general path is `handle_vcpu_exit` …, on AArch64 `handle_interrupt_entry`"); AArch64's local entry
runs no `vcpu::check` before `check_budget` (that call is `#[cfg(not(feature = "aarch64"))]`), so:

* `vm_timer_local_same` (x86_64 `vm_timer_local_same`): an accepted run ends where
  `syscall.handle_interrupt_entry … irq` ends. After read-only checks (the IRQ, the plan, the thread's
  state, bound notification, guest, `current_vm_ok`, `sched_quiet`; after the timestamp `release_due`,
  `sufficient`, `timer_due` and `fire_ok`) it runs the general entry's own `update_timestamp` (at the
  entry state), `check_budget`, `handle_interrupt` and `finish` (`localvm.finish` is `syscall.finish`'s
  body, `vmt_finish_eq`), in that order. Unlike x86_64 the general entry re-reads no current thread
  before `check_budget`, so no placement fact is needed (x86_64's `hN`, `hA` are dropped).
* `vm_timer_local_decline` (x86_64 `vm_timer_local_decline`): a declined run returned the entry state
  or one `update_timestamp`. The arms after the update are written out (x86_64 closes them with
  `FastLocalDecline`'s `decl_walk`, which AArch64 has not ported): `release_due`, the `ok1` check, and
  the accepted tail, which returns `true`.
* `vm_timer_local_triple` (x86_64 `vm_timer_local_triple`): every postcondition of the general entry
  holds on the local entry's `true` results.

Local one-liners (distinct names, so they meet no copy on another A64 line when merged):
`vmt_num_domains_false` (x86_64 `P1/FastVm.lean` `num_domains_ne_one_false`), `vmt_false_inj` (the
`fin` step of x86_64 `vm_timer_local_decline`), `vmt_finish_eq` (x86_64 `P1/LocalVmEnter.lean`
`localvm_finish_eq`).

No named premises.
-/
import Fl4ProofsA64.P1.FastFin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

/-- One domain (x86_64 `P1/FastVm.lean` `num_domains_ne_one_false`). -/
theorem vmt_num_domains_false : (layout.NUM_DOMAINS != 1#u64) = false := by
  simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]

/-- A `false` exit equal to a `false` exit: the same state and Arch value. -/
theorem vmt_false_inj {S A : Type _} {x y : S} {u v : A}
    (e : (ok (false, x, u) : Result (Bool × S × A)) = ok (false, y, v)) : y = x ∧ v = u := by
  have e := ok_inj_ff e
  simp only [Prod.mk.injEq, true_and] at e
  exact ⟨e.1.symm, e.2.symm⟩

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A)

/-- `localvm.finish` is `syscall.finish`'s body (x86_64 `localvm_finish_eq`). -/
theorem vmt_finish_eq (s : S) (a : A) : localvm.finish st ar s a = syscall.finish st ar s a := by
  unfold localvm.finish syscall.finish; rfl

set_option maxHeartbeats 4000000 in
/-- **`vm_timer_local_same`: the kernel timer's guest interrupt beside the serial gate, where it ran,
is `handle_interrupt_entry … irq`** (x86_64 `vm_timer_local_same`, whose general path is
`handle_vcpu_exit`). -/
theorem vm_timer_local_same {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    syscall.handle_interrupt_entry st ar s a irq = ok (s', a') := by
  unfold localvm.handle_vm_timer_irq_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨cpu, -, h⟩ := bind_eq_ok h
  rw [vmt_num_domains_false] at h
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
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  by_cases c3 : (i2 != sched.TS_RUNNING_VM) = true
  · rw [if_pos c3] at h; simp at h
  rw [if_neg c3] at h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  by_cases c4 : (i3 != n) = true
  · rw [if_pos c4] at h; simp at h
  rw [if_neg c4] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b4, -, h⟩ := bind_eq_ok h
  cases b4
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨b5, -, h⟩ := bind_eq_ok h
  cases b5
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  obtain ⟨b6, -, h⟩ := bind_eq_ok h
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
  obtain ⟨⟨s4, a4⟩, efin, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold syscall.handle_interrupt_entry
  rw [eu]; simp only [bind_ok, uncurry_apply_pair]
  rw [ecb]; simp only [bind_ok, uncurry_apply_pair]
  rw [ehi]; simp only [bind_ok, uncurry_apply_pair]
  rw [← vmt_finish_eq]
  exact efin

set_option maxHeartbeats 4000000 in
/-- **A declined kernel-timer guest interrupt**: the entry state, or one `update_timestamp`
(fl4-sync then runs `handle_interrupt_entry` from it) (x86_64 `vm_timer_local_decline`). -/
theorem vm_timer_local_decline {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (false, s', a')) :
    (s' = s ∧ a' = a) ∨ sched.update_timestamp st ar s a = ok (s', a') := by
  unfold localvm.handle_vm_timer_irq_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨cpu, -, h⟩ := bind_eq_ok h
  rw [vmt_num_domains_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  by_cases c1 : irq > i
  · rw [if_pos c1] at h; exact Or.inl (vmt_false_inj h)
  rw [if_neg c1] at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  by_cases c2 : (i1 != interrupt.IRQ_TIMER) = true
  · rw [if_pos c2] at h; exact Or.inl (vmt_false_inj h)
  rw [if_neg c2] at h
  obtain ⟨tip, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (vmt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨ct, -, h⟩ := bind_eq_ok h
  obtain ⟨csc, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  by_cases c3 : (i2 != sched.TS_RUNNING_VM) = true
  · rw [if_pos c3] at h; exact Or.inl (vmt_false_inj h)
  rw [if_neg c3] at h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  by_cases c4 : (i3 != n) = true
  · rw [if_pos c4] at h; exact Or.inl (vmt_false_inj h)
  rw [if_neg c4] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (vmt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (vmt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  cases b3
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (vmt_false_inj h)
  simp only [↓reduceIte] at h
  obtain ⟨b4, -, h⟩ := bind_eq_ok h
  cases b4
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl (vmt_false_inj h)
  simp only [↓reduceIte] at h
  right
  obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨now, -, h⟩ := bind_eq_ok h
  obtain ⟨b5, -, h⟩ := bind_eq_ok h
  cases b5
  swap
  · simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := vmt_false_inj h
    exact eu
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i4, -, h⟩ := bind_eq_ok h
  obtain ⟨b6, -, h⟩ := bind_eq_ok h
  obtain ⟨due, -, h⟩ := bind_eq_ok h
  obtain ⟨ok1, -, h⟩ := bind_eq_ok h
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := vmt_false_inj h
    exact eu
  -- the accepted tail returns `true`
  simp only [↓reduceIte] at h
  obtain ⟨⟨x, s2, a2⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨⟨s3, a3⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s4, a4⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp at e

/-- **The kernel-timer guest-interrupt local entry where it ran: the general entry's
postconditions** (on the `true` results) (x86_64 `vm_timer_local_triple`). -/
theorem vm_timer_local_triple (hA : P0.ArchTotal ar) [L : LawfulStore st] {s : S} {a : A} {irq n : U64}
    {p : localtimer.TimerIrqPlan} {P : S × A → Prop}
    (hG : syscall.handle_interrupt_entry st ar s a irq ⦃ P ⦄) :
    localvm.handle_vm_timer_irq_local st ar s a irq p n ⦃ r => r.1 = true → P (r.2.1, r.2.2) ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ :=
    spec_ex_fd (P0.localvm.handle_vm_timer_irq_local.p0 st ar s a irq p n L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := vm_timer_local_same ar e
  rw [hs, WP.spec_ok] at hG
  exact hG

end

end Fl4ProofsA64.P1

/-
# P2 (AArch64 vcpu run, line P2-A64V gen 5): an accepted `ARMVCPURun` exit, read back

* `vxa_current_vm_ok_true` (A64 `localvm.current_vm_ok`, x86_64 `AccessLvmSplit.current_vm_ok_true`'s shape): the
  current thread is homed here, yields to nobody, runs on the current SC, which is on this core;
* `vxa_aq_true`: `awaken_quiet` passed: no timer and no release due;
* `vxa_tcb_ne_false`: `t != g` answering `false` means `t = g`;
* **`vexitA_split`**: an accepted exit is its checks passing at the entry state (the current thread `RUNNING_VM`,
  `vc ≠ 0`, `current_vm_ok`, `is_schedulable`, `sched_quiet`; an HVC exit's guest is `vc`'s), then
  `update_timestamp` to `X1`, the budget sufficient and `awaken_quiet` there, and the accepted tail (`vxTail`, or
  `vxTailH` for an HVC exit) returning the result.

No premises.
-/
import Fl4ProofsA64.P2.VexitAMid
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`current_vm_ok` passed** (module docstring). -/
theorem vxa_current_vm_ok_true {s : S} {cpu ct csc : U64}
    (h : localvm.current_vm_ok st s cpu ct csc = ok true) :
    L.mem s (affA ct) = cpu ∧ L.mem s (yieldA ct) = 0#u64 ∧ L.mem s (scA ct) = csc ∧
      L.mem s (scCoreA csc) = cpu := by
  unfold localvm.current_vm_ok at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  swap
  · simp at h
  rw [aff_ok] at h
  simp only [bind_ok] at h
  split at h
  swap
  · simp at h
  rename_i h1
  rw [eq_of_spec_fd (obj.Tcb.yield_to.spec (L := L) s ct)] at h
  simp only [bind_ok] at h
  split at h
  swap
  · simp at h
  rename_i h2
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s ct)] at h
  simp only [bind_ok] at h
  split at h
  swap
  · simp at h
  rename_i h3
  rw [eq_of_spec_fd (obj.Sc.cpu.spec (L := L) s csc)] at h
  simp only [bind_ok] at h
  split at h
  swap
  · simp at h
  rename_i h4
  exact ⟨h1, h2, h3, h4⟩

/-- **`awaken_quiet` passed**: no timer and no release due. -/
theorem vxa_aq_true {s : S} {cpu now : U64} (h : localvm.awaken_quiet st s cpu now = ok true) :
    localtimer.timer_due st s cpu now = ok false ∧ localtimer.release_due st s cpu = ok false := by
  unfold localvm.awaken_quiet at h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, eb1, h⟩ := bind_eq_ok h
    cases b1
    · exact ⟨eb, eb1⟩
    · simp at h
  · simp at h

/-- `t != g` answering `false` means `t = g`. -/
theorem vxa_tcb_ne_false {t g : obj.Tcb}
    (h : core.cmp.PartialEq.ne.trait_default obj.Tcb.Insts.CoreCmpPartialEqTcb t g = ok false) : t = g := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  simp [obj.Tcb.Insts.CoreCmpPartialEqTcb, obj.Tcb.Insts.CoreCmpPartialEqTcb.eq] at h
  exact h

variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **An accepted `ARMVCPURun` exit, read back** (module docstring). -/
theorem vexitA_split {s s' : S} {a a' : A} {vc stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)}
    (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok (true, s', a')) :
    L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM ∧ vc ≠ 0#u64 ∧
      localvm.current_vm_ok st s (L.cpu s) (L.curW s) (L.cscW s) = ok true ∧
      sched.is_schedulable st s (L.curW s) = ok true ∧ localtimer.sched_quiet st s (L.cpu s) = ok true ∧
      (∀ g elr, hvc = some (g, elr) → localvm.vcpu_guest st s vc = ok g) ∧
      ∃ X1 a1 now, sched.update_timestamp st ar s a = ok (X1, a1) ∧ sched.cur_time st X1 = ok now ∧
        sporadic.sufficient st ar X1 a1 (L.cscW s) (L.mem X1 (cnA (L := L) X1)) = ok true ∧
        localvm.awaken_quiet st X1 (L.cpu s) now = ok true ∧
        (hvc = none → vxTail ar st X1 a1 (L.curW s) stop w1 w2 w3 = ok (true, s', a')) ∧
        (∀ g elr, hvc = some (g, elr) → vxTailH ar st X1 a1 (L.curW s) stop w1 w2 w3 g elr = ok (true, s', a')) := by
  unfold localvm.handle_arm_vcpu_run_exit_local at h
  rw [cur_thread_ok, L.cur_cpu_eq, eq_of_spec_fd (sched.cur_sc.spec (L := L) s)] at h
  simp only [bind_ok] at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [eq_of_spec_fd (obj.Tcb.state.spec (L := L) s _)] at h
  simp only [bind_ok] at h
  by_cases c1 : (L.mem s (stA (L.curW s)) != sched.TS_RUNNING_VM) = true
  · rw [if_pos c1] at h; simp at h
  rw [if_neg c1] at h
  have hst : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM := by
    by_contra hne; exact c1 (bne_iff_ne.mpr hne)
  by_cases c2 : vc = 0#u64
  · rw [if_pos c2] at h; simp at h
  rw [if_neg c2] at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  by_cases c3 : (i1 != vc) = true
  · rw [if_pos c3] at h; simp at h
  rw [if_neg c3] at h
  obtain ⟨b1, eb1, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b2, eb2, h⟩ := bind_eq_ok h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b3, eb3, h⟩ := bind_eq_ok h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  rcases hvc with _ | ⟨g, elr⟩
  · dsimp only at h
    obtain ⟨⟨X1, a1⟩, eu, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨now, enow, h⟩ := bind_eq_ok h
    obtain ⟨i2, ei2, h⟩ := bind_eq_ok h
    rw [consumed_ok] at ei2
    have e2 := ok_inj_ff ei2
    subst e2
    obtain ⟨b4, eb4, h⟩ := bind_eq_ok h
    cases b4
    · simp at h
    simp only [↓reduceIte] at h
    obtain ⟨b5, eb5, h⟩ := bind_eq_ok h
    cases b5
    · simp at h
    simp only [↓reduceIte] at h
    exact ⟨hst, c2, eb1, eb2, eb3, (fun _ _ e => nomatch e), X1, a1, now, eu, enow, eb4, eb5, fun _ => h,
      (fun _ _ e => nomatch e)⟩
  · dsimp only at h
    obtain ⟨t, et, h⟩ := bind_eq_ok h
    obtain ⟨b4, eb4, h⟩ := bind_eq_ok h
    cases b4
    swap
    · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have etg := vxa_tcb_ne_false eb4
    subst etg
    obtain ⟨⟨X1, a1⟩, eu, h⟩ := bind_eq_ok h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨now, enow, h⟩ := bind_eq_ok h
    obtain ⟨i2, ei2, h⟩ := bind_eq_ok h
    rw [consumed_ok] at ei2
    have e2 := ok_inj_ff ei2
    subst e2
    obtain ⟨b5, eb5, h⟩ := bind_eq_ok h
    cases b5
    · simp at h
    simp only [↓reduceIte] at h
    obtain ⟨b6, eb6, h⟩ := bind_eq_ok h
    cases b6
    · simp at h
    simp only [↓reduceIte] at h
    refine ⟨hst, c2, eb1, eb2, eb3, fun g' elr' e => ?_, X1, a1, now, eu, enow, eb5, eb6, (fun e => nomatch e),
      fun g' elr' e => ?_⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact et
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h

end

end Fl4ProofsA64.P2.PathObl

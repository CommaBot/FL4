/-
# P2 (AArch64 vm timer, line P2-A64VT gen 2): the AArch64 deltas of `local_vm_timer_irq`'s walk

`localvm.handle_vm_timer_irq_local` is `vtimerHead (vtimerTail …)` (`P2/VtHead.lean`, generated from x86_64
`AccessLvm`). Its AArch64 work differs from x86_64's: no `vcpu::check` before `check_budget`; `ok1` declines an
expired budget (no `round_robin_ok`) and a due timer unless `fire_ok` holds, the plan has no waiter and its
notification (if any) is not `WAITING`; `vm_running` reads the current thread's `RUN_VCPU` (TCB offset 3672); and
`finish`'s `vcpu::check` is AArch64's (`RUN_VCPU`, `BOUND_NTFN`, the notification's tail state). Here, hand-written:

* `vm_running_true`, `vm_running.guard`: `vm_running` passed (`RUN_VCPU ≠ 0`), and its one read;
* `VtCase`, `vtimerTail_split`: the accepted work step by step, quiet or a non-waking-plan fire;
* `vtimerTail_replay`: the work on another store answering each call of an accepted run as `st`;
* `vt_vcheck_id`: `vcpu::check` of a `RUNNING_VM` thread running a VCPU whose bound notification is not active
  changes nothing (its guard is `PathObl.vcpu.check.guard_idle`, `P2/AccessVcpu.lean`).

No named premises.
-/
import Fl4ProofsA64.P2.VtHead
import Fl4ProofsA64.P2.FootTimerFireNw
import Fl4ProofsA64.P2.FootTimerFireTk
import Fl4ProofsA64.P2.VexitASplit
import Fl4ProofsA64.P2.FootTimerSetG
import Fl4ProofsA64.P2.FootTimerIrqRG
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

section split
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

/-- `run_vcpu` answers the `RUN_VCPU` word. -/
theorem run_vcpu_val (s : S) (ct : U64) : localvm.run_vcpu st s ct = ok (L.mem s (runVcpuA ct)) := by
  unfold localvm.run_vcpu
  rw [PathObl.eq_ok_of_spec layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift]
  rw [L.read_eq]
  rfl

/-- **`vm_running` passed** (AArch64): the current thread runs a VCPU. -/
theorem vm_running_true {s : S} {ct : U64} (h : localvm.vm_running st s ct = ok true) :
    L.mem s (runVcpuA ct) ≠ 0#u64 := by
  unfold localvm.vm_running at h
  rw [run_vcpu_val] at h
  simp only [bind_ok] at h
  exact bne_iff_ne.mp (ok_inj_ff h)

/-- The accepted cases of the AArch64 work: quiet, or a due timer whose `fire_ok` holds, with no waiter in the
plan and its notification (if any) not `WAITING`. -/
inductive VtCase (st : machine.Store S) (s1 : S) (cpu ct : U64) (p : localtimer.TimerIrqPlan) (now : U64)
    (b4 due : Bool) : Prop
  | quiet (h4 : b4 = true) (hd : due = false)
  | fire (h4 : b4 = true) (hd : due = true) (hf : localtimer.fire_ok st s1 cpu ct p now = ok true)
      (hw : p.waiter = 0#u64)
      (hn : p.ntfn ≠ 0#u64 → ∃ x, obj.Ntfn.state st p.ntfn s1 = ok x ∧ x ≠ obj.NTFN_WAITING)

set_option maxHeartbeats 4000000 in
/-- **The work of an accepted VM-timer run, step by step** (AArch64). -/
theorem vtimerTail_split {s s' : S} {a a' : A} {irq : U64} {p : localtimer.TimerIrqPlan} {ct csc cpu : U64}
    (h : vtimerTail st ar s a irq p ct csc cpu = ok (true, s', a')) :
    ∃ (s1 : S) (a1 : A) (now i2 : U64) (b4 due : Bool) (x : Bool) (s3 : S) (a3 : A) (s4 : S) (a4 : A),
      sched.update_timestamp st ar s a = ok (s1, a1) ∧ sched.cur_time st s1 = ok now ∧
      localtimer.release_due st s1 cpu = ok false ∧ sched.consumed st s1 = ok i2 ∧
      sporadic.sufficient st ar s1 a1 csc i2 = ok b4 ∧ localtimer.timer_due st s1 cpu now = ok due ∧
      VtCase st s1 cpu ct p now b4 due ∧ sched.check_budget st ar s1 a1 = ok (x, s3, a3) ∧
      interrupt.handle_interrupt st ar s3 a3 irq = ok (s4, a4) ∧ localvm.finish st ar s4 a4 = ok (s', a') := by
  unfold vtimerTail at h
  obtain ⟨⟨s1, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨now, enow, h⟩ := bind_eq_ok h
  obtain ⟨b3, eb3, h⟩ := bind_eq_ok h
  cases b3
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i2, ei2, h⟩ := bind_eq_ok h
  obtain ⟨b4, eb4, h⟩ := bind_eq_ok h
  obtain ⟨due, edue, h⟩ := bind_eq_ok h
  obtain ⟨ok1, eok1, h⟩ := bind_eq_ok h
  cases ok1
  · simp at h
  simp only [↓reduceIte] at h
  have hc : VtCase st s1 cpu ct p now b4 due := by
    cases b4 <;> cases due
    · simp at eok1
    · simp at eok1
    · exact .quiet rfl rfl
    · simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ↓reduceIte] at eok1
      obtain ⟨b7, e7, h7⟩ := bind_eq_ok eok1
      cases b7
      · simp at h7
      simp only [↓reduceIte] at h7
      by_cases hw : p.waiter = 0#u64
      · rw [if_pos hw] at h7
        refine .fire rfl rfl e7 hw fun hn => ?_
        rw [if_neg hn] at h7
        obtain ⟨y, ey, h7⟩ := bind_eq_ok h7
        exact ⟨y, ey, bne_iff_ne.mp (ok_inj_ff h7)⟩
      · rw [if_neg hw] at h7
        simp at h7
  obtain ⟨⟨x, s3, a3⟩, ecb, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  obtain ⟨⟨s4, a4⟩, ehi, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s5, a5⟩, efin, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  have e := ok_inj_ff h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨s1, a1, now, i2, b4, due, x, s3, a3, s4, a4, eu, enow, eb3, ei2, eb4, edue, hc, ecb, ehi, efin⟩

end split

section replay
variable {S : Type} {st st' : machine.Store S} {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **Replay of the AArch64 work** on a store answering each call of an accepted run as `st`. -/
theorem vtimerTail_replay {s s' : S} {a a' : A} {irq : U64} {p : localtimer.TimerIrqPlan}
    {ct csc cpu now i2 : U64} {b4 due x : Bool} {s1 s3 s4 : S} {a1 a3 a4 : A}
    (eu : sched.update_timestamp st ar s a = ok (s1, a1))
    (gu : sched.update_timestamp st' ar s a = sched.update_timestamp st ar s a)
    (enow : sched.cur_time st s1 = ok now) (gnow : sched.cur_time st' s1 = sched.cur_time st s1)
    (eb3 : localtimer.release_due st s1 cpu = ok false)
    (gb3 : localtimer.release_due st' s1 cpu = localtimer.release_due st s1 cpu)
    (ei2 : sched.consumed st s1 = ok i2) (gi2 : sched.consumed st' s1 = sched.consumed st s1)
    (eb4 : sporadic.sufficient st ar s1 a1 csc i2 = ok b4)
    (gb4 : sporadic.sufficient st' ar s1 a1 csc i2 = sporadic.sufficient st ar s1 a1 csc i2)
    (edue : localtimer.timer_due st s1 cpu now = ok due)
    (gdue : localtimer.timer_due st' s1 cpu now = localtimer.timer_due st s1 cpu now)
    (hc : VtCase st s1 cpu ct p now b4 due)
    (gfire : due = true → localtimer.fire_ok st' s1 cpu ct p now = localtimer.fire_ok st s1 cpu ct p now)
    (gns : due = true → p.ntfn ≠ 0#u64 → obj.Ntfn.state st' p.ntfn s1 = obj.Ntfn.state st p.ntfn s1)
    (ecb : sched.check_budget st ar s1 a1 = ok (x, s3, a3))
    (gcb : sched.check_budget st' ar s1 a1 = sched.check_budget st ar s1 a1)
    (ehi : interrupt.handle_interrupt st ar s3 a3 irq = ok (s4, a4))
    (ghi : interrupt.handle_interrupt st' ar s3 a3 irq = interrupt.handle_interrupt st ar s3 a3 irq)
    (gfin : localvm.finish st' ar s4 a4 = ok (s', a')) :
    vtimerTail st' ar s a irq p ct csc cpu = ok (true, s', a') := by
  have tl : (do
      let (_, s3', a3') ← sched.check_budget st' ar s1 a1
      let (s4', a4') ← interrupt.handle_interrupt st' ar s3' a3' irq
      let (s5', a5') ← localvm.finish st' ar s4' a4'
      ok (true, s5', a5') : Result (Bool × S × A)) = ok (true, s', a') := by
    rw [gcb, ecb]; simp only [bind_ok, uncurry_apply_pair]
    rw [ghi, ehi]; simp only [bind_ok, uncurry_apply_pair]
    rw [gfin]; simp only [bind_ok, uncurry_apply_pair]
  unfold vtimerTail
  rw [gu, eu]
  simp only [bind_ok, uncurry_apply_pair]
  rw [gnow, enow]
  simp only [bind_ok]
  rw [gb3, eb3]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [gi2, ei2]
  simp only [bind_ok]
  rw [gb4, eb4]
  simp only [bind_ok]
  rw [gdue, edue]
  simp only [bind_ok]
  cases hc with
  | quiet h4 hd =>
    subst h4 hd
    simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ↓reduceIte, bind_ok]
    exact tl
  | fire h4 hd hf hw hn =>
    subst h4 hd
    simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ↓reduceIte, bind_ok]
    rw [gfire rfl, hf]
    simp only [bind_ok, ↓reduceIte]
    rw [if_pos hw]
    by_cases h0 : p.ntfn = 0#u64
    · rw [if_pos h0]
      simp only [bind_ok, ↓reduceIte]
      exact tl
    · rw [if_neg h0, gns rfl h0]
      obtain ⟨y, ey, hy⟩ := hn h0
      rw [ey]
      simp only [bind_ok]
      rw [if_pos (bne_iff_ne.mpr hy)]
      exact tl

end replay

section vcheck
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R]
variable {A : Type} (ar : machine.Arch A)

/-- **`vm_running` on a store answering `RUN_VCPU` as `st`.** -/
theorem vm_running.guard (s : S) (ct : U64) (h : R (runVcpuA ct)) :
    localvm.vm_running gS s ct = localvm.vm_running st s ct := by
  unfold localvm.vm_running
  rw [PathObl.localvm.run_vcpu.guard s ct h]

/-- **AArch64's `vcpu::check` of a `RUNNING_VM` thread running a VCPU, its bound notification not active,
changes nothing.** -/
theorem vt_vcheck_id (s : S) (a : A) (t : U64) (hvm : L.mem s (stA t) = sched.TS_RUNNING_VM)
    (h0 : L.mem s (runVcpuA t) ≠ 0#u64)
    (hq : L.mem s (boundA t) ≠ 0#u64 → ∀ x, obj.Ntfn.state st (L.mem s (boundA t)) s = ok x →
      x ≠ obj.NTFN_ACTIVE) :
    vcpu.check st ar s a t = ok (s, a) := by
  unfold vcpu.check
  rw [eq_of_spec_fd (obj.Tcb.state.spec s t)]
  simp only [bind_ok]
  rw [hvm]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [PathObl.eq_ok_of_spec layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift]
  have h0' : ¬ L.mem s (core.num.U64.wrapping_add t 3672#u64) = 0#u64 := h0
  rw [L.read_eq]
  simp only [bind_ok]
  rw [if_neg h0', eq_of_spec_fd (obj.Tcb.bound_ntfn.val s t)]
  simp only [bind_ok]
  by_cases hz : (L.mem s (boundA t) != 0#u64) = true
  · rw [if_pos hz]
    obtain ⟨y, ey, -⟩ := spec_ex_fd (obj.Ntfn.state.spec (L := L) s (L.mem s (boundA t)))
    rw [ey]
    simp only [bind_ok]
    rw [if_neg (hq (bne_iff_ne.mp hz) y ey)]
  · rw [if_neg hz]

end vcheck

end Fl4ProofsA64.P2

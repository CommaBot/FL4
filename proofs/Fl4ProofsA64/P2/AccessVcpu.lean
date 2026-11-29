/-
# P2 (AArch64): guarded-store lemmas for `schedule_tcb`, `set_thread_state` and `vcpu.check`

Generic over any `GRd gS st R` / `GWr gS st W` (as `P2/AccessSched.lean`), for the A64 local paths whose
tail runs `syscall.finish` (`vcpu.check` of the thread chosen) or sets a thread state.

* TCB word helpers `set_reg_ok'`, `nd_wr`, `tcb_wr_other`, `reg_wr_sc`, `st_wr_sc` (x86_64 has them in `P2/AccessIo.lean`,
  which is not generated for AArch64; the generated `P2/AccessTail.lean` imports this module in its place);
* `sched.is_runnable.guard`, `sporadic.sc_active.guard`, `sched.is_schedulable.guard`;
* `NodeSt R W s`: the node's `CUR_THREAD` (read) and `SCHED_ACTION` (read and written), the words
  `schedule_tcb` touches besides the thread's; `sched.schedule_tcb.guard`, `sched.set_thread_state.guardV`
  (the `STATE` write as an `SWr` leaf hypothesis);
* AArch64's own `vcpu.check t` (arch/aarch64/vcpu.rs `check`), by the case the run takes:
  `vcpu.check.guard_nvm` (`t` not in `TS_RUNNING_VM`: one `STATE` read), `vcpu.check.guard_norun` (in
  `TS_RUNNING_VM` without a run VCPU: `RUN_VCPU`, `NEXT_IP` read, `FAULT_IP` written, then `set_thread_state`,
  whose guard is a hypothesis at its state), `vcpu.check.guard_idle` (with a run VCPU, but no bound
  notification or one that is not active: `bound_ntfn` and the notification's tail-state word read).
  `vcBound` / `vcpu.check.guard_bound` (the shared prefix of the last two cases), and
  `vcpu.check.guard_run` (an active bound notification: badge read, notification made idle, then
  `complete_run`, whose guard is a hypothesis at its state); `obj.Ntfn.state.guard`.

No premises.
-/
import Fl4ProofsA64.P2.AccessVmRoot
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
variable [L : LawfulStore st]

/-! ## TCB word helpers (x86_64 has them in `P2/AccessIo.lean`; the generated `P2/AccessTail.lean` uses them) -/

theorem set_reg_ok' (s : S) (t r v : U64) : obj.Tcb.set_reg st t s r v = ok (L.wr s (regA t r) v) := by
  unfold obj.Tcb.set_reg regA; simp only [lift, bind_ok, L.write_eq]

/-- A write keeps the node's addresses. -/
theorem nd_wr (s : S) (a v o : U64) :
    L.nodeAt (L.wr s a v) (L.cpu (L.wr s a v)) o = L.nodeAt s (L.cpu s) o := by
  rw [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]

/-- Two different words of one TCB. -/
theorem tcb_wr_other {s : S} {t K1 K2 v : U64} (hT : TcbAddr t) (h1 : K1.val < 4096) (h18 : K1.val % 8 = 0)
    (h2 : K2.val < 4096) (h28 : K2.val % 8 = 0) (hne : K1.val ≠ K2.val) :
    L.mem (L.wr s (core.num.U64.wrapping_add t K1) v) (core.num.U64.wrapping_add t K2) =
      L.mem s (core.num.U64.wrapping_add t K2) := by
  refine mem_wr_ne' (field_aligned hT h1 h18) (field_aligned hT h2 h28) (fun e => hne ?_)
  have := congrArg UScalar.val e
  rw [tcb_wadd_val hT h1, tcb_wadd_val hT h2] at this
  omega

/-- A register write keeps the SC word. -/
theorem reg_wr_sc {s : S} {t r v : U64} (hT : TcbAddr t) (hr : r.val < 384) :
    L.mem (L.wr s (regA t r) v) (scA t) = L.mem s (scA t) := by
  obtain ⟨K, hK, e⟩ := regA_eq hT hr
  rw [e]; unfold scA
  exact tcb_wr_other hT (by omega) (by omega) (by simp) (by simp) (by simp; omega)

/-- A state write keeps the SC word. -/
theorem st_wr_sc {s : S} {t v : U64} (hT : TcbAddr t) : L.mem (L.wr s (stA t) v) (scA t) = L.mem s (scA t) := by
  unfold stA scA
  exact tcb_wr_other hT (by simp [layout.tcb.STATE]) (by simp [layout.tcb.STATE]) (by simp) (by simp)
    (by simp [layout.tcb.STATE])

theorem sched.is_runnable.guard (s : S) (t : obj.Tcb) (h : R (stA t)) :
    sched.is_runnable gS s t = sched.is_runnable st s t := by
  unfold sched.is_runnable; rw [obj.Tcb.state.guard (gS := gS) t s h]

theorem sporadic.sc_active.guard (s : S) (sc : obj.Sc) (h : R (maxA sc)) :
    sporadic.sc_active gS s sc = sporadic.sc_active st s sc := by
  unfold sporadic.sc_active; rw [obj.Sc.refill_max.guard (gS := gS) sc s h]

theorem sched.is_schedulable.guard (s : S) (t : obj.Tcb) (h1 : R (stA t)) (h2 : R (scA t))
    (h3 : R (maxA (L.mem s (scA t)))) (h4 : R (inqA t)) :
    sched.is_schedulable gS s t = sched.is_schedulable st s t := by
  unfold sched.is_schedulable
  rw [sched.is_runnable.guard (gS := gS) s t h1, obj.Tcb.sc.guard (gS := gS) t s h2, tcb_sc_ok s t]
  simp only [bind_ok]
  rw [sporadic.sc_active.guard (gS := gS) s _ h3, sched.in_release_queue.guard (gS := gS) s t h4]

variable (R W) in
/-- The node words `schedule_tcb` touches: `CUR_THREAD` read, `SCHED_ACTION` read and written. -/
def NodeSt (s : S) : Prop :=
  R (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) ∧ R (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
    W (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)

theorem NodeSt.wr {s : S} {a v : U64} (h : NodeSt (L := L) R W s) : NodeSt (L := L) R W (L.wr s a v) := by
  unfold NodeSt; simp only [LawfulStore.cpu_wr, nodeAt_of_ksb (L.ksb_wr s a v)]; exact h

theorem sched.schedule_tcb.guard (s : S) (t : obj.Tcb) (hn : NodeSt (L := L) R W s)
    (h1 : R (stA t)) (h2 : R (scA t)) (h3 : R (maxA (L.mem s (scA t)))) (h4 : R (inqA t)) :
    sched.schedule_tcb gS s t = sched.schedule_tcb st s t := by
  obtain ⟨hc, ha, hwa⟩ := hn
  unfold sched.schedule_tcb
  rw [sched.cur_thread.guard (gS := gS) s hc, sched.action.guard (gS := gS) s ha,
    sched.is_schedulable.guard (gS := gS) s t h1 h2 h3 h4, sched.set_action.guard (gS := gS) s _ hwa]

theorem sched.set_thread_state.guardV (s : S) (t : obj.Tcb) (v : U64) (hn : NodeSt (L := L) R W s)
    (hw : SWr gS st t v) (h1 : R (stA t)) (h2 : R (scA t))
    (h3 : R (maxA (L.mem (L.wr s (stA t) v) (scA t)))) (h4 : R (inqA t)) :
    sched.set_thread_state gS s t v = sched.set_thread_state st s t v := by
  unfold sched.set_thread_state
  rw [obj.Tcb.set_state.guardV t s v hw, eq_of_spec_fd (obj.Tcb.set_state.spec s t v)]
  simp only [bind_ok]
  exact sched.schedule_tcb.guard (L.wr s (stA t) v) t hn.wr h1 h2 h3 h4

/-! ## `vcpu.check` (AArch64) -/

variable {A : Type} (ar : machine.Arch A)

/-- `t` not in `TS_RUNNING_VM`: `vcpu.check` reads its `STATE` only. -/
theorem vcpu.check.guard_nvm (s : S) (a : A) (t : U64) (hr : R (stA t))
    (hv : L.mem s (stA t) ≠ sched.TS_RUNNING_VM) :
    vcpu.check gS ar s a t = vcpu.check st ar s a t := by
  unfold vcpu.check
  rw [obj.Tcb.state.guard (gS := gS) t s hr, eq_of_spec_fd (obj.Tcb.state.spec s t)]
  have hb : (L.mem s (stA t) != sched.TS_RUNNING_VM) = true := by rw [bne_iff_ne]; exact hv
  simp only [bind_ok]
  rw [if_pos hb, if_pos hb]

/-- `t` in `TS_RUNNING_VM` without a run VCPU: `NEXT_IP` is copied to `FAULT_IP` and the state set to
`TS_RUNNING` (`hS`: `set_thread_state`'s guard at the state after the register write). -/
theorem vcpu.check.guard_norun (s : S) (a : A) (t : U64) (hr : R (stA t))
    (hrv : R (runVcpuA t)) (h0 : L.mem s (runVcpuA t) = 0#u64) (hip : R (regA t layout.reg.NEXT_IP))
    (hfw : W (regA t layout.reg.FAULT_IP))
    (hS : sched.set_thread_state gS (L.wr s (regA t layout.reg.FAULT_IP) (L.mem s (regA t layout.reg.NEXT_IP))) t
        sched.TS_RUNNING =
      sched.set_thread_state st (L.wr s (regA t layout.reg.FAULT_IP) (L.mem s (regA t layout.reg.NEXT_IP))) t
        sched.TS_RUNNING) :
    vcpu.check gS ar s a t = vcpu.check st ar s a t := by
  unfold vcpu.check
  rw [obj.Tcb.state.guard (gS := gS) t s hr, eq_of_spec_fd (obj.Tcb.state.spec s t)]
  simp only [bind_ok]
  by_cases hv : (L.mem s (stA t) != sched.TS_RUNNING_VM) = true
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv, eq_ok_of_spec layout.tcb.RUN_VCPU.spec]
    simp only [bind_ok, lift]
    have hrv' : R (core.num.U64.wrapping_add t 3672#u64) := hrv
    have h0' : L.mem s (core.num.U64.wrapping_add t 3672#u64) = 0#u64 := h0
    rw [gst_read hrv', L.read_eq]
    simp only [bind_ok]
    rw [if_pos h0', if_pos h0', obj.Tcb.reg.guard (gS := gS) t s _ hip, reg_ok]
    simp only [bind_ok]
    rw [obj.Tcb.set_reg.guard (gS := gS) t s _ _ hfw]
    refine bind_guard_congr rfl fun s1 h1 => ?_
    have e : s1 = L.wr s (regA t layout.reg.FAULT_IP) (L.mem s (regA t layout.reg.NEXT_IP)) := by
      unfold obj.Tcb.set_reg at h1
      simp only [lift, bind_ok, L.write_eq] at h1
      exact (ok_inj_ff h1).symm
    rw [e, hS]

/-- `vcpu.check`'s branch for a thread in `TS_RUNNING_VM` with a run VCPU, from the bound notification `n`
(on any store `m`). -/
def vcBound (m : machine.Store S) (s : S) (a : A) (t n : U64) : Result (S × A) :=
  if (n != 0#u64) = true then do
    let i4 ← obj.Ntfn.state m n s
    if i4 = obj.NTFN_ACTIVE then do
      let badge ← obj.Ntfn.badge m n s
      let s1 ← obj.Ntfn.set_state m n s obj.NTFN_IDLE
      vcpu.complete_run m ar s1 a t fl4_abi.consts.vcpu_run_stop.INTERRUPT badge 0#u64 0#u64
    else ok (s, a)
  else ok (s, a)

/-- `t` in `TS_RUNNING_VM` with a run VCPU: `vcpu.check` reads `STATE`, `RUN_VCPU`, `BOUND_NTFN`, then runs
`vcBound` (`hB`: its guard). -/
theorem vcpu.check.guard_bound (s : S) (a : A) (t : U64) (hr : R (stA t)) (hrv : R (runVcpuA t))
    (h0 : L.mem s (runVcpuA t) ≠ 0#u64) (hb : R (boundA t))
    (hB : vcBound ar gS s a t (L.mem s (boundA t)) = vcBound ar st s a t (L.mem s (boundA t))) :
    vcpu.check gS ar s a t = vcpu.check st ar s a t := by
  unfold vcpu.check
  rw [obj.Tcb.state.guard (gS := gS) t s hr, eq_of_spec_fd (obj.Tcb.state.spec s t)]
  simp only [bind_ok]
  by_cases hv : (L.mem s (stA t) != sched.TS_RUNNING_VM) = true
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv, eq_ok_of_spec layout.tcb.RUN_VCPU.spec]
    simp only [bind_ok, lift]
    have hrv' : R (core.num.U64.wrapping_add t 3672#u64) := hrv
    have h0' : ¬ L.mem s (core.num.U64.wrapping_add t 3672#u64) = 0#u64 := h0
    rw [gst_read hrv', L.read_eq]
    simp only [bind_ok]
    rw [if_neg h0', if_neg h0', obj.Tcb.bound_ntfn.guard (gS := gS) t s hb,
      eq_of_spec_fd (obj.Tcb.bound_ntfn.val s t)]
    simp only [bind_ok]
    unfold vcBound at hB
    exact hB

theorem obj.Ntfn.state.guard (n : U64) (s : S) (h : R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE)) :
    obj.Ntfn.state gS n s = obj.Ntfn.state st n s := by
  unfold obj.Ntfn.state; rw [obj.Ntfn.tail_state.guard (gS := gS) _ s h]

/-- `t` in `TS_RUNNING_VM` with a run VCPU, and no active bound notification: `vcpu.check` reads `STATE`,
`RUN_VCPU`, `BOUND_NTFN` and (when bound) the notification's tail-state word, and changes nothing. -/
theorem vcpu.check.guard_idle (s : S) (a : A) (t : U64) (hr : R (stA t)) (hrv : R (runVcpuA t))
    (h0 : L.mem s (runVcpuA t) ≠ 0#u64) (hb : R (boundA t))
    (hn : L.mem s (boundA t) ≠ 0#u64 →
      R (core.num.U64.wrapping_add (L.mem s (boundA t)) layout.ntfn.TAIL_STATE) ∧
      ∀ v, obj.Ntfn.state st (L.mem s (boundA t)) s = ok v → v ≠ obj.NTFN_ACTIVE) :
    vcpu.check gS ar s a t = vcpu.check st ar s a t := by
  refine vcpu.check.guard_bound ar s a t hr hrv h0 hb ?_
  unfold vcBound
  by_cases hz : (L.mem s (boundA t) != 0#u64) = true
  · rw [if_pos hz, if_pos hz]
    obtain ⟨h1, h2⟩ := hn (by rw [bne_iff_ne] at hz; exact hz)
    rw [obj.Ntfn.state.guard (gS := gS) _ s h1]
    refine bind_guard_congr rfl fun v hv => ?_
    rw [if_neg (h2 v hv), if_neg (h2 v hv)]
  · rw [if_neg hz, if_neg hz]

/-- **`t` in `TS_RUNNING_VM` with a run VCPU and an active bound notification `n`**: `vcpu.check` reads
`STATE`, `RUN_VCPU`, `BOUND_NTFN`, `n`'s tail-state and badge words, writes `n`'s tail-state word (the
notification made idle), then runs `complete_run` with the badge (`hC`: its guard at the state after the
notification write, e.g. from `P2/AccessVcpuRun.lean`'s `vcpu.complete_run.guard`). -/
theorem vcpu.check.guard_run (s : S) (a : A) (t : U64) (hr : R (stA t)) (hrv : R (runVcpuA t))
    (h0 : L.mem s (runVcpuA t) ≠ 0#u64) (hb : R (boundA t)) (hn0 : L.mem s (boundA t) ≠ 0#u64)
    (hts : R (core.num.U64.wrapping_add (L.mem s (boundA t)) layout.ntfn.TAIL_STATE))
    (hwts : W (core.num.U64.wrapping_add (L.mem s (boundA t)) layout.ntfn.TAIL_STATE))
    (hbg : R (core.num.U64.wrapping_add (L.mem s (boundA t)) layout.ntfn.BADGE))
    (hC : ∀ s1, obj.Ntfn.set_state st (L.mem s (boundA t)) s obj.NTFN_IDLE = ok s1 →
      vcpu.complete_run gS ar s1 a t fl4_abi.consts.vcpu_run_stop.INTERRUPT
          (L.mem s (core.num.U64.wrapping_add (L.mem s (boundA t)) layout.ntfn.BADGE)) 0#u64 0#u64 =
        vcpu.complete_run st ar s1 a t fl4_abi.consts.vcpu_run_stop.INTERRUPT
          (L.mem s (core.num.U64.wrapping_add (L.mem s (boundA t)) layout.ntfn.BADGE)) 0#u64 0#u64) :
    vcpu.check gS ar s a t = vcpu.check st ar s a t := by
  refine vcpu.check.guard_bound ar s a t hr hrv h0 hb ?_
  have hz : (L.mem s (boundA t) != 0#u64) = true := bne_iff_ne.mpr hn0
  have hbv : obj.Ntfn.badge st (L.mem s (boundA t)) s =
      ok (L.mem s (core.num.U64.wrapping_add (L.mem s (boundA t)) layout.ntfn.BADGE)) := by
    unfold obj.Ntfn.badge; simp only [lift, bind_ok, L.read_eq]
  have ess : obj.Ntfn.set_state gS (L.mem s (boundA t)) s obj.NTFN_IDLE =
      obj.Ntfn.set_state st (L.mem s (boundA t)) s obj.NTFN_IDLE := by
    unfold obj.Ntfn.set_state obj.Ntfn.tail
    rw [obj.Ntfn.tail_state.guard (gS := gS) _ s hts]
    simp only [obj.Ntfn.set_tail_state.guard (gS := gS) _ _ _ hwts]
  unfold vcBound
  rw [if_pos hz, if_pos hz, obj.Ntfn.state.guard (gS := gS) _ s hts]
  refine bind_guard_congr rfl fun v _ => ?_
  by_cases hact : v = obj.NTFN_ACTIVE
  · rw [if_pos hact, if_pos hact, obj.Ntfn.badge.guard (gS := gS) _ s hbg, hbv, bind_ok, bind_ok, ess]
    exact bind_guard_congr rfl fun s1 h1 => hC s1 h1
  · rw [if_neg hact, if_neg hact]

end

end Fl4ProofsA64.P2.PathObl

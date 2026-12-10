import Fl4ProofsA64.P1.S1aActFaultS2
import Fl4ProofsA64.P1.S1aActErrS2
import Fl4ProofsA64.P1.S1aActVmWit
import Fl4ProofsA64.P1.S1aEntryW22S4Unk

/-!
P1 (aarch64, Wave 34 slot 5): **the unknown-syscall and `SysVMEnter` entries at `S2` take the fault branch** (`s2_unkVm` states only
the `S1aEntryOK` constructor; `s2_unk_*_closed` of `S1aEntryW22S4Unk` only an entry-kind fact).

* **`s2_unk_run`**: for `number = 0` and `SysVMEnter`, `syscall` from `S2` is `handle_fault` of the root thread with
  `UnknownSyscall number`, then `finish` (`S2` has no VCPU bound to the root thread: `s2_bound0`).
* **`s2_unk_fault`**: **fault branch**, closed: the root thread has no fault handler, so it ends **`TS_INACTIVE`** and the **idle
  thread is current**, in an `S1aExitState`.

Not covered: other numbers outside the syscall range (the debug syscalls, `SysSetTLSBase`).
Premises: [P] `Wit2.OpaqueWA`. Closed to the exit state. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "S2" => witS r wNow mt sl uw

/-- **No VCPU is bound to the root thread at `S2`.** -/
theorem s2_bound0 : vcpu.bound bst (witS r wNow mt sl uw) RT = ok 0#u64 := by
  have off : layout.tcb.VCPU = ok 3664#u64 := by
    have hnm : layout.tcb.NAME = ok 3600#u64 := by
      unfold layout.tcb.NAME layout.tcb.F; rfl
    unfold layout.tcb.VCPU
    rw [hnm, bind_ok]
    unfold layout.tcb.NAME_LEN; rfl
  unfold vcpu.bound
  rw [off, bind_ok]
  simp only [lift, bind_ok]
  rw [bL.read_eq, s2c_rtWord WitMsg.copy r mt sl uw 3664#u64 (by simp) (by simp) (by simp)]
  simp [rtW]

/-- **`debug_syscall` declines `number = 0` and `SysVMEnter`**: nothing is written. -/
theorem s2_dbg (a : WA) {number : Std.I64}
    (hn : number = 0#i64 ∨ number = fl4_abi.syscall.SysVMEnter) :
    syscall.debug_syscall bst AR1 (witS r wNow mt sl uw) a RT number =
      ok (false, witS r wNow mt sl uw, a) := by
  unfold syscall.debug_syscall
  rcases hn with rfl | rfl <;>
    simp [fl4_abi.syscall.SysVMEnter, fl4_abi.syscall.SysDebugHalt, fl4_abi.syscall.SysDebugSnapshot,
      fl4_abi.syscall.SysDebugCapIdentify, fl4_abi.syscall.SysDebugNameThread,
      fl4_abi.syscall.SysDebugGetThreadAffinity, fl4_abi.syscall.SysDebugSendIPI, fl4_abi.config.ENABLE_SMP_SUPPORT]

/-- **`syscall` from `S2` with `number = 0` or `SysVMEnter` is `handle_fault (UnknownSyscall number)` of the root thread, then
`finish`** (module docstring). `hb` is the budget update of `wit_budget_id`. -/
theorem s2_unk_run {a a1 : WA} {number : Std.I64} (hn : number = 0#i64 ∨ number = fl4_abi.syscall.SysVMEnter)
    (hb : syscall.budget_ok bst AR1 S2 a = ok (true, S2, a1)) :
    syscall.syscall bst AR1 S2 a number false =
      (do
        let (s3, a2) ← faults.handle_fault bst AR1 S2 a1 RT (error.Fault.UnknownSyscall (IScalar.hcast .U64 number))
        let (s4, a3) ← syscall.finish bst AR1 s3 a2
        ok (false, s4, a3)) := by
  have ct : sched.cur_thread bst S2 = ok RT := by rw [cur_thread_ok, curW2]
  have fault : syscall.unknown_syscall_fault bst AR1 S2 a (IScalar.hcast .U64 number) false =
      (do
        let (s3, a2) ← faults.handle_fault bst AR1 S2 a1 RT (error.Fault.UnknownSyscall (IScalar.hcast .U64 number))
        let (s4, a3) ← syscall.finish bst AR1 s3 a2
        ok (false, s4, a3)) := by
    unfold syscall.unknown_syscall_fault
    rw [hb, bind_ok]
    simp only [uncurry_apply_pair, if_true, Bool.false_eq_true, if_false]
    rw [ct, bind_ok]
  have fid := wit_faultIP_id (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  rw [curW2] at fid
  have hfl : bL.mem S2 (core.num.U64.wrapping_add RT 3456#u64) = 0#u64 :=
    s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have trap0 : ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by
    simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl
  have dbg := s2_dbg (r := r) (mt := mt) (sl := sl) (uw := uw) a hn
  have n1 : number ≠ fl4_abi.syscall.SysDebugPutChar := by
    rcases hn with rfl | rfl <;> simp [fl4_abi.syscall.SysVMEnter, fl4_abi.syscall.SysDebugPutChar]
  have n2 : number ≠ fl4_abi.syscall.SysDebugDumpScheduler := by
    rcases hn with rfl | rfl <;> simp [fl4_abi.syscall.SysVMEnter, fl4_abi.syscall.SysDebugDumpScheduler]
  have n3 : number ≠ fl4_abi.syscall.SysSetTLSBase := by
    rcases hn with rfl | rfl <;> simp [fl4_abi.syscall.SysVMEnter, fl4_abi.syscall.SysSetTLSBase]
  have unk : syscall.handle_unknown_syscall bst AR1 S2 a number false =
      syscall.unknown_syscall_fault bst AR1 S2 a (IScalar.hcast .U64 number) false := by
    unfold syscall.handle_unknown_syscall
    rw [ct, bind_ok]
    simp only [fl4_abi.config.PRINTING, fl4_abi.config.DEBUG_BUILD, fl4_abi.config.SET_TLS_BASE_SELF, if_true]
    rw [if_neg n1, if_neg n2, dbg, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, if_false]
    rw [if_neg n3]
    by_cases vm : number = fl4_abi.syscall.SysVMEnter
    · obtain ⟨i, hi, -⟩ := spec_exists_u (P := fun _ => True)
        (WP.spec_mono (Wit2.ar1_total.virtualization a) fun _ _ => trivial)
      rw [if_pos vm, hi, bind_ok]
      split
      · rw [s2_bound0, bind_ok]
        simp [lift]
      · simp [lift]
    · rw [if_neg vm]
      simp [lift]
  have out : syscall.syscall bst AR1 S2 a number false =
      syscall.handle_unknown_syscall bst AR1 S2 a number false := by
    unfold syscall.syscall
    rw [ct, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok]
    rw [ut_set_regA, bind_ok, fid, flags_ok, bind_ok, hfl]
    simp only [lift, bind_ok, trap0, Bool.false_eq_true, if_false]
    rcases hn with rfl | rfl
    · rw [if_neg (by simp [fl4_abi.syscall.SYSCALL_MIN]), if_pos (by simp [fl4_abi.syscall.SYSCALL_MAX])]
    · rw [if_pos (by simp [fl4_abi.syscall.SysVMEnter, fl4_abi.syscall.SYSCALL_MIN])]
  rw [out, unk, fault]

set_option maxHeartbeats 16000000 in
/-- **Fault branch, closed** (module docstring): `number = 0` and `SysVMEnter` at `S2` leave the root thread `TS_INACTIVE` and
run the idle thread. -/
theorem s2_unk_fault (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      ∀ number : Std.I64, (number = 0#i64 ∨ number = fl4_abi.syscall.SysVMEnter) →
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a number false ⦃ _ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.mem s' (stA RT) = sched.TS_INACTIVE ∧ bL.curW s' = bL.idleW s' ∧ bL.curW s' ≠ RT ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, fun number hn => ?_⟩
  have nvm : bL.mem (witS r wNow 0#u64 sl uw) (stA (bL.curW (witS r wNow 0#u64 sl uw))) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have k : S1aEntryOK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
      S2Q (s2entK r 0#u64 sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow 0#u64 sl uw) a
      number := by
    rcases hn with rfl | rfl
    · obtain ⟨hu, n1, n2, n3⟩ := s2_zero_facts
      obtain ⟨hcur, hact, -⟩ := s2_root_current (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := 0#u64) (sl := sl)
        (uw := uw)
      have cb0 := s2_canBlock (r := r) (now := wNow) (mt := 0#u64) (sl := sl) (uw := uw)
      refine S1aEntryOK.unk hu n1 n2 nvm fun Ac Ub D => s2_pfx (r := r) (mt := 0#u64) (sl := sl) (uw := uw)
        (fun s => UnkPreR bst AR1 (w1H KB IB 1) Ac (bootCs 1) (w1OS KB IB 1) witExtra (bwv (RRb + 64)) 0#i64 s a) ?_
      have cb : CanBlock bst (w1H KB IB 1).tcbs Ac (witS r wNow 0#u64 sl uw) RT :=
        { mem := cb0.mem, nb := cb0.nb, nrp := cb0.nrp, nq := cb0.nq, nr := cb0.nr, na := cb0.na, ni := cb0.ni,
          ac := fun h0 => D.ch.blk.2.1.sact _ cb0.mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hact, hcur⟩))))) h0 }
      intro _ _
      rw [curW2, s2_dbg a (Or.inl rfl), WP.spec_ok]
      simp only [WP.uncurry'_pair]
      intro _
      refine ⟨fun h => absurd h n3, fun _ => ?_⟩
      obtain ⟨a1, hb, hup⟩ := wit_budget_id (c0 := WitMsg.copy) (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
      have bs : BudgetSuff bst AR1 (witS r wNow 0#u64 sl uw) a1 := by
        unfold syscall.budget_ok at hb
        rw [hup] at hb
        simp only [bind_ok] at hb
        exact budgetSuff_of_restart hb
      rw [hup]
      refine (WP.spec_ok _).2 ⟨bs, s2_sysPlace, ?_, ?_, fun y hy h0 => absurd (s2_runVcpu_zero hy) h0⟩
      · rw [curW2]; exact cb
      · rw [curW2, s2_rt_running]
        simp [sched.TS_RUNNING, sched.TS_INACTIVE]
    · exact s2_unkVm (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨⟨x, y, a'⟩, esys, hexit⟩ := spec_exists_u (S1aEntryState.entry Wit2.ar1_total E k)
  simp only [WP.uncurry'_pair] at hexit
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.copy) (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  have run := esys
  rw [s2_unk_run hn hb] at run
  obtain ⟨⟨s3, a2⟩, hf, run⟩ := bind_eq_ok run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨s4, a3⟩, hfin, run⟩ := bind_eq_ok run
  have ey : s4 = y := by
    have := ok_inj_ff run
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  subst ey
  have ff := s2_fault_finish (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := 0#u64) (sl := sl) (uw := uw) a1
    (error.Fault.UnknownSyscall (IScalar.hcast .U64 number))
  rw [hf, WP.spec_ok] at ff
  simp only [WP.uncurry'_pair] at ff
  rw [hfin, WP.spec_ok] at ff
  simp only [WP.uncurry'_pair] at ff
  rw [esys, WP.spec_ok]
  simp only [WP.uncurry'_pair]
  exact ⟨hexit, ff, s2_exit_idle hexit ff⟩

end

end Fl4ProofsA64.P3.Wit

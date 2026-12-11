import Fl4ProofsA64.P3.S1aActFastRRS2

/-!
P3 (aarch64, Wave 35 slot 3): **the `fast = true` `ReplyRecv` entry from `S2`, closed to the exit state** (`s2_replyRecv_fast_exit`). It is the **DECLINE** branch followed by a **fault** branch.

The fast path declines (`reply_recv = ok (false, S2, a1)`, no reply cap), the general path swallows the Null-cap error of its first half and takes `cap_fault_recv` (`s2_rr_shape`), so the run
is the same `handle_fault` then `finish` as `Recv` from `S2` (`s2_rr_syscall_recv`). The exit state is therefore that of the general `Recv` entry (`syscall.syscall.recv.entDF`, as in `s2_recv_fault`).
At the end the root thread is `TS_INACTIVE` and the idle thread is current. Nothing is received or replied.

Premises: [P] `Wit2.OpaqueWA`. No [J]/[S]/[V?]. Closed to the exit state.
Not covered: a fast-path hit; a `ReplyRecv` that replies or receives.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "RT" => (bwv RTb)

set_option maxHeartbeats 16000000 in
/-- **At `S2` the `fast = true` `ReplyRecv` syscall and the `Recv` syscall are the same run** (both fault on the CNode cap at cptr `2`). -/
theorem s2_rr_syscall_recv (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysReplyRecv true =
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysRecv false := by
  obtain ⟨a1, hb, shape⟩ := s2_rr_shape (mt := mt) O U hsl hr a ha
  have dispatch : syscall.dispatch_syscall bst AR1 (witS r wNow mt sl uw) a1 fl4_abi.syscall.SysRecv =
      syscall.handle_recv bst AR1 (witS r wNow mt sl uw) a1 true true := by
    unfold syscall.dispatch_syscall
    rw [cur_thread_ok, bind_ok]
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      tcb_reg_eqA]
  have trap : (((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) != 0#u64) = false := by
    have : (0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS = 0#u64 := by
      apply UScalar.eq_of_val_eq; simp
    rw [this]; rfl
  have low : ¬ fl4_abi.syscall.SysRecv < fl4_abi.syscall.SYSCALL_MIN := by
    simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SYSCALL_MIN]
  have high : ¬ fl4_abi.syscall.SysRecv > fl4_abi.syscall.SYSCALL_MAX := by
    simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SYSCALL_MAX]
  rw [shape true]
  unfold syscall.syscall
  rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
  simp only [lift, bind_ok]
  rw [ut_set_regA, bind_ok, wit_faultIP_id (c0 := WitMsg.copy), flags_ok, bind_ok, curW2,
    s2_flags0 (c0 := WitMsg.copy)]
  simp only [trap, Bool.false_eq_true, ↓reduceIte, ite_eq_right low, ite_eq_right high, hb, bind_ok,
    uncurry_apply_pair, dispatch, s2_rr_recv a1]

set_option maxHeartbeats 16000000 in
/-- **Closed** (decline, then fault): the `fast = true` `ReplyRecv` entry goes from the entry state `S2` to an exit state in which the root thread is `TS_INACTIVE` and the idle thread is current. -/
theorem s2_replyRecv_fast_exit (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a a1 : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      FastPre (st := bst) AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysReplyRecv ∧
      syscall.budget_ok bst AR1 (witS r wNow mt sl uw) a = ok (true, witS r wNow mt sl uw, a1) ∧
      fastpath.reply_recv bst AR1 (witS r wNow mt sl uw) a1 = ok (false, witS r wNow mt sl uw, a1) ∧
      ∃ (s' : BS) (a' : WA),
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysReplyRecv true = ok (false, s', a') ∧
        S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
          (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
          S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
        bL.mem s' (stA RT) = sched.TS_INACTIVE ∧ bL.curW s' = bL.idleW s' ∧ bL.curW s' ≠ RT := by
  obtain ⟨sl, uw, hsl, U⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have exit : syscall.syscall bst AR1 (witS r wNow 0#u64 sl uw) a fl4_abi.syscall.SysRecv false ⦃ _ s' _ =>
      S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r 0#u64 sl uw (fun _ => 0) (fun _ => 0)) s' ⦄ := by
    obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E
    have nvm : bL.mem (witS r wNow 0#u64 sl uw) (stA (bL.curW (witS r wNow 0#u64 sl uw))) ≠ sched.TS_RUNNING_VM := by
      rw [curW2, s2_rt_running]
      simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
    have hpre : S1aPre bst AR1 (witS r wNow 0#u64 sl uw) a (fun _ _ => True) :=
      WP.spec_mono (s2_prefixB (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha) fun _ h1 =>
        WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => ⟨h3.1, WP.spec_mono h3.2 fun _ h4 => ⟨h4, trivial⟩⟩
    refine WP.spec_mono (syscall.syscall.recv.entDF Wit2.ar1_total a (blk := true) (rep := true)
      (Or.inl ⟨rfl, rfl, rfl⟩) D Pz hU hC ni nvm hRV hpre) fun res h => ?_
    obtain ⟨x, y, z⟩ := res
    try simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨hSE, hsa, hcr, hrv⟩, Ac', Ub', -, c⟩ := h
    exact ⟨⟨Ac', Ub', c⟩, hSE, hsa, hcr, hrv⟩
  obtain ⟨a1, hb, shape⟩ := s2_rr_shape (mt := 0#u64) O U hsl hr a ha
  have faulted : syscall.syscall bst AR1 (witS r wNow 0#u64 sl uw) a fl4_abi.syscall.SysReplyRecv true ⦃ b s' _ =>
      b = false ∧ bL.mem s' (stA RT) = sched.TS_INACTIVE ⦄ := by
    rw [shape]
    refine WP.spec_bind (s2_fault_finish (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := 0#u64) (sl := sl)
      (uw := uw) a1 _) ?_
    rintro ⟨s3, a2⟩ h3
    try simp only [WP.uncurry'_pair] at h3 ⊢
    refine WP.spec_bind h3 ?_
    rintro ⟨s4, a3⟩ h4
    exact (WP.spec_ok _).2 ⟨rfl, h4⟩
  rw [← s2_rr_syscall_recv O U hsl hr a ha] at exit
  obtain ⟨⟨b, s', a'⟩, ev, h⟩ := spec_exists_dut (WP.spec_and exit faulted)
  try simp only [WP.uncurry'_pair] at h
  obtain ⟨X, flag, I⟩ := h
  subst flag
  exact ⟨r, 0#u64, sl, uw, a, a1, E, s2_fastPre_replyRecv O hsl hr a ha, hb, s2_rr_decline a1, s', a', ev, X, I,
    s2_exit_idle X I⟩

end

end Fl4ProofsA64.P3.Wit

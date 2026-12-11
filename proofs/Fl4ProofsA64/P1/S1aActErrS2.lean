import Fl4ProofsA64.P1.S1aActFlagsSet
import Fl4ProofsA64.P1.S1aActG2S2

/-!
P1 (aarch64, Wave 33 slot 5): **decisive post-conditions for the error-branch witnesses at `S2`** (`flags_closed`, `domain_closed`
of `S1aActG2S2` state only an `S1aExitState`).

Both messages have length 1 and no extra cap, so their invocations are **rejected by the decoder with `TruncatedMessage`**:
* **`s2_err_closed`**: for a `G2Arm` message whose `decode_invocation` returns `Err (Sys _)` without touching the state, `NBSend`
  and `Send` run `finish` from `S2` and end in `S1aExitState` with the root thread current and running and **every root TCB word as
  at `S2`**.
* **`flags_trunc_closed`**: `TCBSetFlags` (`decode_set_flags` needs two words): the flags word is `0` at `S2` and stays so.
* **`domain_trunc_closed`**: `DomainSetSet` (needs a thread extra cap): the domain word stays as at `S2`.

`Call` is not covered (its error reply writes the caller's registers). Depends on `P2` through `S1aActFlagsSet` (`finish.resumeW`).
Premises: [P] `Wit2.OpaqueWA`. Closed to the exit state. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, core.num.U64.MAX, U64.rMax]))

local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)

/-- **A root TCB word from offset 552 on** is the boot word, for any message. -/
theorem s2c_rtWord (c0 : WitMsg) (r mt sl : U64) (uw : U64 → U64) (K : U64) (h : 552 ≤ K.val) (hK : K.val < 4096)
    (h76 : K.val ≠ 3576) :
    bL.mem (witSc c0 r wNow mt sl uw) (core.num.U64.wrapping_add RT K) = rtW IB K.val := by
  have v : (core.num.U64.wrapping_add RT K).val = (bwv RTb).val + K.val := by
    have := rtAddr.fits
    rw [vRT] at this
    rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by omega)
  rw [wit_rtWords (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ K.val hK h76 v]
  unfold witRtW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]
  by_cases h' : K.val = 528
  · omega
  · rw [if_neg h']

set_option maxHeartbeats 8000000 in
/-- **`finish` from `S2` writes no root TCB word** and leaves the root current (module docstring). -/
theorem s2c_finish (c0 : WitMsg) (r mt sl : U64) (uw : U64 → U64) {Ac Ub : Set U64} {a1 a' : WA} {y : BS}
    (D : S1aChainD bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) Ac S2Q
      (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) (witSc c0 r wNow mt sl uw))
    (hC : CurRun bst (witSc c0 r wNow mt sl uw))
    (ni : bL.idleW (witSc c0 r wNow mt sl uw) ≠ bL.curW (witSc c0 r wNow mt sl uw))
    (e : syscall.finish bst AR1 (witSc c0 r wNow mt sl uw) a1 = ok (y, a')) :
    bL.curW y = RT ∧ ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      bL.mem y (core.num.U64.wrapping_add RT K) = bL.mem (witSc c0 r wNow mt sl uw) (core.num.U64.wrapping_add RT K) := by
  set s : BS := witSc c0 r wNow mt sl uw with hs
  have h := D.ch.blk
  have root := s2_root_current (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have cur : bL.curW s = RT := root.1
  have hcT : RT ∈ (H1).tcbs := w1_rtT
  have hsc : bL.mem s (scA RT) = bwv SCb := by
    rw [hs, scA, s2c_rtWord c0 r mt sl uw 3464#u64 (by simp) (by simp) (by simp)]
    simp [rtW]
  have hcsc : bL.cscW s = bwv SCb := root.2.2
  have hAc : bL.cscW s ∈ Ac := (cur_ac h.2.1 (BlkOK.curMem h) (hC ni).1 (hC ni).2.2.2.2.2.2).2
  have acc : ∀ (c : U64) (zc : Nat), ScAcc (fun _ => True) (fun _ => True) c zc := fun _ _ =>
    { rd := fun _ _ _ => trivial, wr := fun _ _ _ => trivial, cons := trivial }
  have io : IoAcc bst (fun _ => True) (fun _ => True) s (bL.cscW s) ((H1).scBits (bL.cscW s)) :=
    { acc := acc _ _, nd := fun _ _ _ => ⟨trivial, trivial⟩, sc := trivial, dt := trivial, td := fun _ => trivial,
      rs := fun _ => ⟨trivial, trivial, trivial, trivial⟩, ryl := trivial, rst := trivial, rfi := trivial, -- audit:anon-ok conjunction R ∧ RdHead, not IoAcc
      wnx := trivial, rin := trivial }
  have F := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) (BlkOK.bxi h) hAc (by rw [cur, hsc, hcsc]) io
  have zr : ∀ (K : U64) (k : Nat), K.val = k → k < 4288 → NZ k → k ≠ 16 → k ≠ 0 → k ≠ 24 →
      bL.mem s (bL.nodeAt s (bL.cpu s) K) = 0#u64 := fun K k hk hK hz h16 h0 h24 => by
    have h1 := nz1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (c := 0#u64) (by simp [bootCs])
      (K := K) hk hK hz h16
    have h2 := node_keep (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      (c := 0#u64) (o := K) (by simp) (by omega) (fun _ => by omega)
    rw [show bL.cpu s = 0#u64 from cpu2, hs, nodeAt21]
    exact h2.trans h1
  have htm := zr layout.node.TIMER_MIN 112 (by simp [layout.node.TIMER_MIN]) (by omega) (by unfold NZ; decide)
    (by omega) (by omega) (by omega)
  have hrh := zr layout.node.RELEASE_HEAD 64 (by simp [layout.node.RELEASE_HEAD]) (by omega) (by unfold NZ; decide)
    (by omega) (by omega) (by omega)
  have yv : bL.mem s (yieldA (bL.curW s)) = 0#u64 := by
    rw [cur, yieldA, hs, s2c_rtWord c0 r mt sl uw 3472#u64 (by simp) (by simp) (by simp)]
    simp [rtW]
  have sv : bL.mem s (stA (bL.curW s)) = sched.TS_RUNNING := by
    rw [cur, hs]; exact s2c_rt_running (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have act : bL.actionW s = sched.ACTION_RESUME_CURRENT := by
    rw [show bL.actionW s = 0#u64 from root.2.1]; unfold sched.ACTION_RESUME_CURRENT; rfl
  have w := syscall.finish.resumeW (st := bst) (ar := AR1) Wit2.ar1_total F act htm hrh yv sv e
  exact ⟨(F.curM w).trans cur, fun K hK h8 => F.tcbM w hcT hK h8⟩

set_option maxHeartbeats 16000000 in
/-- **A rejected `NBSend` / `Send` from `S2`** (module docstring). -/
theorem s2_err_closed (O : Wit2.OpaqueWA) (c0 : WitMsg) {cap : capability.Cap} {slot : U64}
    {info : msginfo.MessageInfo} {e : error.SysError} (hlen : ¬ info.length > msg.N_MSG_REGISTERS)
    (dp : ∀ (r mt sl : U64) (uw : U64 → U64), DecPre bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies
      (H1).scs (H1).ntfns (H1).scBits w1U (H1).scs (witSc c0 r wNow mt sl uw) cap ipc.NO_EXTRA_CAPS)
    (Pz : ∀ (r mt sl : U64) (uw : U64 → U64), SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns
      (w1OS KB IB 1) (witSc c0 r wNow mt sl uw) ipc.NO_EXTRA_CAPS slot)
    (hArm : ∀ (r mt sl : U64) (uw : U64 → U64), G2Arm bst (witSc c0 r wNow mt sl uw) c0.x0)
    (hmi : ∀ (r mt sl : U64) (uw : U64 → U64), msg.msg_info bst (witSc c0 r wNow mt sl uw) RT = ok info)
    (hlk : ∀ (r mt sl : U64) (uw : U64 → U64), cspace.lookup_slot bst (witSc c0 r wNow mt sl uw) RT c0.x0 =
      ok (.Ok { slot := slot, bits_left := 0#u64 }))
    (hc : ∀ (r mt sl : U64) (uw : U64 → U64), obj.Slot.cap bst slot (witSc c0 r wNow mt sl uw) = ok cap)
    (hex : ∀ (r mt sl : U64) (uw : U64 → U64), ipc.lookup_extra_caps bst (witSc c0 r wNow mt sl uw) RT (bwv IPb) info =
      ok (.Ok ipc.NO_EXTRA_CAPS))
    (hdec : ∀ (r mt sl : U64) (uw : U64 → U64) (a : WA) (blk : Bool),
      syscall.decode_invocation bst AR1 (witSc c0 r wNow mt sl uw) a info.label info.length slot cap blk false false false
        (bwv IPb) ipc.NO_EXTRA_CAPS = ok (.Err (.Sys e), witSc c0 r wNow mt sl uw, a)) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS slot (witSc c0 r wNow mt sl uw) ∧
      ∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend) →
        ∃ (s' : BS) (a1 a' : WA) (blk : Bool),
          syscall.decode_invocation bst AR1 (witSc c0 r wNow mt sl uw) a1 info.label info.length slot cap blk false false
            false (bwv IPb) ipc.NO_EXTRA_CAPS = ok (.Err (.Sys e), witSc c0 r wNow mt sl uw, a1) ∧
          syscall.syscall bst AR1 (witSc c0 r wNow mt sl uw) a number false = ok (false, s', a') ∧
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.curW s' = RT ∧ bL.mem s' (stA RT) = sched.TS_RUNNING ∧
          ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem s' (core.num.U64.wrapping_add RT K) =
            bL.mem (witSc c0 r wNow mt sl uw) (core.num.U64.wrapping_add RT K) := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc c0 wNow 0#u64 sl uw).machineState
  set mt : U64 := 0#u64
  have E := s2c_entryState (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) (dp r mt sl uw) (Pz r mt sl uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, mt, sl, uw, a, E, fun number hn => ?_⟩
  set s : BS := witSc c0 r wNow mt sl uw with hs
  have E' := E
  obtain ⟨⟨Ac, Ub, D⟩, -, -, hC, ni, -⟩ := E'
  have root := s2_root_current (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have cur : bL.curW s = RT := root.1
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [cur, hs, s2c_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 s a (S1aCapArm bst fun s c => NtfnArm bst s c ∨ G2Arm bst s c) := by
    obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
    refine hp (fun s2 a2 => S1aCapArm bst (fun s c => NtfnArm bst s c ∨ G2Arm bst s c) s2 a2) ?_
    intro cptr h
    rw [s2_cap_reg (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at h
    have e' := ok_inj_ff h
    subst e'
    exact Or.inr (hArm r mt sl uw)
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have creg : obj.Tcb.reg bst RT s layout.reg.CAP = ok c0.x0 := by
    have h := s2_cap_reg (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [curW2] at h
    exact h
  have ct : sched.cur_thread bst s = ok RT := by rw [cur_thread_ok, cur]
  -- the invocation: rejected, state unchanged
  have hi : ∀ blk : Bool, syscall.handle_invocation bst AR1 s a1 false blk false false c0.x0 = ok (.Ok (), s, a1) := by
    intro blk
    unfold syscall.handle_invocation
    rw [ct, bind_ok, hmi r mt sl uw, bind_ok, hlk r mt sl uw, bind_ok]
    try simp only
    rw [hc r mt sl uw, bind_ok, wit_ipcBuffer, bind_ok, hex r mt sl uw, bind_ok]
    try simp only
    rw [if_neg hlen, bind_ok]
    try simp only
    rw [hdec r mt sl uw a1 blk, bind_ok]
    simp [← hs]
  have rep : obj.Tcb.reg bst RT s layout.reg.REPLY = ok (bL.mem s (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add RT layout.tcb.REGS) (core.num.U64.wrapping_mul layout.reg.REPLY 8#u64))) := by
    unfold obj.Tcb.reg; simp only [lift, bind_ok, bL.read_eq]
  have dsp : ∃ blk : Bool, syscall.dispatch_syscall bst AR1 s a1 number = ok (s, a1) ∧
      syscall.handle_invocation bst AR1 s a1 false blk false false c0.x0 = ok (.Ok (), s, a1) := by
    rcases hn with rfl | rfl
    · refine ⟨false, ?_, hi false⟩
      unfold syscall.dispatch_syscall
      rw [ct, bind_ok, creg, bind_ok, rep, bind_ok, if_neg (by simp [fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysSend]),
        if_pos rfl, hi false, bind_ok]
      simp only [uncurry_apply_pair, syscall.after_invocation, bind_ok]
    · refine ⟨true, ?_, hi true⟩
      unfold syscall.dispatch_syscall
      rw [ct, bind_ok, creg, bind_ok, rep, bind_ok, if_pos rfl, hi true, bind_ok]
      simp only [uncurry_apply_pair, syscall.after_invocation, bind_ok]
  obtain ⟨blk, dsp, -⟩ := dsp
  have pre : syscall.syscall bst AR1 s a number false =
      (do let (s4, a3) ← syscall.finish bst AR1 s a1; ok (false, s4, a3)) := by
    have fid := wit_faultIP_id (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [← hs, cur] at fid
    have hfl : bL.mem s (core.num.U64.wrapping_add RT 3456#u64) = 0#u64 :=
      s2_flags0 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    have trap0 : ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by
      simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl
    have mn : ¬ number < fl4_abi.syscall.SYSCALL_MIN := by
      rcases hn with rfl | rfl <;>
        simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MIN]
    have mx : ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
      rcases hn with rfl | rfl <;>
        simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MAX]
    unfold syscall.syscall
    rw [ct, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok]
    rw [ut_set_regA, bind_ok, fid, flags_ok, bind_ok, hfl]
    simp only [lift, bind_ok, trap0, Bool.false_eq_true, if_false, if_neg mn, if_neg mx]
    rw [hb, bind_ok]
    simp only [uncurry_apply_pair, if_true, Bool.false_eq_true, if_false]
    rw [dsp, bind_ok]
    simp only [uncurry_apply_pair]
  have k : S1aEntryOK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
      S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS slot s a number := by
    rcases hn with rfl | rfl
    · exact S1aEntryOK.sendG2 (blk := false) (Or.inr ⟨rfl, rfl⟩) nvm hpre
    · exact S1aEntryOK.sendG2 (blk := true) (Or.inl ⟨rfl, rfl⟩) nvm hpre
  obtain ⟨⟨x1, y, a'⟩, esys, hexit⟩ := spec_exists_u (S1aEntryState.entry Wit2.ar1_total E k)
  simp only [WP.uncurry'_pair] at hexit
  rw [pre] at esys
  obtain ⟨⟨y', a3⟩, hfin, e2⟩ := bind_eq_ok esys
  have ey : y' = y := by
    have := ok_inj_ff e2
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  subst ey
  have e0 : syscall.syscall bst AR1 s a number false = ok (false, y', a3) := by
    rw [pre, hfin]; simp only [bind_ok, uncurry_apply_pair]
  obtain ⟨cy, ty⟩ := s2c_finish c0 r mt sl uw D hC ni hfin
  refine ⟨y', a1, a3, blk, hdec r mt sl uw a1 blk, e0, hexit, cy, ?_, ty⟩
  rw [stA_eq, ty 3328#u64 (by simp) (by simp), ← stA_eq]
  exact s2c_rt_running (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)

/-- **The root thread's decode prerequisites at `S2`**: no remote stall (own core, no bound VCPU). -/
theorem s2c_stall (c0 : WitMsg) (r mt sl : U64) (uw : U64 → U64) (a : WA) :
    smp.remote_tcb_stall bst AR1 (witSc c0 r wNow mt sl uw) a RT = ok (witSc c0 r wNow mt sl uw, a) := by
  set s : BS := witSc c0 r wNow mt sl uw with hs
  have aff : obj.Tcb.affinity bst RT s = ok (bL.cpu s) := by
    rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := bL) s RT)]
    refine congrArg ok ?_
    change bL.mem s (core.num.U64.wrapping_add RT 3520#u64) = _
    rw [hs, s2c_rtWord c0 r mt sl uw 3520#u64 (by simp) (by simp) (by simp)]
    simp [rtW, cpu2]
  have vc : vcpu.bound bst s RT = ok 0#u64 := by
    have z : bL.mem s (core.num.U64.wrapping_add RT 3664#u64) = 0#u64 := by
      rw [hs, s2c_rtWord c0 r mt sl uw 3664#u64 (by simp) (by simp) (by simp)]
      simp [rtW]
    unfold vcpu.bound
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
    simp only [lift, bind_ok, bL.read_eq, z]
  unfold smp.remote_tcb_stall
  rw [aff, bind_ok, bL.cur_cpu_eq, bind_ok]
  simp [vc]

/-- **`TCBSetFlags` of length 1 is `TruncatedMessage`** (error branch); the flags word is `0` at `S2` and stays so. -/
theorem flags_trunc_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS (bwv (RRb + 32))
        (witSc WitMsg.flags r wNow mt sl uw) ∧
      ∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend) →
        ∃ (s' : BS) (a1 a' : WA) (blk : Bool),
          syscall.decode_invocation bst AR1 (witSc WitMsg.flags r wNow mt sl uw) a1 17#u64 1#u64 (bwv (RRb + 32))
            (.Thread (bwv RTb)) blk false false false (bwv IPb) ipc.NO_EXTRA_CAPS =
            ok (.Err (.Sys .TruncatedMessage), witSc WitMsg.flags r wNow mt sl uw, a1) ∧
          syscall.syscall bst AR1 (witSc WitMsg.flags r wNow mt sl uw) a number false = ok (false, s', a') ∧
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.curW s' = bwv RTb ∧ bL.mem s' (stA (bwv RTb)) = sched.TS_RUNNING ∧
          bL.mem s' (core.num.U64.wrapping_add (bwv RTb) 3456#u64) =
            bL.mem (witSc WitMsg.flags r wNow mt sl uw) (core.num.U64.wrapping_add (bwv RTb) 3456#u64) ∧
          bL.mem s' (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 := by
  obtain ⟨r, mt, sl, uw, a, E, h⟩ := s2_err_closed O WitMsg.flags (cap := .Thread (bwv RTb)) (slot := bwv (RRb + 32))
    (info := { label := 17#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 })
    (e := .TruncatedMessage) (by simp [msg.N_MSG_REGISTERS])
    (fun r mt sl uw => s2c_decPre (c0 := WitMsg.flags) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      capOK_th (fun _ _ x hx hne => absurd (noExtra_zero hx) hne))
    (fun r mt sl uw => s2c_sysPlace (c0 := WitMsg.flags) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      (fun x hx hne => absurd (noExtra_zero hx) hne) sl1_mem (rr_capSlotW lay1 (i := 1) (by norm_num) sl1v))
    (fun _ _ _ _ => Or.inr (Or.inl flags_flagsArm)) (fun _ _ _ _ => flags_msgInfo) (fun _ _ _ _ => flags_slot1)
    (fun _ _ _ _ => by rw [capA_eq, flags_cap1]) (fun _ _ _ _ => flags_extra)
    (fun r mt sl uw a blk => by
      have ct : sched.cur_thread bst (witSc WitMsg.flags r wNow mt sl uw) = ok RT := by rw [cur_thread_ok, curW2]
      unfold syscall.decode_invocation
      rw [ct, bind_ok]
      simp only [Bool.false_eq_true, if_false]
      unfold tcb.decode
      rw [s2c_stall WitMsg.flags r mt sl uw a, bind_ok]
      simp only [uncurry_apply_pair]
      have hl : (17#u64 : U64) = fl4_abi.label.TCBSetFlags := by simp [fl4_abi.label.TCBSetFlags]
      iterate 22 rw [if_neg (by rw [hl]; lbl_ne)]
      rw [if_pos hl]
      unfold tcb.decode_set_flags
      rw [if_pos (by simp)]
      simp [error.truncated])
  refine ⟨r, mt, sl, uw, a, E, fun number hn => ?_⟩
  obtain ⟨s', a1, a', blk, d, e, x, c, run, t⟩ := h number hn
  have eq := t 3456#u64 (by simp) (by simp)
  refine ⟨s', a1, a', blk, d, e, x, c, run, eq, eq.trans ?_⟩
  exact s2_flags0 (c0 := WitMsg.flags) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)

/-- **`DomainSetSet` without a thread cap is `TruncatedMessage`**; the root's domain stays `0`. -/
theorem domain_trunc_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS (bwv (RRb + 352))
        (witSc WitMsg.domain r wNow mt sl uw) ∧
      ∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend) →
        ∃ (s' : BS) (a1 a' : WA) (blk : Bool),
          syscall.decode_invocation bst AR1 (witSc WitMsg.domain r wNow mt sl uw) a1 33#u64 1#u64 (bwv (RRb + 352))
            .Domain blk false false false (bwv IPb) ipc.NO_EXTRA_CAPS =
            ok (.Err (.Sys .TruncatedMessage), witSc WitMsg.domain r wNow mt sl uw, a1) ∧
          syscall.syscall bst AR1 (witSc WitMsg.domain r wNow mt sl uw) a number false = ok (false, s', a') ∧
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.curW s' = bwv RTb ∧ bL.mem s' (stA (bwv RTb)) = sched.TS_RUNNING ∧
          bL.mem s' (domA (bwv RTb)) = bL.mem (witSc WitMsg.domain r wNow mt sl uw) (domA (bwv RTb)) ∧
          bL.mem s' (domA (bwv RTb)) = 0#u64 := by
  obtain ⟨r, mt, sl, uw, a, E, h⟩ := s2_err_closed O WitMsg.domain (cap := .Domain) (slot := bwv (RRb + 352))
    (info := { label := 33#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 })
    (e := .TruncatedMessage) (by simp [msg.N_MSG_REGISTERS])
    (fun r mt sl uw => s2c_decPre (c0 := WitMsg.domain) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      capOK_dom (fun _ _ x hx hne => absurd (noExtra_zero hx) hne))
    (fun r mt sl uw => s2c_sysPlace (c0 := WitMsg.domain) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      (fun x hx hne => absurd (noExtra_zero hx) hne) sl11_mem (rr_capSlotW lay1 (i := 11) (by norm_num) sl11v))
    (fun _ _ _ _ => Or.inr (Or.inr domain_domainArm)) (fun _ _ _ _ => domain_msgInfo) (fun _ _ _ _ => domain_slot11)
    (fun _ _ _ _ => by rw [capA_eq, domain_cap11]) (fun _ _ _ _ => domain_extra)
    (fun r mt sl uw a blk => by
      set s : BS := witSc WitMsg.domain r wNow mt sl uw with hs
      have ct : sched.cur_thread bst s = ok RT := by rw [cur_thread_ok, hs, curW2]
      have arg : msg.syscall_arg bst s RT (bwv IPb) 0#u64 = ok 0#u64 := by
        have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
        have m : msg.msg_register 0#u64 = ok 2#u64 := by simp [msg.msg_register, layout.reg.X2]
        unfold msg.syscall_arg
        rw [n, if_pos (by scalar_tac), m, bind_ok, hs, regW2 2#u64 (by simp)]
        simp [witRtW, WitMsg.domain]
      have hl : (33#u64 : U64) = fl4_abi.label.DomainSetSet := by simp [fl4_abi.label.DomainSetSet]
      have x0 : Aeneas.Std.Array.index_usize ipc.NO_EXTRA_CAPS 0#usize = ok 0#u64 := by
        unfold ipc.NO_EXTRA_CAPS Aeneas.Std.Array.make; rfl
      have nd : ¬ (0#u64 : U64) >= layout.NUM_DOMAINS := by simp [layout.NUM_DOMAINS]
      unfold syscall.decode_invocation
      rw [ct, bind_ok]
      simp only [Bool.false_eq_true, if_false]
      unfold domain.decode
      rw [ct, bind_ok, if_pos hl, if_neg (by simp), arg, bind_ok, if_neg nd, x0, bind_ok]
      simp [obj.Slot.is_null, error.truncated])
  refine ⟨r, mt, sl, uw, a, E, fun number hn => ?_⟩
  obtain ⟨s', a1, a', blk, d, e, x, c, run, t⟩ := h number hn
  have eq : bL.mem s' (domA (bwv RTb)) = bL.mem (witSc WitMsg.domain r wNow mt sl uw) (domA (bwv RTb)) :=
    t 3432#u64 (by simp) (by simp)
  refine ⟨s', a1, a', blk, d, e, x, c, run, eq, eq.trans ?_⟩
  rw [domA, s2c_rtWord WitMsg.domain r mt sl uw 3432#u64 (by simp) (by simp) (by simp)]
  simp [rtW]

end

end Fl4ProofsA64.P3.Wit

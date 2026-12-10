import Fl4ProofsA64.P1.S1aActFlagsSet
import Fl4ProofsA64.P1.S1aActFlagsSetMsg
import Fl4ProofsA64.P1.QueueSlotTyEp

/-!
P1 (aarch64, Wave 33 slot 5): **a two-entry run from `S2` in which the first entry sets `TRAP_SYSCALLS` and the second takes the trap**.

* **`s2_trap_run`**: closed to the exit state, no argument besides [P] `Wit2.OpaqueWA`. `S2 = witSc WitMsg.flagsSet …` has root
  flags word 0. Message length 2 (`S1aActFlagsSetMsg`; `flags_closed`'s message has length 1 and ends in `Truncated`).
  Step 1 (`Send`, success branch): `decode_invocation = ok (.Ok ())` at the arch state `budget_ok` leaves, `dispatch_syscall` and
  `finish` compose to the exit state `s1`, where the root thread is current and `TS_RUNNING` with flags word `2#u64`.
  Step 2 (any syscall number): the entry from `s1` is `unknown_syscall_fault` (flag set, either budget, `sysTrap` / `sysTrapExh`), and the
  two entries are an `S1aRunK` ending in an `S1aExitState`. The trap arm's fault number is the `X8` register after the
  `FAULT_IP` write, not the syscall `number`. The user step between them writes nothing. What the fault delivery
  does to the thread is not stated.

Witness parameters (`MIN_BUDGET ≤ sl`, `specPtr r`, an arch clock) exist. No `[S]`/`[W]`/`[V?]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL1" => (bwv (RRb + 32))

/-- **A two-entry `S1aRunK` from `S2`: `SetFlags` sets `TRAP_SYSCALLS`, then any syscall traps** (module docstring). -/
theorem s2_trap_run (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA) (s1 : BS),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS SL1 (witSc WitMsg.flagsSet r wNow mt sl uw) ∧
      bL.mem (witSc WitMsg.flagsSet r wNow mt sl uw) (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 ∧
      -- step 1: the decode succeeds, and this dispatch followed by `finish` is the syscall, ending in `s1`
      (∃ s3 a1 a', syscall.budget_ok bst AR1 (witSc WitMsg.flagsSet r wNow mt sl uw) a =
          ok (true, witSc WitMsg.flagsSet r wNow mt sl uw, a1) ∧
        syscall.decode_invocation bst AR1 (witSc WitMsg.flagsSet r wNow mt sl uw) a1 17#u64 2#u64 SL1 (.Thread (bwv RTb))
          true false false false (bwv IPb) ipc.NO_EXTRA_CAPS = ok (.Ok (), s3, a1) ∧
        syscall.dispatch_syscall bst AR1 (witSc WitMsg.flagsSet r wNow mt sl uw) a1 fl4_abi.syscall.SysSend = ok (s3, a1) ∧
        syscall.finish bst AR1 s3 a1 = ok (s1, a') ∧
        syscall.syscall bst AR1 (witSc WitMsg.flagsSet r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, s1, a')) ∧
      bL.curW s1 = bwv RTb ∧ bL.mem s1 (stA (bwv RTb)) = sched.TS_RUNNING ∧
      bL.mem s1 (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 2#u64 ∧
      bL.mem s1 (core.num.U64.wrapping_add (bwv RTb) 3456#u64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS ≠ 0#u64 ∧
      -- step 2: any syscall number takes the trap arm, and the two entries are a run
      ∀ (a2 : WA) (number : Std.I64), ∃ x s2 a', syscall.syscall bst AR1 s1 a2 number false = ok (x, s2, a') ∧
        (∃ next s0 x8, obj.Tcb.reg bst (bL.curW s1) s1 layout.reg.NEXT_IP = ok next ∧
          obj.Tcb.set_reg bst (bL.curW s1) s1 layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) = ok s0 ∧
          obj.Tcb.reg bst (bL.curW s1) s0 layout.reg.X8 = ok x8 ∧
          syscall.syscall bst AR1 s1 a2 number false = syscall.unknown_syscall_fault bst AR1 s0 a2 x8 false) ∧
        S1aRunK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
          (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
          S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) (witSc WitMsg.flagsSet r wNow mt sl uw) s2 ∧
        S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
          (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
          S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s2 := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.flagsSet wNow 0#u64 sl uw).machineState
  set mt : U64 := 0#u64
  set s : BS := witSc WitMsg.flagsSet r wNow mt sl uw with hs
  have dp := s2c_decPre (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) capOK_th
    (extra := ipc.NO_EXTRA_CAPS) (fun _ _ x hx hne => absurd (noExtra_zero hx) hne)
  have E := s2c_entryState (c0 := WitMsg.flagsSet) (r := r) (mt := mt) (sl := sl) (uw := uw) dp
    (s2c_sysPlace (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      (fun x hx hne => absurd (noExtra_zero hx) hne) sl1_mem (rr_capSlotW lay1 (i := 1) (by norm_num) sl1v))
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have E' := E
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩ := E'
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [hs, (s2_root_current (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).1,
      s2c_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 s a (S1aCapArm bst fun s c => NtfnArm bst s c ∨ G2Arm bst s c) := by
    obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.flagsSet) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
    refine hp (fun s2 a2 => S1aCapArm bst (fun s c => NtfnArm bst s c ∨ G2Arm bst s c) s2 a2) ?_
    intro cptr h
    rw [s2_cap_reg (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at h
    have e := ok_inj_ff h
    subst e
    exact Or.inr (Or.inr (Or.inl flagsSet_flagsArm))
  have k1 : S1aEntryOK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
      S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS SL1 s a fl4_abi.syscall.SysSend :=
    S1aEntryOK.sendG2 (blk := true) (Or.inl ⟨rfl, rfl⟩) nvm hpre
  obtain ⟨⟨x1, y, a'⟩, esys, hexit⟩ := spec_exists_u (S1aEntryState.entry Wit2.ar1_total E k1)
  simp only [WP.uncurry'_pair] at hexit
  -- placement and the current thread at `s`
  have h := D.ch.blk
  have q := h.1.choose_spec.choose_spec
  have cur : bL.curW s = RT :=
    (s2_root_current (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).1
  have act : bL.actionW s = 0#u64 :=
    (s2_root_current (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).2.1
  have hcT : RT ∈ (H1).tcbs := w1_rtT
  have ht : TcbAddr RT := q.tcbs _ hcT
  have B : BXI bst (H1).tcbs (bootCs 1) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits Ac s :=
    BlkOK.bxi h
  have hsc : bL.mem s (scA RT) = bwv SCb := by
    rw [hs, scA, flagsSet_rtWord 3464#u64 (by simp) (by simp) (by simp)]
    simp [rtW]
  have hc0 : (bwv SCb : U64) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vSC] at this
    simp at this
  have hcsc : bL.cscW s = bwv SCb :=
    (s2_root_current (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).2.2
  have hAc : bL.cscW s ∈ Ac := (cur_ac h.2.1 (BlkOK.curMem h) (hC ni).1 (hC ni).2.2.2.2.2.2).2
  have acc : ∀ (c : U64) (zc : Nat), ScAcc (fun _ => True) (fun _ => True) c zc := fun _ _ =>
    { rd := fun _ _ _ => trivial, wr := fun _ _ _ => trivial, cons := trivial }
  have io : ∀ (z : BS) (c : U64) (zc : Nat), IoAcc bst (fun _ => True) (fun _ => True) z c zc := fun z c zc =>
    { acc := acc c zc, nd := fun _ _ _ => ⟨trivial, trivial⟩, sc := trivial, dt := trivial, td := fun _ => trivial,
      rs := fun _ => ⟨trivial, trivial, trivial, trivial⟩, ryl := trivial, rst := trivial, rfi := trivial,
      wnx := trivial, rin := trivial }
  have F0 := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) B hAc
    (by rw [cur, hsc, hcsc]) (io s _ _)
  have mx : core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX = bwv (SCb + 72) := by
    apply UScalar.eq_of_val_eq
    rw [wa_valm, vSC, bwv_val (by simp)]
    simp [layout.sc.REFILL_MAX]
  have mxv : (core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX).val = SCb + 72 := by
    rw [mx, bwv_val (by simp)]
  have stv : (stA RT).val = RTb + 3328 := by
    rw [stA_eq, wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
  have flv : (core.num.U64.wrapping_add RT 3456#u64).val = RTb + 3456 := by
    rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
  have hrm : bL.mem s (core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX) ≠ 0#u64 := by
    have := F0.act
    rw [hcsc] at this
    exact this
  have hcf : core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX ≠ core.num.U64.wrapping_add RT 3456#u64 := by
    intro e
    have := congrArg UScalar.val e
    rw [mxv, flv] at this
    simp at this
  have hcs : core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX ≠ stA RT := by
    intro e
    have := congrArg UScalar.val e
    rw [mxv, stv] at this
    simp at this
  have hca : Aligned (core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX) := by
    unfold Aligned; rw [mxv]
  have inq0 : bL.mem s (inqA RT) = 0#u64 := by
    rw [hs, inqA, flagsSet_rtWord 3592#u64 (by simp) (by simp) (by simp)]
    simp [rtW]
  have arg : ∀ (i k : U64), i.val < 4 → msg.msg_register i = ok k → k.val < 6 →
      msg.syscall_arg bst s RT (bwv IPb) i = ok (witRtW WitMsg.flagsSet (256 + 8 * k.val)) := fun i k hi e hk => by
    unfold msg.syscall_arg
    have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    rw [n, if_pos (by scalar_tac), e, bind_ok, hs, regW2 k hk]
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.flagsSet) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have haff : bL.mem s (affA RT) = bL.cpu s := by
    rw [hs, affA, flagsSet_rtWord 3520#u64 (by simp) (by simp) (by simp)]
    simp [rtW, cpu2]
  have hvc : vcpu.bound bst s RT = ok 0#u64 := by
    have z : bL.mem s (core.num.U64.wrapping_add RT 3664#u64) = 0#u64 := by
      rw [hs, flagsSet_rtWord 3664#u64 (by simp) (by simp) (by simp)]
      simp [rtW]
    unfold vcpu.bound
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
    simp only [lift, bind_ok, bL.read_eq, z]
  have hfl : bL.mem s (core.num.U64.wrapping_add RT 3456#u64) = 0#u64 :=
    s2_flags0 (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have creg : obj.Tcb.reg bst RT s layout.reg.CAP = ok 1#u64 := by
    have h := s2_cap_reg (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [curW2] at h
    exact h
  have st0 : bL.mem s (stA RT) = sched.TS_RUNNING := by
    rw [hs]; exact s2c_rt_running (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have DS := syscall.dispatch_syscall.setFlags (st := bst) (ar := AR1) (T := (H1).tcbs) (s := s) a1 (t := RT)
    (c := bwv SCb) (cptr := 1#u64) (buf := bwv IPb) (bl := 0#u64) (slot := SL1) hcT ht (q.nodes _ q.cur) cur act
    st0 hsc hc0 hca hcs hcf hrm (by rw [inq0]; simp) creg
    (by rw [hs]; exact flagsSet_msgInfo) (by rw [hs]; exact flagsSet_slot1)
    (by rw [hs, capA_eq, flagsSet_cap1]) (by rw [hs]; exact wit_ipcBuffer) (by rw [hs]; exact flagsSet_extra)
    haff hvc
    (by rw [arg 0#u64 2#u64 (by simp) (by simp [msg.msg_register, layout.reg.X2]) (by simp)]
        simp [witRtW, WitMsg.flagsSet])
    (by rw [arg 1#u64 3#u64 (by simp) (by simp [msg.msg_register, layout.reg.X3]) (by simp)]
        simp [witRtW, WitMsg.flagsSet]) hfl
  obtain ⟨dsp, di, rs1, rs3⟩ := DS
  have M := syscall.setFlags.mem (st := bst) (s := s) ht
  have FF : core.num.U64.wrapping_add RT 3456#u64 ≠ stA RT := fun e => by
    have := congrArg UScalar.val e
    rw [flv, stv] at this
    simp at this
  have aS : Aligned (stA RT) := by unfold Aligned; rw [stv]
  have aF : Aligned (core.num.U64.wrapping_add RT 3456#u64) := by unfold Aligned; rw [flv]
  set s1 : BS := bL.wr s (stA RT) sched.TS_RESTART with hs1
  set s2 : BS := bL.wr s1 (core.num.U64.wrapping_add RT 3456#u64) 2#u64 with hs2
  set X : BS := bL.wr s2 (stA RT) sched.TS_RUNNING with hX
  simp only [← hs1, ← hs2, ← hX] at M
  obtain ⟨kX, cX, mst, mfl, mfr⟩ := M
  -- the syscall is `finish` from `X`
  have pre : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false =
      (do let (s4, a3) ← syscall.finish bst AR1 X a1; ok (false, s4, a3)) := by
    have fid := wit_faultIP_id (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [← hs, cur] at fid
    have trap0 : ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by
      simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl
    have mn : ¬ fl4_abi.syscall.SysSend < fl4_abi.syscall.SYSCALL_MIN := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MIN]
    have mx' : ¬ fl4_abi.syscall.SysSend > fl4_abi.syscall.SYSCALL_MAX := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MAX]
    unfold syscall.syscall
    rw [cur_thread_ok, cur, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok]
    rw [ut_set_regA, bind_ok, fid, flags_ok, bind_ok, hfl]
    simp only [lift, bind_ok, trap0, Bool.false_eq_true, if_false, if_neg mn, if_neg mx']
    rw [hb, bind_ok]
    simp only [uncurry_apply_pair, if_true, Bool.false_eq_true, if_false]
    rw [dsp, bind_ok]
    simp only [uncurry_apply_pair]
  rw [pre] at esys
  obtain ⟨⟨y', a3⟩, hfin, e⟩ := bind_eq_ok esys
  have ey : y' = y := by
    have := ok_inj_ff e
    simp only [Prod.mk.injEq] at this
    exact this.2.1
  subst ey
  have e0 : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y', a3) := by
    rw [pre, hfin]; simp only [bind_ok, uncurry_apply_pair]
  -- the invariants at `X`
  have naX : ∀ o : U64, bL.nodeAt X (bL.cpu X) o = bL.nodeAt s (bL.cpu s) o := fun o => by
    rw [cX]; exact nodeAt_of_ksb kX _ _
  have np := q.nodes _ q.cur
  have nS : ∀ o : U64, o.val < 4288 → bL.nodeAt s (bL.cpu s) o ≠ stA RT := fun o ho => by
    rw [stA_eq]; exact node_ne_field np ho hcT ht (by simp)
  have nF : ∀ o : U64, o.val < 4288 → bL.nodeAt s (bL.cpu s) o ≠ core.num.U64.wrapping_add RT 3456#u64 := fun o ho =>
    node_ne_field np ho hcT ht (by simp)
  have nfr : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem X (bL.nodeAt X (bL.cpu X) o) = bL.mem s (bL.nodeAt s (bL.cpu s) o) := fun o ho h8 => by
    rw [naX]; exact mfr _ (nodeAt_aligned np ho h8) (nS o ho) (nF o ho)
  have tfr : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3456 →
      bL.mem X (core.num.U64.wrapping_add RT K) = bL.mem s (core.num.U64.wrapping_add RT K) :=
    fun K hK h8 n1 n2 => mfr _ (field_aligned ht hK h8)
      (fun e => field_ne (K2 := 3328#u64) ht ht hK (by simp) (fun _ => by simpa using n1) (by rw [← stA_eq]; exact e))
      (field_ne ht ht hK (by simp) (fun _ => by simpa using n2))
  have curX : bL.curW X = RT :=
    (nfr layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans cur
  have actX : bL.actionW X = 0#u64 :=
    (nfr layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans act
  have cscX : bL.cscW X = bL.cscW s :=
    nfr layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have actne : ∀ z : BS, bL.actionW z = 0#u64 → bL.actionW z ≠ RT := fun z h0 e => by
    rw [h0] at e
    have := congrArg UScalar.val e
    rw [vRT] at this
    simp at this
  have inqS : inqA RT ≠ stA RT := fun e => by
    rw [inqA, stA_eq] at e
    exact field_ne (K1 := 3592#u64) (K2 := 3328#u64) ht ht (by simp) (by simp) (fun _ => by simp) e
  have inqF : inqA RT ≠ core.num.U64.wrapping_add RT 3456#u64 := fun e => by
    rw [inqA] at e
    exact field_ne (K1 := 3592#u64) (K2 := 3456#u64) ht ht (by simp) (by simp) (fun _ => by simp) e
  have aQ : Aligned (inqA RT) := field_aligned (K := 3592#u64) ht (by simp) (by simp)
  have B1 : BXI bst (H1).tcbs (bootCs 1) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits Ac s1 := by
    have h' := sts_bxi (st := bst) (v := sched.TS_RESTART) B hcT not_blocked_restart restart_ne
      (by rw [st0]; exact ⟨not_blocked_running, running_ne⟩)
      (by rw [inq0]; simp) (by rw [inq0]; simp) (actne s act)
    rw [rs1, WP.spec_ok] at h'
    exact h'.1
  have B2 : BXI bst (H1).tcbs (bootCs 1) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits Ac s2 :=
    bxi_field B1 hcT (K := 3456#u64) (v := 2#u64) (by simp) (by simp) (by simp) (by simp)
  have st2 : bL.mem s2 (stA RT) = sched.TS_RESTART :=
    (LawfulStore.mem_wr_off aF aS FF.symm).trans (LawfulStore.mem_wr_on aS)
  have inq2 : bL.mem s2 (inqA RT) = 0#u64 :=
    ((LawfulStore.mem_wr_off aF aQ inqF).trans (LawfulStore.mem_wr_off aS aQ inqS)).trans inq0
  have act2 : bL.actionW s2 = 0#u64 := by
    have n2 : bL.nodeAt s2 (bL.cpu s2) layout.node.SCHED_ACTION = bL.nodeAt s (bL.cpu s) layout.node.SCHED_ACTION := by
      rw [show bL.cpu s2 = bL.cpu s by simp [hs2, hs1]]
      exact nodeAt_of_ksb (by simp [hs2, hs1]) _ _
    have o16 : layout.node.SCHED_ACTION.val < 4288 := by simp [layout.node.SCHED_ACTION]
    have al := nodeAt_aligned np o16 (by simp [layout.node.SCHED_ACTION])
    unfold LawfulStore.actionW
    rw [n2]
    exact ((LawfulStore.mem_wr_off aF al (nF _ o16)).trans (LawfulStore.mem_wr_off aS al (nS _ o16))).trans act
  have B3 : BXI bst (H1).tcbs (bootCs 1) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits Ac X := by
    have h' := sts_bxi (st := bst) (v := sched.TS_RUNNING) B2 hcT not_blocked_running running_ne
      (by rw [st2]; exact ⟨not_blocked_restart, restart_ne⟩)
      (by rw [inq2]; simp) (by rw [inq2]; simp) (actne s2 act2)
    rw [rs3, WP.spec_ok] at h'
    exact h'.1
  have hscX : bL.mem X (scA (bL.curW X)) = bL.cscW X := by
    rw [curX, cscX, hcsc]
    exact (tfr 3464#u64 (by simp) (by simp) (by simp) (by simp)).trans hsc
  have FX := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) B3 (by rw [cscX]; exact hAc) hscX (io X _ _)
  have zr : ∀ (K : U64) (k : Nat), K.val = k → k < 4288 → NZ k → k ≠ 16 → k ≠ 0 → k ≠ 24 → k % 8 = 0 →
      bL.mem X (bL.nodeAt X (bL.cpu X) K) = 0#u64 := fun K k hk hK hz h16 h0 h24 h8 => by
    rw [nfr K (by omega) (by omega)]
    have h1 := nz1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (c := 0#u64) (by simp [bootCs])
      (K := K) hk hK hz h16
    have h2 := node_keep (c0 := WitMsg.flagsSet) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      (c := 0#u64) (o := K) (by simp) (by omega) (fun _ => by omega)
    rw [show bL.cpu s = 0#u64 from cpu2, hs, nodeAt21]
    exact h2.trans h1
  have htm := zr layout.node.TIMER_MIN 112 (by simp [layout.node.TIMER_MIN]) (by omega) (by unfold NZ; decide)
    (by omega) (by omega) (by omega) (by omega)
  have hrh := zr layout.node.RELEASE_HEAD 64 (by simp [layout.node.RELEASE_HEAD]) (by omega) (by unfold NZ; decide)
    (by omega) (by omega) (by omega) (by omega)
  have yX : bL.mem X (yieldA (bL.curW X)) = 0#u64 := by
    rw [curX]
    refine (tfr 3472#u64 (by simp) (by simp) (by simp) (by simp)).trans ?_
    rw [hs, flagsSet_rtWord 3472#u64 (by simp) (by simp) (by simp)]
    simp [rtW]
  have stX : bL.mem X (stA (bL.curW X)) = sched.TS_RUNNING := by rw [curX]; exact mst
  have wY : WritesIn bst X y' (SwB bst X (bL.cscW X) ((H1).scBits (bL.cscW X))) :=
    syscall.finish.resumeW (st := bst) (ar := AR1) Wit2.ar1_total FX
      (by rw [actX]; unfold sched.ACTION_RESUME_CURRENT; rfl) htm hrh yX stX hfin
  -- the exit state's words
  have curY : bL.curW y' = RT := (FX.curM wY).trans curX
  have flY : bL.mem y' (core.num.U64.wrapping_add RT 3456#u64) = 2#u64 :=
    (FX.tcbM wY hcT (K := 3456#u64) (by simp) (by simp)).trans mfl
  have stY : bL.mem y' (stA (bL.curW y')) = sched.TS_RUNNING := by
    rw [curY, stA_eq]
    exact (FX.tcbM wY hcT (K := 3328#u64) (by simp) (by simp)).trans (by rw [← stA_eq]; exact mst)
  have niY : bL.idleW y' ≠ bL.curW y' := by
    have e : bL.idleW y' = bL.idleW s :=
      (FX.nodeM wY layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
        (by simp [SwNode, layout.node.IDLE_THREAD])).trans
        (nfr layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]))
    rw [e, curY, ← cur]
    exact ni
  -- `SysPlace` at the exit state
  have wX : WritesIn bst s X (fun b => b = stA RT ∨ b = core.num.U64.wrapping_add RT 3456#u64) := by
    refine ⟨kX, cX, fun b hb hn => mfr b hb (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e))⟩
  have wsy : WritesIn bst s y' (fun b => (b = stA RT ∨ b = core.num.U64.wrapping_add RT 3456#u64) ∨
      SwB bst X (bL.cscW X) ((H1).scBits (bL.cscW X)) b) := wX.trans wY
  have hcs : bL.cscW X ∈ (H1).scs := by
    obtain ⟨-, -, ⟨-, -, hXI⟩, -, -⟩ := B3
    exact hXI.cur
  have osk : OSKeep bst (w1OS KB IB 1) s y' := by
    refine OSKeep.of_in D.I.del.os wsy fun x hx b hb h1 h2 hF => ?_
    refine kw7_not_os (st := bst) (Scs := (H1).scs) (Z := (H1).scBits) (Es := ∅) q h.2.2.2.2.sub D.I.del.sca
      (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2 ?_
    rcases hF with (rfl | rfl) | (⟨o, ho, rfl⟩ | hin)
    · exact Or.inl ⟨RT, hcT, 3328#u64, by simp, by simp, by simp, by simp, stA_eq _⟩
    · exact Or.inl ⟨RT, hcT, 3456#u64, by simp, by simp, by simp, by simp, rfl⟩
    · refine Or.inr (Or.inl ⟨bL.cpu s, q.cur, o, ho.lt.1, ?_, naX o⟩)
      unfold SwNode at ho; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hcs, hin⟩)))
  have kY : bL.ksb y' = bL.ksb s := wsy.1
  have PzY := Pz.keepO osk kY
  -- step 2
  have EY : S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
      S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) y' := hexit
  have wr0 : WritesIn bst y' y' (fun b => b ∈ (∅ : Set U64)) := WritesIn.refl _ _
  have E2 := S1aExitState.user (extra := ipc.NO_EXTRA_CAPS) (slot := SL1) EY niY
    (W := ∅) (fun b hb => absurd hb (Set.notMem_empty b)) wr0 PzY
  have nvmY : bL.mem y' (stA (bL.curW y')) ≠ sched.TS_RUNNING_VM := by
    rw [stY]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have t2 : (2#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS ≠ 0#u64 := by
    simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]
    intro h
    have : ((2#u64 : U64) &&& 2#u64) = 2#u64 := by rfl
    rw [this] at h
    exact absurd (congrArg UScalar.val h) (by simp)
  have Run1 : S1aRunK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
      S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s y' :=
    S1aRunK.first Pz (S1aStepAny.sys k1 e0)
  have fl1 : bL.mem y' (core.num.U64.wrapping_add RT 3456#u64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS ≠ 0#u64 := by
    rw [flY]; exact t2
  refine ⟨r, mt, sl, uw, a, y', E, hfl, ⟨X, a1, a3, hb, di, dsp, hfin, e0⟩, curY, by rw [← curY]; exact stY, flY, fl1,
    fun a2 number => ?_⟩
  have fl2 : bL.mem y' (core.num.U64.wrapping_add (bL.curW y') 3456#u64) &&&
      fl4_abi.consts.tcb_flag.TRAP_SYSCALLS ≠ 0#u64 := by rw [curY]; exact fl1
  obtain ⟨x2, y2, a2', e2, step, exit⟩ := syscall.syscall.trap.step Wit2.ar1_total E2 nvmY fl2 a2 number
  exact ⟨x2, y2, a2', e2, syscall.syscall.trap.arm E2 fl2 a2 number, S1aRunK.next Run1 niY (W := ∅) (fun b hb => absurd hb (Set.notMem_empty b)) wr0 PzY
    (UserRegs.refl y') (UserVcpu.refl y') step, exit⟩
end
end Fl4ProofsA64.P3.Wit

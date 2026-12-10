import Fl4ProofsA64.P1.S1aActErrS2

/-!
P1 (aarch64, Wave 34 slot 5): **a `TCBSetTLSBase` that succeeds and changes the TLS word** (`tls_closed` of `S1aActG2S2` states only
an `S1aExitState`, and its message writes the value `0` the word already has).

`WitMsg.tlsV` is `WitMsg.tls` with message word 0 = `4096`.
* **`s2_tls_set`**: **success branch**, `Send` from the root-current state: `decode_invocation` returns `Ok`, the root's TLS word goes
  from `0` to `4096`, and before the epilogue the root is `TS_RESTART` with the action `CHOOSE_NEW`; `syscall` is this dispatch
  followed by `finish`, ending in an `S1aExitState`.

Not stated: the current thread and the TLS word **at the exit** (the invocation calls `reschedule_required`, so `finish` takes the
`ChooseNew` branch).
Premises: [P] `Wit2.OpaqueWA`. Closed to the exit state. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P0.Consts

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
local notation "SL1" => (bwv (RRb + 32))
/-- The `msg_info` of the message: `TCBSetTLSBase`, no extra cap, length 1. -/
abbrev tlsMI : msginfo.MessageInfo := { label := 16#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 }

/-- **The `TCBSetTLSBase` message with a non-zero base**: `WitMsg.tls` with `x2 = 4096`. -/
abbrev WitMsg.tlsV : WitMsg :=
  { x0 := 1#u64, x1 := 65537#u64, x2 := 4096#u64, x3 := 0#u64, x4 := 0#u64, x5 := 0#u64, x6 := 0#u64 }

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S0" => witSc WitMsg.tlsV r wNow mt sl uw

theorem tlsV_msgInfo : msg.msg_info bst S0 RT = ok tlsMI := by
  have e : layout.reg.MSG_INFO = 1#u64 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  have v : witRtW WitMsg.tlsV (256 + 8 * (1#u64 : U64).val) = 65537#u64 := by simp [witRtW, WitMsg.tlsV]
  have s12 : (65537#u64 : U64) >>> 12#i32 = ok 16#u64 := by rfl
  have s9 : (65537#u64 : U64) >>> 9#i32 = ok 128#u64 := by rfl
  have s7 : (65537#u64 : U64) >>> 7#i32 = ok 512#u64 := by rfl
  have m1 : (128#u64 : U64) &&& 7#u64 = 0#u64 := by rfl
  have m2 : (512#u64 : U64) &&& 3#u64 = 0#u64 := by rfl
  have m3 : (65537#u64 : U64) &&& 127#u64 = 1#u64 := by rfl
  have le : ¬ (1#u64 : U64) > fl4_abi.consts.MSG_MAX_LENGTH := by
    simp [fl4_abi.consts.MSG_MAX_LENGTH]
  unfold msg.msg_info
  rw [e, regW2 1#u64 (by simp), bind_ok, v]
  unfold msginfo.MessageInfo.from_word_clamped msginfo.MessageInfo.from_word
  rw [s12, bind_ok, s9, bind_ok]
  simp only [lift, bind_ok]
  rw [s7, bind_ok]
  simp only [bind_ok, m1, m2, m3]
  rw [if_neg le]

theorem tlsV_slot1 : cspace.lookup_slot bst S0 RT 1#u64 = ok (.Ok { slot := SL1, bits_left := 0#u64 }) :=
  wit_lookupSlot (cptr := 1#u64) (by simp) (slot := SL1) (by rw [sl1v]; simp)

theorem tlsV_cap1 : capA bst S0 SL1 = .Thread (bwv RTb) := by
  rw [capS2_rs (i := 1) (by omega) sl1v]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

theorem tlsV_extra : ipc.lookup_extra_caps bst S0 RT (bwv IPb) tlsMI = ok (.Ok ipc.NO_EXTRA_CAPS) := by
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have b0 : ipc.lookup_extra_caps_loop.body bst S0 RT (bwv IPb) 0#u64 ipc.NO_EXTRA_CAPS 0#u64 =
      ok (ControlFlow.done (.Ok ipc.NO_EXTRA_CAPS)) := by
    unfold ipc.lookup_extra_caps_loop.body
    rw [if_neg (by simp)]
  unfold ipc.lookup_extra_caps
  rw [if_neg ne]
  unfold ipc.lookup_extra_caps_loop
  rw [loop.eq_def]
  simp only [b0, bind_ok]

/-- **`TlsArm` at the `tlsV` state** (cptr 1). -/
theorem tlsV_tlsArm : TlsArm bst (witSc WitMsg.tlsV r wNow mt sl uw) 1#u64 := by
  refine ⟨{ slot := SL1, bits_left := 0#u64 }, bwv RTb, bwv IPb, tlsMI, ipc.NO_EXTRA_CAPS,
    ?_, ?_, ?_, ?_, ?_, by simp [fl4_abi.label.TCBSetTLSBase]⟩
  · rw [curW2]; exact tlsV_slot1
  · change obj.Slot.cap bst SL1 _ = _
    rw [capA_eq, tlsV_cap1]
  · rw [curW2]; exact tlsV_msgInfo
  · rw [curW2]; exact wit_ipcBuffer
  · rw [curW2]; exact tlsV_extra

set_option maxHeartbeats 16000000 in
/-- **Success branch, closed** (module docstring): `Send` of `TCBSetTLSBase 4096` on the root's own thread cap. -/
theorem s2_tls_set (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a a1 : WA) (s3 s4 s' : BS) (a' : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS (bwv (RRb + 32))
        (witSc WitMsg.tlsV r wNow mt sl uw) ∧
      syscall.decode_invocation bst AR1 (witSc WitMsg.tlsV r wNow mt sl uw) a1 16#u64 1#u64 (bwv (RRb + 32))
        (.Thread (bwv RTb)) true false false false (bwv IPb) ipc.NO_EXTRA_CAPS = ok (.Ok (), s3, a1) ∧
      bL.mem (witSc WitMsg.tlsV r wNow mt sl uw) (core.num.U64.wrapping_add (bwv RTb) 536#u64) = 0#u64 ∧
      bL.mem s3 (core.num.U64.wrapping_add (bwv RTb) 536#u64) = 4096#u64 ∧
      bL.mem s3 (stA (bwv RTb)) = sched.TS_RESTART ∧ bL.actionW s3 = sched.ACTION_CHOOSE_NEW ∧
      syscall.dispatch_syscall bst AR1 (witSc WitMsg.tlsV r wNow mt sl uw) a1 fl4_abi.syscall.SysSend = ok (s4, a1) ∧
      bL.mem s4 (core.num.U64.wrapping_add (bwv RTb) 536#u64) = 4096#u64 ∧
      syscall.finish bst AR1 s4 a1 = ok (s', a') ∧
      syscall.syscall bst AR1 (witSc WitMsg.tlsV r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, s', a') ∧
      S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.tlsV wNow 0#u64 sl uw).machineState
  set mt : U64 := 0#u64
  set s : BS := witSc WitMsg.tlsV r wNow mt sl uw with hs
  have dp := s2c_decPre (c0 := WitMsg.tlsV) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) capOK_th
    (extra := ipc.NO_EXTRA_CAPS) (fun _ _ x hx hne => absurd (noExtra_zero hx) hne)
  have E := s2c_entryState (c0 := WitMsg.tlsV) (r := r) (mt := mt) (sl := sl) (uw := uw) dp
    (s2c_sysPlace (c0 := WitMsg.tlsV) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      (fun x hx hne => absurd (noExtra_zero hx) hne) sl1_mem (rr_capSlotW lay1 (i := 1) (by norm_num) sl1v))
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have E' := E
  obtain ⟨⟨Ac, Ub, D⟩, -, -, hC, ni, -⟩ := E'
  have root := s2_root_current (c0 := WitMsg.tlsV) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have cur : bL.curW s = RT := root.1
  have act : bL.actionW s = 0#u64 := root.2.1
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [cur, hs, s2c_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 s a (S1aCapArm bst fun s c => NtfnArm bst s c ∨ G2Arm bst s c) := by
    obtain ⟨a1, -, hp⟩ := s2_prefix (c0 := WitMsg.tlsV) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
    refine hp (fun s2 a2 => S1aCapArm bst (fun s c => NtfnArm bst s c ∨ G2Arm bst s c) s2 a2) ?_
    intro cptr h
    rw [s2_cap_reg (c0 := WitMsg.tlsV) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at h
    have e := ok_inj_ff h
    subst e
    exact Or.inr (Or.inl tlsV_tlsArm)
  have k1 : S1aEntryOK bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv
      (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
      S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) ipc.NO_EXTRA_CAPS SL1 s a fl4_abi.syscall.SysSend :=
    S1aEntryOK.sendG2 (blk := true) (Or.inl ⟨rfl, rfl⟩) nvm hpre
  obtain ⟨⟨x1, y, a'⟩, esys, hexit⟩ := spec_exists_u (S1aEntryState.entry Wit2.ar1_total E k1)
  simp only [WP.uncurry'_pair] at hexit
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.tlsV) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  rw [← hs] at hb
  -- the thread's words at `s`
  have h := D.ch.blk
  have q := h.1.choose_spec.choose_spec
  have hcT : RT ∈ (H1).tcbs := w1_rtT
  have ht : TcbAddr RT := q.tcbs _ hcT
  have np : NodePlaced bst (H1).tcbs s (bL.cpu s) := q.nodes _ q.cur
  have hsc : bL.mem s (scA RT) = bwv SCb := by
    rw [hs, scA, s2c_rtWord WitMsg.tlsV r mt sl uw 3464#u64 (by simp) (by simp) (by simp)]
    simp [rtW]
  have hc0 : (bwv SCb : U64) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vSC] at this
    simp at this
  have hcsc : bL.cscW s = bwv SCb := root.2.2
  have hAc : bL.cscW s ∈ Ac := (cur_ac h.2.1 (BlkOK.curMem h) (hC ni).1 (hC ni).2.2.2.2.2.2).2
  have acc : ∀ (c : U64) (zc : Nat), ScAcc (fun _ => True) (fun _ => True) c zc := fun _ _ =>
    { rd := fun _ _ _ => trivial, wr := fun _ _ _ => trivial, cons := trivial }
  have io : IoAcc bst (fun _ => True) (fun _ => True) s (bL.cscW s) ((H1).scBits (bL.cscW s)) :=
    { acc := acc _ _, nd := fun _ _ _ => ⟨trivial, trivial⟩, sc := trivial, dt := trivial, td := fun _ => trivial,
      rs := fun _ => ⟨trivial, trivial, trivial, trivial⟩, ryl := trivial, rst := trivial, rfi := trivial, -- audit:anon-ok conjunction R ∧ RdHead, not IoAcc
      wnx := trivial, rin := trivial }
  have F0 := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) (BlkOK.bxi h) hAc (by rw [cur, hsc, hcsc]) io
  have mx : core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX = bwv (SCb + 72) := by
    apply UScalar.eq_of_val_eq
    rw [wa_valm, vSC, bwv_val (by simp)]
    simp [layout.sc.REFILL_MAX]
  have mxv : (core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX).val = SCb + 72 := by
    rw [mx, bwv_val (by simp)]
  have stv : (stA RT).val = RTb + 3328 := by
    rw [stA_eq, wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
  have tlv : (core.num.U64.wrapping_add RT 536#u64).val = RTb + 536 := by
    rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
  have hrm : bL.mem s (core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX) ≠ 0#u64 := by
    have := F0.act
    rw [hcsc] at this
    exact this
  have hcs : core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX ≠ stA RT := fun e => by
    have := congrArg UScalar.val e
    rw [mxv, stv] at this
    simp at this
  have hca : Aligned (core.num.U64.wrapping_add (bwv SCb) layout.sc.REFILL_MAX) := by
    unfold Aligned; rw [mxv]
  have inq0 : bL.mem s (inqA RT) = 0#u64 := by
    rw [hs, inqA, s2c_rtWord WitMsg.tlsV r mt sl uw 3592#u64 (by simp) (by simp) (by simp)]
    simp [rtW]
  have aS : Aligned (stA RT) := by unfold Aligned; rw [stv]
  have aT : Aligned (core.num.U64.wrapping_add RT 536#u64) := by unfold Aligned; rw [tlv]
  have fne : ∀ K : U64, K.val < 4096 → K.val ≠ 3328 → core.num.U64.wrapping_add RT K ≠ stA RT := fun K hK hne => by
    rw [stA_eq]; exact field_ne ht ht hK (by simp) (fun _ => by simpa using hne)
  have aQ : Aligned (inqA RT) := field_aligned (K := 3592#u64) ht (by simp) (by simp)
  have aC : Aligned (scA RT) := field_aligned (K := 3464#u64) ht (by simp) (by simp)
  -- the TLS word before
  have tls0 : bL.mem s (core.num.U64.wrapping_add RT 536#u64) = 0#u64 := by
    rw [hs, wit_rtWords (c0 := WitMsg.tlsV) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 536 (by norm_num)
      (by norm_num) tlv]
    simp [witRtW, rtW]
  -- the three writes of the decoder
  set s1 : BS := bL.wr s (stA RT) sched.TS_RESTART with hs1
  set s2 : BS := bL.wr s1 (core.num.U64.wrapping_add RT 536#u64) 4096#u64 with hs2
  set n : U64 := bL.nodeAt s (bL.cpu s) layout.node.SCHED_ACTION with hn
  set s3 : BS := bL.wr s2 n sched.ACTION_CHOOSE_NEW with hs3
  set s4 : BS := bL.wr s3 (stA RT) sched.TS_RUNNING with hs4
  have alt : layout.node.SCHED_ACTION.val < 4288 := by simp [layout.node.SCHED_ACTION]
  have al8 : layout.node.SCHED_ACTION.val % 8 = 0 := by simp [layout.node.SCHED_ACTION]
  have aN : Aligned n := nodeAt_aligned np alt al8
  have nS : n ≠ stA RT := by rw [hn, stA_eq]; exact node_ne_field np alt hcT ht (by simp)
  have nT : n ≠ core.num.U64.wrapping_add RT 536#u64 := node_ne_field np alt hcT ht (by simp)
  have rs1 : sched.set_thread_state bst s RT sched.TS_RESTART = ok s1 := by
    have nw : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
        bL.mem s1 (bL.nodeAt s1 (bL.cpu s1) o) = bL.mem s (bL.nodeAt s (bL.cpu s) o) := fun o ho h8 => by
      rw [hs1, bL.cpu_wr, nodeAt_wr]
      exact LawfulStore.mem_wr_off aS (nodeAt_aligned np ho h8) (by rw [stA_eq]; exact node_ne_field np ho hcT ht (by simp))
    refine sched.set_thread_state.curRun (c := bwv SCb) ?_ ?_ (Or.inr rfl) (LawfulStore.mem_wr_on aS) ?_ hc0 ?_ ?_
    · exact (nw layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
        (by simp [layout.node.CUR_THREAD])).trans cur
    · exact (nw layout.node.SCHED_ACTION alt al8).trans act
    · exact (LawfulStore.mem_wr_off aS aC (fne _ (by simp) (by simp))).trans hsc
    · change bL.mem s1 _ ≠ 0#u64
      rw [hs1, LawfulStore.mem_wr_off aS hca hcs]; exact hrm
    · change bL.mem s1 (inqA RT) &&& _ = _
      rw [hs1, LawfulStore.mem_wr_off aS aQ (fne 3592#u64 (by simp) (by simp)), inq0]; simp
  have k2 : bL.ksb s2 = bL.ksb s ∧ bL.cpu s2 = bL.cpu s := ⟨by simp [hs2, hs1], by simp [hs2, hs1]⟩
  have curk : ∀ x : BS, bL.ksb x = bL.ksb s → bL.cpu x = bL.cpu s →
      bL.mem x (bL.nodeAt s (bL.cpu s) layout.node.CUR_THREAD) = RT → bL.curW x = RT := fun x k c m => by
    unfold LawfulStore.curW
    rw [nodeAt_of_ksb k, c]
    exact m
  have offN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem s2 (bL.nodeAt s (bL.cpu s) o) = bL.mem s (bL.nodeAt s (bL.cpu s) o) := fun o ho h8 => by
    have a0 := nodeAt_aligned np ho h8
    exact (LawfulStore.mem_wr_off aT a0 (node_ne_field np ho hcT ht (by simp))).trans
      (LawfulStore.mem_wr_off aS a0 (by rw [stA_eq]; exact node_ne_field np ho hcT ht (by simp)))
  have cur2 : bL.curW s2 = RT := curk s2 k2.1 k2.2
    ((offN _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans cur)
  have act2 : bL.actionW s2 = 0#u64 := by
    unfold LawfulStore.actionW
    rw [nodeAt_of_ksb k2.1, k2.2]
    exact (offN _ alt al8).trans act
  have rr : sched.reschedule_required bst s2 = ok s3 := by
    have ac : sched.action bst s2 = ok 0#u64 := by
      unfold sched.action
      rw [bL.cur_cpu_eq, bind_ok, node_get_ok]
      exact congrArg ok act2
    unfold sched.reschedule_required
    rw [ac, bind_ok]
    have z : ((0#u64 : U64) != sched.ACTION_RESUME_CURRENT) = false := by
      simp [sched.ACTION_RESUME_CURRENT]
    simp only [z, Bool.false_eq_true, if_false, bind_ok]
    rw [set_action_ok, k2.2, nodeAt_of_ksb k2.1]
  have k3 : bL.ksb s3 = bL.ksb s ∧ bL.cpu s3 = bL.cpu s :=
    ⟨by simp [hs3, hs2, hs1], by simp [hs3, hs2, hs1]⟩
  have st3 : bL.mem s3 (stA RT) = sched.TS_RESTART :=
    (LawfulStore.mem_wr_off aN aS nS.symm).trans
      ((LawfulStore.mem_wr_off aT aS (fne _ (by simp) (by simp)).symm).trans (LawfulStore.mem_wr_on aS))
  have tls3 : bL.mem s3 (core.num.U64.wrapping_add RT 536#u64) = 4096#u64 :=
    (LawfulStore.mem_wr_off aN aT nT.symm).trans (LawfulStore.mem_wr_on aT)
  have act3 : bL.actionW s3 = sched.ACTION_CHOOSE_NEW := by
    unfold LawfulStore.actionW
    rw [nodeAt_of_ksb k3.1, k3.2]
    exact LawfulStore.mem_wr_on aN
  have cur3 : bL.curW s3 = RT := by
    refine curk s3 k3.1 k3.2 ?_
    have a0 : Aligned (bL.nodeAt s (bL.cpu s) layout.node.CUR_THREAD) :=
      nodeAt_aligned np (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
    have ne : bL.nodeAt s (bL.cpu s) layout.node.CUR_THREAD ≠ n :=
      nodeAt_ne np (by simp [layout.node.CUR_THREAD]) alt (by simp [layout.node.CUR_THREAD, layout.node.SCHED_ACTION])
    exact (LawfulStore.mem_wr_off aN a0 ne).trans
      ((offN _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans cur)
  -- the running write of the epilogue
  have rs4 : sched.set_thread_state bst s3 RT sched.TS_RUNNING = ok s4 := by
    have w : obj.Tcb.set_state bst RT s3 sched.TS_RUNNING = ok s4 :=
      eq_of_spec_fd (obj.Tcb.set_state.spec (L := bL) s3 RT sched.TS_RUNNING) |>.trans (by rfl)
    have k4 : bL.ksb s4 = bL.ksb s ∧ bL.cpu s4 = bL.cpu s :=
      ⟨by simp [hs4, hs3, hs2, hs1], by simp [hs4, hs3, hs2, hs1]⟩
    have nw : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
        bL.mem s4 (bL.nodeAt s (bL.cpu s) o) = bL.mem s3 (bL.nodeAt s (bL.cpu s) o) := fun o ho h8 =>
      LawfulStore.mem_wr_off aS (nodeAt_aligned np ho h8) (by rw [stA_eq]; exact node_ne_field np ho hcT ht (by simp))
    have cur4 : bL.curW s4 = RT := by
      refine curk s4 k4.1 k4.2 ?_
      refine (nw _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans ?_
      have := cur3
      unfold LawfulStore.curW at this
      rwa [nodeAt_of_ksb k3.1, k3.2] at this
    have ac : sched.action bst s4 = ok sched.ACTION_CHOOSE_NEW := by
      unfold sched.action
      rw [bL.cur_cpu_eq, bind_ok, node_get_ok, k4.2, nodeAt_of_ksb k4.1]
      refine congrArg ok ((nw _ alt al8).trans ?_)
      exact LawfulStore.mem_wr_on aN
    unfold sched.set_thread_state
    rw [w, bind_ok]
    unfold sched.schedule_tcb
    rw [cur_thread_ok, cur4, bind_ok]
    have eqt : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq RT RT = ok true := by
      simp [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq]
    rw [eqt, bind_ok, if_pos rfl, ac, bind_ok,
      if_neg (by simp [sched.ACTION_CHOOSE_NEW, sched.ACTION_RESUME_CURRENT])]
  -- the decode
  have ct : sched.cur_thread bst s = ok RT := by rw [cur_thread_ok, cur]
  have dsf : tcb.decode_set_tls_base bst s RT
      { length := 1#u64, buf := bwv IPb, call := false, slot := SL1, extra := ipc.NO_EXTRA_CAPS } = ok (.Ok (), s3) := by
    have arg0 : tcb.arg bst s
        { length := 1#u64, buf := bwv IPb, call := false, slot := SL1, extra := ipc.NO_EXTRA_CAPS } 0#u64 =
          ok 4096#u64 := by
      have n4 : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
      have m : msg.msg_register 0#u64 = ok 2#u64 := by simp [msg.msg_register, layout.reg.X2]
      unfold tcb.arg
      rw [ct, bind_ok]
      unfold msg.syscall_arg
      rw [n4, if_pos (by scalar_tac), m, bind_ok, hs, regW2 2#u64 (by simp)]
      simp [witRtW, WitMsg.tlsV]
    have rc : tcb.restart_caller bst s = ok s1 := by unfold tcb.restart_caller; rw [ct, bind_ok]; exact rs1
    have san : regs.sanitise layout.reg.TLS_BASE 4096#u64 = ok 4096#u64 := by
      unfold regs.sanitise
      rw [if_neg (by simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0, layout.reg.SPSR_EL1])]
    have wr2 : obj.Tcb.set_reg bst RT s1 layout.reg.TLS_BASE 4096#u64 = ok s2 := by
      obtain ⟨x, ex, K, hK, e⟩ := spec_exists_u (obj.Tcb.set_reg.wrK (st := bst) s1 RT layout.reg.TLS_BASE 4096#u64 ht
        (by simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]))
      have : K = 536#u64 := by
        apply UScalar.eq_of_val_eq
        rw [hK]; simp [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]
      rw [ex, e, this]
    unfold tcb.decode_set_tls_base
    rw [if_neg (by simp), arg0, bind_ok, rc, bind_ok, san, bind_ok, wr2, bind_ok, cur_thread_ok, cur2, bind_ok]
    have eqt : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq RT RT = ok true := by
      simp [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq]
    rw [eqt, bind_ok, if_pos rfl, rr, bind_ok]
  have di : syscall.decode_invocation bst AR1 s a1 16#u64 1#u64 SL1 (.Thread RT) true false false false (bwv IPb)
      ipc.NO_EXTRA_CAPS = ok (.Ok (), s3, a1) := by
    have hl : (16#u64 : U64) = fl4_abi.label.TCBSetTLSBase := by simp [fl4_abi.label.TCBSetTLSBase]
    unfold syscall.decode_invocation
    rw [ct, bind_ok]
    simp only [Bool.false_eq_true, if_false]
    unfold tcb.decode
    rw [s2c_stall WitMsg.tlsV r mt sl uw a1, bind_ok]
    simp only [uncurry_apply_pair]
    iterate 21 rw [if_neg (by rw [hl]; lbl_ne)]
    rw [if_pos hl, ← hs, dsf, bind_ok]
    try simp only [uncurry_apply_pair]
  have creg : obj.Tcb.reg bst RT s layout.reg.CAP = ok 1#u64 := by
    have h := s2_cap_reg (c0 := WitMsg.tlsV) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [curW2] at h
    exact h
  have hi : syscall.handle_invocation bst AR1 s a1 false true false false 1#u64 = ok (.Ok (), s4, a1) := by
    have n4 : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    have state : obj.Tcb.state bst RT s3 = ok sched.TS_RESTART := by
      rw [eq_of_spec_fd (obj.Tcb.state.spec (L := bL) s3 RT)]; exact congrArg ok st3
    unfold syscall.handle_invocation
    rw [ct, bind_ok, hs, tlsV_msgInfo, bind_ok, tlsV_slot1, bind_ok]
    try simp only
    rw [capA_eq, tlsV_cap1, bind_ok, wit_ipcBuffer, bind_ok, tlsV_extra, bind_ok]
    try simp only
    rw [n4, if_neg (by scalar_tac), bind_ok]
    try simp only
    rw [← hs, di, bind_ok]
    simp [state, rs4]
  have dsp : syscall.dispatch_syscall bst AR1 s a1 fl4_abi.syscall.SysSend = ok (s4, a1) := by
    have rep : obj.Tcb.reg bst RT s layout.reg.REPLY = ok (bL.mem s (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add RT layout.tcb.REGS) (core.num.U64.wrapping_mul layout.reg.REPLY 8#u64))) := by
      unfold obj.Tcb.reg; simp only [lift, bind_ok, bL.read_eq]
    unfold syscall.dispatch_syscall
    rw [ct, bind_ok, creg, bind_ok, rep, bind_ok, if_pos rfl, hi, bind_ok]
    simp only [uncurry_apply_pair, syscall.after_invocation, bind_ok]
  have tls4 : bL.mem s4 (core.num.U64.wrapping_add RT 536#u64) = 4096#u64 :=
    (LawfulStore.mem_wr_off aS aT (fne _ (by simp) (by simp))).trans tls3
  have pre : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false =
      (do let (s5, a3) ← syscall.finish bst AR1 s4 a1; ok (false, s5, a3)) := by
    have fid := wit_faultIP_id (c0 := WitMsg.tlsV) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [← hs, cur] at fid
    have hfl : bL.mem s (core.num.U64.wrapping_add RT 3456#u64) = 0#u64 :=
      s2_flags0 (c0 := WitMsg.tlsV) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    have trap0 : ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by
      simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl
    have mn : ¬ fl4_abi.syscall.SysSend < fl4_abi.syscall.SYSCALL_MIN := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MIN]
    have mx' : ¬ fl4_abi.syscall.SysSend > fl4_abi.syscall.SYSCALL_MAX := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MAX]
    unfold syscall.syscall
    rw [ct, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok]
    rw [ut_set_regA, bind_ok, fid, flags_ok, bind_ok, hfl]
    simp only [lift, bind_ok, trap0, Bool.false_eq_true, if_false, if_neg mn, if_neg mx']
    rw [hb, bind_ok]
    simp only [uncurry_apply_pair, if_true, Bool.false_eq_true, if_false]
    rw [dsp, bind_ok]
    simp only [uncurry_apply_pair]
  have esys' := esys
  rw [pre] at esys'
  obtain ⟨⟨y', a3⟩, hfin, e2⟩ := bind_eq_ok esys'
  have e2' := ok_inj_ff e2
  simp only [Prod.mk.injEq] at e2'
  obtain ⟨-, ey, ea⟩ := e2'
  subst ey ea
  have e0 : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y', a3) := by
    rw [pre, hfin]; simp only [bind_ok, uncurry_apply_pair]
  exact ⟨r, mt, sl, uw, a, a1, s3, s4, y', a3, E, di, tls0, tls3, st3, act3, dsp, tls4, hfin, e0, hexit⟩

end

end Fl4ProofsA64.P3.Wit

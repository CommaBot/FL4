import Fl4ProofsA64.P1.S1aActErrS2
import Fl4ProofsA64.P1.S1aActArmS2
import Fl4ProofsA64.P1.MdbPoolN
import Fl4ProofsA64.P2.FootTimerFireNw

/-!
P1 (aarch64, Wave 33 slot 5): **the success-branch post-condition of the CNode Copy witness** (`s2_sendC_closed` states only an
`S1aExitState`).

* **`s2_copy_closed`**: from `S2`, where root slot 1000 is `Null`, `NBSend` and `Send` of the Copy message decode with `Ok`
  (`decode_invocation = ok (.Ok ())`) and end in `S1aExitState` with the root current and running and **root slot 1000 holding the
  CNode cap of slot 2**.

`Call` is not covered (its success reply writes the caller's registers). Needs `wit_decodeEq` (`A64WitCopyA`). Depends on `P2`
(`SwOK`, `SCq.agree'`, `finish.resumeW`). Premises: [P] `Wit2.OpaqueWA`. Closed to the exit state. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "SL2" => (bwv (RRb + 64))
local notation "SLd" => (bwv (RRb + 32000))
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

set_option maxHeartbeats 16000000 in
/-- **The CNode Copy from `S2` writes slot 1000** (module docstring). -/
theorem s2_copy_closed (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra SL2 (witS r wNow mt sl uw) ∧
      capA bst (witS r wNow mt sl uw) SLd = .Null ∧
      ∀ number : Std.I64, (number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend) →
        ∃ (s' s3 : BS) (a1 a' : WA) (blk : Bool),
          syscall.decode_invocation bst AR1 (witS r wNow mt sl uw) a1 24#u64 5#u64 SL2 RC blk false false false (bwv IPb)
            witExtra = ok (.Ok (), s3, a1) ∧
          syscall.syscall bst AR1 (witS r wNow mt sl uw) a number false = ok (false, s', a') ∧
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.curW s' = RT ∧ bL.mem s' (stA RT) = sched.TS_RUNNING ∧ capA bst s' SLd = RC := by
  obtain ⟨sl, uw, hsl, U⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  set mt : U64 := 0#u64
  have E := s2_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  set s : BS := witS r wNow mt sl uw with hs
  have E' := E
  obtain ⟨⟨Ac, Ub, D⟩, Pz, -, hC, ni, -⟩ := E'
  have h := D.ch.blk
  have q := h.1.choose_spec.choose_spec
  have root := s2_root_current (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have cur : bL.curW s = RT := root.1
  have act : bL.actionW s = 0#u64 := root.2.1
  have hcsc : bL.cscW s = bwv SCb := root.2.2
  have hcT : RT ∈ (H1).tcbs := w1_rtT
  have ht : TcbAddr RT := q.tcbs _ hcT
  have hO := D.I.del.os
  have dv : (SLd).val = RRb + 32 * 1000 := bwv_val (by omega)
  have dOS : SLd ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, dv⟩
  have sOS : SL2 ∈ w1OS KB IB 1 := Or.inr ⟨2, by norm_num, sl2v⟩
  have ne : SL2 ≠ SLd := fun e => by
    have := congrArg UScalar.val e
    rw [sl2v, dv] at this
    omega
  have dcap : capA bst s SLd = .Null := by
    rw [hs, capS2_rs (i := 1000) (by omega) dv]
    unfold capOf
    rw [slotC_hi (by omega), tailC_big (by omega)]
  have st0 : bL.mem s (stA RT) = sched.TS_RUNNING := by rw [hs]; exact s2_rt_running
  have word : ∀ K : U64, 552 ≤ K.val → K.val < 4096 → K.val ≠ 3576 →
      bL.mem s (core.num.U64.wrapping_add RT K) = rtW IB K.val := fun K h1 h2 h3 =>
    s2c_rtWord WitMsg.copy r mt sl uw K h1 h2 h3
  have hsc : bL.mem s (scA RT) = bwv SCb := by
    rw [scA, word 3464#u64 (by simp) (by simp) (by simp)]; simp [rtW]
  have inq0 : bL.mem s (inqA RT) = 0#u64 := by
    rw [inqA, word 3592#u64 (by simp) (by simp) (by simp)]; simp [rtW]
  have acc : ∀ (c : U64) (zc : Nat), ScAcc (fun _ => True) (fun _ => True) c zc := fun _ _ =>
    { rd := fun _ _ _ => trivial, wr := fun _ _ _ => trivial, cons := trivial }
  have io : IoAcc bst (fun _ => True) (fun _ => True) s (bL.cscW s) ((H1).scBits (bL.cscW s)) :=
    { acc := acc _ _, nd := fun _ _ _ => ⟨trivial, trivial⟩, sc := trivial, dt := trivial, td := fun _ => trivial,
      rs := fun _ => ⟨trivial, trivial, trivial, trivial⟩, ryl := trivial, rst := trivial, rfi := trivial, -- audit:anon-ok conjunction R ∧ RdHead, not IoAcc
      wnx := trivial, rin := trivial }
  have hAc : bL.cscW s ∈ Ac := (cur_ac h.2.1 (BlkOK.curMem h) (hC ni).1 (hC ni).2.2.2.2.2.2).2
  have F := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) (BlkOK.bxi h) hAc (by rw [cur, hsc, hcsc]) io
  have hcs : bL.cscW s ∈ (H1).scs := by
    obtain ⟨-, -, ⟨-, -, hXI⟩, -, -⟩ := BlkOK.bxi h
    exact hXI.cur
  have hz : (H1).scBits (bL.cscW s) = 7 := by
    rcases scLoc hcs with ⟨-, h1, -⟩ | ⟨-, h2⟩
    · rw [hcsc, vSC] at h1; omega
    · exact h2
  -- no `K7.KW` word lies in an `OS` slot
  have kwn : ∀ b : U64, Aligned b → K7.KW bst (H1).tcbs (bootCs 1) (H1).frame (H1).scs (H1).scBits ∅ s b →
      ¬ InOS (w1OS KB IB 1) b := by
    rintro b hb hk ⟨y, hy, h1, h2⟩
    have ya := hO.al0 hy
    unfold Aligned at ya hb
    have kv : (bwv (b.val - y.val)).val = b.val - y.val := bwv_val (by omega)
    have hw := hO.cw hy (k := bwv (b.val - y.val)) (by rw [kv]; omega) (by rw [kv]; omega)
    have e : core.num.U64.wrapping_add y (bwv (b.val - y.val)) = b := by
      apply UScalar.eq_of_val_eq
      rw [wa_valm, kv, Nat.mod_eq_of_lt (by have := b.hBounds; scalar_tac)]; omega
    rw [e] at hw
    exact kw7_not_os q h.2.2.2.2.sub D.I.del.sca (fun e he => absurd he (Set.notMem_empty e)) hy hw h1 h2 hk
  have np := q.nodes _ q.cur
  have kwT : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val ≠ 3576 → K.val ≠ 3584 →
      K7.KW bst (H1).tcbs (bootCs 1) (H1).frame (H1).scs (H1).scBits ∅ s (core.num.U64.wrapping_add RT K) :=
    fun K h1 h2 h3 h4 => Or.inl ⟨RT, hcT, K, h1, h2, h3, h4, rfl⟩
  have kwN : ∀ o : U64, o.val < 4288 → o.val ≠ 88 →
      K7.KW bst (H1).tcbs (bootCs 1) (H1).frame (H1).scs (H1).scBits ∅ s (bL.nodeAt s (bL.cpu s) o) :=
    fun o h1 h2 => Or.inr (Or.inl ⟨_, q.cur, o, h1, h2, rfl⟩)
  have mxv : (maxA (bL.cscW s)).val = SCb + 72 := by
    unfold maxA
    rw [wa_valm, hcsc, vSC]
    simp [layout.sc.REFILL_MAX]
  have mxa : Aligned (maxA (bL.cscW s)) := by unfold Aligned; rw [mxv]
  have kwS : K7.KW bst (H1).tcbs (bootCs 1) (H1).frame (H1).scs (H1).scBits ∅ s (maxA (bL.cscW s)) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hcs, F.q.2.2.2.1⟩)))
  have aS : Aligned (stA RT) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have kS : K7.KW bst (H1).tcbs (bootCs 1) (H1).frame (H1).scs (H1).scBits ∅ s (stA RT) := by
    rw [stA_eq]; exact kwT 3328#u64 (by simp) (by simp) (by simp) (by simp)
  have dS : ∀ b : U64, InOS (w1OS KB IB 1) b → b ≠ stA RT := fun b hb e => kwn _ aS kS (e ▸ hb)
  -- the three writes: `Restart`, the insert, `Running`
  set s2 : BS := bL.wr s (stA RT) sched.TS_RESTART with hs2
  have off2 : ∀ b, Aligned b → b ≠ stA RT → bL.mem s2 b = bL.mem s b := fun b hb h' => LawfulStore.mem_wr_off aS hb h'
  have k2 : bL.ksb s2 = bL.ksb s ∧ bL.cpu s2 = bL.cpu s := ⟨by simp [hs2], by simp [hs2]⟩
  have osk2 : OSKeep bst (w1OS KB IB 1) s s2 := by
    refine OSKeep.of_in hO (F := fun b => b = stA RT) (writesIn_wr aS) fun x hx b hb h1 h2 e => ?_
    exact kw7_not_os q h.2.2.2.2.sub D.I.del.sca (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2 (e ▸ kS)
  have c2 : capA bst s2 SL2 = RC := by
    have : capA bst s2 SL2 = capA bst s SL2 := by unfold capA; rw [(osk2 _ sOS).1, (osk2 _ sOS).2.1]
    rw [this, hs]; exact sl2_cap
  have hwf : CapRt.EncWf RC := by
    have w : CapRt.EncWf (capA bst s2 SL2) := CapRt.decodeF_encWf _ _
    rwa [c2] at w
  obtain ⟨s3, e3, w3, d3, -, -⟩ := spec_exists_u (cdt.insert.osKU (st := bst) hO (D.ch.sys.sys.stz.1.1.mdbS.keep osk2)
    sOS dOS ne (hO.canon Pz.win dOS) (nc := RC) (by rw [c2]; simp) hwf)
  have ic : cdt.insert_with_cap bst s2 RC RC SL2 SLd = ok s3 := by
    unfold cdt.insert at e3
    rwa [capA_eq, c2, bind_ok] at e3
  have off3 : ∀ b, Aligned b → ¬ InOS (w1OS KB IB 1) b → b ≠ stA RT → bL.mem s3 b = bL.mem s b := fun b hb n1 n2 =>
    (w3.2.2 b hb n1).trans (off2 b hb n2)
  set s4 : BS := bL.wr s3 (stA RT) sched.TS_RUNNING with hs4
  have k4 : bL.ksb s4 = bL.ksb s ∧ bL.cpu s4 = bL.cpu s :=
    ⟨by rw [hs4, bL.ksb_wr, w3.1, k2.1], by rw [hs4, bL.cpu_wr, w3.2.1, k2.2]⟩
  have st4 : bL.mem s4 (stA RT) = sched.TS_RUNNING := LawfulStore.mem_wr_on aS
  have off4 : ∀ b, Aligned b → K7.KW bst (H1).tcbs (bootCs 1) (H1).frame (H1).scs (H1).scBits ∅ s b → b ≠ stA RT →
      bL.mem s4 b = bL.mem s b := fun b hb hk n =>
    (LawfulStore.mem_wr_off aS hb n).trans (off3 b hb (kwn b hb hk) n)
  have nS : ∀ o : U64, o.val < 4288 → bL.nodeAt s (bL.cpu s) o ≠ stA RT := fun o ho => by
    rw [stA_eq]; exact node_ne_field np ho hcT ht (by simp)
  have tS : ∀ K : U64, K.val < 4096 → K.val ≠ 3328 → core.num.U64.wrapping_add RT K ≠ stA RT := fun K h1 h2 e => by
    rw [stA_eq] at e
    exact field_ne (K2 := 3328#u64) ht ht h1 (by simp) (fun _ => by simpa using h2) e
  have mS : maxA (bL.cscW s) ≠ stA RT := fun e => by
    have := congrArg UScalar.val e
    rw [mxv, stA_eq, wa_valm, vRT] at this
    simp at this
  have n4 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 88 →
      bL.mem s4 (bL.nodeAt s4 (bL.cpu s4) o) = bL.mem s (bL.nodeAt s (bL.cpu s) o) := fun o ho h8 h88 => by
    rw [k4.2, nodeAt_of_ksb k4.1]
    exact off4 _ (nodeAt_aligned np ho h8) (kwN o ho h88) (nS o ho)
  have t4 : ∀ K : U64, 552 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3576 → K.val ≠ 3584 →
      bL.mem s4 (core.num.U64.wrapping_add RT K) = bL.mem s (core.num.U64.wrapping_add RT K) :=
    fun K h1 h2 h3 h4 h5 h6 => off4 _ (field_aligned ht h2 h3) (kwT K (by omega) h2 h5 h6) (tS K h2 h4)
  have cur4 : bL.curW s4 = RT :=
    (n4 layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD])).trans cur
  have act4 : bL.actionW s4 = 0#u64 :=
    (n4 layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION])).trans act
  have csc4 : bL.cscW s4 = bL.cscW s :=
    n4 layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have sc4 : bL.mem s4 (scA RT) = bL.cscW s := by
    rw [hcsc, ← hsc]
    exact t4 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have rm4 : bL.mem s4 (maxA (bL.cscW s)) = bL.mem s (maxA (bL.cscW s)) := off4 _ mxa kwS mS
  have q4 : SCq bst s4 (H1).omega (bL.cscW s) ((H1).scBits (bL.cscW s)) :=
    Fl4ProofsA64.P2.SCq.agree' F.q fun b hb hin => by
      have bv : (bL.cscW s).val ≤ b.val ∧ b.val < (bL.cscW s).val + 128 := by
        unfold InSC at hin; rw [hz] at hin; omega
      refine off4 b hb (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hcs, hin⟩)))) fun e => ?_
      rw [e, stA_eq, wa_valm, vRT, hcsc, vSC] at bv
      simp at bv
  have c0 : bL.cscW s ≠ 0#u64 := by
    rw [hcsc]
    intro e
    have := congrArg UScalar.val e
    rw [vSC] at this
    simp at this
  -- `set_thread_state` at the two ends
  have rs2 : sched.set_thread_state bst s RT sched.TS_RESTART = ok s2 := by
    have n2 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
        bL.mem s2 (bL.nodeAt s2 (bL.cpu s2) o) = bL.mem s (bL.nodeAt s (bL.cpu s) o) := fun o ho h8 => by
      rw [k2.2, nodeAt_of_ksb k2.1]; exact off2 _ (nodeAt_aligned np ho h8) (nS o ho)
    refine sched.set_thread_state.curRun (c := bL.cscW s)
      ((n2 layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans cur)
      ((n2 layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans act)
      (Or.inr rfl) (LawfulStore.mem_wr_on aS) ?_ c0 ?_ ?_
    · rw [hcsc, ← hsc]
      exact off2 _ (field_aligned (K := 3464#u64) ht (by simp) (by simp)) (tS 3464#u64 (by simp) (by simp))
    · change bL.mem s2 (maxA (bL.cscW s)) ≠ 0#u64
      rw [off2 _ mxa mS]; exact F.act
    · change bL.mem s2 (inqA RT) &&& _ = _
      rw [off2 (inqA RT) (field_aligned (K := 3592#u64) ht (by simp) (by simp)) (tS 3592#u64 (by simp) (by simp)),
        inq0]; simp
  have rs4 : sched.set_thread_state bst s3 RT sched.TS_RUNNING = ok s4 := by
    refine sched.set_thread_state.curRun (c := bL.cscW s) cur4 act4 (Or.inl rfl) st4 sc4 c0 ?_ ?_
    · change bL.mem s4 (maxA (bL.cscW s)) ≠ 0#u64
      rw [rm4]; exact F.act
    · have : bL.mem s4 (inqA RT) = 0#u64 :=
        (t4 3592#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans inq0
      change bL.mem s4 (inqA RT) &&& _ = _
      rw [this]; simp
  -- the decode
  have dec : ∀ (a1 : WA) (blk : Bool), syscall.decode_invocation bst AR1 s a1 24#u64 5#u64 SL2 RC blk false false false
      (bwv IPb) witExtra = ok (.Ok (), s3, a1) := fun a1 blk => by
    obtain ⟨x2, x3, h2, h3, h4⟩ := wit_decodeEq (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) U AR1 a1 blk
      false false
    rw [← hs] at h2 h4
    rw [rs2] at h2
    obtain rfl := ok_inj_ff h2
    rw [ic] at h3
    obtain rfl := ok_inj_ff h3
    exact h4
  have ct : sched.cur_thread bst s = ok RT := by rw [cur_thread_ok, cur]
  have mi : msg.msg_info bst s RT = ok { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } :=
    by rw [hs]; exact wit_msgInfo
  have lk : cspace.lookup_slot bst s RT 2#u64 = ok (.Ok { slot := SL2, bits_left := 0#u64 }) := by
    rw [hs]; exact wit_lookupSlot (cptr := 2#u64) (by simp) (slot := SL2) (by rw [sl2v]; simp)
  have cp : obj.Slot.cap bst SL2 s = ok RC := by rw [capA_eq, hs, sl2_cap]
  have hi : ∀ (a1 : WA) (blk : Bool),
      syscall.handle_invocation bst AR1 s a1 false blk false false 2#u64 = ok (.Ok (), s4, a1) := fun a1 blk => by
    have buf : msg.lookup_ipc_buffer bst s false RT = ok (bwv IPb) := by rw [hs]; exact wit_ipcBuffer
    have ex : ipc.lookup_extra_caps bst s RT (bwv IPb)
        { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } = ok (.Ok witExtra) := by
      rw [hs]; exact wit_extraCaps U
    have bne : (bwv IPb) ≠ 0#u64 := fun e => by
      have := congrArg UScalar.val e
      rw [vIP] at this
      simp at this
    have state : obj.Tcb.state bst RT s3 = ok sched.TS_RESTART := by
      rw [eq_of_spec_fd (obj.Tcb.state.spec (L := bL) s3 RT)]
      refine congrArg ok ?_
      change bL.mem s3 (stA RT) = _
      exact (w3.2.2 _ aS (kwn _ aS kS)).trans (LawfulStore.mem_wr_on aS)
    unfold syscall.handle_invocation
    rw [ct, bind_ok, mi, bind_ok, lk, bind_ok]
    try simp only
    rw [cp, bind_ok, buf, bind_ok, ex, bind_ok]
    try simp only
    rw [if_pos (by simp [msg.N_MSG_REGISTERS]), if_neg bne, bind_ok]
    try simp only
    rw [dec a1 blk, bind_ok]
    simp [state, rs4]
  have creg : obj.Tcb.reg bst RT s layout.reg.CAP = ok 2#u64 := by
    have h' := s2_cap_two (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [← hs, cur] at h'
    exact h'
  have rep : obj.Tcb.reg bst RT s layout.reg.REPLY = ok (bL.mem s (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add RT layout.tcb.REGS) (core.num.U64.wrapping_mul layout.reg.REPLY 8#u64))) := by
    unfold obj.Tcb.reg; simp only [lift, bind_ok, bL.read_eq]
  -- the exit
  refine ⟨r, mt, sl, uw, a, E, dcap, fun number hn => ?_⟩
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [cur, st0]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre := s2_sendC_pre (r := r) (mt := mt) (sl := sl) (uw := uw) O U hsl hr a ha
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.copy) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have dsp : ∃ blk : Bool, syscall.dispatch_syscall bst AR1 s a1 number = ok (s4, a1) := by
    rcases hn with rfl | rfl
    · refine ⟨false, ?_⟩
      unfold syscall.dispatch_syscall
      rw [ct, bind_ok, creg, bind_ok, rep, bind_ok, if_neg (by simp [fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysSend]),
        if_pos rfl, hi a1 false, bind_ok]
      simp only [uncurry_apply_pair, syscall.after_invocation, bind_ok]
    · refine ⟨true, ?_⟩
      unfold syscall.dispatch_syscall
      rw [ct, bind_ok, creg, bind_ok, rep, bind_ok, if_pos rfl, hi a1 true, bind_ok]
      simp only [uncurry_apply_pair, syscall.after_invocation, bind_ok]
  obtain ⟨blk, dsp⟩ := dsp
  have pre : syscall.syscall bst AR1 s a number false =
      (do let (s5, a3) ← syscall.finish bst AR1 s4 a1; ok (false, s5, a3)) := by
    have fid := wit_faultIP_id (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [show witSc WitMsg.copy r wNow mt sl uw = s from hs.symm, cur] at fid
    have hfl : bL.mem s (core.num.U64.wrapping_add RT 3456#u64) = 0#u64 :=
      s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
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
      S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra SL2 s a number := by
    rcases hn with rfl | rfl
    · exact S1aEntryOK.sendC (blk := false) (Or.inr ⟨rfl, rfl⟩) nvm hpre
    · exact S1aEntryOK.sendC (blk := true) (Or.inl ⟨rfl, rfl⟩) nvm hpre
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
  -- `finish` from the state after the three writes
  have zr : ∀ (K : U64) (n : Nat), K.val = n → n < 4288 → NZ n → n ≠ 16 → n ≠ 0 → n ≠ 24 → n ≠ 88 → n % 8 = 0 →
      bL.mem s4 (bL.nodeAt s4 (bL.cpu s4) K) = 0#u64 := fun K n hk hK hz' h16 h0 h24 h88 h8 => by
    rw [n4 K (by omega) (by omega) (by omega)]
    have h1 := nz1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (c := 0#u64) (by simp [bootCs])
      (K := K) hk hK hz' h16
    have h2 := node_keep (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      (c := 0#u64) (o := K) (by simp) (by omega) (fun _ => by omega)
    rw [show bL.cpu s = 0#u64 from cpu2, hs, nodeAt21]
    exact h2.trans h1
  have F4 : SwOK bst (H1).tcbs (bootCs 1) (H1).omega (fun _ => True) (fun _ => True) s4 (bL.cscW s)
      ((H1).scBits (bL.cscW s)) :=
    { tp := F.tp, cpu := by rw [k4.2]; exact F.cpu, np := by rw [k4.2]; exact F.np.ksb k4.1,
      om := fun b hb => (F.om b hb).ksb k4.1, cT := by rw [cur4]; exact hcT, csc := csc4,
      i := by rw [cur4]; exact sc4, q := q4, act := by change bL.mem s4 (maxA _) ≠ _; rw [rm4]; exact F.act,
      acc := F.acc, nd := fun _ _ _ => ⟨trivial, trivial⟩, sc := trivial, dt := trivial, td := fun _ => trivial,
      rs := fun _ => ⟨trivial, trivial, trivial, trivial⟩, -- audit:anon-ok conjunction R ∧ RdHead, not SwOK
      rh := fun h0 => absurd (zr layout.node.RELEASE_HEAD 64 (by simp [layout.node.RELEASE_HEAD]) (by omega)
        (by unfold NZ; decide) (by omega) (by omega) (by omega) (by omega) (by omega)) h0 }
  have w := syscall.finish.resumeW (st := bst) (ar := AR1) Wit2.ar1_total F4
    (by rw [act4]; unfold sched.ACTION_RESUME_CURRENT; rfl)
    (zr layout.node.TIMER_MIN 112 (by simp [layout.node.TIMER_MIN]) (by omega) (by unfold NZ; decide)
      (by omega) (by omega) (by omega) (by omega) (by omega))
    (zr layout.node.RELEASE_HEAD 64 (by simp [layout.node.RELEASE_HEAD]) (by omega) (by unfold NZ; decide)
      (by omega) (by omega) (by omega) (by omega) (by omega))
    (by rw [cur4, yieldA, t4 3472#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          word 3472#u64 (by simp) (by simp) (by simp)]; simp [rtW])
    (by rw [cur4]; exact st4) hfin
  refine ⟨y', s3, a1, a3, blk, dec a1 blk, e0, hexit, (F4.curM w).trans cur4, ?_, ?_⟩
  · rw [stA_eq]
    exact (F4.tcbM w hcT (K := 3328#u64) (by simp) (by simp)).trans (by rw [← stA_eq]; exact st4)
  -- slot 1000
  have off : ∀ b, Aligned b → InOS (w1OS KB IB 1) b → bL.mem y' b = bL.mem s3 b := fun b hb hin => by
    have e1 : bL.mem y' b = bL.mem s4 b := by
      refine w.2.2 b hb fun hsw => kwn b hb ?_ hin
      rcases hsw with ⟨o, ho, e⟩ | hsc'
      · refine Or.inr (Or.inl ⟨_, q.cur, o, ho.lt.1, by unfold SwNode at ho; omega, ?_⟩)
        rw [e, k4.2, nodeAt_of_ksb k4.1]
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hcs, hsc'⟩)))
    exact e1.trans (LawfulStore.mem_wr_off aS hb (dS b hin))
  have w0 := off SLd (hO.al0 dOS) ⟨_, dOS, le_refl _, by omega⟩
  have a8 := hO.al dOS (k := 8#u64) (by simp) (by simp)
  have v8 : (core.num.U64.wrapping_add SLd 8#u64).val = (SLd).val + 8 := by
    rw [wv (hO.fit _ dOS) (by simp)]; simp
  have w8 := off (core.num.U64.wrapping_add SLd 8#u64) a8 ⟨_, dOS, by omega, by omega⟩
  have : capA bst y' SLd = capA bst s3 SLd := by unfold capA; rw [w0, w8]
  exact this.trans d3

end

end Fl4ProofsA64.P3.Wit

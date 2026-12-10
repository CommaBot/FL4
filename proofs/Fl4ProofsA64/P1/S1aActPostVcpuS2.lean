import Fl4ProofsA64.P1.S1aActFaultS2
import Fl4ProofsA64.P1.S1aActNsS2
import Fl4ProofsA64.P1.S1aActUnkX

/-!
P1 (aarch64, Wave 34 slot 5): **the vCPU-fault entry at `S2` takes the fault branch** (`s2_ns_closed` of `S1aActNsS2` states only an
`S1aExitState`). The Rust entry does not look at a VCPU: it writes `FAULT_IP := NEXT_IP` and delivers `VcpuFault` to the current thread.

* **`null_fault_finish`**: from any chain state over `w1H` whose root thread is runnable with a `Null` fault handler (all other
  threads idle, no timeout set), `handle_fault` of the root thread followed by `finish` leaves the root thread `TS_INACTIVE`
  (the argument of `s2_fault_state`, stated for a start state other than `S2`).
* **`s2_vcpu_fault`**: **fault branch**, closed: for every `hsr`, `handle_vcpu_fault` from `S2` leaves the root thread
  **`TS_INACTIVE`** and the **idle thread current**, in an `S1aExitState`.

Premises: [P] `Wit2.OpaqueWA`. Closed to the exit state. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)

set_option maxHeartbeats 16000000 in
/-- **`handle_fault` with a `Null` handler, then `finish`** (module docstring). -/
theorem null_fault_finish {s : BS} {Ub Ac : Set U64} {Re bits KLv : U64 → Nat} {n : U64} {K : capability.Cap → Prop}
    {Ty : BS → Prop} (a : WA) (f : error.Fault)
    (D : S1aChainD bst AR1 H1 (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv
      Re bits KLv n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac K Ty s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (Pz : SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s extra slot)
    (hc : CanBlock bst (H1).tcbs Ac s RT) (running : bL.mem s (stA RT) = sched.TS_RUNNING)
    (hRV : RunVcpuInv bst (H1).tcbs s)
    (hnull : capA bst s (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hz : bL.mem s (runVcpuA RT) = 0#u64)
    (noTimer : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.TIMER_MIN) = 0#u64)
    (idle : ∀ y ∈ (H1).tcbs, y ≠ RT → bL.mem s (stA y) = 7#u64) :
    faults.handle_fault bst AR1 s a RT f ⦃ s3 a3 =>
      syscall.finish bst AR1 s3 a3 ⦃ s4 _ => bL.mem s4 (stA RT) = sched.TS_INACTIVE ⦄ ⦄ := by
  have ht : RT ∈ (H1).tcbs := w1_rtT
  have chain := faults.handle_fault.chainDK Wit2.ar1_total a RT f D Pz hc
    (by rw [running]; simp [sched.TS_RUNNING, sched.TS_INACTIVE]) hRV
  have rv := faults.handle_fault.nullRv (ar := AR1) a RT f D.ch.blk ht hRV hnull hz
  obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := id D.ch.blk
  have run : faults.handle_fault bst AR1 s a RT f ⦃ s3 _ =>
      bL.mem s3 (stA RT) = sched.TS_INACTIVE ∧ KeepT bst (H1).tcbs (bootCs 1) (H1).replies (H1).scs (H1).ntfns RT s s3 ⦄ := by
    have hs : obj.Tcb.slot RT layout.tcb.SLOT_FAULT_HANDLER = ok (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) := by
      simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
    unfold faults.handle_fault
    rw [hs, bind_ok, capA_eq, bind_ok]
    step with obj.Tcb.sc.spec as ⟨sci, esci⟩
    rw [hnull]
    unfold faults.send_fault_ipc
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (sched.set_thread_state.state s RT sched.TS_INACTIVE Q R q ht hX.1 hSg.sub) fun s3 h3 => ?_
    exact (WP.spec_ok _).2 h3
  obtain ⟨⟨s3, a3⟩, ev, h⟩ := fault_spec_exists (WP.spec_and (WP.spec_and chain rv) run)
  try simp only [WP.uncurry'_pair] at h
  obtain ⟨⟨⟨Ub3, -, D3, -⟩, rv3⟩, inactive, keep⟩ := h
  rw [ev, WP.spec_ok]
  try simp only [WP.uncurry'_pair]
  have timer : bL.mem s3 (bL.nodeAt s3 (bL.cpu s3) layout.node.TIMER_MIN) = 0#u64 := by
    have kept := keep.tnd (bL.cpu s) q.cur layout.node.TIMER_MIN
      (Or.inr (Or.inr timer_min_val))
    rw [keep.cpu, nodeAt_of_ksb keep.ksb, kept]
    exact noTimer
  refine WP.spec_mono (syscall.finish.keepSt Wit2.ar1_total a3 D3 rv3 timer (fun y hy => ?_)) ?_
  · by_cases root : y = RT
    · rw [root, inactive]; simp [sched.TS_INACTIVE, sched.TS_RESTART, sched.TS_RUNNING_VM]
    have other : bL.mem s3 (stA y) = bL.mem s (stA y) := by
      rw [stA_eq]
      exact keep.fld y hy 3328#u64 (by simp) (by simp) (by simp) (by simp) (fun e => absurd e root)
    rw [other, idle y hy root]
    simp [sched.TS_RESTART, sched.TS_RUNNING_VM]
  rintro ⟨s4, a4⟩ kept
  try simp only [WP.uncurry'_pair] at kept ⊢
  rw [kept RT ht]
  exact inactive

set_option maxHeartbeats 16000000 in
/-- **Fault branch, closed** (module docstring): a vCPU fault at `S2` leaves the root thread `TS_INACTIVE` and runs the idle
thread. -/
theorem s2_vcpu_fault (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      ∀ hsr : U64,
        syscall.handle_vcpu_fault bst AR1 (witS r wNow mt sl uw) a hsr ⦃ s' _ =>
          S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
            (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
            S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
          bL.mem s' (stA RT) = sched.TS_INACTIVE ∧ bL.curW s' = bL.idleW s' ∧ bL.curW s' ≠ RT ⦄ := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  refine ⟨r, 0#u64, sl, uw, a, E, fun hsr => ?_⟩
  have E' := E
  obtain ⟨⟨Ac, Ub, D⟩, -, -, hC, ni, -⟩ := E'
  set S2 : BS := witS r wNow 0#u64 sl uw with hS2
  have cur : bL.curW S2 = RT := curW2
  have ht : RT ∈ (H1).tcbs := w1_rtT
  have q := D.ch.blk.1.choose_spec.choose_spec
  have htA : TcbAddr RT := q.tcbs _ ht
  obtain ⟨⟨y, a'⟩, erun, hexit⟩ := spec_exists_u (syscall.handle_vcpu_fault.exit Wit2.ar1_total a hsr E
    (s2_tsPre (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha))
  simp only [WP.uncurry'_pair] at hexit
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.copy) (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha
  have hb' : syscall.budget_ok bst AR1 S2 a = ok (true, S2, a1) := hb
  obtain ⟨next, enext, -⟩ := spec_exists_u (P := fun _ => True)
    (WP.spec_mono (P0.obj.Tcb.reg.p0 bst RT S2 layout.reg.NEXT_IP bL.total) fun _ _ => trivial)
  have hfip : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
  obtain ⟨s3, e3, K, hK, es3⟩ := spec_exists_u (obj.Tcb.set_reg.wrK (st := bst) S2 RT layout.reg.FAULT_IP next htA hfip)
  have hKv : K.val = 528 := by rw [hK]; simp [layout.reg.FAULT_IP]
  have e3' : obj.Tcb.set_reg bst (bL.curW S2) S2 layout.reg.FAULT_IP next = ok s3 := by rw [cur]; exact e3
  -- the chain, `SysPlace` and the current-thread facts after the write
  have set0 := curreg_set.keep (st := bst) layout.reg.FAULT_IP next hfip D.ch.blk
  have chain := syscall.fault_ip_set.chainDK next D s2_sysPlace (P := fun _ => True)
    (WP.spec_mono set0 fun _ _ => trivial)
  rw [e3', WP.spec_ok] at set0 chain
  obtain ⟨ck, hRVk⟩ := set0
  obtain ⟨⟨Ub3, -, D3, -⟩, Pz3, -⟩ := chain
  have rv0 : RunVcpuInv bst (H1).tcbs S2 := fun z hz h0 => absurd (s2_runVcpu_zero hz) h0
  have C3 : CurRun bst s3 := hC.of_keep ck
  have ni3 : bL.idleW s3 ≠ bL.curW s3 := by rw [ck.1, ck.2.1]; exact ni
  have hc : CanBlock bst (H1).tcbs Ac s3 RT := by
    have := CanBlock.ofCur D3.ch.sys D3.ch.blk C3 ni3
    rwa [ck.1, cur] at this
  -- the words the write misses
  have vw : (wa RT K).val = RTb + 528 := by
    rw [field_val htA (by omega), hKv]; congr 1; try exact bwv_val (by norm_num)
  have aw : Aligned (wa RT K) := field_aligned htA (by omega) (by omega)
  have fld : ∀ z ∈ (H1).tcbs, ∀ F : U64, F.val < 4096 → F.val % 8 = 0 → F.val ≠ 528 →
      bL.mem s3 (wa z F) = bL.mem S2 (wa z F) := fun z hz F h1 h8 hne => by
    rw [es3]
    exact bL.mem_wr_ne aw (field_aligned (q.tcbs _ hz) h1 h8)
      (fun e => field_ne (K2 := F) htA (q.tcbs _ hz) (by omega) h1 (fun _ => by omega) (UScalar.eq_of_val_eq e))
  have running : bL.mem s3 (stA RT) = sched.TS_RUNNING := by
    rw [stA_eq, fld RT ht 3328#u64 (by simp) (by simp) (by simp), ← stA_eq]
    exact s2_rt_running
  have hz3 : bL.mem s3 (runVcpuA RT) = 0#u64 := by
    show bL.mem s3 (wa RT 3672#u64) = 0#u64
    rw [fld RT ht 3672#u64 (by simp) (by simp) (by simp)]
    exact s2_runVcpu_zero ht
  have idle : ∀ z ∈ (H1).tcbs, z ≠ RT → bL.mem s3 (stA z) = 7#u64 := fun z hz ne => by
    rw [stA_eq, fld z hz 3328#u64 (by simp) (by simp) (by simp), ← stA_eq]
    rcases m1_st (r := r) (now := wNow) (mt := 0#u64) (sl := sl) (uw := uw) lay1 hz with ⟨-, h7⟩ | ⟨e, -⟩
    · exact (stA2 hz).trans h7
    · exact absurd e ne
  have noTimer : bL.mem s3 (bL.nodeAt s3 (bL.cpu s3) layout.node.TIMER_MIN) = 0#u64 := by
    have hN : NodePlaced bst (H1).tcbs S2 (bL.cpu S2) := q.nodes _ q.cur
    have hlt : layout.node.TIMER_MIN.val < 4288 := by rw [timer_min_val]; omega
    rw [es3, bL.cpu_wr, nodeAt_wr, bL.mem_wr_ne aw (nodeAt_aligned hN hlt (by rw [timer_min_val]))
      (fun e => node_ne_field hN hlt ht htA (by omega) (UScalar.eq_of_val_eq e).symm)]
    exact s2_noTimer
  have hnull : capA bst s3 (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
    have h : capA bst S2 (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
      have := wit_faultCap (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := 0#u64) (sl := sl) (uw := uw)
      rw [curW2] at this
      exact this
    have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
    have v0 : (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER).val = RTb + 96 := by
      rw [slotIdx_valG (by rw [vRT, h3]; omega), vRT, h3]
    have v1 : (wa (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) 8#u64).val = RTb + 104 := by
      rw [wa_valm, v0]
      exact Nat.mod_eq_of_lt (by simp)
    have a0 : Aligned (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) := by unfold Aligned; rw [v0]; try decide
    have a1 : Aligned (wa (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) 8#u64) := by unfold Aligned; rw [v1]; try decide
    unfold capA at h ⊢
    rw [es3, bL.mem_wr_ne aw a0 (by rw [vw, v0]; omega), bL.mem_wr_ne aw a1 (by rw [vw, v1]; omega)]
    exact h
  have ff := null_fault_finish a1 (error.Fault.VcpuFault hsr) D3 Pz3 hc running (hRVk rv0) hnull hz3 noTimer idle
  have e := erun
  unfold syscall.handle_vcpu_fault at e
  rw [hb', bind_ok] at e
  simp only [uncurry_apply_pair, if_true] at e
  obtain ⟨⟨s5, a5⟩, hin, hfin⟩ := bind_eq_ok e
  rw [cur_thread_ok, cur, bind_ok, enext, bind_ok, e3, bind_ok] at hin
  rw [hin, WP.spec_ok] at ff
  simp only [uncurry_apply_pair, WP.uncurry'_pair] at ff hfin
  rw [hfin, WP.spec_ok] at ff
  simp only [WP.uncurry'_pair] at ff
  rw [erun, WP.spec_ok]
  simp only [WP.uncurry'_pair]
  exact ⟨hexit, ff, s2_exit_idle hexit ff⟩

end

end Fl4ProofsA64.P3.Wit

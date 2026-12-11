import Fl4ProofsA64.P1.S1aActFaultFin
import Fl4ProofsA64.P1.S1aActRecvS2W31
import Fl4ProofsA64.P1.S1aEntryW22S4Flt
import Fl4ProofsA64.P3.A64Wit2EntryA
import Fl4ProofsA64.P3.A64WitTopA
import Fl4ProofsA64.P1.S1aActFaultX
import Fl4ProofsA64.P1.S1aSysPlaceCp2

/-!
P1 (aarch64, Wave 33 slot 4, fault line 2): **what the `S2` witnesses that go through a fault actually do.** Every theorem here is about an **error / fault branch**.

* **`s2_fault_finish`**: from `S2` (any message), `handle_fault` of the root thread (its fault-handler slot is `Null`) followed by `finish` leaves the root thread `TS_INACTIVE`.
* **`s2_exit_idle`**: an exit state over `w1H` whose root thread is `TS_INACTIVE` has the idle thread current.
* **`s2_recv_fault`** (the run of `s2_recv_closed`): `Recv` from `S2` looks up cptr `2`, finds the **root CNode cap**, takes `cap_fault_recv`; with no fault handler the root thread ends **`TS_INACTIVE`** and the **idle thread is current**. Nothing is received.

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
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witSc c0 r now mt sl uw

/-- No timeout is set at `S2`: core 0's `TIMER_MIN` is `0`. -/
theorem s2_noTimer : bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) layout.node.TIMER_MIN) = 0#u64 := by
  have off : layout.node.TIMER_MIN.val = 112 := timer_min_val
  have n21 : bL.nodeAt S2 (bL.cpu S2) layout.node.TIMER_MIN = bL.nodeAt S1 0#u64 layout.node.TIMER_MIN := rfl
  rw [n21, node_keep (by simp) (by rw [off]; omega) (fun _ => by rw [off]; omega),
    w1_node lay1 (c := 0#u64) (K := layout.node.TIMER_MIN) (by simp) (by rw [off]; omega) (by rw [off]; omega)]
  have v : (bL.nodeAt (bootS KB IB 1 r now mt) 0#u64 layout.node.TIMER_MIN).val = (KB : U64).val + 223600 := by
    have h := nodeAt_bv (r := r) (now := now) (mt := mt) lay1.w0 (c := 0#u64) (o := layout.node.TIMER_MIN)
      (by simp) (by rw [off]; omega)
    rw [h, off]
    simp
  refine (bootS_mem lay1.w0 _).trans ?_
  show bootM KB IB 1 r now mt (bL.nodeAt (bootS KB IB 1 r now mt) 0#u64 layout.node.TIMER_MIN) = 0#u64
  rw [bootM_ks lay1.w0.kbw (o := 223600) (by omega) v]
  simp [ksW, nodeW]

set_option maxHeartbeats 8000000 in
/-- **Fault branch**: the state after `handle_fault` of the root thread at `S2` (no fault handler): the chain, `RunVcpuInv`, no timeout, every thread `TS_INACTIVE`
or idle (`7`), the root `TS_INACTIVE`, `SysPlace`, and `SchedAct` if `S2` has it. -/
theorem s2_fault_state (a : WA) (f : error.Fault) :
    faults.handle_fault bst AR1 S2 a RT f ⦃ s3 _ =>
      (∃ (Ty : BS → Prop) (Ub : Set U64), S1aChainD bst AR1 H1 (bootCs 1) (w1OS KB IB 1) ∅ w1Ub Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192) (H1).scs S2Q Ty s3) ∧
      RunVcpuInv bst (H1).tcbs s3 ∧ bL.mem s3 (bL.nodeAt s3 (bL.cpu s3) layout.node.TIMER_MIN) = 0#u64 ∧
      (∀ y ∈ (H1).tcbs, bL.mem s3 (stA y) = sched.TS_INACTIVE ∨ bL.mem s3 (stA y) = 7#u64) ∧
      bL.mem s3 (stA RT) = sched.TS_INACTIVE ∧
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s3
        (Aeneas.Std.Array.repeat 3#usize (0#u64 : obj.Slot)) (bwv RRb) ∧
      (SchedAct bst S2 → SchedAct bst s3) ⦄ := by
  obtain ⟨Ub', -, D⟩ := s2_chainAR1 (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have hz : ∀ y ∈ (H1).tcbs, bL.mem S2 (runVcpuA y) = 0#u64 := fun y hy => s2c_runVcpu_zero hy
  have hRV : RunVcpuInv bst (H1).tcbs S2 := fun y hy h0 => absurd (hz y hy) h0
  have ht : RT ∈ (H1).tcbs := w1_rtT
  have running : bL.mem S2 (stA RT) = sched.TS_RUNNING := s2c_rt_running
  have Pz := s2c_sysPlace (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    (extra := Aeneas.Std.Array.repeat 3#usize (0#u64 : obj.Slot)) (slot := bwv RRb)
    (fun x hx hne => absurd (by simpa [Aeneas.Std.Array.repeat] using hx) hne) rr_slot0
    (rr_capSlotW lay1 (i := 0) (by norm_num) (by rw [vRR]))
  have hnull : capA bst S2 (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
    have := wit_faultCap (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)
    rwa [curW2] at this
  have chain := faults.handle_fault.chainDK Wit2.ar1_total a RT f D Pz
    (s2c_canBlock (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw))
    (by rw [running]; simp [sched.TS_RUNNING, sched.TS_INACTIVE]) hRV
  have rv := faults.handle_fault.nullRv (ar := AR1) a RT f D.ch.blk ht hRV hnull (hz _ ht)
  obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := id D.ch.blk
  -- the run is `set_thread_state RT Inactive`
  have run : faults.handle_fault bst AR1 S2 a RT f ⦃ s3 _ =>
      bL.mem s3 (stA RT) = sched.TS_INACTIVE ∧ KeepT bst (H1).tcbs (bootCs 1) (H1).replies (H1).scs (H1).ntfns RT S2 s3 ⦄ := by
    have hs : obj.Tcb.slot RT layout.tcb.SLOT_FAULT_HANDLER = ok (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) := by
      simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
    unfold faults.handle_fault
    rw [hs, bind_ok, capA_eq, bind_ok]
    step with obj.Tcb.sc.spec as ⟨sci, esci⟩
    rw [hnull]
    unfold faults.send_fault_ipc
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (sched.set_thread_state.state S2 RT sched.TS_INACTIVE Q R q ht hX.1 hSg.sub) fun s3 h3 => ?_
    exact (WP.spec_ok _).2 h3
  have place : faults.handle_fault bst AR1 S2 a RT f ⦃ s3 _ =>
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s3
        (Aeneas.Std.Array.repeat 3#usize (0#u64 : obj.Slot)) (bwv RRb) ⦄ := by
    have hs : obj.Tcb.slot RT layout.tcb.SLOT_FAULT_HANDLER = ok (slotIdx RT layout.tcb.SLOT_FAULT_HANDLER) := by
      simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
    unfold faults.handle_fault
    rw [hs, bind_ok, capA_eq, bind_ok]
    step with obj.Tcb.sc.spec as ⟨sci, esci⟩
    rw [hnull]
    unfold faults.send_fault_ipc
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (sched.set_thread_state.sysPlace q Pz ht sched.TS_INACTIVE) fun s3 h3 => ?_
    exact (WP.spec_ok _).2 h3
  have act : SchedAct bst S2 → faults.handle_fault bst AR1 S2 a RT f ⦃ s3 _ => SchedAct bst s3 ⦄ := fun hs =>
    WP.spec_mono (faults.handle_fault.schedRvXW Wit2.ar1_total a RT f Pz (RpWV.start D.ch.sys D.ch.sym D.ch.blk).1 D.I D.ch.hks
      (s2c_canBlock (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)) hRV
      (by rw [running]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]) hs (fun _ => curW2)) fun _ h => h.1
  have all := WP.spec_and (WP.spec_and (WP.spec_and chain rv) run) place
  obtain ⟨⟨s3, a3⟩, ev, h⟩ := fault_spec_exists all
  try simp only [WP.uncurry'_pair] at h
  obtain ⟨⟨⟨⟨Ub3, -, D3, -⟩, rv3⟩, inactive, keep⟩, place3⟩ := h
  rw [ev, WP.spec_ok]
  try simp only [WP.uncurry'_pair]
  have timer : bL.mem s3 (bL.nodeAt s3 (bL.cpu s3) layout.node.TIMER_MIN) = 0#u64 := by
    have kept := keep.tnd (bL.cpu S2) (show (0#u64 : U64) ∈ bootCs 1 from lay1.w0.nc0) layout.node.TIMER_MIN
      (Or.inr (Or.inr timer_min_val))
    rw [keep.cpu, nodeAt_of_ksb keep.ksb, kept]
    exact s2_noTimer
  have states : ∀ y ∈ (H1).tcbs, bL.mem s3 (stA y) = sched.TS_INACTIVE ∨ bL.mem s3 (stA y) = 7#u64 := by
    intro y hy
    by_cases root : y = RT
    · rw [root]; exact Or.inl inactive
    have other : bL.mem s3 (stA y) = bL.mem S2 (stA y) := by
      rw [stA_eq]
      exact keep.fld y hy 3328#u64 (by simp) (by simp) (by simp) (by simp) (fun e => absurd e root)
    rcases m1_st (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 hy with ⟨-, idle⟩ | ⟨e, -⟩
    · exact Or.inr (by rw [other, stA2 hy]; exact idle)
    · exact absurd e root
  refine ⟨⟨_, _, D3⟩, rv3, timer, states, inactive, place3, fun hs => ?_⟩
  have h := act hs
  rw [ev] at h
  simpa only [WP.spec_ok, WP.uncurry'_pair] using h

/-- **Fault branch**: `handle_fault` of the root thread at `S2` (no fault handler), then `finish`: the root thread is `TS_INACTIVE`. -/
theorem s2_fault_finish (a : WA) (f : error.Fault) :
    faults.handle_fault bst AR1 S2 a RT f ⦃ s3 a3 =>
      syscall.finish bst AR1 s3 a3 ⦃ s4 _ => bL.mem s4 (stA RT) = sched.TS_INACTIVE ⦄ ⦄ := by
  refine WP.spec_mono (s2_fault_state (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) a f) ?_
  rintro ⟨s3, a3⟩ h
  try simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨_, _, D3⟩, rv3, timer, states, inactive, -, -⟩ := h
  have ht : RT ∈ (H1).tcbs := w1_rtT
  refine WP.spec_mono (syscall.finish.keepSt Wit2.ar1_total a3 D3 rv3 timer (fun y hy => ?_)) ?_
  · rcases states y hy with e | e <;> rw [e] <;>
      simp [sched.TS_INACTIVE, sched.TS_RESTART, sched.TS_RUNNING_VM]
  rintro ⟨s4, a4⟩ kept
  try simp only [WP.uncurry'_pair] at kept ⊢
  rw [kept RT ht]
  exact inactive

/-- **An exit state over `w1H` with the root thread `TS_INACTIVE` runs the idle thread.** -/
theorem s2_exit_idle {Vc Uq Pt Pp Tb Hr Te Kt U : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}
    {K : capability.Cap → Prop} {Ty : BS → Prop} {s : BS}
    (E : S1aExitState bst AR1 H1 (bootCs 1) (w1OS KB IB 1) Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n
      (IB : U64).val ((IB : U64).val + 1 * 8192) K Ty s)
    (inactive : bL.mem s (stA RT) = sched.TS_INACTIVE) : bL.curW s = bL.idleW s ∧ bL.curW s ≠ RT := by
  obtain ⟨⟨Ac, Ub, D⟩, -, -, hC, -⟩ := E
  have q := D.ch.blk.1.choose_spec.choose_spec
  have idleIn := D.ch.sys.ly.idleIn
  have rtv : (RT).val = RTb := bwv_val (by norm_num)
  have iv := ibv
  have idleNotRt : bL.idleW s ≠ RT := fun e => by
    rw [e, rtv] at idleIn
    omega
  have curNotRt : bL.curW s ≠ RT := fun e => by
    have run := hC.run (by rw [e]; exact idleNotRt)
    rw [e, inactive] at run
    simp [Runnable, sched.TS_INACTIVE, sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM] at run
  have idleVal : ∀ y ∈ (H1).tcbs, y ≠ RT → y.val = (IB : U64).val := fun y hy ne => by
    rcases w1H_tcbs lay1 hy with ⟨c, hc, e⟩ | h
    · have : c = 0 := by omega
      omega
    · exact absurd (rtEq h) ne
  refine ⟨UScalar.eq_of_val_eq ?_, curNotRt⟩
  have curT : bL.curW s ∈ (H1).tcbs := q.curT
  have idleT : bL.idleW s ∈ (H1).tcbs := q.idleT
  rw [idleVal _ curT curNotRt, idleVal _ idleT idleNotRt]

set_option maxHeartbeats 16000000 in
/-- **Fault branch**: at `S2` the `Recv` entry is `handle_fault` of the root thread (the receive cap word names a CNode cap), then `finish`. -/
theorem s2_recv_shape (O : Wit2.OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.copy wNow mt sl uw).machineState) :
    ∃ a1 : WA,
      syscall.handle_recv bst AR1 (witS r wNow mt sl uw) a1 true true =
        faults.handle_fault bst AR1 (witS r wNow mt sl uw) a1 RT
          (error.Fault.Cap 2#u64 true (error.LookupFault.MissingCapability 0#u64)) ∧
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysRecv false =
        (do
          let (s3, a2) ← faults.handle_fault bst AR1 (witS r wNow mt sl uw) a1 RT
            (error.Fault.Cap 2#u64 true (error.LookupFault.MissingCapability 0#u64))
          let (s4, a3) ← syscall.finish bst AR1 s3 a2
          ok (false, s4, a3)) := by
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  -- `handle_recv` is the fault
  have recv : syscall.handle_recv bst AR1 (witS r wNow mt sl uw) a1 true true =
      faults.handle_fault bst AR1 (witS r wNow mt sl uw) a1 RT
        (error.Fault.Cap 2#u64 true (error.LookupFault.MissingCapability 0#u64)) := by
    have ct : bL.curW (witS r wNow mt sl uw) = RT := curW2
    have reg : obj.Tcb.reg bst RT (witS r wNow mt sl uw) layout.reg.CAP = ok 2#u64 := by
      rw [tcb_reg_eqA, wit_capWord]
    have slot : cspace.lookup_slot bst (witS r wNow mt sl uw) RT 2#u64 =
        ok (.Ok { slot := bwv (RRb + 64), bits_left := 0#u64 }) :=
      wit_lookupSlot (c0 := WitMsg.copy) (cptr := 2#u64) (by simp) (slot := bwv (RRb + 64))
        (by rw [bwv_val (by omega)]; simp)
    have cap : obj.Slot.cap bst (bwv (RRb + 64)) (witS r wNow mt sl uw) = ok RC := by
      rw [capA_eq, sl2_cap (c0 := WitMsg.copy)]
    unfold syscall.handle_recv
    rw [cur_thread_ok, ct, bind_ok, reg, bind_ok]
    unfold cspace.lookup_cap
    rw [slot, bind_ok]
    dsimp only
    rw [cap, bind_ok, bind_ok]
    dsimp only
    unfold syscall.cap_fault_recv
    rw [cur_thread_ok, ct, bind_ok]
  have shape : syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysRecv false =
      (do
        let (s3, a2) ← faults.handle_fault bst AR1 (witS r wNow mt sl uw) a1 RT
          (error.Fault.Cap 2#u64 true (error.LookupFault.MissingCapability 0#u64))
        let (s4, a3) ← syscall.finish bst AR1 s3 a2
        ok (false, s4, a3)) := by
    have fid := wit_faultIP_id (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    have flags := s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    have dispatch : syscall.dispatch_syscall bst AR1 (witS r wNow mt sl uw) a1 fl4_abi.syscall.SysRecv =
        syscall.handle_recv bst AR1 (witS r wNow mt sl uw) a1 true true := by
      unfold syscall.dispatch_syscall
      rw [cur_thread_ok, bind_ok]
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
        tcb_reg_eqA]
    unfold syscall.syscall
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok]
    rw [ut_set_regA, bind_ok, fid, flags_ok, bind_ok, curW2, flags]
    have trap : (((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) != 0#u64) = false := by
      have : (0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS = 0#u64 := by
        apply UScalar.eq_of_val_eq; simp
      rw [this]; rfl
    have low : ¬ fl4_abi.syscall.SysRecv < fl4_abi.syscall.SYSCALL_MIN := by
      simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SYSCALL_MIN]
    have high : ¬ fl4_abi.syscall.SysRecv > fl4_abi.syscall.SYSCALL_MAX := by
      simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SYSCALL_MAX]
    simp only [trap, Bool.false_eq_true, ↓reduceIte, ite_eq_right low, ite_eq_right high, hb, bind_ok,
      uncurry_apply_pair, dispatch, recv]
  exact ⟨a1, recv, shape⟩

set_option maxHeartbeats 16000000 in
/-- **Fault branch, closed**: `Recv` from `S2` finds a CNode cap, faults with no handler; the root thread ends `TS_INACTIVE` and the idle thread is current. -/
theorem s2_recv_fault (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a a1 : WA),
      S1aEntryState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
        (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
        S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) witExtra (bwv (RRb + 64)) (witS r wNow mt sl uw) ∧
      syscall.handle_recv bst AR1 (witS r wNow mt sl uw) a1 true true =
        faults.handle_fault bst AR1 (witS r wNow mt sl uw) a1 RT
          (error.Fault.Cap 2#u64 true (error.LookupFault.MissingCapability 0#u64)) ∧
      ∃ (s' : BS) (a' : WA),
        syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysRecv false = ok (false, s', a') ∧
        S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv
          (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64 (IB : U64).val ((IB : U64).val + 1 * 8192)
          S2Q (s2entK r mt sl uw (fun _ => 0) (fun _ => 0)) s' ∧
        bL.mem s' (stA RT) = sched.TS_INACTIVE ∧ bL.curW s' = bL.idleW s' ∧ bL.curW s' ≠ RT := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  -- the exit state (`s2_recv_closed`'s run)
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
  obtain ⟨a1, recv, shape⟩ := s2_recv_shape (mt := 0#u64) (uw := uw) O hsl hr a ha
  have faulted : syscall.syscall bst AR1 (witS r wNow 0#u64 sl uw) a fl4_abi.syscall.SysRecv false ⦃ b s' _ =>
      b = false ∧ bL.mem s' (stA RT) = sched.TS_INACTIVE ⦄ := by
    rw [shape]
    refine WP.spec_bind (s2_fault_finish (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := 0#u64) (sl := sl)
      (uw := uw) a1 _) ?_
    rintro ⟨s3, a2⟩ h3
    try simp only [WP.uncurry'_pair] at h3 ⊢
    refine WP.spec_bind h3 ?_
    rintro ⟨s4, a3⟩ h4
    exact (WP.spec_ok _).2 ⟨rfl, h4⟩
  obtain ⟨⟨b, s', a'⟩, ev, h⟩ := spec_exists_dut (WP.spec_and exit faulted)
  try simp only [WP.uncurry'_pair] at h
  obtain ⟨X, flag, I⟩ := h
  subst flag
  exact ⟨r, 0#u64, sl, uw, a, a1, E, recv, s', a', ev, X, I, s2_exit_idle X I⟩

end

end Fl4ProofsA64.P3.Wit

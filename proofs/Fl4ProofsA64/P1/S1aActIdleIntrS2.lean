import Fl4ProofsA64.P1.S1aActFaultS2
import Fl4ProofsA64.P1.S1aActRun2S2
import Fl4ProofsA64.P1.S1aActIdleExh
import Fl4ProofsA64.P1.S1aActYield
import Fl4ProofsA64.P1.S1aActYieldPlace
import Fl4ProofsA64.P1.S1aActEntNS
import Fl4ProofsA64.P1.S1aActUnkX

/-!
P1 (aarch64, Wave 33 slot 4, idle-interrupt line): **an interrupt taken while the idle thread runs, on a concrete run from `S2`.**

The first entry is the `Recv` of `s2_recv_fault`: a **fault branch** (cap fault, no handler), which leaves the root thread `TS_INACTIVE` and the idle thread current.
The second entry is an interrupt entry from that state.

* **`syscall.finish.cscCur`**: when nothing is to be resumed and no timeout is set, `finish` ends with the current SC equal to the current thread's SC.
* **`s2_recv_then_intr`**: the two-entry `S1aRunK`. At the second entry `idle = cur`, and after `update_timestamp` the idle thread is not runnable and the current SC is its SC (`IdleSk`).

Which constructor closes the run is a case split on the actual `update_timestamp` result: `intrExit` if `BudgetSuff`, `intrExhIdleExit` if not
(`intrExhExit` is excluded: `idle = cur`). The split is not decided here: nothing proved about the first entry's exit arch state fixes its clock.

Premises: [P] `Wit2.OpaqueWA` (the witness), [P] `P0.ArchTotal` (`cscCur`); `cscCur` takes the chain, [J] `RunVcpuInv` and `SchedAct`. No `[S]`/`[W]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 8000000 in
/-- **`finish` ends with `CUR_SC` = the current thread's SC** when no thread is to be resumed and no timeout is set. -/
theorem syscall.finish.cscCur (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s) (hRV : RunVcpuInv st H.tcbs s)
    (noTimer : L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) = 0#u64)
    (hst : ∀ y ∈ H.tcbs, L.mem s (stA y) ≠ sched.TS_RESTART ∧ L.mem s (stA y) ≠ sched.TS_RUNNING_VM)
    (hs : SchedAct st s) :
    syscall.finish st ar s a ⦃ s' _ => L.cscW s' = L.mem s' (scA (L.curW s')) ⦄ := by
  have h := D.ch.blk
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  have fire : timer.fire st ar s a = ok (s, a) := timer_fire_none ar s a (Or.inl noTimer)
  have hfire : timer.fire st ar s a ⦃ s1 _ => Good st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 ⦄ := by
    rw [fire]; exact (WP.spec_ok _).2 ⟨⟨Q, Rq, q⟩, hB, hS, hX⟩
  obtain ⟨s2, e2, released, -⟩ := fault_spec_exists (sched.awaken_loop.sch s layout.WALK_FUEL Q Rq q hB hSg)
  have awake : sched.awaken st ar s a = ok (s2, a) := by
    unfold sched.awaken
    rw [fire]
    simp only [bind_ok, uncurry_apply_pair, e2]
  unfold syscall.finish
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.schedule.midF hA s a Q Rq q hB hS hX hfire)
    (sched.schedule.chainDK hA a D hRV))
    (sched.schedule.schedAct hA s a Q Rq q hB hS hX hfire hs fun h0 =>
      sched.awaken.schedAct' hA a h D.ch.sys.ly.h0 D.ch.sym D.ch.sys.vr hRV h0)) ?_
  rintro ⟨s3, a3⟩ ⟨⟨mid, chain⟩, act⟩
  try simp only [WP.uncurry'_pair] at mid chain act ⊢
  obtain ⟨-, -, -, -, -, -, csc, -, s1, a1, aw, states⟩ := mid
  obtain ⟨_, -, D3, -⟩ := chain
  have same : s1 = s2 := (Prod.mk.inj (ok_inj_ff (aw.symm.trans awake))).1
  have k3 : ∀ y ∈ H.tcbs, L.mem s3 (stA y) = L.mem s (stA y) := fun y hy => by
    rw [states y hy, same]
    exact released.fr.st y hy
  refine WP.spec_bind (WP.spec_and (sched.activate_thread.keepSt hA a3 D3.ch.blk
    (fun y hy => by rw [k3 y hy]; exact (hst y hy).1)) (sched.activate_thread.runK hA a3 D3.ch.blk act)) ?_
  rintro ⟨s4, a4⟩ ⟨⟨k4, -, h4⟩, run⟩
  step with sched.cur_thread.spec as ⟨t, et⟩
  have e : t = L.curW s4 := et
  subst e
  have hct : L.curW s4 ∈ H.tcbs := h4.1.choose_spec.choose_spec.curT
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  have ne : (i != sched.TS_RUNNING_VM) = true := by
    have : i ≠ sched.TS_RUNNING_VM := by rw [ei, k4 _ hct, k3 _ hct]; exact (hst _ hct).2
    simpa using this
  rw [ite_eq_left ne]
  obtain ⟨cur, -, cscK, scK, -⟩ := run
  refine (WP.spec_ok _).2 ?_
  show L.cscW s4 = L.mem s4 (scA (L.curW s4))
  rw [cscK, cur, scK]
  exact csc

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

set_option maxHeartbeats 16000000 in
/-- **Two entries from `S2`, the second an interrupt taken while idle runs.** First entry: `Recv`, **fault branch** (root ends `TS_INACTIVE`, idle current).
Second: for every `irq`, an interrupt entry from `s'`; `idle = cur` there and `IdleSk` holds after `update_timestamp`. The run closes by `intrExit` or
`intrExhIdleExit` according to `BudgetSuff` of the actual result (not decided here). -/
theorem s2_recv_then_intr (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a a' : WA) (s' : BS),
      syscall.syscall bst AR1 (witS r wNow mt sl uw) a fl4_abi.syscall.SysRecv false = ok (false, s', a') ∧
      S2Run r mt sl uw s' ∧ bL.mem s' (stA (bwv RTb)) = sched.TS_INACTIVE ∧
      bL.idleW s' = bL.curW s' ∧ bL.curW s' ≠ bwv RTb ∧
      ∃ (s1 : BS) (a1 : WA), sched.update_timestamp bst AR1 s' a' = ok (s1, a1) ∧
        bL.idleW s1 = bL.curW s1 ∧ IdleSk bst s1 ∧
        ∀ irq : U64, ∃ (s'' : BS) (a'' : WA),
          syscall.handle_interrupt_entry bst AR1 s' a' irq = ok (s'', a'') ∧ S2Run r mt sl uw s'' := by
  obtain ⟨sl, uw, hsl, -⟩ := witParams_ex
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨a, ha⟩ := wa_clock_ex (witSAc WitMsg.copy wNow 0#u64 sl uw).machineState
  have E := s2_entryState (r := r) (mt := 0#u64) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  obtain ⟨a1, -, shape⟩ := s2_recv_shape (mt := 0#u64) (uw := uw) O hsl hr a ha
  -- the state after `handle_fault`
  obtain ⟨⟨s3, a3⟩, e3, h3⟩ := fault_spec_exists (s2_fault_state (c0 := WitMsg.copy) (r := r) (now := wNow)
    (mt := 0#u64) (sl := sl) (uw := uw) a1 (error.Fault.Cap 2#u64 true (error.LookupFault.MissingCapability 0#u64)))
  try simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨Ty, Ub, D3⟩, rv3, timer, states, inactive, place3, act⟩ := h3
  have act3 := act (SchedAct.ofCurRun E.2.2.2.1)
  have hst : ∀ y ∈ (w1H KB IB 1).tcbs, bL.mem s3 (stA y) ≠ sched.TS_RESTART ∧ bL.mem s3 (stA y) ≠ sched.TS_RUNNING_VM :=
    fun y hy => by
      rcases states y hy with e | e <;> rw [e] <;>
        simp [sched.TS_INACTIVE, sched.TS_RESTART, sched.TS_RUNNING_VM]
  -- `finish`
  obtain ⟨⟨s4, a4⟩, e4, h4⟩ := fault_spec_exists (WP.spec_and
    (WP.spec_and (syscall.finish.keepSt Wit2.ar1_total a3 D3 rv3 timer hst) (syscall.finish.osKeep Wit2.ar1_total a3 D3 rv3))
    (syscall.finish.cscCur Wit2.ar1_total a3 D3 rv3 timer hst act3))
  try simp only [WP.uncurry'_pair] at h4
  obtain ⟨⟨kept, os4, ksb4⟩, csc4⟩ := h4
  have ev : syscall.syscall bst AR1 (witS r wNow 0#u64 sl uw) a fl4_abi.syscall.SysRecv false = ok (false, s4, a4) := by
    simp only [shape, e3, e4, bind_ok, uncurry_apply_pair]
  have nvm : bL.mem (witS r wNow 0#u64 sl uw) (stA (bL.curW (witS r wNow 0#u64 sl uw))) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2_rt_running]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 (witS r wNow 0#u64 sl uw) a (fun _ _ => True) :=
    WP.spec_mono (s2_prefixB (r := r) (mt := 0#u64) (sl := sl) (uw := uw) O hsl hr a ha) fun _ h1 =>
      WP.spec_mono h1 fun _ h2 => WP.spec_mono h2 fun _ h3 => ⟨h3.1, WP.spec_mono h3.2 fun _ h4 => ⟨h4, trivial⟩⟩
  have run1 : S2Run r 0#u64 sl uw s4 :=
    S1aRunK.first E.2.1 (S1aStepAny.sys (S1aEntryOK.recvF (blk := true) (rep := true) (Or.inl ⟨rfl, rfl, rfl⟩) nvm hpre) ev)
  have X := S1aRunK.exit Wit2.ar1_total E run1
  have rtIn : bwv RTb ∈ (w1H KB IB 1).tcbs := w1_rtT
  have rtInactive : bL.mem s4 (stA (bwv RTb)) = sched.TS_INACTIVE := by rw [kept _ rtIn]; exact inactive
  obtain ⟨curIdle, curNotRt⟩ := s2_exit_idle X rtInactive
  have place4 := place3.keepO os4 ksb4
  obtain ⟨⟨Ac4, Ub4, D4⟩, -, -, -, rv4⟩ := id X
  have curT : bL.curW s4 ∈ (w1H KB IB 1).tcbs := D4.ch.blk.1.choose_spec.choose_spec.curT
  -- `update_timestamp` at the second entry
  obtain ⟨⟨s5, a5⟩, e5, h5⟩ := fault_spec_exists (WP.spec_and
    (sched.update_timestamp.place Wit2.ar1_total a4 D4 place4 rv4) (sched.update_timestamp.curKeep Wit2.ar1_total a4 D4))
  try simp only [WP.uncurry'_pair] at h5
  obtain ⟨⟨place5, rv5⟩, cur5, idle5, -, csc5, st5, -, sc5⟩ := h5
  have idleCur5 : bL.idleW s5 = bL.curW s5 := by rw [idle5, cur5]; exact curIdle.symm
  have sk : IdleSk bst s5 := fun _ => by
    rw [show bL.idleW s5 = bL.curW s4 by rw [idle5]; exact curIdle.symm, st5, csc5, sc5, kept _ curT]
    refine ⟨?_, csc4⟩
    rcases states _ curT with e | e <;> rw [e] <;>
      simp [Runnable, sched.TS_INACTIVE, sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM]
  refine ⟨r, 0#u64, sl, uw, a, a4, s4, ev, run1, rtInactive, curIdle.symm, curNotRt, s5, a5, e5, idleCur5, sk, fun irq => ?_⟩
  by_cases hb : BudgetSuff bst AR1 s5 a5
  · have hp : sched.update_timestamp bst AR1 s4 a4 ⦃ s2 a2 => BudgetSuff bst AR1 s2 a2 ∧
        SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s2
          (Aeneas.Std.Array.repeat 3#usize (0#u64 : obj.Slot)) (bwv RRb) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s2 ⦄ := by
      rw [e5]; simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hb, place5, rv5⟩
    obtain ⟨⟨s6, a6⟩, e6, -⟩ := fault_spec_exists (P := fun _ => True)
      (WP.spec_mono (S1aExitState.intr (s := s4) Wit2.ar1_total a4 irq X hp) fun _ _ => trivial)
    exact ⟨s6, a6, e6, S1aRunK.intrExit run1 hp e6⟩
  · have hp : sched.update_timestamp bst AR1 s4 a4 ⦃ s2 a2 => ¬ BudgetSuff bst AR1 s2 a2 ∧
        SysPlace bst (w1H KB IB 1) (bootCs 1) (w1H KB IB 1).frame (w1H KB IB 1).replies (w1H KB IB 1).ntfns (w1OS KB IB 1) s2
          (Aeneas.Std.Array.repeat 3#usize (0#u64 : obj.Slot)) (bwv RRb) ∧ RunVcpuInv bst (w1H KB IB 1).tcbs s2 ∧
        IdleSk bst s2 ⦄ := by
      rw [e5]; simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨hb, place5, rv5, sk⟩
    obtain ⟨⟨s6, a6⟩, e6, -⟩ := fault_spec_exists (P := fun _ => True)
      (WP.spec_mono (syscall.handle_interrupt_entry.exhI.exitX (s := s4) Wit2.ar1_total a4 irq X curIdle.symm hp)
        fun _ _ => trivial)
    exact ⟨s6, a6, e6, S1aRunK.intrExhIdleExit run1 curIdle.symm hp e6⟩

end

end Fl4ProofsA64.P3.Wit

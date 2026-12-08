/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D3b1: `callKernel .interrupt` on a real two-run pair** (policy `wAag gD ExL.lo`).

The pre-state is `kC o`: the witness state `wtS o` of `ConfWitTime` with the machine clock at `timeState = 0`; `updateTimeStamp` reads the opaque `timeOracle`, but the clock of `wtS` sits at its cap (`lastMachineTime = curTime = -(getCurrentTimeBuffer+1)`), so the
update is the identity on everything but `timeState` whatever the oracle says: `tsF (kC o) = wtS o` (`tsF_kC`). No premise, no [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitTime
import Fl4ProofsA64.P4.ConfTopKernel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The pre-state of `callKernel`: `wtS o` with the machine clock at `timeState = 0`. -/
def kC (o : Notification) : State DetExt := { wtS o with machineState := { (wtS o).machineState with timeState := 0 } }

theorem gct_cap (ts : Nat) : gctCur ts (-(getCurrentTimeBuffer + 1)) = -(getCurrentTimeBuffer + 1) := by
  unfold gctCur
  generalize (-(getCurrentTimeBuffer + 1) : Word64) = x
  rw [Nat.min_eq_left (Nat.le_add_right _ _)]
  simp [unat]

theorem minBudget_lt : MIN_BUDGET < maxTime := by
  have h := MIN_BUDGET_bound
  unfold MIN_BUDGET kernelWCETTicks usToTicks
  generalize kernelWCETUs = a at h ⊢
  generalize ticksPerTimerUnit = b at h ⊢
  generalize timerUnit = c
  rw [BitVec.lt_def]
  have hmax : maxTime.toNat < 2 ^ 64 := maxTime.isLt
  have hab : a.toNat * b.toNat < 2 ^ 64 := by nlinarith
  have h1 : (a * b).toNat = a.toNat * b.toNat := by rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt hab
  have h2 : (a * b / c).toNat ≤ a.toNat * b.toNat := by rw [BitVec.toNat_udiv, h1]; exact Nat.div_le_self _ _
  have h3 : (2 * (a * b / c)).toNat = 2 * (a * b / c).toNat := by
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    rw [BitVec.toNat_mul, h2n]; exact Nat.mod_eq_of_lt (by nlinarith)
  rw [h3]
  nlinarith

theorem tsF_kC (o : Notification) : tsF (kC o) = wtS o := by
  have hT : gctCur (kC o).machineState.timeState (kC o).machineState.lastMachineTime = -(getCurrentTimeBuffer + 1) := gct_cap _
  unfold tsF tsArgs clkSet
  simp only [hT]
  have h0 : (-(getCurrentTimeBuffer + 1) : Word64) - (kC o).curTime = 0 := sub_self _
  have hd : ¬ ((0 : Word64) + MIN_BUDGET ≥ (kC o).domainTime) := by
    show ¬ ((0 : Word64) + MIN_BUDGET ≥ maxTime)
    rw [zero_add]
    intro h
    have h1 := BitVec.le_def.mp h
    have h2 := BitVec.lt_def.mp minBudget_lt
    omega
  rw [h0]
  by_cases hn : numDomains > 1
  · rw [if_pos hn, if_neg hd]
    simp only [add_zero, sub_zero]
    rfl
  · rw [if_neg hn]
    simp only [add_zero, sub_zero]
    rfl


theorem gct_rev (ms : MachineState) : (gctCur ms.timeState ms.lastMachineTime, { ms with timeState := ms.timeState + 1, lastMachineTime := gctCur ms.timeState ms.lastMachineTime }) ∈
    (getCurrentTime ms).1 := by
  unfold getCurrentTime
  exact ⟨((), { ms with timeState := ms.timeState + 1 }), rfl, (timeOracle (ms.timeState + 1), { ms with timeState := ms.timeState + 1 }), rfl,
    (ms.lastMachineTime, { ms with timeState := ms.timeState + 1 }), rfl, (unat ms.lastMachineTime, { ms with timeState := ms.timeState + 1 }), rfl,
    (min (unat (-(getCurrentTimeBuffer + 1))) (unat ms.lastMachineTime + timeOracle (ms.timeState + 1)), { ms with timeState := ms.timeState + 1 }), rfl,
    ((), { ms with timeState := ms.timeState + 1, lastMachineTime := gctCur ms.timeState ms.lastMachineTime }), rfl, rfl⟩

theorem uts_rev (σ : State DetExt) : ((), tsF σ) ∈ ((updateTimeStamp : SMonad DetExt Unit) σ).1 := by
  unfold updateTimeStamp
  refine ⟨(σ.curTime, σ), rfl, (gctCur σ.machineState.timeState σ.machineState.lastMachineTime, _), doMachineOp_mem_rev (gct_rev σ.machineState), (_, _), rfl,
    ((), _), rfl, ((), _), rfl, (_, _), rfl, ?_⟩
  unfold NonDet.when
  dsimp only
  split_ifs with hnd hc hc'
  all_goals
    refine Set.mem_singleton_iff.mpr ?_
    first
      | (simp [tsF, tsArgs, clkSet, hnd, hc]; done)
      | (simp [tsF, tsArgs, clkSet, hnd, hc']; done)
      | (simp [tsF, tsArgs, clkSet, hnd]; done)

/-! ### The event stage: `handleEvent .interrupt` on `kC o` -/

/-- The state after the event: only the IRQ counter moved. -/
def s1 (o : Notification) : State DetExt := irqSet (wtS o) ((wtS o).machineState.irqState + 1)

theorem wt_gai0 (o : Notification) : gaiRes0 (wtS o).machineState = none := by
  simp [gaiRes0, wtS, fixF]

theorem wt_gai0_rev (o : Notification) : (none, { (wtS o).machineState with irqState := (wtS o).machineState.irqState + 1 }) ∈
    ((getActiveIRQ false : MachineMonad (Option Irq)) (wtS o).machineState).1 := by
  unfold getActiveIRQ
  refine ⟨((wtS o).machineState.irqMasks, (wtS o).machineState), rfl, ((), { (wtS o).machineState with irqState := (wtS o).machineState.irqState + 1 }),
    rfl, (irqOracle ((wtS o).machineState.irqState + 1), { (wtS o).machineState with irqState := (wtS o).machineState.irqState + 1 }), rfl, ?_⟩
  have hm : (wtS o).machineState.irqMasks = fun _ => true := rfl
  simp [hm]

theorem mhi0_wt (o : Notification) (x : Unit × State DetExt) :
    x ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) (wtS o)).1 ↔ x = ((), s1 o) := by
  unfold maybeHandleInterrupt
  constructor
  · intro hx
    obtain ⟨⟨a1, a2⟩, ha, hx1⟩ := bind_mem hx
    obtain ⟨ms4, hs4, hm4⟩ := doMachineOp_mem ha
    obtain ⟨hms4, hga⟩ := gai0_mem hm4
    dsimp only at hs4 hga hx1 hms4
    rw [hga, wt_gai0] at hx1
    have e : x = ((), a2) := hx1
    rw [e, hs4, hms4]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨(none, { wtS o with machineState := { (wtS o).machineState with irqState := (wtS o).machineState.irqState + 1 } }),
      doMachineOp_mem_rev (wt_gai0_rev o), ?_⟩
    rfl

theorem ev_wt (o : Notification) (x : Except Unit Unit × State DetExt) :
    x ∈ ((handleEvent .interrupt : PMonad DetExt Unit) (kC o)).1 ↔ x = (Except.ok (), s1 o) := by
  show x ∈ ((NonDetE.liftE (do updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false) : PMonad DetExt Unit) (kC o)).1 ↔ _
  constructor
  · intro hx
    obtain ⟨a, s', h1, rfl⟩ := liftE_mem hx
    obtain ⟨u, hu, h2⟩ := bind_mem h1
    rw [uts_mem hu, tsF_kC] at h2
    obtain ⟨c, hc, h3⟩ := bind_mem h2
    rw [(wt_cb o c).1 hc] at h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj ((mhi0_wt o _).1 h3)
    subst e1 e2
    rfl
  · intro hx
    subst hx
    refine ⟨((), s1 o), ?_, rfl⟩
    refine bind_mem' ⟨((), tsF (kC o)), uts_rev _, ?_⟩
    rw [tsF_kC]
    exact bind_mem' ⟨(true, wtS o), (wt_cb o _).2 rfl, (mhi0_wt o _).2 rfl⟩


/-! ### `schedule` and `activateThread` on `s1 o`: every run of them leaves `s1 o` -/

theorem s1_rq (o : Notification) : (s1 o).releaseQueue = [] := rfl
theorem s1_rp (o : Notification) : (s1 o).reprogramTimer = false := rfl

theorem s1_dom (o : Notification) : isCurDomainExpired (s1 o) = false := wt_dom o

theorem awaken_s1 (o : Notification) (a : Unit × State DetExt) : a ∈ ((awaken : SMonad DetExt Unit) (s1 o)).1 ↔ a = ((), s1 o) := by
  unfold awaken
  apply whileLoop_stop
  have h : readReleaseQNonEmptyAndReady (s1 o) = some false := by
    simp [readReleaseQNonEmptyAndReady, bind, ReaderT.bind, Lookup.asks, Lookup.oreturn, s1_rq]
  show ¬ (the (readReleaseQNonEmptyAndReady (s1 o)) = true)
  rw [h]
  simp [the]

theorem cdt_s1 (o : Notification) (c : Unit × State DetExt) : c ∈ ((checkDomainTime : SMonad DetExt Unit) (s1 o)).1 ↔ c = ((), s1 o) := by
  unfold checkDomainTime
  constructor
  · intro h
    obtain ⟨y, hy, h1⟩ := bind_mem h
    have e : y = (isCurDomainExpired (s1 o), s1 o) := hy
    rw [e, s1_dom] at h1
    exact pure_mem (show c ∈ (NonDet.pure () (s1 o)).1 by unfold NonDet.when at h1; rwa [if_neg (by simp)] at h1)
  · intro h
    subst h
    refine bind_mem' ⟨(isCurDomainExpired (s1 o), s1 o), rfl, ?_⟩
    rw [s1_dom]
    unfold NonDet.when
    rw [if_neg (by simp)]
    rfl


abbrev tcW : Tcb := { tcbF .running none with tcbSchedContext := some 7 }

theorem s1_k1 (o : Notification) : (s1 o).kheap 1 = some (.tcb tcW) := wt_k1 o
theorem s1_k7 (o : Notification) : (s1 o).kheap 7 = some (.schedContext scT 0) := wt_k7 o

theorem whenF_mem {σ : State DetExt} {c : Prop} [Decidable c] (hc : ¬ c) (m : SMonad DetExt Unit) (x : Unit × State DetExt) :
    x ∈ ((NonDet.when c m : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  unfold NonDet.when
  rw [if_neg hc]
  exact ⟨pure_mem, fun h => by rw [h]; rfl⟩

theorem sw_s1 (o : Notification) (x : Unit × State DetExt) : x ∈ ((switchSchedContext : SMonad DetExt Unit) (s1 o)).1 ↔ x = ((), s1 o) := by
  have hk : (s1 o).kheap (s1 o).curThread = some (.tcb tcW) := s1_k1 o
  have hsc : (scT, s1 o) ∈ ((getSchedContext 7 : SMonad DetExt SchedContext) (s1 o)).1 := by
    unfold getSchedContext
    exact bind_mem' ⟨(.schedContext scT 0, s1 o), getsThe_mem _ (s1_k7 o), rfl⟩
  have hd7 : ¬ ((7 : ObjRef) ≠ 7) := by simp
  have hfF : ¬ (false = true) := by simp
  unfold switchSchedContext
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = (7, s1 o) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (1, s1 o) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    obtain ⟨x3, hk3, e3⟩ := threadGet_memZ hy3
    have hx3 : x3 = tcW := KernelObject.tcb.inj (Option.some.inj (hk3.symm.trans hk))
    subst hx3
    rw [e3] at h3
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    obtain ⟨hv4, hs4⟩ := assertOpt_memZ hy4
    have e4 : y4 = (7, s1 o) := Prod.ext (Option.some.inj hv4).symm hs4
    rw [e4] at h4
    obtain ⟨y5, hy5, h5⟩ := bind_mem h4
    have hs5 : y5.2 = s1 o := pres_getSC _ _ y5 hy5
    rw [hs5] at h5
    obtain ⟨y6, hy6, h6⟩ := bind_mem h5
    have e6 : y6 = ((), s1 o) := (whenF_mem hd7 _ _).1 hy6
    rw [e6] at h6
    obtain ⟨y7, hy7, h7⟩ := bind_mem h6
    have e7 : y7 = (false, s1 o) := hy7
    rw [e7] at h7
    obtain ⟨y8, hy8, h8⟩ := bind_mem h7
    have e8 : y8 = ((), s1 o) := (whenF_mem hfF _ _).1 hy8
    rw [e8] at h8
    rw [(show x = ((), { s1 o with curSc := 7 }) from h8)]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨(7, s1 o), rfl, bind_mem' ⟨(1, s1 o), rfl, bind_mem' ⟨(some 7, s1 o), ?_, bind_mem' ⟨(7, s1 o), rfl, bind_mem' ⟨(scT, s1 o), hsc,
      bind_mem' ⟨((), s1 o), ?_, bind_mem' ⟨(false, s1 o), rfl, bind_mem' ⟨((), s1 o), ?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩
    · show (some 7, s1 o) ∈ (threadGet Tcb.tcbSchedContext 1 (s1 o)).1
      rw [threadGet_eqAD _ (s1_k1 o)]
      rfl
    · exact (whenF_mem hd7 _ _).2 rfl
    · exact (whenF_mem hfF _ _).2 rfl

abbrev hfF' : ¬ (false = true) := by simp

theorem sat_s1 (o : Notification) (x : Unit × State DetExt) : x ∈ ((scAndTimer : SMonad DetExt Unit) (s1 o)).1 ↔ x = ((), s1 o) := by
  unfold scAndTimer
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 := (sw_s1 o _).1 hy1
    subst e1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (false, s1 o) := hy2
    rw [e2] at h2
    exact (whenF_mem hfF' _ _).1 h2
  · intro hx
    subst hx
    exact bind_mem' ⟨((), s1 o), (sw_s1 o _).2 rfl, bind_mem' ⟨(false, s1 o), rfl, (whenF_mem hfF' _ _).2 rfl⟩⟩

theorem sch_s1 (o : Notification) (x : Unit × State DetExt) : x ∈ ((schedule : SMonad DetExt Unit) (s1 o)).1 ↔ x = ((), s1 o) := by
  constructor
  · intro hx
    obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
    have ea := (awaken_s1 o a).1 ha
    subst ea
    have ec := (cdt_s1 o c).1 hc
    subst ec
    exact (sat_s1 o x).1 h
  · intro hx
    subst hx
    unfold schedule
    exact bind_mem' ⟨((), s1 o), (awaken_s1 o _).2 rfl, bind_mem' ⟨((), s1 o), (cdt_s1 o _).2 rfl, bind_mem' ⟨(1, s1 o), rfl,
      bind_mem' ⟨(schedulable 1 (s1 o), s1 o), rfl, bind_mem' ⟨(.resumeCurThread, s1 o), rfl, (sat_s1 o _).2 rfl⟩⟩⟩⟩⟩

theorem act_s1 (o : Notification) (x : Unit × State DetExt) : x ∈ ((activateThread : SMonad DetExt Unit) (s1 o)).1 ↔ x = ((), s1 o) := by
  have hk : (s1 o).kheap (s1 o).curThread = some (.tcb tcW) := s1_k1 o
  constructor
  · intro hx
    have h := activate_eval hk rfl hx
    rw [if_neg (by simp [tcbF])] at h
    exact Prod.ext rfl h
  · intro hx
    subst hx
    unfold activateThread
    refine bind_mem' ⟨(1, s1 o), rfl, bind_mem' ⟨(none, s1 o), ?_, bind_mem' ⟨((), s1 o), ?_, bind_mem' ⟨(.running, s1 o), ?_, rfl⟩⟩⟩⟩
    · show (none, s1 o) ∈ (threadGet Tcb.tcbYieldTo 1 (s1 o)).1
      rw [threadGet_eqAD _ (s1_k1 o)]
      rfl
    · exact (whenF_mem (by simp) _ _).2 rfl
    · show (ThreadState.running, s1 o) ∈ (threadGet Tcb.tcbState 1 (s1 o)).1
      rw [threadGet_eqAD _ (s1_k1 o)]
      rfl

end

end Fl4ProofsA64.P4

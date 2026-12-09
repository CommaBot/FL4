/-
P4 (DESIGN.md §9), confidentiality **C11-W1 slice A1 (`ConfWitTopKernelVA`)**: the `.interrupt` event stage on the VCPU scheduler world
`c10s_D` (thread `1`, active linked VCPU `6`), with the clock at its cap and no IRQ pending. `c11k_c q` is the entry state of `callKernel`;
the event has the one outcome `c11k_s q`. The two runs differ in the hidden thread `3`'s priority. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitSchedVcpuD
import Fl4ProofsA64.P4.ConfWitTopCall
import Fl4ProofsA64.P4.ConfTopKernelV

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

/-- The pre-state of `callKernel`, the state after `updateTimeStamp`, and after the event. -/
abbrev c11k_c (q : Priority) : State DetExt := setFW (c10s_D q) 0
abbrev c11k_d (q : Priority) : State DetExt := setFW (c10s_D q) 1
abbrev c11k_s (q : Priority) : State DetExt := irqSet (c11k_d q) ((c11k_d q).machineState.irqState + 1)

theorem c11k_ts (q : Priority) : tsF (c11k_c q) = c11k_d q := by
  have hT : gctCur (c11k_c q).machineState.timeState (c11k_c q).machineState.lastMachineTime = -(getCurrentTimeBuffer + 1) := gct_cap _
  unfold tsF tsArgs clkSet
  simp only [hT]
  have h0 : (-(getCurrentTimeBuffer + 1) : Word64) - (c11k_c q).curTime = 0 := sub_self _
  have hd : ¬ ((0 : Word64) + MIN_BUDGET ≥ (c11k_c q).domainTime) := by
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

theorem c11k_live (q : Priority) : isCurDomainExpired (c11k_d q) = false :=
  decide_eq_false fun h => maxTime_ne h.2

theorem c11k_cb (q : Priority) (x : Bool × State DetExt) : x ∈ ((checkBudget : SMonad DetExt Bool) (c11k_d q)).1 ↔ x = (true, c11k_d q) := by
  have suff : readScRefillSufficient (Z := DetExt) 7 0 (c11k_d q) = some true := by
    have hk7 : (c11k_d q).kheap 7 = some (.schedContext scT 0) := c10s_D7 q
    unfold readScRefillSufficient
    simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq hk7, if_neg (show scT.scRefills ≠ [] by simp [scT])]
    simpa [Lookup.oreturn, scT, scW, refillHd, the] using (refill_scW 1 0).2
  unfold checkBudget
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = ((c11k_d q).curSc, c11k_d q) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = ((c11k_d q).consumedTime, c11k_d q) := hy2
    rw [e2] at h2
    obtain ⟨⟨c, st⟩, hy3, h3⟩ := bind_mem h2
    obtain ⟨hf, hs⟩ := getsThe_mem' hy3
    dsimp only at hf hs h3
    subst hs
    have hc : c = true := Option.some.inj (hf.symm.trans suff)
    subst hc
    rw [if_pos rfl] at h3
    obtain ⟨z, hz, h4⟩ := bind_mem h3
    have ez : z = (isCurDomainExpired (c11k_d q), c11k_d q) := hz
    rw [ez] at h4
    rw [pure_mem h4, c11k_live]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨((c11k_d q).curSc, c11k_d q), rfl, bind_mem' ⟨((c11k_d q).consumedTime, c11k_d q), rfl, bind_mem' ⟨(true, c11k_d q), getsThe_mem _ suff, ?_⟩⟩⟩
    rw [if_pos rfl]
    refine bind_mem' ⟨(isCurDomainExpired (c11k_d q), c11k_d q), rfl, ?_⟩
    rw [c11k_live]
    rfl

theorem c11k_mhi (q : Priority) (x : Unit × State DetExt) :
    x ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) (c11k_d q)).1 ↔ x = ((), c11k_s q) := by
  have hm : (c11k_d q).machineState.irqMasks = fun _ => true := rfl
  have g0 : gaiRes0 (c11k_d q).machineState = none := by simp [gaiRes0, hm]
  unfold maybeHandleInterrupt
  constructor
  · intro hx
    obtain ⟨⟨a1, a2⟩, ha, hx1⟩ := bind_mem hx
    obtain ⟨ms4, hs4, hm4⟩ := doMachineOp_mem ha
    obtain ⟨hms4, hga⟩ := gai0_mem hm4
    dsimp only at hs4 hga hx1 hms4
    rw [hga, g0] at hx1
    have e : x = ((), a2) := hx1
    rw [e, hs4, hms4]
    rfl
  · intro hx
    subst hx
    have rev : (none, { (c11k_d q).machineState with irqState := (c11k_d q).machineState.irqState + 1 }) ∈
        ((getActiveIRQ false : MachineMonad (Option Irq)) (c11k_d q).machineState).1 := by
      unfold getActiveIRQ
      refine ⟨((c11k_d q).machineState.irqMasks, (c11k_d q).machineState), rfl,
        ((), { (c11k_d q).machineState with irqState := (c11k_d q).machineState.irqState + 1 }), rfl,
        (irqOracle ((c11k_d q).machineState.irqState + 1), { (c11k_d q).machineState with irqState := (c11k_d q).machineState.irqState + 1 }), rfl, ?_⟩
      simp [hm]
    refine bind_mem' ⟨(none, { c11k_d q with machineState := { (c11k_d q).machineState with irqState := (c11k_d q).machineState.irqState + 1 } }),
      doMachineOp_mem_rev rev, ?_⟩
    rfl

theorem c11k_ev (q : Priority) (x : Except Unit Unit × State DetExt) :
    x ∈ ((handleEvent .interrupt : PMonad DetExt Unit) (c11k_c q)).1 ↔ x = (Except.ok (), c11k_s q) := by
  show x ∈ ((NonDetE.liftE (do updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false) : PMonad DetExt Unit) (c11k_c q)).1 ↔ _
  constructor
  · intro hx
    obtain ⟨a, s', h1, rfl⟩ := liftE_mem hx
    obtain ⟨u, hu, h2⟩ := bind_mem h1
    rw [uts_mem hu, c11k_ts] at h2
    obtain ⟨c, hc, h3⟩ := bind_mem h2
    rw [(c11k_cb q c).1 hc] at h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj ((c11k_mhi q _).1 h3)
    subst e1 e2
    rfl
  · intro hx
    subst hx
    refine ⟨((), c11k_s q), ?_, rfl⟩
    refine bind_mem' ⟨((), tsF (c11k_c q)), uts_rev _, ?_⟩
    rw [c11k_ts]
    exact bind_mem' ⟨(true, c11k_d q), (c11k_cb q _).2 rfl, (c11k_mhi q _).2 rfl⟩

theorem c11k_evS (q : Priority) (x : Except Unit Unit × State DetExt) :
    x ∈ ((evStage .interrupt : SMonad DetExt (Except Unit Unit)) (c11k_c q)).1 ↔ x = (Except.ok (), c11k_s q) := by
  unfold evStage NonDetE.handleE
  constructor
  · intro hx
    obtain ⟨⟨r, S⟩, hr, h2⟩ := bind_mem hx
    obtain ⟨e1, e2⟩ := Prod.mk.inj ((c11k_ev q _).1 hr)
    subst e1
    subst e2
    exact pure_mem h2
  · intro hx
    subst hx
    exact bind_mem' ⟨(Except.ok (), c11k_s q), (c11k_ev q _).2 rfl, rfl⟩

/-- The entry pair: related and different; the pair after the event: related. -/
theorem c11k_entry {q q' : Priority} (hne : q ≠ q') : ReadsEquiv wAagS (c11k_c q) (c11k_c q') ∧
    AffectsEquiv wAagS ExL.lo (c11k_c q) (c11k_c q') ∧ c11k_c q ≠ c11k_c q' := by
  have P := c10s_pair loD 1 (some (6, true)) hne
  refine ⟨P.1.setFW' 0, P.2.1.setFW' 0, fun h => ?_⟩
  have e := (c10s_k loD 1 (some (6, true)) q).2.1.symm.trans
    ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (c10s_k loD 1 (some (6, true)) q').2.1)
  exact hne (congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj e)))

theorem c11k_after {q q' : Priority} (hne : q ≠ q') : ReadsEquiv wAagS (c11k_s q) (c11k_s q') ∧
    AffectsEquiv wAagS ExL.lo (c11k_s q) (c11k_s q') := by
  have P := c10s_pair loD 1 (some (6, true)) hne
  exact ⟨(P.1.setFW' 1).irqSet rfl, (P.2.1.setFW' 1).irqSet _ _⟩

/-- **The event premise of `callKernel_rrV`**: both runs have the one outcome, and the outcomes are related. -/
theorem c11k_hE {q q' : Priority} (hne : q ≠ q') : ERun wAagS ExL.lo (handleEvent .interrupt : PMonad DetExt Unit) (c11k_c q) (c11k_c q') :=
  fun x hx y hy => by
    rw [(c11k_ev q x).1 hx, (c11k_ev q' y).1 hy]
    exact ⟨rfl, c11k_after hne⟩

end

end Fl4ProofsA64.P4

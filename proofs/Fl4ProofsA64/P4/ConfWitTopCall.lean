/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D3b1: `callKernel .interrupt` on a real two-run pair**, on the two-domain policy `wAagS` (`PolicyWfNI`, diagonal graph `gD`) of the scheduler witness `ConfWitSched`.

The pair is `kcW true` / `kcW false`: the state `sS b` of `ConfWitSched` (thread `1` current, the hidden context `8` differing in the ready time) with the release queue emptied, `reprogramTimer = false`, the machine clock at its cap
(`curTime = lastMachineTime = -(getCurrentTimeBuffer+1)`, `timeState = 0`) and `domainTime = maxTime`. `updateTimeStamp` reads the opaque `timeOracle`, but at the cap it is the identity on everything but `timeState`
whatever the oracle says: `tsF (kcW b) = kdW b` (`MIN_BUDGET < maxTime` from the timer axiom `MIN_BUDGET_bound`). Every stage of the run (event, `awaken`, `checkDomainTime`, `scAndTimer`, `schedule`, `activateThread`)
has the one outcome `s1W b` (`kdW b` with the IRQ counter advanced). No premise, no [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitSched2
import Fl4ProofsA64.P4.ConfTopKernel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem maxTime_ne : maxTime ≠ 0 := fun h => by
  have := MIN_BUDGET_bound
  rw [h] at this
  simp [unat] at this

abbrev Xc : Word64 := -(getCurrentTimeBuffer + 1)

/-- The fields the witness fixes: empty release queue, no reprogramming, the clock at its cap, the domain time at `maxTime`, the machine clock at `ts`. -/
def setFW (σ : State DetExt) (ts : Nat) : State DetExt :=
  { σ with releaseQueue := [], reprogramTimer := false, curTime := Xc, domainTime := maxTime,
           machineState := { σ.machineState with timeState := ts, lastMachineTime := Xc } }

/-- The state after `updateTimeStamp`, and the pre-state of `callKernel`. -/
def kdW (b : Bool) : State DetExt := setFW (sS b) 1
def kcW (b : Bool) : State DetExt := setFW (sS b) 0

theorem StatesEquivFor.setFW' {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt} (h : StatesEquivFor P Q R S s t) (ts : Nat) :
    StatesEquivFor P Q R S (setFW s ts) (setFW t ts) where
  kheap := h.kheap
  machine := ⟨h.machine.1, h.machine.2⟩
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := rfl

theorem ReadsEquiv.setFW' {L : Type} {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (ts : Nat) : ReadsEquiv aag (setFW s ts) (setFW t ts) :=
  { h with states := fun d hd => (h.states d hd).setFW' ts, curTime := rfl, domainTime := rfl, timeState := rfl, lastMachineTime := rfl, releaseQueue := rfl }

theorem AffectsEquiv.setFW' {L : Type} {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (ts : Nat) : AffectsEquiv aag l (setFW s ts) (setFW t ts) :=
  fun hc => StatesEquivFor.setFW' (h hc) ts

theorem kdW_dom (b : Bool) : isCurDomainExpired (kdW b) = false := by simp [isCurDomainExpired, kdW, setFW, maxTime_ne]
theorem kdW_suff (b : Bool) : readScRefillSufficient (Z := DetExt) 7 0 (kdW b) = some true := by
  have hk7 : (kdW b).kheap 7 = some (.schedContext scL 0) := sS_k7 b
  unfold readScRefillSufficient
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq hk7, if_neg (show scL.scRefills ≠ [] by simp [scL, scT])]
  simpa [Lookup.oreturn, scL, scT, scW, refillHd, the] using (refill_scW 1 0).2

/-- **`checkBudget` on `kdW b`**: the one outcome is `true`, the state unchanged (the budget is sufficient, the domain not expired). -/
theorem kdW_cb (b : Bool) (x : Bool × State DetExt) : x ∈ ((checkBudget : SMonad DetExt Bool) (kdW b)).1 ↔ x = (true, kdW b) := by
  unfold checkBudget
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = ((kdW b).curSc, kdW b) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = ((kdW b).consumedTime, kdW b) := hy2
    rw [e2] at h2
    obtain ⟨⟨c, st⟩, hy3, h3⟩ := bind_mem h2
    obtain ⟨hf, hs⟩ := getsThe_mem' hy3
    dsimp only at hf hs h3
    subst hs
    have hc : c = true := Option.some.inj (hf.symm.trans (kdW_suff b))
    subst hc
    rw [if_pos rfl] at h3
    obtain ⟨z, hz, h4⟩ := bind_mem h3
    have ez : z = (isCurDomainExpired (kdW b), kdW b) := hz
    rw [ez] at h4
    rw [pure_mem h4, kdW_dom]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨((kdW b).curSc, kdW b), rfl, bind_mem' ⟨((kdW b).consumedTime, kdW b), rfl, bind_mem' ⟨(true, kdW b), getsThe_mem _ (kdW_suff b), ?_⟩⟩⟩
    rw [if_pos rfl]
    refine bind_mem' ⟨(isCurDomainExpired (kdW b), kdW b), rfl, ?_⟩
    rw [kdW_dom]
    rfl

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


theorem tsF_kcW (b : Bool) : tsF (kcW b) = kdW b := by
  have hT : gctCur (kcW b).machineState.timeState (kcW b).machineState.lastMachineTime = -(getCurrentTimeBuffer + 1) := gct_cap _
  unfold tsF tsArgs clkSet
  simp only [hT]
  have h0 : (-(getCurrentTimeBuffer + 1) : Word64) - (kcW b).curTime = 0 := sub_self _
  have hd : ¬ ((0 : Word64) + MIN_BUDGET ≥ (kcW b).domainTime) := by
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


/-- The state after the event: only the IRQ counter moved. -/
def s1W (b : Bool) : State DetExt := irqSet (kdW b) ((kdW b).machineState.irqState + 1)

theorem kdW_gai0 (b : Bool) : gaiRes0 (kdW b).machineState = none := by
  have hm : (kdW b).machineState.irqMasks = fun _ => true := rfl
  simp [gaiRes0, hm]

theorem kdW_gai0_rev (b : Bool) : (none, { (kdW b).machineState with irqState := (kdW b).machineState.irqState + 1 }) ∈
    ((getActiveIRQ false : MachineMonad (Option Irq)) (kdW b).machineState).1 := by
  unfold getActiveIRQ
  refine ⟨((kdW b).machineState.irqMasks, (kdW b).machineState), rfl, ((), { (kdW b).machineState with irqState := (kdW b).machineState.irqState + 1 }),
    rfl, (irqOracle ((kdW b).machineState.irqState + 1), { (kdW b).machineState with irqState := (kdW b).machineState.irqState + 1 }), rfl, ?_⟩
  have hm : (kdW b).machineState.irqMasks = fun _ => true := rfl
  simp [hm]

theorem mhi0_kdW (b : Bool) (x : Unit × State DetExt) :
    x ∈ ((maybeHandleInterrupt false : SMonad DetExt Unit) (kdW b)).1 ↔ x = ((), s1W b) := by
  unfold maybeHandleInterrupt
  constructor
  · intro hx
    obtain ⟨⟨a1, a2⟩, ha, hx1⟩ := bind_mem hx
    obtain ⟨ms4, hs4, hm4⟩ := doMachineOp_mem ha
    obtain ⟨hms4, hga⟩ := gai0_mem hm4
    dsimp only at hs4 hga hx1 hms4
    rw [hga, kdW_gai0] at hx1
    have e : x = ((), a2) := hx1
    rw [e, hs4, hms4]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨(none, { kdW b with machineState := { (kdW b).machineState with irqState := (kdW b).machineState.irqState + 1 } }),
      doMachineOp_mem_rev (kdW_gai0_rev b), ?_⟩
    rfl

theorem ev_kcW (b : Bool) (x : Except Unit Unit × State DetExt) :
    x ∈ ((handleEvent .interrupt : PMonad DetExt Unit) (kcW b)).1 ↔ x = (Except.ok (), s1W b) := by
  show x ∈ ((NonDetE.liftE (do updateTimeStamp; let _ ← checkBudget; maybeHandleInterrupt false) : PMonad DetExt Unit) (kcW b)).1 ↔ _
  constructor
  · intro hx
    obtain ⟨a, s', h1, rfl⟩ := liftE_mem hx
    obtain ⟨u, hu, h2⟩ := bind_mem h1
    rw [uts_mem hu, tsF_kcW] at h2
    obtain ⟨c, hc, h3⟩ := bind_mem h2
    rw [(kdW_cb b c).1 hc] at h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj ((mhi0_kdW b _).1 h3)
    subst e1 e2
    rfl
  · intro hx
    subst hx
    refine ⟨((), s1W b), ?_, rfl⟩
    refine bind_mem' ⟨((), tsF (kcW b)), uts_rev _, ?_⟩
    rw [tsF_kcW]
    exact bind_mem' ⟨(true, kdW b), (kdW_cb b _).2 rfl, (mhi0_kdW b _).2 rfl⟩



/-! ### `schedule` and `activateThread` on `s1W b`: every run of them leaves `s1W b` -/

theorem s1W_rq (b : Bool) : (s1W b).releaseQueue = [] := rfl
theorem s1W_rp (b : Bool) : (s1W b).reprogramTimer = false := rfl
theorem s1W_dom (b : Bool) : isCurDomainExpired (s1W b) = false := kdW_dom b

theorem awaken_s1W (b : Bool) (a : Unit × State DetExt) : a ∈ ((awaken : SMonad DetExt Unit) (s1W b)).1 ↔ a = ((), s1W b) := by
  unfold awaken
  apply whileLoop_stop
  have h : readReleaseQNonEmptyAndReady (s1W b) = some false := by
    simp [readReleaseQNonEmptyAndReady, bind, ReaderT.bind, Lookup.asks, Lookup.oreturn, s1W_rq]
  show ¬ (the (readReleaseQNonEmptyAndReady (s1W b)) = true)
  rw [h]
  simp [the]

theorem cdt_s1W (b : Bool) (c : Unit × State DetExt) : c ∈ ((checkDomainTime : SMonad DetExt Unit) (s1W b)).1 ↔ c = ((), s1W b) := by
  unfold checkDomainTime
  constructor
  · intro h
    obtain ⟨y, hy, h1⟩ := bind_mem h
    have e : y = (isCurDomainExpired (s1W b), s1W b) := hy
    rw [e, s1W_dom] at h1
    exact pure_mem (show c ∈ (NonDet.pure () (s1W b)).1 by unfold NonDet.when at h1; rwa [if_neg (by simp)] at h1)
  · intro h
    subst h
    refine bind_mem' ⟨(isCurDomainExpired (s1W b), s1W b), rfl, ?_⟩
    rw [s1W_dom]
    unfold NonDet.when
    rw [if_neg (by simp)]
    rfl


theorem s1W_k1 (b : Bool) : (s1W b).kheap 1 = some (.tcb tLo) := sS_k1 b
theorem s1W_k7 (b : Bool) : (s1W b).kheap 7 = some (.schedContext scL 0) := sS_k7 b

theorem whenF_mem {σ : State DetExt} {c : Prop} [Decidable c] (hc : ¬ c) (m : SMonad DetExt Unit) (x : Unit × State DetExt) :
    x ∈ ((NonDet.when c m : SMonad DetExt Unit) σ).1 ↔ x = ((), σ) := by
  unfold NonDet.when
  rw [if_neg hc]
  exact ⟨pure_mem, fun h => by rw [h]; rfl⟩

theorem sw_s1W (b : Bool) (x : Unit × State DetExt) : x ∈ ((switchSchedContext : SMonad DetExt Unit) (s1W b)).1 ↔ x = ((), s1W b) := by
  have hk : (s1W b).kheap (s1W b).curThread = some (.tcb tLo) := s1W_k1 b
  have hsc : (scL, s1W b) ∈ ((getSchedContext 7 : SMonad DetExt SchedContext) (s1W b)).1 := by
    unfold getSchedContext
    exact bind_mem' ⟨(.schedContext scL 0, s1W b), getsThe_mem _ (s1W_k7 b), rfl⟩
  have hd7 : ¬ ((7 : ObjRef) ≠ 7) := by simp
  have hfF : ¬ (false = true) := by simp
  unfold switchSchedContext
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = (7, s1W b) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (1, s1W b) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    obtain ⟨x3, hk3, e3⟩ := threadGet_memZ hy3
    have hx3 : x3 = tLo := KernelObject.tcb.inj (Option.some.inj (hk3.symm.trans hk))
    subst hx3
    rw [e3] at h3
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    obtain ⟨hv4, hs4⟩ := assertOpt_memZ hy4
    have e4 : y4 = (7, s1W b) := Prod.ext (Option.some.inj hv4).symm hs4
    rw [e4] at h4
    obtain ⟨y5, hy5, h5⟩ := bind_mem h4
    have hs5 : y5.2 = s1W b := pres_getSC _ _ y5 hy5
    rw [hs5] at h5
    obtain ⟨y6, hy6, h6⟩ := bind_mem h5
    have e6 : y6 = ((), s1W b) := (whenF_mem hd7 _ _).1 hy6
    rw [e6] at h6
    obtain ⟨y7, hy7, h7⟩ := bind_mem h6
    have e7 : y7 = (false, s1W b) := hy7
    rw [e7] at h7
    obtain ⟨y8, hy8, h8⟩ := bind_mem h7
    have e8 : y8 = ((), s1W b) := (whenF_mem hfF _ _).1 hy8
    rw [e8] at h8
    rw [(show x = ((), { s1W b with curSc := 7 }) from h8)]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨(7, s1W b), rfl, bind_mem' ⟨(1, s1W b), rfl, bind_mem' ⟨(some 7, s1W b), ?_, bind_mem' ⟨(7, s1W b), rfl, bind_mem' ⟨(scL, s1W b), hsc,
      bind_mem' ⟨((), s1W b), ?_, bind_mem' ⟨(false, s1W b), rfl, bind_mem' ⟨((), s1W b), ?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩
    · show (some 7, s1W b) ∈ (threadGet Tcb.tcbSchedContext 1 (s1W b)).1
      rw [threadGet_eqAD _ (s1W_k1 b)]
      rfl
    · exact (whenF_mem hd7 _ _).2 rfl
    · exact (whenF_mem hfF _ _).2 rfl

abbrev hfF' : ¬ (false = true) := by simp

theorem sat_s1W (b : Bool) (x : Unit × State DetExt) : x ∈ ((scAndTimer : SMonad DetExt Unit) (s1W b)).1 ↔ x = ((), s1W b) := by
  unfold scAndTimer
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 := (sw_s1W b _).1 hy1
    subst e1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (false, s1W b) := hy2
    rw [e2] at h2
    exact (whenF_mem hfF' _ _).1 h2
  · intro hx
    subst hx
    exact bind_mem' ⟨((), s1W b), (sw_s1W b _).2 rfl, bind_mem' ⟨(false, s1W b), rfl, (whenF_mem hfF' _ _).2 rfl⟩⟩

theorem sch_s1W (b : Bool) (x : Unit × State DetExt) : x ∈ ((schedule : SMonad DetExt Unit) (s1W b)).1 ↔ x = ((), s1W b) := by
  constructor
  · intro hx
    obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
    have ea := (awaken_s1W b a).1 ha
    subst ea
    have ec := (cdt_s1W b c).1 hc
    subst ec
    exact (sat_s1W b x).1 h
  · intro hx
    subst hx
    unfold schedule
    exact bind_mem' ⟨((), s1W b), (awaken_s1W b _).2 rfl, bind_mem' ⟨((), s1W b), (cdt_s1W b _).2 rfl, bind_mem' ⟨(1, s1W b), rfl,
      bind_mem' ⟨(schedulable 1 (s1W b), s1W b), rfl, bind_mem' ⟨(.resumeCurThread, s1W b), rfl, (sat_s1W b _).2 rfl⟩⟩⟩⟩⟩

theorem act_s1W (b : Bool) (x : Unit × State DetExt) : x ∈ ((activateThread : SMonad DetExt Unit) (s1W b)).1 ↔ x = ((), s1W b) := by
  have hk : (s1W b).kheap (s1W b).curThread = some (.tcb tLo) := s1W_k1 b
  constructor
  · intro hx
    have h := activate_eval hk rfl hx
    rw [if_neg (by simp [tLo, tcbF])] at h
    exact Prod.ext rfl h
  · intro hx
    subst hx
    unfold activateThread
    refine bind_mem' ⟨(1, s1W b), rfl, bind_mem' ⟨(none, s1W b), ?_, bind_mem' ⟨((), s1W b), ?_, bind_mem' ⟨(.running, s1W b), ?_, rfl⟩⟩⟩⟩
    · show (none, s1W b) ∈ (threadGet Tcb.tcbYieldTo 1 (s1W b)).1
      rw [threadGet_eqAD _ (s1W_k1 b)]
      rfl
    · exact (whenF_mem (by simp) _ _).2 rfl
    · show (ThreadState.running, s1W b) ∈ (threadGet Tcb.tcbState 1 (s1W b)).1
      rw [threadGet_eqAD _ (s1W_k1 b)]
      rfl


theorem kdW_equiv : ReadsEquiv wAagS (kdW true) (kdW false) ∧ AffectsEquiv wAagS ExL.lo (kdW true) (kdW false) :=
  ⟨sS_equiv.1.setFW' 1, sS_equiv.2.setFW' 1⟩
theorem kcW_equiv : ReadsEquiv wAagS (kcW true) (kcW false) ∧ AffectsEquiv wAagS ExL.lo (kcW true) (kcW false) :=
  ⟨sS_equiv.1.setFW' 0, sS_equiv.2.setFW' 0⟩
theorem s1W_equiv : ReadsEquiv wAagS (s1W true) (s1W false) ∧ AffectsEquiv wAagS ExL.lo (s1W true) (s1W false) :=
  ⟨kdW_equiv.1.irqSet rfl, kdW_equiv.2.irqSet _ _⟩
theorem s1W_sa (b : Bool) : (s1W b).schedulerAction = .resumeCurThread := rfl

theorem s1W_awInv (b : Bool) : AwInv wAagS ExL.lo (s1W b) where
  rqOk t ht := by rw [s1W_rq] at ht; exact absurd ht List.not_mem_nil
  sorted := by rw [s1W_rq]; exact List.Pairwise.nil
  dom := (sS_awInv b).dom
  swDom p h := by rw [s1W_sa] at h; cases h
  cls t ht := by rw [s1W_rq] at ht; exact absurd ht List.not_mem_nil
  scRead := (sS_awInv b).scRead

theorem s1W_chq (b : Bool) : ChQ wAagS ExL.lo (s1W b) := let h := chq_S b; ⟨h.dom, h.qdom, h.sw, h.fpu, h.idle⟩
theorem s1W_sched (b : Bool) : schedulable 1 (s1W b) = true := sched1 (s1W_k1 b) (s1W_k7 b) (by rw [s1W_rq]; simp)

theorem s1W_chk : ChkPre wAagS ExL.lo (s1W true) (s1W false) :=
  ⟨(s1W_awInv true).dom, (s1W_awInv false).dom, (fun p h => by rw [s1W_sa] at h; cases h), (fun p x sc h => by rw [s1W_sa] at h; cases h)⟩

theorem s1W_arm : ArmPreF wAagS ExL.lo (s1W true) (s1W false) where
  ct := Or.inl ⟨rfl, Or.inl (canRead_lo (Or.inl rfl))⟩
  qs := s1W_chq true
  qt := s1W_chq false
  idle := rfl
  cur := ⟨tLo, tLo, s1W_k1 true, s1W_k1 false, Or.inl ⟨canRead_lo (Or.inl rfl), (s1W_sched true).trans (s1W_sched false).symm, rfl⟩⟩
  bb := (s1W_sched true).trans (s1W_sched false).symm
  cds := ⟨tLo, s1W_k1 true, Or.inr rfl⟩
  cdt := ⟨tLo, s1W_k1 false, Or.inr rfl⟩
  sw p h := by rw [s1W_sa] at h; cases h
  swt p h := by rw [s1W_sa] at h; cases h
  nz h := absurd rfl (h.elim id fun ⟨p, h⟩ => by rw [s1W_sa] at h; cases h)
  diff h := absurd rfl h

theorem s1W_sc : ScPre wAagS ExL.lo (s1W true) (s1W false) :=
  ⟨tLo, tLo, 7, 7, s1W_k1 true, s1W_k1 false, rfl, rfl, Or.inl ⟨rfl, canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩,
    Or.inl ⟨canRead_lo (Or.inr rfl), rfl⟩,
    fun sc n h => by rw [s1W_k7] at h; exact (KernelObject.schedContext.inj (Option.some.inj h)).1 ▸ rfl,
    fun sc n h => by rw [s1W_k7] at h; exact (KernelObject.schedContext.inj (Option.some.inj h)).1 ▸ rfl,
    ⟨fun h => h.elim (fun h => by cases h) (fun h => absurd rfl h), fun h => h.elim (fun h => by cases h) (fun h => absurd rfl h)⟩⟩

theorem s1W_act (b : Bool) : ActOne wAagS (s1W b) :=
  ⟨tLo, s1W_k1 b, rfl, fun _ sc h => by
    obtain rfl : sc = 7 := (Option.some.inj h).symm
    exact canRead_lo (Or.inr rfl)⟩

theorem evS_kcW (b : Bool) (x : Except Unit Unit × State DetExt) : x ∈ ((evStage .interrupt : SMonad DetExt (Except Unit Unit)) (kcW b)).1 ↔ x = (Except.ok (), s1W b) := by
  unfold evStage NonDetE.handleE
  constructor
  · intro hx
    obtain ⟨⟨r, S⟩, hr, h2⟩ := bind_mem hx
    obtain ⟨e1, e2⟩ := Prod.mk.inj ((ev_kcW b _).1 hr)
    subst e1
    subst e2
    exact pure_mem h2
  · intro hx
    subst hx
    exact bind_mem' ⟨(Except.ok (), s1W b), (ev_kcW b _).2 rfl, rfl⟩
theorem s1W_dd : wAagS.DomainsDistinct := fun d => by
  by_cases h : d = hiD
  · exact ⟨ExL.hi, if_pos h⟩
  · exact ⟨ExL.lo, if_neg h⟩


theorem kdW_k7 (b : Bool) : (kdW b).kheap 7 = some (.schedContext scL 0) := sS_k7 b
theorem kdW_k1 (b : Bool) : (kdW b).kheap 1 = some (.tcb tLo) := sS_k1 b
theorem scL_consumed : { scL with scConsumed := scL.scConsumed + 0 } = scL := by simp [scL, scT]

theorem kdW_ho (b : Bool) (x : Ticks × State DetExt) : x ∈ ((handleOverrun 7 0 : SMonad DetExt Ticks) (kdW b)).1 ↔ x = (0, kdW b) := by
  unfold handleOverrun
  refine whileLoop_stop ?_
  rw [headRefillOverrun_eq 0 (kdW_k7 b)]
  simp [refillHd, scL, scT, the]
  exact fun h => absurd h wt_pos

theorem kdW_hi (b : Bool) (x : Unit × State DetExt) : x ∈ ((headInsufficientLoop 7 : SMonad DetExt Unit) (kdW b)).1 ↔ x = ((), kdW b) := by
  unfold headInsufficientLoop
  refine whileLoop_stop ?_
  rw [refillHeadInsufficient_eq (kdW_k7 b)]
  simp [refillHd, scL, scT, the, BitVec.lt_def]

theorem kdW_rr (b : Bool) (x : Bool × State DetExt) : x ∈ ((isRoundRobin 7 : SMonad DetExt Bool) (kdW b)).1 → x = (false, kdW b) := by
  intro hx
  unfold isRoundRobin at hx
  obtain ⟨y, hy, h2⟩ := bind_mem hx
  obtain ⟨n, hk, hs⟩ := getSchedContext_mem hy
  have hsc : y.1 = scL := (KernelObject.schedContext.inj (Option.some.inj (hk.symm.trans (kdW_k7 b)))).1
  have e : x = (decide (y.1.scPeriod = 0), y.2) := pure_mem h2
  rw [e, hs, hsc]
  simp [scL, scT]

theorem kdW_rb (b : Bool) (x : Unit × State DetExt) : x ∈ ((refillBudgetCheckAt 7 0 : SMonad DetExt Unit) (kdW b)).1 → x = ((), kdW b) := by
  intro hx
  unfold refillBudgetCheckAt at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := kdW_rr b y1 hy1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = ((), kdW b) := by obtain ⟨hp, e⟩ : _ ∧ y2 = ((), kdW b) := hy2; exact e
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (kdW_ho b y3).1 hy3
  rw [e3] at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨hh, hs4⟩ := getsThe_mem' hy4
  dsimp only at h4 hs4
  rw [hs4] at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  rcases when_memT hy5 with ⟨hc, -⟩ | ⟨-, e5⟩
  · exact absurd hc.1 (by simp)
  · rw [e5] at h5
    exact (kdW_hi b x).1 h5

theorem kdW_upd7 (b : Bool) : updK (kdW b) 7 (.schedContext scL 0) = kdW b := updK_same (kdW_k7 b)

/-- The refill step of `chargeBudget` on the witness state changes nothing. -/
theorem kdW_cbody (b : Bool) (x : Unit × State DetExt) : x ∈ ((chargeBody 7 0 : SMonad DetExt Unit) (kdW b)).1 → x = ((), kdW b) := by
  intro hx
  unfold chargeBody at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := kdW_rr b y1 hy1
  rw [e1] at h1
  dsimp only at h1
  rw [if_neg (by simp)] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := kdW_rb b y2 hy2
  rw [e2] at h2
  rw [updateSchedContext_eq _ (kdW_k7 b), scL_consumed] at h2
  rw [Set.mem_singleton_iff.mp h2, kdW_upd7 b]

/-- **The prefix `chargeMid` of `chargeBudget` on the witness state** (nothing consumed, the budget sufficient) changes nothing. -/
theorem kdW_cm (b : Bool) (x : Unit × State DetExt) : x ∈ ((chargeMid 0 : SMonad DetExt Unit) (kdW b)).1 → x = ((), kdW b) := by
  intro hx
  unfold chargeMid at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = ((kdW b).curSc, kdW b) := hy1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have ex : x = ((), { y2.2 with consumedTime := 0 }) := h2
  rcases when_memT hy2 with ⟨-, hm⟩ | ⟨hn, -⟩
  · have := kdW_cbody b y2 (chargeBody_of hm)
    rw [ex, this]
    rfl
  · exact absurd (not_not.mp hn) wt_idle


theorem kdW_noto (b : Bool) : NoTimeoutPre true (kdW b) := by
  intro _ sc n _ _ x hx _ c hc
  have hk : (kdW b).kheap (kdW b).curThread = some (.tcb tLo) := kdW_k1 b
  rw [hk] at hx
  have hxe := (KernelObject.tcb.inj (Option.some.inj hx)).symm
  have hcap : capsOfState (kdW b) (getTcbTimeoutHandlerPtr (kdW b).curThread) = some tLo.tcbTimeoutHandler := by
    show (match (kdW b).kheap (kdW b).curThread with | some ko => capOf ko (tcbCnodeIndex 4) | none => none) = _
    rw [hk]
    exact tcbCnodeMap_field _ (by decide)
  have := Option.some.inj (hcap.symm.trans hc)
  rw [← this]
  simp [tLo, tcbF, defaultTcb, isEpCap]

theorem kdW_post (b : Bool) : PostponePre wAagS ExL.lo (kdW b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sc n tp hk hs
    rw [show (kdW b).curSc = 7 from rfl, kdW_k7] at hk
    have := (KernelObject.schedContext.inj (Option.some.inj hk)).1
    rw [← this] at hs
    obtain rfl : tp = 1 := (Option.some.inj hs).symm
    exact canRead_lo (Or.inl rfl)
  · show List.Pairwise _ (kdW b).releaseQueue
    exact List.Pairwise.nil
  · intro y sc h
    have h' : (getTcb y (kdW b)).bind (fun a => some a.tcbSchedContext) = some (some sc) := h
    cases hg : getTcb y (kdW b) with
    | none => simp [hg] at h'
    | some x =>
      simp [hg] at h'
      rcases sS_tcb (getTcb_kheapZ hg) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : sc = 7 := (Option.some.inj h').symm
        exact ⟨fun _ => canRead_lo (Or.inr rfl), fun ha => ⟨ha.1, by
          have h2 := ha.2
          rw [lo_obj (Or.inl rfl)] at h2
          show SubjectReads _ _ (wAagS.objAbs 7)
          rw [lo_obj (Or.inr rfl)]
          exact h2⟩⟩
      · obtain rfl : sc = 8 := (Option.some.inj h').symm
        exact ⟨fun h => absurd h not_read3, fun ha => ⟨ha.1, by
          have e : wAagS.objAbs 3 = wAagS.objAbs 8 := by simp [wAagS]
          show SubjectReads _ _ (wAagS.objAbs 8)
          rw [← e]
          exact ha.2⟩⟩
theorem kdW_cur (b : Bool) : CurPre wAagS (kdW b) where
  hp := canRead_lo (Or.inr rfl)
  hct := canRead_lo (Or.inl rfl)
  hSc := ⟨scL, 0, kdW_k7 b⟩
  hxt := ⟨tLo, kdW_k1 b⟩
  hctsc := fun xt hxt sc hsc => by
    rw [show (kdW b).curThread = 1 from rfl, kdW_k1] at hxt
    obtain rfl := (KernelObject.tcb.inj (Option.some.inj hxt)).symm
    obtain rfl : sc = 7 := (Option.some.inj hsc).symm
    exact canRead_lo (Or.inr rfl)
  hsw := fun p h => by rw [show (kdW b).schedulerAction = .resumeCurThread from rfl] at h; cases h
  hscr := fun p x sc h => by rw [show (kdW b).schedulerAction = .resumeCurThread from rfl] at h; cases h
theorem kdW_cbr (b : Bool) : CbrPre wAagS ExL.lo (kdW b) where
  cur := kdW_cur b
  pre u hu := by rw [kdW_cm b u hu]; exact ⟨kdW_noto b, kdW_post b⟩
  post r hr := by
    rw [(kdW_cb b r).1 hr]
    exact ⟨canRead_lo (Or.inl rfl), fun xt hxt sc hsc => by
      rw [show (kdW b).curThread = 1 from rfl, kdW_k1] at hxt
      obtain rfl := (KernelObject.tcb.inj (Option.some.inj hxt)).symm
      obtain rfl : sc = 7 := (Option.some.inj hsc).symm
      exact canRead_lo (Or.inr rfl)⟩
theorem kcW_hE : ERun wAagS ExL.lo (handleEvent .interrupt : PMonad DetExt Unit) (kcW true) (kcW false) :=
  interrupt_rr wAagS ExL.lo kcW_equiv.1 kcW_equiv.2 (by rw [tsF_kcW]; exact kdW_cbr true)
    (fun u hu => by rw [tsF_kcW, tsF_kcW] at hu; rw [kdW_cm false u hu]; exact kdW_post false)
    (fun r hr r' hr' => by
      rw [tsF_kcW] at hr hr'
      rw [(kdW_cb true r).1 hr, (kdW_cb false r').1 hr']
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro irq h <;> rw [kdW_gai0] at h <;> cases h)

theorem sS_obj {b : Bool} {p : ObjRef} {ko : KernelObject} (h : (sS b).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb tLo) ∨ (p = 3 ∧ ko = .tcb tHi) ∨ (p = 7 ∧ ko = .schedContext scL 0) ∨ (p = 8 ∧ ko = .schedContext (scH b) 0) := by
  simp only [sS, s0, updK_kheap, Function.update_apply] at h
  split_ifs at h <;> simp_all
theorem sS_caps {b : Bool} {ptr : CslotPtr} {cap : Cap} (h : capsOfState (sS b) ptr = some cap) : cap = .nullCap := by
  unfold capsOfState at h
  rcases hk : (sS b).kheap ptr.1 with _ | ko
  · simp [hk] at h
  · rw [hk] at h
    rcases sS_obj hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [capOf, tcbCnodeMap, tLo, tHi, tcbF, defaultTcb, defaultTcb.eq_1] at h <;>
      first | exact (Option.some.inj h).symm | (simp only [Function.update_apply] at h; split_ifs at h <;> first | exact (Option.some.inj h).symm | cases h)
theorem sS_label {b : Bool} {x y : ObjRef} {a : Auth} (h : StateObjsToPolicy (sS b) x a y) : wAagS.objAbs x = wAagS.objAbs y := by
  have tc : ∀ {p : ObjRef} {x : Tcb}, tcbOf (sS b) p = some x → (p = 1 ∧ x = tLo) ∨ (p = 3 ∧ x = tHi) := fun h => sS_tcb (kheap_of_tcbOf h)
  have hr : ∀ {p : ObjRef} {ko : KernelObject}, (sS b).kheap p = some ko → ∀ {Q : Prop}, (∀ x, ko = .tcb x → Q) → (∀ s n, ko = .schedContext s n → Q) → Q := fun hk _ f g => by
    rcases sS_obj hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    exacts [f _ h, f _ h, g _ _ h, g _ _ h]
  cases h with
  | caps ptr cap oref a h1 h2 h3 => rw [sS_caps h1] at h2; simp [objRefsAc, objRefs] at h2
  | untyped ptr cap oref h1 h2 => rw [sS_caps h1] at h2; simp [untypedRange] at h2
  | threadSt o o' st a h1 h2 =>
    simp only [tcbStates, Option.map_eq_some_iff] at h1
    obtain ⟨t, ht, rfl⟩ := h1
    rcases tc ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [tLo, tHi, tcbF, tcbStToAuth] at h2
  | bound o o' a h1 h2 =>
    obtain ⟨t, ht, hb⟩ := h1
    rcases tc ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [tLo, tHi, tcbF] at hb
  | cdt slot slot' h1 => have e : (sS b).cdt slot' = none := rfl
                         rw [e] at h1; cases h1
  | cdtDel slot slot' h1 => have e : (sS b).cdt slot' = none := rfl
                            rw [e] at h1; cases h1
  | hrefTcb t v h1 =>
    obtain ⟨x, hx, hv⟩ := h1
    rcases tc hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (change none = some _ at hv; cases hv)
  | hrefVcpu v t h1 => obtain ⟨vc, hv, -⟩ := h1; exact hr hv (fun _ h => by cases h) (fun _ _ h => by cases h)
  | runTcb t v h1 =>
    obtain ⟨x, hx, hv⟩ := h1
    rcases tc hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (change none = some _ at hv; cases hv)
  | runVcpu v t h1 => obtain ⟨vc, hv, -⟩ := h1; exact hr hv (fun _ h => by cases h) (fun _ _ h => by cases h)
  | scTcb sc t h1 =>
    obtain ⟨s, n, hs, hst⟩ := h1
    rcases sS_obj hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · cases h
    · cases h
    · obtain rfl := (KernelObject.schedContext.inj h).1
      simp [scL, scT] at hst
      rw [← hst]; decide
    · obtain rfl := (KernelObject.schedContext.inj h).1
      simp [scH, scT] at hst
      rw [← hst]; simp [wAagS]
  | tcbSc t sc h1 =>
    obtain ⟨x, hx, hv⟩ := h1
    rcases tc hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [tLo, tcbF, defaultTcb] at hv
      rw [← hv]; decide
    · simp [tHi, tcbF, defaultTcb] at hv
      rw [← hv]; simp [wAagS]
  | ntfnSc n sc h1 => obtain ⟨x, hx, -⟩ := h1; exact hr hx (fun _ h => by cases h) (fun _ _ h => by cases h)
  | replyCapTcb ptr r t a h1 => obtain ⟨r', hc, -⟩ := h1; cases sS_caps hc
  | scReply sc r h1 =>
    obtain ⟨s, n, hs, hr'⟩ := h1
    rcases sS_obj hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · obtain rfl := (KernelObject.schedContext.inj h).1
      simp [scL, scT] at hr'
    · obtain rfl := (KernelObject.schedContext.inj h).1
      simp [scH, scT] at hr'
  | replyTcb r t h1 => obtain ⟨x, hx, -⟩ := h1; exact hr hx (fun _ h => by cases h) (fun _ _ h => by cases h)
  | vref p p' a h1 =>
    obtain ⟨sh, ko, -, hk, he⟩ := h1
    exact hr hk (fun _ h => by subst h; simp [VsEdge, PoolEnt, PteIn] at he) (fun _ _ h => by subst h; simp [VsEdge, PoolEnt, PteIn] at he)
  | scYieldFrom sc t h1 =>
    obtain ⟨s, n, hs, hy⟩ := h1
    rcases sS_obj hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · obtain rfl := (KernelObject.schedContext.inj h).1
      simp [scL, scT] at hy
    · obtain rfl := (KernelObject.schedContext.inj h).1
      simp [scH, scT] at hy

theorem sS_pasRefined (b : Bool) : PasRefined wAagS (sS b) where
  wf := wAagS_wfNI.wfAll ExL.lo (Or.inl ⟨1, lo_obj (Or.inl rfl)⟩)
  irqMap i := by show wAagS.objAbs 100 = ExL.lo; decide
  domMap := (sS_awInv b).dom
  objs x a y h := sS_label h
  asids l a l' h := by
    cases h with
    | asid ptr a' asid h1 _ => cases sS_caps h1
    | pool asid pp h1 _ => cases h1
    | lookup asid pp root h1 _ => cases h1
  irqs l a l' h := by
    cases h with
    | controlled ptr cap irq h1 h2 => rw [sS_caps h1] at h2; simp [capIrqsControlled] at h2
  replyCapLabel sl r rr h := by cases sS_caps h
  recvReplyLabel t x ep r pl hk hs := by rcases sS_tcb hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [tLo, tHi, tcbF, defaultTcb] at hs
  replyGrantLabel sl r rr h _ := by cases sS_caps h

theorem kdW_pas (b : Bool) : PasRefined wAagS (kdW b) := (sS_pasRefined b).of_frame rfl rfl rfl rfl
theorem kcW_pas (b : Bool) : PasRefined wAagS (kcW b) := (sS_pasRefined b).of_frame rfl rfl rfl rfl
theorem s1W_pas (b : Bool) : PasRefined wAagS (s1W b) := (sS_pasRefined b).of_frame rfl rfl rfl rfl

/-- **`callKernel .interrupt` on a real two-run pair** (policy `wAagS`, `PolicyWfNI`): the two pre-states are `ReadsEquiv` / `AffectsEquiv` and differ (the hidden context `8`); each run has the outcome `s1W b`;
the outcomes are `ReadsEquiv` / `AffectsEquiv` (through `callKernel_rr`, its exit relation `KernOut.reads`) and differ. No free hook. -/
theorem callKernel_interrupt_wit :
    PasRefined wAagS (kcW true) ∧ PasRefined wAagS (kcW false) ∧ kcW true ≠ kcW false ∧ ReadsEquiv wAagS (kcW true) (kcW false) ∧ AffectsEquiv wAagS ExL.lo (kcW true) (kcW false) ∧
    ∃ a ∈ ((callKernel .interrupt : SMonad DetExt Unit) (kcW true)).1, ∃ b ∈ ((callKernel .interrupt : SMonad DetExt Unit) (kcW false)).1,
      PasRefined wAagS a.2 ∧ PasRefined wAagS b.2 ∧ ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 := by
  have hE := kcW_hE
  have hP : ∀ s1 t1, (Except.error (), s1) ∈ ((handleEvent .interrupt : PMonad DetExt Unit) (kcW true)).1 →
      (Except.error (), t1) ∈ ((handleEvent .interrupt : PMonad DetExt Unit) (kcW false)).1 → PpPre wAagS ExL.lo s1 t1 :=
    fun s1 t1 h _ => by cases (Prod.mk.inj ((ev_kcW true _).1 h)).1
  have key := callKernel_rr wAagS ExL.lo .interrupt hE hP
    (fun x hx => by rw [(evS_kcW true x).1 hx]; exact s1W_awInv true) (fun y hy => by rw [(evS_kcW false y).1 hy]; exact s1W_awInv false)
    s1W_dd hcls_w
    (fun x hx y hy u hu v hv => by
      obtain rfl := (evS_kcW true x).1 hx
      obtain rfl := (evS_kcW false y).1 hy
      obtain rfl := (awaken_s1W true u).1 hu
      obtain rfl := (awaken_s1W false v).1 hv
      exact s1W_chk)
    (fun x hx y hy u hu v hv u' hu' v' hv' => by
      obtain rfl := (evS_kcW true x).1 hx
      obtain rfl := (evS_kcW false y).1 hy
      obtain rfl := (awaken_s1W true u).1 hu
      obtain rfl := (awaken_s1W false v).1 hv
      obtain rfl := (cdt_s1W true u').1 hu'
      obtain rfl := (cdt_s1W false v').1 hv'
      exact s1W_arm)
    (fun x hx y hy u hu v hv u' hu' v' hv' z hz z' hz' => by
      obtain rfl := (evS_kcW true x).1 hx
      obtain rfl := (evS_kcW false y).1 hy
      obtain rfl := (awaken_s1W true u).1 hu
      obtain rfl := (awaken_s1W false v).1 hv
      obtain rfl := (cdt_s1W true u').1 hu'
      obtain rfl := (cdt_s1W false v').1 hv'
      obtain rfl : z = ((), s1W true) := hz
      obtain rfl : z' = ((), s1W false) := hz'
      exact s1W_sc)
    (fun x hx z hz => by rw [(evS_kcW true x).1 hx] at hz; rw [(sch_s1W true z).1 hz]; exact s1W_act true)
    (fun y hy z hz => by rw [(evS_kcW false y).1 hy] at hz; rw [(sch_s1W false z).1 hz]; exact s1W_act false)
  have m : ∀ b : Bool, ((), s1W b) ∈ ((callKernel .interrupt : SMonad DetExt Unit) (kcW b)).1 := fun b => by
    rw [callKernel_eq]
    exact bind_mem' ⟨(Except.ok (), s1W b), (evS_kcW b _).2 rfl, bind_mem' ⟨((), s1W b), (sch_s1W b _).2 rfl, (act_s1W b _).2 rfl⟩⟩
  have k := (key _ (m true) _ (m false)).reads ⟨rfl, rfl⟩
  refine ⟨kcW_pas true, kcW_pas false, fun h => ?_, kcW_equiv.1, kcW_equiv.2, _, m true, _, m false, s1W_pas true, s1W_pas false, k.1, k.2, fun h => ?_⟩
  · have := congrArg (fun σ : State DetExt => σ.kheap 8) h
    simp [kcW, setFW, sS, updK_kheap, scH] at this
  · have := congrArg (fun σ : State DetExt => σ.kheap 8) h
    simp [s1W, irqSet, kdW, setFW, sS, updK_kheap, scH] at this

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for Slice B (time and budget) at `DetExt`**, one-label policy `wAag gD ExL.lo`.

The state `wtS o` is `fixF (emb (wuS o))`: the subject's thread `1` current and running with the scheduling context `7` (`scW 1`: one ready, sufficient refill)
bound to it, the hidden notification `0` differing between the runs (`o = nIdle` / `nAct`), and the environment fields the base state leaves unspecified fixed:
`curSc = 7`, `consumedTime = 0`, `domainTime = maxTime` (not expired after `updateTimeStamp`: `MIN_BUDGET < maxTime`), an empty release queue, every IRQ masked, and the machine clock at its cap (`curTime = lastMachineTime = -(getCurrentTimeBuffer+1)`, `timeState = 1`: `updateTimeStamp` on `timeState = 0` leaves the state unchanged whatever `timeOracle` says). `fixF` keeps `ReadsEquiv` / `AffectsEquiv` (the fields it sets are equal in the two runs).
-/
import Fl4ProofsA64.P4.ConfWitScArm
import Fl4ProofsA64.P4.ConfPreempt2
import Fl4ProofsA64.P4.ConfWitRdCtx
import Fl4ProofsA64.P4.ConfWitPol
import Fl4ProofsA64.P4.ConfWitTcbPerf

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem maxTime_ne : maxTime ≠ 0 := fun h => by
  have := MIN_BUDGET_bound
  rw [h] at this
  simp [unat] at this

/-- The environment fields the witness fixes. -/
def fixF (σ : State DetExt) : State DetExt :=
  { σ with curSc := 7, consumedTime := 0, domainTime := maxTime, releaseQueue := [], reprogramTimer := false, curTime := -(getCurrentTimeBuffer + 1),
           machineState := { σ.machineState with irqMasks := fun _ => true, timeState := 1, lastMachineTime := -(getCurrentTimeBuffer + 1) } }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem fixF (h : StatesEquivFor P Q R S s t) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) where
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

end StatesEquivFor

theorem ReadsEquiv.fixF {L : Type} {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) :
    ReadsEquiv aag (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) :=
  { h with states := fun d hd => (h.states d hd).fixF, curSc := fun _ => rfl, consumedTime := rfl, domainTime := rfl, curTime := rfl, timeState := rfl, lastMachineTime := rfl, irqMasks := rfl, releaseQueue := rfl }

theorem AffectsEquiv.fixF {L : Type} {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.fixF s) (Fl4ProofsA64.P4.fixF t) := fun hc => StatesEquivFor.fixF (h hc)

/-- Every IRQ line is the timer line (for the `handleInterrupt` timer witness). -/
def timerF (σ : State DetExt) : State DetExt := { σ with interruptStates := fun _ => .irqTimer }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem timerF (h : StatesEquivFor P Q R S s t) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.timerF s) (Fl4ProofsA64.P4.timerF t) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := fun _ _ => rfl
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.timerF {L : Type} {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) :
    ReadsEquiv aag (Fl4ProofsA64.P4.timerF s) (Fl4ProofsA64.P4.timerF t) := { h with states := fun d hd => (h.states d hd).timerF }

theorem AffectsEquiv.timerF {L : Type} {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.timerF s) (Fl4ProofsA64.P4.timerF t) := fun hc => StatesEquivFor.timerF (h hc)

/-- **A fully specified scheduling context** (no `Classical.ofNonempty` field): period `10`, one ready refill of `MIN_BUDGET`, two refills at most, bound to thread `1`,
nothing consumed. Exported for the later witnesses (`ConfWitSched`, `ConfWitTopCall`). -/
def scT : SchedContext :=
  { scPeriod := 10, scBudget := MIN_BUDGET, scConsumed := 0, scTcb := some 1, scNtfn := none,
    scRefills := [{ rTime := 0, rAmount := MIN_BUDGET }], scRefillMax := 2, scBadge := 0, scYieldFrom := none, scReplies := [], scSporadic := false }

theorem scT_obj : WitObj 7 (.schedContext scT 0) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨scT, 0, rfl, by decide, (fun t h => by simp [scT] at h; subst h; decide),
    (fun r hr => by simp [scT] at hr), rfl⟩)))))

theorem scT_refills : scT.scRefills ≠ [] := by simp [scT]
theorem scT_period : scT.scPeriod ≠ 0 := by simp [scT]
theorem scT_tcb : scT.scTcb = some 1 := rfl

/-- The witness state: `wuS` with the context `7` replaced by `scT`, the environment fields fixed. -/
def wtS (o : Notification) : State DetExt := fixF (updK (emb (wuS o)) 7 (.schedContext scT 0))

theorem wsT_pairG : ReadsEquiv (wAag gD ExL.lo) (wsT nIdle) (wsT nAct) ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (wsT nIdle) (wsT nAct) := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen (wAag gD ExL.lo) ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  exact ⟨(hR.curUpd_same 1).schedUpd_same .resumeCurThread, (hA.curUpd_same 1).schedUpd_any .resumeCurThread .resumeCurThread⟩

theorem wt_equiv : ReadsEquiv (wAag gD ExL.lo) (wtS nIdle) (wtS nAct) ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (wtS nIdle) (wtS nAct) := by
  have P := wsT_pairG
  have w1 := write2_equiv P.1 P.2 7 (NonArch.schedContext (scW 1) 0) (NonArch.schedContext (scW 1) 0) fun _ => rfl
  have w2 := write2_equiv w1.1 w1.2 1 (NonArch.tcb { tcbF .running none with tcbSchedContext := some 7 })
    (NonArch.tcb { tcbF .running none with tcbSchedContext := some 7 }) fun _ => rfl
  have w3 := write2_equiv (ReadsEquiv.emb w2.1) (AffectsEquiv.emb w2.2) 7 (NonArch.schedContext scT 0) (NonArch.schedContext scT 0) fun _ => rfl
  exact ⟨w3.1.fixF, w3.2.fixF⟩

section
variable (o : Notification)

theorem wt_k7 : (wtS o).kheap 7 = some (.schedContext scT 0) := by
  show (updK (emb (wuS o)) 7 (.schedContext scT 0)).kheap 7 = _
  simp [updK_kheap]

theorem wt_k1 : (wtS o).kheap 1 = some (.tcb { tcbF .running none with tcbSchedContext := some 7 }) := by
  show (updK (emb (wuS o)) 7 (.schedContext scT 0)).kheap 1 = _
  rw [updK_kheap, Function.update_of_ne (by decide)]; exact wuS_k1 o

theorem wt_k0 : (wtS o).kheap 0 = some (.notification o) := by
  show (updK (emb (wuS o)) 7 (.schedContext scT 0)).kheap 0 = _
  rw [updK_kheap, Function.update_of_ne (by decide)]; exact wuS_k0 o

theorem wt_curSc : (wtS o).curSc = 7 := rfl
theorem wt_curThread : (wtS o).curThread = 1 := rfl
theorem wt_sa : (wtS o).schedulerAction = .resumeCurThread := rfl
theorem wt_rq : (wtS o).releaseQueue = [] := rfl
theorem wt_cons : (wtS o).consumedTime = 0 := rfl

end

theorem wt_ne : wtS nIdle ≠ wtS nAct := fun h => by
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [wt_k0] at this
  simp [nIdle, nAct] at this

section Eval
variable (o : Notification)

theorem wt_sched : schedulable 1 (wtS o) = true := by
  simp only [schedulable, optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, Fl4SpecA64.tcbOf, scsOf, scsOfKh, Fl4SpecA64.scOf, wt_k1, wt_k7, wt_rq]
  simp [runnable, scActive, activeSc, MIN_REFILLS, scT, tcbF]

theorem wt_suff_eq : readScRefillSufficient (Z := DetExt) 7 0 (wtS o) = some true := by
  unfold readScRefillSufficient
  simp only [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq (wt_k7 o), if_neg scT_refills]
  simpa [Lookup.oreturn, scT, scW, refillHd, the] using (refill_scW 1 0).2

theorem wt_dom : isCurDomainExpired (wtS o) = false := by
  simp [isCurDomainExpired, wtS, fixF, maxTime_ne]

/-- **`checkBudget` on the witness state** has the one outcome `true`, the state unchanged (the budget is sufficient, the domain not expired). -/
theorem wt_cb (x : Bool × State DetExt) : x ∈ ((checkBudget : SMonad DetExt Bool) (wtS o)).1 ↔ x = (true, wtS o) := by
  unfold checkBudget
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    have e1 : y1 = ((wtS o).curSc, wtS o) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = ((wtS o).consumedTime, wtS o) := hy2
    rw [e2] at h2
    obtain ⟨⟨b, st⟩, hy3, h3⟩ := bind_mem h2
    obtain ⟨hf, hs⟩ := getsThe_mem' hy3
    dsimp only at hf hs h3
    subst hs
    have hb : b = true := Option.some.inj (hf.symm.trans (wt_suff_eq o))
    subst hb
    rw [if_pos rfl] at h3
    obtain ⟨z, hz, h4⟩ := bind_mem h3
    have ez : z = (isCurDomainExpired (wtS o), wtS o) := hz
    rw [ez] at h4
    rw [pure_mem h4, wt_dom]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨((wtS o).curSc, wtS o), rfl, bind_mem' ⟨((wtS o).consumedTime, wtS o), rfl, bind_mem' ⟨(true, wtS o), getsThe_mem _ (wt_suff_eq o), ?_⟩⟩⟩
    rw [if_pos rfl]
    refine bind_mem' ⟨(isCurDomainExpired (wtS o), wtS o), rfl, ?_⟩
    rw [wt_dom]
    rfl

theorem wt_gai : gaiRes (wtS o).machineState = none := by
  simp [gaiRes, wtS, fixF]

theorem doMachineOp_mem_rev {α : Type} {mop : NonDet MachineState α} {σ : State DetExt} {r : α} {ms' : MachineState}
    (h : (r, ms') ∈ (mop σ.machineState).1) : (r, { σ with machineState := ms' }) ∈ ((doMachineOp mop : SMonad DetExt α) σ).1 :=
  ⟨(σ.machineState, σ), rfl, ((r, ms'), σ), ⟨h, rfl⟩, ((), { σ with machineState := ms' }), rfl, rfl⟩

theorem wt_gai_rev : (none, { (wtS o).machineState with irqState := (wtS o).machineState.irqState + 1 }) ∈
    ((getActiveIRQ true : MachineMonad (Option Irq)) (wtS o).machineState).1 := by
  unfold getActiveIRQ
  refine ⟨((wtS o).machineState.irqMasks, (wtS o).machineState), rfl, ((), { (wtS o).machineState with irqState := (wtS o).machineState.irqState + 1 }),
    rfl, (irqOracle ((wtS o).machineState.irqState + 1), { (wtS o).machineState with irqState := (wtS o).machineState.irqState + 1 }), rfl, ?_⟩
  have hm : (wtS o).machineState.irqMasks = fun _ => true := rfl
  simp [hm]

/-- **`maybeHandleInterrupt true` on the witness state** (every IRQ masked: no active IRQ, `handleSpuriousIrq`): the one outcome advances the IRQ counter. -/
theorem wt_mhi (x : Unit × State DetExt) :
    x ∈ ((maybeHandleInterrupt true : SMonad DetExt Unit) (wtS o)).1 ↔ x = ((), irqSet (wtS o) ((wtS o).machineState.irqState + 1)) := by
  unfold maybeHandleInterrupt
  constructor
  · intro hx
    obtain ⟨⟨a1, a2⟩, ha, hx1⟩ := bind_mem hx
    obtain ⟨ms4, hs4, hm4⟩ := doMachineOp_mem ha
    obtain ⟨hms4, hga⟩ := gai_mem hm4
    dsimp only at hs4 hga hx1 hms4
    rw [hga, wt_gai] at hx1
    have e : x = ((), a2) := hx1
    rw [e, hs4, hms4]
    rfl
  · intro hx
    subst hx
    refine bind_mem' ⟨(none, { wtS o with machineState := { (wtS o).machineState with irqState := (wtS o).machineState.irqState + 1 } }),
      doMachineOp_mem_rev (wt_gai_rev o), ?_⟩
    rfl

/-- **`preemptionPath`'s prefix on the witness state**: the one outcome leaves the state unchanged. -/
theorem wt_pp (r : Unit × State DetExt) : r ∈ ((ppPre : SMonad DetExt Unit) (wtS o)).1 ↔ r = ((), wtS o) := by
  unfold ppPre
  have hsch : schedulable (wtS o).curThread (wtS o) = true := wt_sched o
  constructor
  · intro hr
    obtain ⟨y1, hy1, h1⟩ := bind_mem hr
    have e1 : y1 = ((wtS o).curThread, wtS o) := hy1
    rw [e1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = (schedulable (wtS o).curThread (wtS o), wtS o) := hy2
    rw [e2, hsch] at h2
    dsimp only at h2
    rw [if_pos rfl] at h2
    obtain ⟨c, hc, h3⟩ := bind_mem h2
    have ec := (wt_cb o c).1 hc
    rw [ec] at h3
    exact pure_mem h3
  · intro hr
    subst hr
    refine bind_mem' ⟨((wtS o).curThread, wtS o), rfl, bind_mem' ⟨(true, wtS o), by rw [← hsch]; rfl, ?_⟩⟩
    dsimp only
    rw [if_pos rfl]
    exact bind_mem' ⟨(true, wtS o), (wt_cb o _).2 rfl, rfl⟩

theorem whileLoop_stop {α : Type} {C : α → State DetExt → Prop} {B : α → SMonad DetExt α} {r : α} {s : State DetExt} {x : α × State DetExt}
    (h : ¬ C r s) : x ∈ ((NonDet.whileLoop C B r : SMonad DetExt α) s).1 ↔ x = (r, s) := by
  constructor
  · intro hx
    cases (show NonDet.WhileResults C B r s x from hx) with
    | done _ => rfl
    | step hc _ _ => exact absurd hc h
  · intro hx
    subst hx
    exact NonDet.WhileResults.done h

theorem wt_pos : MIN_BUDGET ≠ 0 := by
  have h : (0 : Ticks) < MIN_BUDGET := MIN_BUDGET_pos'
  rw [BitVec.lt_def] at h
  intro h0
  rw [h0] at h
  simp at h

theorem wt_ho (x : Ticks × State DetExt) : x ∈ ((handleOverrun 7 0 : SMonad DetExt Ticks) (wtS o)).1 ↔ x = (0, wtS o) := by
  unfold handleOverrun
  refine whileLoop_stop ?_
  rw [headRefillOverrun_eq 0 (wt_k7 o)]
  simp [refillHd, scT, the]
  exact fun h => absurd h wt_pos

theorem wt_hi (x : Unit × State DetExt) : x ∈ ((headInsufficientLoop 7 : SMonad DetExt Unit) (wtS o)).1 ↔ x = ((), wtS o) := by
  unfold headInsufficientLoop
  refine whileLoop_stop ?_
  rw [refillHeadInsufficient_eq (wt_k7 o)]
  simp [refillHd, scT, the, BitVec.lt_def]

theorem wt_rr (x : Bool × State DetExt) : x ∈ ((isRoundRobin 7 : SMonad DetExt Bool) (wtS o)).1 → x = (false, wtS o) := by
  intro hx
  unfold isRoundRobin at hx
  obtain ⟨y, hy, h2⟩ := bind_mem hx
  obtain ⟨n, hk, hs⟩ := getSchedContext_mem hy
  have hsc : y.1 = scT := (KernelObject.schedContext.inj (Option.some.inj (hk.symm.trans (wt_k7 o)))).1
  have e : x = (decide (y.1.scPeriod = 0), y.2) := pure_mem h2
  rw [e, hs, hsc]
  simp [scT]

theorem wt_rb (x : Unit × State DetExt) : x ∈ ((refillBudgetCheckAt 7 0 : SMonad DetExt Unit) (wtS o)).1 → x = ((), wtS o) := by
  intro hx
  unfold refillBudgetCheckAt at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := wt_rr o y1 hy1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = ((), wtS o) := by obtain ⟨hp, e⟩ : _ ∧ y2 = ((), wtS o) := hy2; exact e
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (wt_ho o y3).1 hy3
  rw [e3] at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨hh, hs4⟩ := getsThe_mem' hy4
  dsimp only at h4 hs4
  rw [hs4] at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  rcases when_memT hy5 with ⟨hc, -⟩ | ⟨-, e5⟩
  · exact absurd hc.1 (by simp)
  · rw [e5] at h5
    exact (wt_hi o x).1 h5

theorem wt_idle : (7 : ObjRef) ≠ idleScPtr := by decide

theorem scT_consumed : { scT with scConsumed := scT.scConsumed + 0 } = scT := by simp [scT]

theorem wt_upd7 : updK (wtS o) 7 (.schedContext scT 0) = wtS o := updK_same (wt_k7 o)

/-- The refill step of `chargeBudget` on the witness state changes nothing. -/
theorem wt_cbody (x : Unit × State DetExt) : x ∈ ((chargeBody 7 0 : SMonad DetExt Unit) (wtS o)).1 → x = ((), wtS o) := by
  intro hx
  unfold chargeBody at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := wt_rr o y1 hy1
  rw [e1] at h1
  dsimp only at h1
  rw [if_neg (by simp)] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := wt_rb o y2 hy2
  rw [e2] at h2
  rw [updateSchedContext_eq _ (wt_k7 o), scT_consumed] at h2
  rw [Set.mem_singleton_iff.mp h2, wt_upd7]

/-- **The prefix `chargeMid` of `chargeBudget` on the witness state** (nothing consumed, the budget sufficient) changes nothing. -/
theorem wt_cm (x : Unit × State DetExt) : x ∈ ((chargeMid 0 : SMonad DetExt Unit) (wtS o)).1 → x = ((), wtS o) := by
  intro hx
  unfold chargeMid at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = ((wtS o).curSc, wtS o) := hy1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have ex : x = ((), { y2.2 with consumedTime := 0 }) := h2
  rcases when_memT hy2 with ⟨-, hm⟩ | ⟨hn, -⟩
  · have := wt_cbody o y2 (chargeBody_of hm)
    rw [ex, this]
    rfl
  · exact absurd (not_not.mp hn) wt_idle

theorem wt_witSt (ho : o = nIdle ∨ o = nAct) : WitSt (trunc (wtS o)) :=
  ((wuS_witSt o ho).upd 7 scT_obj).of_eq rfl rfl rfl rfl

theorem WitObj.tcb_inv {p : ObjRef} {x : Tcb} (h : WitObj p (.tcb x)) : p ≠ 0 ∧ WitTcb x := by
  rcases h with ⟨_, h, _⟩ | ⟨x', h, hp, hw⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  all_goals try cases h
  exact ⟨hp, hw⟩

theorem wt_noto : NoTimeoutPre true (wtS o) := by
  intro _ sc n _ _ x hx _ c hc
  have hk : (wtS o).kheap (wtS o).curThread = some (.tcb { tcbF .running none with tcbSchedContext := some 7 }) := wt_k1 o
  rw [hk] at hx
  have hxe := (KernelObject.tcb.inj (Option.some.inj hx)).symm
  have hcap : capsOfState (wtS o) (getTcbTimeoutHandlerPtr (wtS o).curThread) = some (tcbF .running none).tcbTimeoutHandler := by
    show (match (wtS o).kheap (wtS o).curThread with | some ko => capOf ko (tcbCnodeIndex 4) | none => none) = _
    rw [hk]
    exact tcbCnodeMap_field _ (by decide)
  have := Option.some.inj (hcap.symm.trans hc)
  rw [← this]
  simp [tcbF, defaultTcb, isEpCap]

theorem wt_post (ho : o = nIdle ∨ o = nAct) : PostponePre (wAag gD ExL.lo) ExL.lo (wtS o) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sc n tp hk hs
    rw [show (wtS o).curSc = 7 from rfl, wt_k7] at hk
    have := (KernelObject.schedContext.inj (Option.some.inj hk)).1
    rw [← this] at hs
    obtain rfl : tp = 1 := (Option.some.inj hs).symm
    exact canRead_subject (by simp [wAag])
  · show List.Pairwise _ (wtS o).releaseQueue
    rw [wt_rq]
    exact List.Pairwise.nil
  · intro y sc h
    have h' : (getTcb y (wtS o)).bind (fun a => some a.tcbSchedContext) = some (some sc) := h
    cases hg : getTcb y (wtS o) with
    | none => simp [hg] at h'
    | some x =>
      simp [hg] at h'
      obtain ⟨hy0, hw⟩ := WitObj.tcb_inv ((wt_witSt o ho).shape y (.tcb x) (getTcb_kheapZ hg))
      have hs0 := hw.sc sc h'
      have hyl : (wAag gD ExL.lo).objAbs y = ExL.lo := if_neg hy0
      have hsl : (wAag gD ExL.lo).objAbs sc = ExL.lo := if_neg hs0
      refine ⟨fun _ => canRead_subject (by simpa [wAag] using hsl), fun ha => ⟨ha.1, ?_⟩⟩
      have h2 := ha.2
      rw [hyl] at h2
      rw [hsl]
      exact h2

/-- **`preemptionPath` on the witness state** has the one outcome that advances the IRQ counter. -/
theorem wt_ppath (x : Unit × State DetExt) :
    x ∈ ((preemptionPath : SMonad DetExt Unit) (wtS o)).1 ↔ x = ((), irqSet (wtS o) ((wtS o).machineState.irqState + 1)) := by
  constructor
  · intro hx
    obtain ⟨r, hr, h2⟩ := pp_split hx
    rw [(wt_pp o r).1 hr] at h2
    exact (wt_mhi o x).1 h2
  · intro hx
    have hsch : schedulable (wtS o).curThread (wtS o) = true := wt_sched o
    unfold preemptionPath
    refine bind_mem' ⟨((wtS o).curThread, wtS o), rfl, bind_mem' ⟨(true, wtS o), by rw [← hsch]; rfl, ?_⟩⟩
    rw [if_pos rfl]
    exact bind_mem' ⟨(true, wtS o), (wt_cb o _).2 rfl, (wt_mhi o x).2 hx⟩

theorem wt_canRead {p : ObjRef} (hp : p ≠ 0) : (wAag gD ExL.lo).canRead p := canRead_subject (if_neg hp)

/-- **Freeze-gate witness for `preemptionPath_rr`** (and through it `ppPre_rr`, `checkBudget_rr`, `maybeHandleInterrupt_rr`, `PostponePre`), policy `wAag gD lo`
(`PolicyWfNI`): the two states are `ReadsEquiv`/`AffectsEquiv` and **differ** (hidden notification `0`); every premise holds in both runs at once; the one outcome of each run
exists, the outcomes are equivalent and **differ**. No hook. -/
theorem preemption_witness :
    ReadsEquiv (wAag gD ExL.lo) (wtS nIdle) (wtS nAct) ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (wtS nIdle) (wtS nAct) ∧ wtS nIdle ≠ wtS nAct ∧
    ∃ x y : Unit × State DetExt, x ∈ ((preemptionPath : SMonad DetExt Unit) (wtS nIdle)).1 ∧ y ∈ ((preemptionPath : SMonad DetExt Unit) (wtS nAct)).1 ∧
      ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hI, hA⟩ := wt_equiv
  have hx : ((), irqSet (wtS nIdle) ((wtS nIdle).machineState.irqState + 1)) ∈ ((preemptionPath : SMonad DetExt Unit) (wtS nIdle)).1 := (wt_ppath nIdle _).2 rfl
  have hy : ((), irqSet (wtS nAct) ((wtS nAct).machineState.irqState + 1)) ∈ ((preemptionPath : SMonad DetExt Unit) (wtS nAct)).1 := (wt_ppath nAct _).2 rfl
  have hM : ∀ r ∈ ((ppPre : SMonad DetExt Unit) (wtS nIdle)).1, ∀ r' ∈ ((ppPre : SMonad DetExt Unit) (wtS nAct)).1, MhiPre (wAag gD ExL.lo) r.2 r'.2 := by
    intro r hr r' hr'
    rw [(wt_pp _ r).1 hr, (wt_pp _ r').1 hr']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro irq h <;> rw [wt_gai] at h <;> cases h
  have rr := preemptionPath_rr (wAag gD ExL.lo) ExL.lo hI hA (wt_canRead (p := 7) (by decide)) (wt_canRead (p := 1) (by decide))
    ⟨scT, 0, wt_k7 _⟩ ⟨_, wt_k1 _⟩
    (fun xt hxt sc hsc => by
      rw [show (wtS nIdle).curThread = 1 from rfl, wt_k1] at hxt
      obtain rfl := (KernelObject.tcb.inj (Option.some.inj hxt)).symm
      obtain rfl : sc = 7 := (Option.some.inj hsc).symm
      exact wt_canRead (by decide))
    (fun p h => by rw [wt_sa] at h; cases h) (fun p _ _ h => by rw [wt_sa] at h; cases h)
    (fun u hu => by rw [wt_cm nIdle u hu]; exact ⟨wt_noto _, wt_post _ (Or.inl rfl)⟩)
    (fun u hu => by rw [wt_cm nAct u hu]; exact wt_post _ (Or.inr rfl)) hM hx hy
  refine ⟨hI, hA, wt_ne, _, _, hx, hy, rr.1, rr.2, fun h => wt_ne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [irqSet, wt_k0] at this
  simp [nIdle, nAct] at this

/-- **`checkBudgetRestart` on the witness state**: the budget is sufficient, so the thread is not restarted; the one outcome is `true`, the state unchanged. -/
theorem wt_cbr (x : Bool × State DetExt) : x ∈ ((checkBudgetRestart : SMonad DetExt Bool) (wtS o)).1 ↔ x = (true, wtS o) := by
  have hk : (wtS o).kheap (wtS o).curThread = some (.tcb { tcbF .running none with tcbSchedContext := some 7 }) := wt_k1 o
  have hg : getThreadState (wtS o).curThread (wtS o) = ({(ThreadState.running, wtS o)}, False) := threadGet_eq _ hk
  unfold checkBudgetRestart
  constructor
  · intro hx
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    rw [(wt_cb o y1).1 hy1] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have e2 : y2 = ((wtS o).curThread, wtS o) := hy2
    rw [e2] at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2
    rw [hg] at hy3
    rw [Set.mem_singleton_iff.mp hy3] at h3
    obtain ⟨y4, hy4, h4⟩ := bind_mem h3
    rcases when_memT hy4 with ⟨hc, -⟩ | ⟨-, e4⟩
    · exact absurd rfl hc.1
    · rw [e4] at h4
      exact pure_mem h4
  · intro hx
    subst hx
    refine bind_mem' ⟨(true, wtS o), (wt_cb o _).2 rfl, bind_mem' ⟨((wtS o).curThread, wtS o), rfl, bind_mem' ⟨(ThreadState.running, wtS o), by rw [hg]; rfl, ?_⟩⟩⟩
    refine bind_mem' ⟨((), wtS o), ?_, rfl⟩
    unfold NonDet.when
    rw [if_neg (by simp)]
    rfl

/-- **Freeze-gate witness for `checkBudgetRestart_rr`** (policy `wAag gD lo`): the same pair of states, every premise (including `hpost`) holds, the outcomes are equal in value,
`ReadsEquiv` / `AffectsEquiv`, and the states differ. -/
theorem checkBudgetRestart_witness :
    ∃ x y : Bool × State DetExt, x ∈ ((checkBudgetRestart : SMonad DetExt Bool) (wtS nIdle)).1 ∧ y ∈ ((checkBudgetRestart : SMonad DetExt Bool) (wtS nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hI, hA⟩ := wt_equiv
  have rr := checkBudgetRestart_rr (wAag gD ExL.lo) ExL.lo hI hA (wt_canRead (p := 7) (by decide)) (wt_canRead (p := 1) (by decide))
    ⟨scT, 0, wt_k7 _⟩ ⟨_, wt_k1 _⟩
    (fun xt hxt sc hsc => by
      rw [show (wtS nIdle).curThread = 1 from rfl, wt_k1] at hxt
      obtain rfl := (KernelObject.tcb.inj (Option.some.inj hxt)).symm
      obtain rfl : sc = 7 := (Option.some.inj hsc).symm
      exact wt_canRead (by decide))
    (fun p h => by rw [wt_sa] at h; cases h) (fun p _ _ h => by rw [wt_sa] at h; cases h)
    (fun u hu => by rw [wt_cm nIdle u hu]; exact ⟨wt_noto _, wt_post _ (Or.inl rfl)⟩)
    (fun u hu => by rw [wt_cm nAct u hu]; exact wt_post _ (Or.inr rfl))
    (fun r hr => by
      rw [(wt_cb nIdle r).1 hr]
      refine ⟨wt_canRead (p := 1) (by decide), fun xt hxt sc hsc => ?_⟩
      have hxt' : (wtS nIdle).kheap 1 = some (.tcb xt) := hxt
      rw [wt_k1] at hxt'
      obtain rfl := (KernelObject.tcb.inj (Option.some.inj hxt')).symm
      obtain rfl : sc = 7 := (Option.some.inj hsc).symm
      exact wt_canRead (by decide))
    ((wt_cbr nIdle _).2 rfl) ((wt_cbr nAct _).2 rfl)
  exact ⟨_, _, (wt_cbr nIdle _).2 rfl, (wt_cbr nAct _).2 rfl, rr.1, rr.2.1, rr.2.2, wt_ne⟩

/-- **The release-queue premises of `postpone_rr` / `tcbReleaseEnqueue_rr`** (`RelSorted ∧ SchedRead`, with the readable binding of the current context) hold in both runs of the pair. -/
theorem wit_relEnqueue : PostponePre (wAag gD ExL.lo) ExL.lo (wtS nIdle) ∧ PostponePre (wAag gD ExL.lo) ExL.lo (wtS nAct) ∧ wtS nIdle ≠ wtS nAct :=
  ⟨wt_post _ (Or.inl rfl), wt_post _ (Or.inr rfl), wt_ne⟩

/-- **Freeze-gate witness for `handleInterrupt_rr`, the timer line** (policy `wAag gD lo`): every IRQ line of the witness pair is the timer, IRQ `0` (readable) fires; the outcomes
(`ackDeadlineIRQ`, `reprogramTimer := true`, ack) exist, are `ReadsEquiv` / `AffectsEquiv`, and **differ**. -/
theorem handleInterrupt_witness :
    ∃ x y : Unit × State DetExt, x ∈ ((handleInterrupt 0 : SMonad DetExt Unit) (timerF (wtS nIdle))).1 ∧ y ∈ ((handleInterrupt 0 : SMonad DetExt Unit) (timerF (wtS nAct))).1 ∧
      ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have mem : ∀ o, (((), { timerF (wtS o) with reprogramTimer := true }) : Unit × State DetExt) ∈ ((handleInterrupt 0 : SMonad DetExt Unit) (timerF (wtS o))).1 := by
    intro o
    unfold handleInterrupt
    have hn : ¬ ((0 : Irq) > maxIRQ) := by simp [BitVec.lt_def]
    rw [if_neg hn]
    refine bind_mem' ⟨(IrqState.irqTimer, timerF (wtS o)), rfl, ?_⟩
    exact bind_mem' ⟨((), timerF (wtS o)), doMachineOp_mem_rev rfl, bind_mem' ⟨((), { timerF (wtS o) with reprogramTimer := true }), rfl, doMachineOp_mem_rev rfl⟩⟩
  obtain ⟨hI, hA⟩ := wt_equiv
  have hI' := hI.timerF
  have hA' := hA.timerF
  have rr := handleInterrupt_rr (wAag gD ExL.lo) ExL.lo hI' hA' 0 (Or.inr (SubjectReads.lrefl)) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (mem nIdle) (mem nAct)
  refine ⟨_, _, mem nIdle, mem nAct, rr.1, rr.2, fun h => wt_ne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [timerF, wt_k0] at this
  simp [nIdle, nAct] at this

end Eval

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e (1/2): the clock and the work-unit counter** (l4v `preemption_point_reads_respects`;
port of `Fl4ProofsA64/P4/ConfInvPreempt.lean`, first half).

Run lemmas of `liftE`/`returnOk`/`assertE`, the work-unit counter (`wuSet`, `updateWU_mem`, `resetWU_mem`, `orChoiceE_wl`), the clock
(`clkSet`, `gctCur`, `gct_mem`, `tsArgs`, `tsF`, `uts_mem`: `updateTimeStamp` is a function of the machine clock, `curTime`, `consumedTime`,
`domainTime`) and the IRQ counter (`irqSet`), each with its `ReadsEquivX`/`AffectsEquivX` preservation. `ConfPreemptX2` proves `preemptionPoint_rr`.
No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfHoareX
import Fl4Proofs.P4.ConfBaseX
import Fl4Proofs.P4.AcCsMon

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### Small monad helpers -/

theorem liftE_okD {ε α : Type} {σ : State DetExt} {m : SMonad DetExt α} {a : α} {s' : State DetExt}
    (h : (Except.ok a, s') ∈ ((NonDetE.liftE m : NonDetE (State DetExt) ε α) σ).1) : (a, s') ∈ (m σ).1 := by
  obtain ⟨a', s'', h', e⟩ := liftE_mem h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have := Except.ok.inj e1
  subst this; subst e2
  exact h'

theorem liftE_err {ε α : Type} {σ : State DetExt} {m : SMonad DetExt α} {e : ε} {s' : State DetExt}
    (h : (Except.error e, s') ∈ ((NonDetE.liftE m : NonDetE (State DetExt) ε α) σ).1) : False := by
  obtain ⟨a', s'', h', e'⟩ := liftE_mem h
  cases (Prod.mk.inj e').1

theorem liftE_fail {ε α : Type} {σ : State DetExt} {x : Except ε α × State DetExt}
    (h : x ∈ ((NonDetE.liftE NonDet.fail : NonDetE (State DetExt) ε α) σ).1) : False := by
  obtain ⟨a, s', ha, -⟩ := liftE_mem h
  simp [NonDet.fail] at ha

theorem returnOk_run {ε α : Type} {σ s1 : State DetExt} {a b : α}
    (h : (Except.ok a, s1) ∈ ((NonDetE.returnOk b : NonDetE (State DetExt) ε α) σ).1) : a = b ∧ s1 = σ := by
  have := returnOkE_mem h
  exact ⟨Except.ok.inj (Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

theorem assertE_ok {ε : Type} {P : Prop} {σ s' : State DetExt} {u : Unit}
    (h : (Except.ok u, s') ∈ ((NonDetE.assertE P : NonDetE (State DetExt) ε Unit) σ).1) : P ∧ s' = σ := by
  unfold NonDetE.assertE at h
  obtain ⟨hP, e⟩ := liftE_okD h
  exact ⟨hP, (Prod.mk.inj e).2⟩

theorem liftE_gets {ε β : Type} {f : State DetExt → β} {σ s' : State DetExt} {a : β}
    (h : (Except.ok a, s') ∈ ((NonDetE.liftE (NonDet.gets f) : NonDetE (State DetExt) ε β) σ).1) : a = f σ ∧ s' = σ := by
  have := liftE_okD h
  have e : (a, s') = (f σ, σ) := this
  exact ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩


/-! ### The work-unit counter -/

theorem doExtendedOp_run {σ : State DetExt} {eop : NonDet DetState Unit} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp eop : SMonad DetExt Unit) σ).1) :
    ∃ σ'', ((), σ'') ∈ (eop σ).1 ∧ x = ((), { σ with exst := σ''.exst }) := by
  unfold doExtendedOp at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have e : y = (σ, σ) := hy
  subst e
  obtain ⟨⟨⟨a, es⟩, s2⟩, hz, h2⟩ := bind_mem h1
  obtain ⟨hz1, hz2⟩ := hz
  have hz1' : (a, es) ∈ (eop σ).1 := by simpa only [NonDet.mkEf, StateExt.wrapExtOp] using hz1
  have hs2 : s2 = σ := hz2
  subst hs2
  exact ⟨es, hz1', h2⟩

def wuSet (σ : State DetExt) (w : Word) : State DetExt := { σ with exst := { σ.exst with workUnitsCompletedInternal := w } }

theorem updateWU_mem {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((doExtendedOp updateWorkUnits : SMonad DetExt Unit) σ).1) :
    x = ((), wuSet σ (σ.exst.workUnitsCompletedInternal + 1)) := by
  obtain ⟨σ'', h1, ex⟩ := doExtendedOp_run h
  have e : σ'' = workUnitsCompletedUpdate (fun _ => workUnitsCompleted σ + 1) σ := (Prod.mk.inj (show ((), σ'') = _ from h1)).2
  rw [ex, e]
  rfl

theorem resetWU_mem {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((doExtendedOp resetWorkUnits : SMonad DetExt Unit) σ).1) :
    x = ((), wuSet σ 0) := by
  obtain ⟨σ'', h1, ex⟩ := doExtendedOp_run h
  have e : σ'' = workUnitsCompletedUpdate (fun _ => 0) σ := (Prod.mk.inj (show ((), σ'') = _ from h1)).2
  rw [ex, e]
  rfl

/-! ### The clock and the IRQ counter -/

/-- The state with the machine's IRQ counter replaced. -/
def irqSet (σ : State DetExt) (i : Nat) : State DetExt := { σ with machineState := { σ.machineState with irqState := i } }

/-- The state with the machine clock, the three time counters and nothing else replaced. -/
def clkSet (σ : State DetExt) (ts : Nat) (lt ct cons dom : Word64) : State DetExt :=
  { σ with machineState := { σ.machineState with timeState := ts, lastMachineTime := lt }, curTime := ct, consumedTime := cons, domainTime := dom }
namespace StatesEquivForX

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop} {s t : State DetExt}

theorem wuSet (h : StatesEquivForX P Q R S T s t) (w w' : Word) :
    StatesEquivForX P Q R S T (Fl4Proofs.P4.wuSet s w) (Fl4Proofs.P4.wuSet t w') := { h with }

theorem clkSet (h : StatesEquivForX P Q R S T s t) (ts : Nat) (lt ct cons dom : Word64) :
    StatesEquivForX P Q R S T (Fl4Proofs.P4.clkSet s ts lt ct cons dom) (Fl4Proofs.P4.clkSet t ts lt ct cons dom) := { h with }

theorem irqSet (h : StatesEquivForX P Q R S T s t) (i i' : Nat) :
    StatesEquivForX P Q R S T (Fl4Proofs.P4.irqSet s i) (Fl4Proofs.P4.irqSet t i') := { h with }

end StatesEquivForX

theorem ReadsEquivX.wuSet {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) {w w' : Word} (hw : w = w') :
    ReadsEquivX aag (wuSet s w) (wuSet t w') :=
  { h with states := fun d hd => (h.states d hd).wuSet w w', workUnits := hw }

theorem AffectsEquivX.wuSet {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (w w' : Word) :
    AffectsEquivX aag l (wuSet s w) (wuSet t w') := fun hc => StatesEquivForX.wuSet (h hc) w w'

/-- **The branch of `preemptionPoint`'s `orChoiceE`** is decided by the work-unit counter. -/
theorem orChoiceE_wl {α : Type} {σ : State DetExt} {f g : NonDetE (State DetExt) Unit α} {x : Except Unit α × State DetExt}
    (h : x ∈ ((orChoiceE workUnitsLimitReached f g : NonDetE (State DetExt) Unit α) σ).1) :
    ∃ b : Bool, b = decide (workUnitsLimit ≤ σ.exst.workUnitsCompletedInternal) ∧
      x ∈ ((if b = true then f else g : NonDetE (State DetExt) Unit α) σ).1 := by
  unfold orChoiceE at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, -⟩
  swap
  · obtain ⟨a0, s0, -, e0⟩ := liftE_mem h1
    cases (Prod.mk.inj e0).1
  have hg : (a, s1) = (σ, σ) := liftE_okD h1
  have ha : a = σ := (Prod.mk.inj hg).1
  have hs1 : s1 = σ := (Prod.mk.inj hg).2
  rw [ha, hs1] at h2
  rcases bindE_mem h2 with ⟨p, s2, h3, h4⟩ | ⟨e, s2, h3, -⟩
  swap
  · obtain ⟨a3, s3, -, e3⟩ := liftE_mem h3
    cases (Prod.mk.inj e3).1
  obtain ⟨hmem, hst⟩ := liftE_okD h3
  obtain ⟨rv, es⟩ := p
  have hs2 : s2 = σ := hst
  rw [hs2] at h4
  have hm : (rv, es) ∈ (workUnitsLimitReached σ).1 := by
    simpa only [NonDet.mkEf, StateExt.wrapExtBool] using hmem
  have hrv : rv = decide (workUnitsLimit ≤ σ.exst.workUnitsCompletedInternal) := by
    obtain ⟨y1, hy1, h5⟩ := hm
    have e1 : y1 = (workUnitsCompleted σ, σ) := hy1
    rw [e1] at h5
    exact (Prod.mk.inj h5).1
  exact ⟨rv, hrv, h4⟩

theorem ReadsEquivX.clkSet {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (ts : Nat) (lt ct cons dom : Word64) :
    ReadsEquivX aag (clkSet s ts lt ct cons dom) (clkSet t ts lt ct cons dom) :=
  { h with states := fun d hd => (h.states d hd).clkSet ts lt ct cons dom, curTime := rfl, consumedTime := rfl, domainTime := rfl,
           timeState := rfl, lastMachineTime := rfl }

theorem AffectsEquivX.clkSet {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (ts : Nat) (lt ct cons dom : Word64) :
    AffectsEquivX aag l (clkSet s ts lt ct cons dom) (clkSet t ts lt ct cons dom) := fun hc => StatesEquivForX.clkSet (h hc) ts lt ct cons dom

theorem ReadsEquivX.irqSet {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) {i i' : Nat} (hi : i = i') :
    ReadsEquivX aag (irqSet s i) (irqSet t i') :=
  { h with states := fun d hd => (h.states d hd).irqSet i i', irqState := hi }

theorem AffectsEquivX.irqSet {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (i i' : Nat) :
    AffectsEquivX aag l (irqSet s i) (irqSet t i') := fun hc => StatesEquivForX.irqSet (h hc) i i'

/-- The new clock value of `getCurrentTime` from the old counters. -/
def gctCur (ts : Nat) (lt : Word64) : Word64 :=
  BitVec.ofNat 64 (min (unat (-(getCurrentTimeBuffer + 1))) (unat lt + timeOracle (ts + 1)))

theorem gct_mem {ms ms' : MachineState} {r : Word64} (h : (r, ms') ∈ (getCurrentTime ms).1) :
    r = gctCur ms.timeState ms.lastMachineTime ∧
      ms' = { ms with timeState := ms.timeState + 1, lastMachineTime := gctCur ms.timeState ms.lastMachineTime } := by
  unfold getCurrentTime at h
  obtain ⟨y1, hy1, h1⟩ := h
  have e1 : y1 = ((), { ms with timeState := ms.timeState + 1 }) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := h1
  have e2 : y2 = (timeOracle (ms.timeState + 1), { ms with timeState := ms.timeState + 1 }) := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := h2
  have e3 : y3 = (ms.lastMachineTime, { ms with timeState := ms.timeState + 1 }) := hy3
  subst e3
  obtain ⟨y4, hy4, h4⟩ := h3
  have e4 : y4 = (unat ms.lastMachineTime, { ms with timeState := ms.timeState + 1 }) := hy4
  subst e4
  obtain ⟨y5, hy5, h5⟩ := h4
  have e5 : y5 = (min (unat (-(getCurrentTimeBuffer + 1))) (unat ms.lastMachineTime + timeOracle (ms.timeState + 1)),
      { ms with timeState := ms.timeState + 1 }) := hy5
  subst e5
  obtain ⟨y6, hy6, h6⟩ := h5
  have e6 : y6 = ((), { ms with timeState := ms.timeState + 1, lastMachineTime := gctCur ms.timeState ms.lastMachineTime }) := hy6
  subst e6
  have e7 : (r, ms') = (gctCur ms.timeState ms.lastMachineTime,
      { ms with timeState := ms.timeState + 1, lastMachineTime := gctCur ms.timeState ms.lastMachineTime }) := h6
  exact Prod.mk.inj e7

/-- The arguments of `clkSet` that `updateTimeStamp` computes. -/
def tsArgs (σ : State DetExt) : Nat × Word64 × Word64 × Word64 × Word64 :=
  let T := gctCur σ.machineState.timeState σ.machineState.lastMachineTime
  let c := T - σ.curTime
  (σ.machineState.timeState + 1, T, T, σ.consumedTime + c,
    if numDomains > 1 then (if c + MIN_BUDGET ≥ σ.domainTime then 0 else σ.domainTime - c) else σ.domainTime)

def tsF (σ : State DetExt) : State DetExt :=
  clkSet σ (tsArgs σ).1 (tsArgs σ).2.1 (tsArgs σ).2.2.1 (tsArgs σ).2.2.2.1 (tsArgs σ).2.2.2.2

theorem uts_mem {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ (updateTimeStamp (Z := DetExt) σ).1) : x = ((), tsF σ) := by
  unfold updateTimeStamp at h
  obtain ⟨y1, hy1, h1⟩ := h
  have e1 : y1 = (σ.curTime, σ) := hy1
  subst e1
  obtain ⟨⟨T, s2⟩, hy2, h2⟩ := h1
  obtain ⟨ms', hs2, hT⟩ := doMachineOp_mem hy2
  obtain ⟨hT1, hT2⟩ := gct_mem hT
  dsimp only at hs2 hT1 hT2 h2
  obtain ⟨y3, hy3, h3⟩ := h2
  have e3 : y3 = (T - σ.curTime, s2) := hy3
  subst e3
  obtain ⟨y4, hy4, h4⟩ := h3
  have e4 : y4 = ((), { s2 with curTime := T }) := hy4
  subst e4
  obtain ⟨y5, hy5, h5⟩ := h4
  have e5 : y5 = ((), { s2 with curTime := T, consumedTime := s2.consumedTime + (T - σ.curTime) }) := hy5
  subst e5
  obtain ⟨y6, hy6, h6⟩ := h5
  have e6 : y6 = (s2.domainTime, { s2 with curTime := T, consumedTime := s2.consumedTime + (T - σ.curTime) }) := hy6
  subst e6
  subst hT1
  rw [hT2] at hs2
  subst hs2
  dsimp only at h6
  unfold NonDet.when at h6
  split_ifs at h6 with hnd hc hc'
  all_goals
    have hx : x = _ := h6
    rw [hx]
    first
      | (simp [tsF, tsArgs, clkSet, hnd, hc]; done)
      | (simp [tsF, tsArgs, clkSet, hnd, hc']; done)
      | (simp [tsF, tsArgs, clkSet, hnd]; done)


theorem ReadsEquivX.ts {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) : ReadsEquivX aag (tsF s) (tsF t) := by
  have e : tsArgs s = tsArgs t := by
    unfold tsArgs
    simp only [h.timeState, h.lastMachineTime, h.curTime, h.consumedTime, h.domainTime]
  unfold tsF
  rw [e]
  exact h.clkSet _ _ _ _ _

theorem AffectsEquivX.ts {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (e : tsArgs s = tsArgs t) :
    AffectsEquivX aag l (tsF s) (tsF t) := by
  unfold tsF
  rw [e]
  exact h.clkSet _ _ _ _ _


end

end Fl4Proofs.P4

/-
P4 (DESIGN.md §9), confidentiality **C4, the preemption point at `Z = DetExt`** (l4v `preemption_point_reads_respects`).

`preemptionPoint` counts a work unit (`updateWorkUnits`) and asks `workUnitsLimitReached`; at `Z = DetExt` that is a function of `workUnits`, which `ReadsEquiv` makes equal in the
two runs, so both runs take the same branch (`orChoiceE_wl`). The checking branch resets the counter, runs `updateTimeStamp` (a function of the machine clock, `curTime`,
`consumedTime`, `domainTime`: all compared by `ReadsEquiv`), `getActiveIRQ` (the oracle at `irqState + 1` and the IRQ masks: compared), the domain-expiry test (`domainTime`) and reads the running
scheduling context's `active` flag and refill. It throws when a pending IRQ, an expired domain or an insufficient refill says so; every one of those decisions is the same in both runs, so the two runs
throw together or return together, in `ReadsEquiv`/`AffectsEquiv` states.

**Named premise `[P]`**: the running scheduling context is readable (`aag.canRead s.curSc`): the subject runs on its own SC (carried by the loop invariant of `ConfInvRecDel`'s `RdCtx`). No `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvCdtList

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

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

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem wuSet (h : StatesEquivFor P Q R S s t) (w w' : Word) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.wuSet s w) (Fl4ProofsA64.P4.wuSet t w') where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.wuSet {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) {w w' : Word} (hw : w = w') :
    ReadsEquiv aag (wuSet s w) (wuSet t w') :=
  { h with states := fun d hd => (h.states d hd).wuSet w w', workUnits := hw }

theorem AffectsEquiv.wuSet {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (w w' : Word) :
    AffectsEquiv aag l (wuSet s w) (wuSet t w') := fun hc => StatesEquivFor.wuSet (h hc) w w'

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

/-! ### The clock and the IRQ counter -/

/-- The state with the machine's IRQ counter replaced. -/
def irqSet (σ : State DetExt) (i : Nat) : State DetExt := { σ with machineState := { σ.machineState with irqState := i } }

/-- The state with the machine clock, the three time counters and nothing else replaced. -/
def clkSet (σ : State DetExt) (ts : Nat) (lt ct cons dom : Word64) : State DetExt :=
  { σ with machineState := { σ.machineState with timeState := ts, lastMachineTime := lt }, curTime := ct, consumedTime := cons, domainTime := dom }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem clkSet (h : StatesEquivFor P Q R S s t) (ts : Nat) (lt ct cons dom : Word64) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.clkSet s ts lt ct cons dom) (Fl4ProofsA64.P4.clkSet t ts lt ct cons dom) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

theorem irqSet (h : StatesEquivFor P Q R S s t) (i i' : Nat) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.irqSet s i) (Fl4ProofsA64.P4.irqSet t i') where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.clkSet {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (ts : Nat) (lt ct cons dom : Word64) :
    ReadsEquiv aag (clkSet s ts lt ct cons dom) (clkSet t ts lt ct cons dom) :=
  { h with states := fun d hd => (h.states d hd).clkSet ts lt ct cons dom, curTime := rfl, consumedTime := rfl, domainTime := rfl,
           timeState := rfl, lastMachineTime := rfl }

theorem AffectsEquiv.clkSet {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (ts : Nat) (lt ct cons dom : Word64) :
    AffectsEquiv aag l (clkSet s ts lt ct cons dom) (clkSet t ts lt ct cons dom) := fun hc => StatesEquivFor.clkSet (h hc) ts lt ct cons dom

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


/-! ### The checking branch -/

theorem readScActive_congr {p : ObjRef} {s t : State DetExt} (h : s.kheap p = t.kheap p) : readScActive p s = readScActive p t := by
  unfold readScActive readSchedContext readObject
  rcases hk : t.kheap p with _ | ko
  · simp [bind, ReaderT.bind, h, hk]
  · cases ko <;> simp [bind, ReaderT.bind, h, hk, Lookup.oreturn, Lookup.ofail]

theorem readScRefillSufficient_congr {p : ObjRef} {u : Ticks} {s t : State DetExt} (h : s.kheap p = t.kheap p) :
    readScRefillSufficient p u s = readScRefillSufficient p u t := by
  unfold readScRefillSufficient readRefillHead readSchedContext readObject
  rcases hk : t.kheap p with _ | ko
  · simp [bind, ReaderT.bind, h, hk]
  · cases ko <;> simp [bind, ReaderT.bind, h, hk, Lookup.oreturn, Lookup.ofail, Lookup.oassert] <;> split <;> simp [Lookup.ofail, Lookup.oreturn]

/-- The answer of `getActiveIRQ true` as a function of the masks and the IRQ counter. -/
def gaiRes (ms : MachineState) : Option Irq :=
  if ms.irqMasks (irqOracle (ms.irqState + 1)) = true ∨ (true = true ∧ irqOracle (ms.irqState + 1) ∈ nonKernelIRQs) then none
  else some (irqOracle (ms.irqState + 1))

theorem gai_mem {ms ms' : MachineState} {r : Option Irq} (h : (r, ms') ∈ (getActiveIRQ true ms).1) :
    ms' = { ms with irqState := ms.irqState + 1 } ∧ r = gaiRes ms := by
  unfold getActiveIRQ at h
  obtain ⟨y1, hy1, h1⟩ := h
  have e1 : y1 = (ms.irqMasks, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := h1
  have e2 : y2 = ((), { ms with irqState := ms.irqState + 1 }) := hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := h2
  have e3 : y3 = (irqOracle (ms.irqState + 1), { ms with irqState := ms.irqState + 1 }) := hy3
  subst e3
  dsimp only at h3
  by_cases hc : (ms.irqMasks (irqOracle (ms.irqState + 1)) = true ∨ (true = true ∧ irqOracle (ms.irqState + 1) ∈ nonKernelIRQs))
  · rw [if_pos hc] at h3
    have e : (r, ms') = (none, { ms with irqState := ms.irqState + 1 }) := h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hg : gaiRes ms = none := by unfold gaiRes; exact if_pos hc
    exact ⟨e2, by rw [hg]; exact e1⟩
  · rw [if_neg hc] at h3
    have e : (r, ms') = (some (irqOracle (ms.irqState + 1)), { ms with irqState := ms.irqState + 1 }) := h3
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hg : gaiRes ms = some (irqOracle (ms.irqState + 1)) := by unfold gaiRes; exact if_neg hc
    exact ⟨e2, by rw [hg]; exact e1⟩

theorem ReadsEquiv.irqSet {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) {i i' : Nat} (hi : i = i') :
    ReadsEquiv aag (irqSet s i) (irqSet t i') :=
  { h with states := fun d hd => (h.states d hd).irqSet i i', irqState := hi }

theorem AffectsEquiv.irqSet {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (i i' : Nat) :
    AffectsEquiv aag l (irqSet s i) (irqSet t i') := fun hc => StatesEquivFor.irqSet (h hc) i i'

theorem ReadsEquiv.ts {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) : ReadsEquiv aag (tsF s) (tsF t) := by
  have e : tsArgs s = tsArgs t := by
    unfold tsArgs
    simp only [h.timeState, h.lastMachineTime, h.curTime, h.consumedTime, h.domainTime]
  unfold tsF
  rw [e]
  exact h.clkSet _ _ _ _ _

theorem AffectsEquiv.ts {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (e : tsArgs s = tsArgs t) :
    AffectsEquiv aag l (tsF s) (tsF t) := by
  unfold tsF
  rw [e]
  exact h.clkSet _ _ _ _ _

/-- **`preemptionPoint` respects the equivalence** (l4v `preemption_point_reads_respects`): both runs are preempted or neither is; the states stay equivalent. -/
theorem preemptionPoint_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hcur : aag.canRead s.curSc) {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((preemptionPoint : PMonad DetExt Unit) s).1) (hy : y ∈ ((preemptionPoint : PMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold preemptionPoint at hx hy
  rcases bindE_mem hx with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  swap
  · exact (liftE_err h1).elim
  rcases bindE_mem hy with ⟨b, t1, g1, hy1⟩ | ⟨e, t1, g1, -⟩
  swap
  · exact (liftE_err g1).elim
  have e1 := updateWU_mem (liftE_okD h1)
  have f1 := updateWU_mem (liftE_okD g1)
  obtain ⟨-, es1⟩ := Prod.mk.inj e1
  obtain ⟨-, et1⟩ := Prod.mk.inj f1
  rw [es1] at hx1
  rw [et1] at hy1
  have hwu : s.exst.workUnitsCompletedInternal = t.exst.workUnitsCompletedInternal := hI.workUnits
  have hI1 : ReadsEquiv aag (wuSet s (s.exst.workUnitsCompletedInternal + 1)) (wuSet t (t.exst.workUnitsCompletedInternal + 1)) :=
    hI.wuSet (by rw [hwu])
  have hA1 := hA.wuSet (s.exst.workUnitsCompletedInternal + 1) (t.exst.workUnitsCompletedInternal + 1)
  obtain ⟨bx, hbx, hx2⟩ := orChoiceE_wl hx1
  obtain ⟨by', hby, hy2⟩ := orChoiceE_wl hy1
  have hbb : bx = by' := by
    rw [hbx, hby]
    show decide (workUnitsLimit ≤ s.exst.workUnitsCompletedInternal + 1) = decide (workUnitsLimit ≤ t.exst.workUnitsCompletedInternal + 1)
    rw [hwu]
  subst hbb
  cases bx
  · -- not at the limit: `returnOk ()`
    have ex := returnOkE_mem hx2
    have ey := returnOkE_mem hy2
    rw [ex, ey]
    exact ⟨rfl, hI1, hA1⟩
  · -- the checking branch
    try simp only [↓reduceIte] at hx2 hy2
    rcases bindE_mem hx2 with ⟨u2, s2, h2, hx3⟩ | ⟨e, s2, h2, -⟩
    swap
    · exact (liftE_err h2).elim
    rcases bindE_mem hy2 with ⟨v2, t2, g2, hy3⟩ | ⟨e, t2, g2, -⟩
    swap
    · exact (liftE_err g2).elim
    have e2 := resetWU_mem (liftE_okD h2)
    have f2 := resetWU_mem (liftE_okD g2)
    obtain ⟨-, es2⟩ := Prod.mk.inj e2
    obtain ⟨-, et2⟩ := Prod.mk.inj f2
    rw [es2] at hx3
    rw [et2] at hy3
    have hI2 := hI1.wuSet (rfl : (0 : Word) = 0)
    have hA2 := hA1.wuSet 0 0
    rcases bindE_mem hx3 with ⟨u3, s3, h3, hx4⟩ | ⟨e, s3, h3, -⟩
    swap
    · exact (liftE_err h3).elim
    rcases bindE_mem hy3 with ⟨v3, t3, g3, hy4⟩ | ⟨e, t3, g3, -⟩
    swap
    · exact (liftE_err g3).elim
    have e3 := uts_mem (liftE_okD h3)
    have f3 := uts_mem (liftE_okD g3)
    obtain ⟨-, es3⟩ := Prod.mk.inj e3
    obtain ⟨-, et3⟩ := Prod.mk.inj f3
    rw [es3] at hx4
    rw [et3] at hy4
    have hI3 := hI2.ts
    have hA3 := hA2.ts (by
      unfold tsArgs
      simp only [hI2.timeState, hI2.lastMachineTime, hI2.curTime, hI2.consumedTime, hI2.domainTime])
    -- `getActiveIRQ`
    rcases bindE_mem hx4 with ⟨irq, s4, h4, hx5⟩ | ⟨e, s4, h4, -⟩
    swap
    · exact (liftE_err h4).elim
    rcases bindE_mem hy4 with ⟨irq', t4, g4, hy5⟩ | ⟨e, t4, g4, -⟩
    swap
    · exact (liftE_err g4).elim
    obtain ⟨ms4, hs4, hm4⟩ := doMachineOp_mem (liftE_okD h4)
    obtain ⟨mt4, ht4, hn4⟩ := doMachineOp_mem (liftE_okD g4)
    obtain ⟨hms4, hirq⟩ := gai_mem hm4
    obtain ⟨hmt4, hirq'⟩ := gai_mem hn4
    dsimp only at hs4 ht4 hirq hirq'
    have hgai : irq = irq' := by
      rw [hirq, hirq']
      unfold gaiRes
      rw [hI3.irqMasks, hI3.irqState]
    subst hgai
    have hI4 : ReadsEquiv aag s4 t4 := by
      rw [hs4, ht4, hms4, hmt4]
      exact hI3.irqSet (by rw [hI3.irqState])
    have hA4 : AffectsEquiv aag l s4 t4 := by
      rw [hs4, ht4, hms4, hmt4]
      exact hA3.irqSet _ _
    have hcur4 : aag.canRead s4.curSc := by
      have : s4.curSc = s.curSc := by rw [hs4]; rfl
      rw [this]; exact hcur
    -- the domain-expiry test
    rcases bindE_mem hx5 with ⟨ex, s5, h5, hx6⟩ | ⟨e, s5, h5, -⟩
    swap
    · exact (liftE_err h5).elim
    rcases bindE_mem hy5 with ⟨ex', t5, g5, hy6⟩ | ⟨e, t5, g5, -⟩
    swap
    · exact (liftE_err g5).elim
    obtain ⟨hex, hs5⟩ := liftE_gets h5
    obtain ⟨hex', ht5⟩ := liftE_gets g5
    have hexx : ex = ex' := by
      rw [hex, hex']
      unfold isCurDomainExpired
      rw [hI4.domainTime]
    subst hexx
    rw [hs5] at hx6
    rw [ht5] at hy6
    -- the running scheduling context
    rcases bindE_mem hx6 with ⟨c, s6, h6, hx7⟩ | ⟨e, s6, h6, -⟩
    swap
    · exact (liftE_err h6).elim
    rcases bindE_mem hy6 with ⟨c', t6, g6, hy7⟩ | ⟨e, t6, g6, -⟩
    swap
    · exact (liftE_err g6).elim
    obtain ⟨hc, hs6⟩ := liftE_gets h6
    obtain ⟨hc', ht6⟩ := liftE_gets g6
    have hcc : c = c' := by
      rw [hc, hc']
      exact hI4.curSc (Or.inl hcur4)
    subst hcc
    rw [hs6] at hx7
    rw [ht6] at hy7
    rcases bindE_mem hx7 with ⟨cons, s7, h7, hx8⟩ | ⟨e, s7, h7, -⟩
    swap
    · exact (liftE_err h7).elim
    rcases bindE_mem hy7 with ⟨cons', t7, g7, hy8⟩ | ⟨e, t7, g7, -⟩
    swap
    · exact (liftE_err g7).elim
    obtain ⟨hco, hs7⟩ := liftE_gets h7
    obtain ⟨hco', ht7⟩ := liftE_gets g7
    have hcoo : cons = cons' := by
      rw [hco, hco']
      exact hI4.consumedTime
    subst hcoo
    rw [hs7] at hx8
    rw [ht7] at hy8
    have hkh : s4.kheap c = t4.kheap c := by
      rw [hc]
      exact kheap_eq_of_obs hI4 hA4 (Or.inl hcur4)
    rcases bindE_mem hx8 with ⟨act, s8, h8, hx9⟩ | ⟨e, s8, h8, -⟩
    swap
    · exact (liftE_err h8).elim
    rcases bindE_mem hy8 with ⟨act', t8, g8, hy9⟩ | ⟨e, t8, g8, -⟩
    swap
    · exact (liftE_err g8).elim
    obtain ⟨hac, hs8⟩ := getsThe_mem' (liftE_okD h8)
    obtain ⟨hac', ht8⟩ := getsThe_mem' (liftE_okD g8)
    dsimp only at hac hac' hs8 ht8
    have hact : act = act' := by
      have e1 : readScActive c s4 = readScActive c t4 := readScActive_congr hkh
      rw [e1] at hac
      rw [hac] at hac'
      exact Option.some.inj hac'
    subst hact
    rw [hs8] at hx9
    rw [ht8] at hy9
    rcases bindE_mem hx9 with ⟨suf, s9, h9, hx10⟩ | ⟨e, s9, h9, -⟩
    swap
    · exact (liftE_err h9).elim
    rcases bindE_mem hy9 with ⟨suf', t9, g9, hy10⟩ | ⟨e, t9, g9, -⟩
    swap
    · exact (liftE_err g9).elim
    obtain ⟨hsu, hs9⟩ := liftE_gets h9
    obtain ⟨hsu', ht9⟩ := liftE_gets g9
    have hsuu : suf = suf' := by
      rw [hsu, hsu']
      exact readScRefillSufficient_congr hkh
    subst hsuu
    rw [hs9] at hx10
    rw [ht9] at hy10
    unfold NonDetE.whenE at hx10 hy10
    split_ifs at hx10 hy10 with hP
    · rw [throwE_mem hx10, throwE_mem hy10]
      exact ⟨rfl, hI4, hA4⟩
    · rw [returnOkE_mem hx10, returnOkE_mem hy10]
      exact ⟨rfl, hI4, hA4⟩

end

end Fl4ProofsA64.P4

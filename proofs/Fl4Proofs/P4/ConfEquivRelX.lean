/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C0: `reads_equiv`, `affects_equiv`, `globals_equiv`** (l4v `InfoFlow.thy`, X64
`ArchInfoFlow.thy`), the scheduler relation `SchedEqX` and `ReadsRespectsX`.

The clock (`curTime`, `consumedTime`, `domainTime`, `timeState`, `lastMachineTime`) and the work-unit counter are shared inputs.
`irqMasks` is in `StatesEquivForX`. `x64CurrentCr3` and the TLB are not compared. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfEquivX
import Fl4AcBase.ConfEquivValid

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- l4v `idle_equiv`. -/
def IdleEquivX (s s' : State DetExt) : Prop :=
  s.idleThread = s'.idleThread ∧
  (∀ t t', tcbOf s s.idleThread = some t → tcbOf s' s.idleThread = some t' → t.tcbArch.tcbContext = t'.tcbArch.tcbContext) ∧
  ((∃ t, tcbOf s s.idleThread = some t) ↔ ∃ t, tcbOf s' s.idleThread = some t)

/-- l4v `globals_equiv` (X64): the global PML4, the idle thread, the current thread and the set of device addresses. -/
def GlobalsEquivX (s s' : State DetExt) : Prop :=
  s.archState.x64GlobalPml4 = s'.archState.x64GlobalPml4 ∧
  s.kheap s.archState.x64GlobalPml4 = s'.kheap s.archState.x64GlobalPml4 ∧
  IdleEquivX s s' ∧ s.curThread = s'.curThread ∧
  ∀ x, (s.machineState.deviceState x).isSome = (s'.machineState.deviceState x).isSome

/-- The domain schedule: list, current index, start index. -/
abbrev DomKeyX (σ : State DetExt) := (σ.domainList, σ.domainIndex, σ.domainStartIndex)

/-- l4v `reads_equiv`. `curSc` is compared when readable; the release queue as its readable restriction (**FL4 MCS**). -/
structure ReadsEquivX (aag : PASX L) (s s' : State DetExt) : Prop where
  states : ∀ d, SubjectReads aag.policy aag.subject d → StatesEquivForLabelsX aag (· = d) s s'
  curThread : s.curThread = s'.curThread
  curDomain : s.curDomain = s'.curDomain
  schedulerAction : s.schedulerAction = s'.schedulerAction
  irqState : s.machineState.irqState = s'.machineState.irqState
  curTime : s.curTime = s'.curTime
  consumedTime : s.consumedTime = s'.consumedTime
  domainTime : s.domainTime = s'.domainTime
  domSched : DomKeyX s = DomKeyX s'
  curSc : (SubjectReads aag.policy aag.subject (aag.objAbs s.curSc) ∨ SubjectReads aag.policy aag.subject (aag.objAbs s'.curSc)) →
    s.curSc = s'.curSc
  workUnits : s.exst.workUnitsCompletedInternal = s'.exst.workUnitsCompletedInternal
  timeState : s.machineState.timeState = s'.machineState.timeState
  lastMachineTime : s.machineState.lastMachineTime = s'.machineState.lastMachineTime
  releaseQueue : s.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) =
    s'.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t)))
  /-- The four boot constants the operations branch on (set by `Init` only). -/
  idleSc : s.idleSc = s'.idleSc
  x64Plat : s.archState.x64Plat = s'.archState.x64Plat
  x64NumIoapics : s.archState.x64NumIoapics = s'.archState.x64NumIoapics
  x64IoapicNirqs : s.archState.x64IoapicNirqs = s'.archState.x64IoapicNirqs

/-- The IRQ masks are equal (the subject reads at least its own label). -/
theorem ReadsEquivX.irqMasks {aag : PASX L} {s s' : State DetExt} (h : ReadsEquivX aag s s') :
    s.machineState.irqMasks = s'.machineState.irqMasks := (h.states _ SubjectReads.lrefl).irqMasks

/-- l4v `reads_equiv_g`. -/
def ReadsEquivGX (aag : PASX L) (s s' : State DetExt) : Prop := ReadsEquivX aag s s' ∧ GlobalsEquivX s s'

/-- l4v `affects_equiv aag l`. -/
def AffectsEquivX (aag : PASX L) (l : L) (s s' : State DetExt) : Prop :=
  aag.canAffectLabel l → StatesEquivForLabelsX aag (fun l' => SubjectReads aag.policy l l') s s'

theorem ReadsEquivX.refl (aag : PASX L) (s : State DetExt) : ReadsEquivX aag s s where
  states := fun _ _ => StatesEquivForLabelsX.refl _ _ _
  curThread := rfl
  curDomain := rfl
  schedulerAction := rfl
  irqState := rfl
  curTime := rfl
  consumedTime := rfl
  domainTime := rfl
  domSched := rfl
  curSc := fun _ => rfl
  workUnits := rfl
  timeState := rfl
  lastMachineTime := rfl
  releaseQueue := rfl
  idleSc := rfl
  x64Plat := rfl
  x64NumIoapics := rfl
  x64IoapicNirqs := rfl

theorem ReadsEquivX.symm {aag : PASX L} {s s' : State DetExt} (h : ReadsEquivX aag s s') : ReadsEquivX aag s' s where
  states := fun d hd => (h.states d hd).symm
  curThread := h.curThread.symm
  curDomain := h.curDomain.symm
  schedulerAction := h.schedulerAction.symm
  irqState := h.irqState.symm
  curTime := h.curTime.symm
  consumedTime := h.consumedTime.symm
  domainTime := h.domainTime.symm
  domSched := h.domSched.symm
  curSc := fun hr => (h.curSc hr.symm).symm
  workUnits := h.workUnits.symm
  timeState := h.timeState.symm
  lastMachineTime := h.lastMachineTime.symm
  releaseQueue := h.releaseQueue.symm
  idleSc := h.idleSc.symm
  x64Plat := h.x64Plat.symm
  x64NumIoapics := h.x64NumIoapics.symm
  x64IoapicNirqs := h.x64IoapicNirqs.symm

theorem ReadsEquivX.trans {aag : PASX L} {s s' s'' : State DetExt} (h : ReadsEquivX aag s s') (h' : ReadsEquivX aag s' s'') :
    ReadsEquivX aag s s'' where
  states := fun d hd => (h.states d hd).trans (h'.states d hd)
  curThread := h.curThread.trans h'.curThread
  curDomain := h.curDomain.trans h'.curDomain
  schedulerAction := h.schedulerAction.trans h'.schedulerAction
  irqState := h.irqState.trans h'.irqState
  curTime := h.curTime.trans h'.curTime
  consumedTime := h.consumedTime.trans h'.consumedTime
  domainTime := h.domainTime.trans h'.domainTime
  domSched := h.domSched.trans h'.domSched
  curSc := fun hr => by
    rcases hr with hr | hr
    · have e := h.curSc (Or.inl hr)
      exact e.trans (h'.curSc (Or.inl (by rw [← e]; exact hr)))
    · have e := h'.curSc (Or.inr hr)
      exact (h.curSc (Or.inr (by rw [e]; exact hr))).trans e
  workUnits := h.workUnits.trans h'.workUnits
  timeState := h.timeState.trans h'.timeState
  lastMachineTime := h.lastMachineTime.trans h'.lastMachineTime
  releaseQueue := h.releaseQueue.trans h'.releaseQueue
  idleSc := h.idleSc.trans h'.idleSc
  x64Plat := h.x64Plat.trans h'.x64Plat
  x64NumIoapics := h.x64NumIoapics.trans h'.x64NumIoapics
  x64IoapicNirqs := h.x64IoapicNirqs.trans h'.x64IoapicNirqs

theorem AffectsEquivX.refl (aag : PASX L) (l : L) (s : State DetExt) : AffectsEquivX aag l s s := fun _ => StatesEquivForLabelsX.refl _ _ _
theorem AffectsEquivX.symm {aag : PASX L} {l : L} {s s' : State DetExt} (h : AffectsEquivX aag l s s') : AffectsEquivX aag l s' s :=
  fun hc => (h hc).symm
theorem AffectsEquivX.trans {aag : PASX L} {l : L} {s s' s'' : State DetExt} (h : AffectsEquivX aag l s s')
    (h' : AffectsEquivX aag l s' s'') : AffectsEquivX aag l s s'' := fun hc => (h hc).trans (h' hc)

theorem GlobalsEquivX.refl (s : State DetExt) : GlobalsEquivX s s :=
  ⟨rfl, rfl, ⟨rfl, fun t t' h h' => by rw [h] at h'; cases h'; rfl, Iff.rfl⟩, rfl, fun _ => rfl⟩

theorem GlobalsEquivX.symm {s s' : State DetExt} (h : GlobalsEquivX s s') : GlobalsEquivX s' s := by
  obtain ⟨h1, h2, ⟨i1, i2, i3⟩, h4, h5⟩ := h
  refine ⟨h1.symm, ?_, ⟨i1.symm, ?_, ?_⟩, h4.symm, fun x => (h5 x).symm⟩
  · rw [← h1, ← h2]
  · intro t t' ht ht'; rw [← i1] at ht ht'; exact (i2 t' t ht' ht).symm
  · rw [← i1]; exact i3.symm

theorem GlobalsEquivX.trans {s s' s'' : State DetExt} (h : GlobalsEquivX s s') (h' : GlobalsEquivX s' s'') : GlobalsEquivX s s'' := by
  obtain ⟨h1, h2, ⟨i1, i2, i3⟩, h4, h5⟩ := h
  obtain ⟨k1, k2, ⟨j1, j2, j3⟩, k4, k5⟩ := h'
  refine ⟨h1.trans k1, ?_, ⟨i1.trans j1, ?_, ?_⟩, h4.trans k4, fun x => (h5 x).trans (k5 x)⟩
  · rw [← h1] at k2; exact h2.trans k2
  · intro t t' ht ht'
    rw [← i1] at j2 j3
    obtain ⟨u, hu⟩ := i3.1 ⟨t, ht⟩
    exact (i2 t u ht hu).trans (j2 u t' hu ht')
  · rw [← i1] at j3; exact i3.trans j3

theorem ReadsEquivGX.refl (aag : PASX L) (s : State DetExt) : ReadsEquivGX aag s s := ⟨ReadsEquivX.refl _ _, GlobalsEquivX.refl _⟩
theorem ReadsEquivGX.symm {aag : PASX L} {s s' : State DetExt} (h : ReadsEquivGX aag s s') : ReadsEquivGX aag s' s :=
  ⟨h.1.symm, h.2.symm⟩
theorem ReadsEquivGX.trans {aag : PASX L} {s s' s'' : State DetExt} (h : ReadsEquivGX aag s s') (h' : ReadsEquivGX aag s' s'') :
    ReadsEquivGX aag s s'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-! ### The scheduler relation -/

/-- The state with the current thread and the scheduler action replaced. -/
abbrev setCAX (s : State DetExt) (c : ObjRef) (a : SchedulerAction) : State DetExt := { s with curThread := c, schedulerAction := a }

omit [HasIoAbs L] in
theorem StatesEquivForX.setCAX {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (c : ObjRef) (a : SchedulerAction) :
    StatesEquivForX P Q R S T (setCAX s c a) (setCAX t c a) :=
  { kheap := h.kheap, machine := h.machine, cdt := h.cdt, cdtList := h.cdtList, isOriginal := h.isOriginal,
    irqStates := h.irqStates, irqNode := h.irqNode, x64Irq := h.x64Irq, irqMasks := h.irqMasks, ioPorts := h.ioPorts,
    readyQueues := h.readyQueues, asids := h.asids, fpu := h.fpu, releaseQueue := h.releaseQueue }

/-- `ReadsEquivX` without the current thread and the scheduler action. -/
def SchedEqX (aag : PASX L) (s t : State DetExt) : Prop := ∀ c a, ReadsEquivX aag (setCAX s c a) (setCAX t c a)

theorem SchedEqX.refl (aag : PASX L) (s : State DetExt) : SchedEqX aag s s := fun _ _ => ReadsEquivX.refl _ _
theorem SchedEqX.symm {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) : SchedEqX aag t s := fun c a => (h c a).symm
theorem SchedEqX.trans {aag : PASX L} {s t u : State DetExt} (h : SchedEqX aag s t) (h' : SchedEqX aag t u) : SchedEqX aag s u :=
  fun c a => (h c a).trans (h' c a)

theorem ReadsEquivX.sched {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) : SchedEqX aag s t := fun c a =>
  { h with states := fun d hd => StatesEquivForX.setCAX (h.states d hd) c a, curThread := rfl, schedulerAction := rfl }

theorem SchedEqX.reads {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) (hc : s.curThread = t.curThread)
    (ha : s.schedulerAction = t.schedulerAction) : ReadsEquivX aag s t := by
  have e : setCAX t s.curThread s.schedulerAction = t := by unfold setCAX; rw [hc, ha]
  have := h s.curThread s.schedulerAction
  rw [e] at this
  exact this

/-! ### `reads_respects` -/

/-- l4v `reads_respects aag l P f`. -/
abbrev ReadsRespectsX {α : Type} (aag : PASX L) (l : L) (P : State DetExt → Prop) (f : NonDet (State DetExt) α) : Prop :=
  EquivValidInv (ReadsEquivX aag) (AffectsEquivX aag l) P f

/-- l4v `reads_respects_g`. -/
abbrev ReadsRespectsGX {α : Type} (aag : PASX L) (l : L) (P : State DetExt → Prop) (f : NonDet (State DetExt) α) : Prop :=
  EquivValidInv (ReadsEquivGX aag) (AffectsEquivX aag l) P f

end

end Fl4Proofs.P4

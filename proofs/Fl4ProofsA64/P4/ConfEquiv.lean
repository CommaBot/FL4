/-
P4 (DESIGN.md §9), confidentiality **C1, AArch64: the state equivalences** (l4v `proof/infoflow/InfoFlow.thy` at
`f44de69e426184f5edff14aeb8d8e03385f33c01`, AARCH64 part `ArchInfoFlow.thy`) over `Fl4SpecA64`'s state, and `reads_respects`
as the two-run triple of `Fl4AcBase/ConfEquivValid`.

l4v name → here: `equiv_for` → `EquivFor`; `equiv_machine_state` → `EquivMachine`; `equiv_asid`/`equiv_asids` → `EquivAsid`
(inside `StatesEquivFor`); `equiv_hyp` (`numlistregs`, `cur_vcpu_of`, `hw_vcpu_of`) → `EquivHyp` (with `hwVcpuOf`, built from
`vcpuOfState`, the closed form S1/S4 proved); `equiv_fpu` → `EquivFpu`; `states_equiv_for` → `StatesEquivFor`;
`states_equiv_for_labels` → `StatesEquivForLabels`; `idle_equiv`, `globals_equiv` → `IdleEquiv`, `GlobalsEquiv`;
`reads_equiv`, `reads_equiv_g`, `affects_equiv` → `ReadsEquiv`, `ReadsEquivG`, `AffectsEquiv`; `reads_respects`,
`reads_respects_g` → `ReadsRespects`, `ReadsRespectsG`.

What differs from l4v (all FL4 design clauses, subject to the C2+ stages):
* **Time is a shared environment input** (Architect ruling 2026-12-07): `ReadsEquiv` requires `curTime`, `consumedTime`,
  `domainTime` (and `curDomain`) to be **equal** in the two runs: the clock is read, not protected, and timing channels are out of
  scope. `reprogramTimer` is neither compared nor protected; `machineState.timeState` and `lastMachineTime` (which `getCurrentTime` reads and writes) are compared: the machine clock is an environment input the two runs share. So are the `irqMasks` (which `getActiveIRQ` reads: whether a pending interrupt preempts a preemption point is one decision in both runs).
* **`curSc`** is compared like `curThread` is for the scheduler: equal only when its label is readable (`ReadsEquiv.curSc`), so
  that a run of another label that switches the scheduling context does not break the equivalence for an observer.
* **The deterministic extension** (`DetExt`: `cdtListInternal`, `workUnitsCompletedInternal`, as l4v's `cdt_list`,
  `work_units_completed`) is compared through `ExtView`: `StatesEquivFor.cdtList` on the readable slots, `ReadsEquiv.workUnits`
  (equal: `workUnitsLimitReached` decides preemption). At `Z = Unit` (the nondeterministic spec P4 uses) there is no such data
  (`ExtView Unit` is constant) and preemption is a nondeterministic choice.
* **MCS**: the release queue is compared as one list: `ReadsEquiv.releaseQueue` is its restriction to the threads whose label the
  subject can read, **in order** (and `AffectsEquiv` filters by what `l` can read); the SC/Reply objects are ordinary objects of
  `kheap`. Not yet in the equivalence, to be settled in the scheduler stage (C5): `domainList`/`domainIndex` (state-independent).
* The rest of `exst` is not compared (the MCS and VCPU-run extension data live in `kheap`).
* **Reading guide.** `AffectsEquiv aag l` is trivially true when the subject cannot affect `l`; `ReadsRespects` is meaningful only
  together with integrity (the subject writes only what `Integrity` lets it) and the preconditions of the covered computation.

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.AcIntegrity
import Fl4AcBase.ConfPolicy
import Fl4AcBase.ConfEquivValid

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

/-- The part of the extended state `Z` that the equivalences compare: the CDT child lists and the work-unit counter of
l4v's `det_ext`. -/
class ExtView (Z : Type) where
  work : Z → Word
  cdtL : Z → CdtList

instance : ExtView Unit := ⟨fun _ => 0, fun _ _ => []⟩
instance : ExtView DetExt := ⟨fun e => e.workUnitsCompletedInternal, fun e => e.cdtListInternal⟩

variable {L Z : Type} [ExtView Z]

/-! ### Generic and machine equivalences -/

/-- l4v `equiv_for`. -/
def EquivFor {γ α β : Type} (P : α → Prop) (f : γ → α → β) (c c' : γ) : Prop := ∀ x, P x → f c x = f c' x

theorem EquivFor.refl {γ α β : Type} {P : α → Prop} {f : γ → α → β} (c : γ) : EquivFor P f c c := fun _ _ => rfl
theorem EquivFor.symm {γ α β : Type} {P : α → Prop} {f : γ → α → β} {c c' : γ} (h : EquivFor P f c c') : EquivFor P f c' c :=
  fun x hx => (h x hx).symm
theorem EquivFor.trans {γ α β : Type} {P : α → Prop} {f : γ → α → β} {c c' c'' : γ} (h : EquivFor P f c c')
    (h' : EquivFor P f c' c'') : EquivFor P f c c'' := fun x hx => (h x hx).trans (h' x hx)
theorem EquivFor.mono {γ α β : Type} {P P' : α → Prop} {f : γ → α → β} {c c' : γ} (h : EquivFor P f c c')
    (hP : ∀ x, P' x → P x) : EquivFor P' f c c' := fun x hx => h x (hP x hx)

/-- l4v `equiv_machine_state`: memory and device state on the readable addresses. -/
def EquivMachine (P : ObjRef → Prop) (m m' : MachineState) : Prop :=
  EquivFor P MachineState.underlyingMemory m m' ∧ EquivFor P MachineState.deviceState m m'

/-- The ASID pool at `p`, if any. -/
def asidPoolOf (σ : State Z) (p : ObjRef) : Option AsidPool :=
  match σ.kheap p with
  | some (.archObj (.asidPool pool)) => some pool
  | _ => none

/-- l4v `equiv_asid` (AARCH64): the table entry for the ASID's high bits and the pool's entry for its low bits. -/
def EquivAsid (a : Asid) (s s' : State Z) : Prop :=
  s.archState.armAsidTable (asidHighBitsOf a) = s'.archState.armAsidTable (asidHighBitsOf a) ∧
  ∀ p, s.archState.armAsidTable (asidHighBitsOf a) = some p →
    ((∃ q, asidPoolOf s p = some q) ↔ (∃ q, asidPoolOf s' p = some q)) ∧
    ∀ q q', asidPoolOf s p = some q → asidPoolOf s' p = some q' → q (asidLowBitsOf a) = q' (asidLowBitsOf a)

/-- l4v `hw_vcpu_of` completed with the object (`vcpu_of_state`): the VCPU as the hardware-held state completes it. -/
def hwVcpuOf (σ : State Z) (x : ObjRef) : Option Vcpu :=
  vcpuOfState σ.machineState.vcpuState (curVcpuOf σ.archState.armCurrentVcpu x) σ.archState.armGicvcpuNumlistregs (vcpuAt σ x)

/-- l4v `equiv_hyp` (AARCH64): number of list registers, whether the VCPU is current, and its completed state. -/
def EquivHyp (P : ObjRef → Prop) (s s' : State Z) : Prop :=
  ∀ x, P x → s.archState.armGicvcpuNumlistregs = s'.archState.armGicvcpuNumlistregs ∧
    curVcpuOf s.archState.armCurrentVcpu x = curVcpuOf s'.archState.armCurrentVcpu x ∧ hwVcpuOf s x = hwVcpuOf s' x

/-- l4v `hw_fpu_of`: the hardware FPU state, visible for the current owner only. -/
def hwFpuOf (σ : State Z) (t : ObjRef) : Option (FpuState × Bool) :=
  if σ.archState.armCurrentFpuOwner = some t then some (σ.machineState.fpuState, σ.machineState.fpuEnabled) else none

/-- l4v `equiv_fpu`. -/
def EquivFpu (P : ObjRef → Prop) (s s' : State Z) : Prop := EquivFor P hwFpuOf s s'

/-! ### l4v `states_equiv_for` -/

/-- l4v `states_equiv_for P Q R S`: equal on the objects `P`, the IRQs `Q`, the ASIDs `R` and the domains `S`. The release queue is
compared per label as its restriction to `P` (**FL4 MCS**). -/
structure StatesEquivFor (P : ObjRef → Prop) (Q : Irq → Prop) (R : Asid → Prop) (S : Domain → Prop) (s s' : State Z) : Prop where
  kheap : EquivFor P (fun σ : State Z => σ.kheap) s s'
  machine : EquivMachine P s.machineState s'.machineState
  cdt : EquivFor (fun p : CslotPtr => P p.1) (fun σ : State Z => σ.cdt) s s'
  cdtList : EquivFor (fun p : CslotPtr => P p.1) (fun σ : State Z => ExtView.cdtL σ.exst) s s'
  isOriginal : EquivFor (fun p : CslotPtr => P p.1) (fun σ : State Z => σ.isOriginalCap) s s'
  irqStates : EquivFor Q (fun σ : State Z => σ.interruptStates) s s'
  irqNode : EquivFor Q (fun σ : State Z => σ.interruptIrqNode) s s'
  readyQueues : EquivFor S (fun σ : State Z => σ.readyQueues) s s'
  asids : ∀ a, a ≠ 0 → R a → EquivAsid a s s'
  hyp : EquivHyp P s s'
  fpu : EquivFpu P s s'
  releaseQueue : s.releaseQueue.filter (fun t => decide (P t)) = s'.releaseQueue.filter (fun t => decide (P t))

namespace EquivAsid

theorem refl (a : Asid) (s : State Z) : EquivAsid a s s := ⟨rfl, fun _ _ => ⟨Iff.rfl, fun q q' h h' => by rw [h] at h'; cases h'; rfl⟩⟩

theorem symm {a : Asid} {s s' : State Z} (h : EquivAsid a s s') : EquivAsid a s' s := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.symm, fun p hp => ?_⟩
  obtain ⟨h3, h4⟩ := h2 p (h1 ▸ hp)
  exact ⟨h3.symm, fun q q' hq hq' => (h4 q' q hq' hq).symm⟩

theorem trans {a : Asid} {s s' s'' : State Z} (h : EquivAsid a s s') (h' : EquivAsid a s' s'') : EquivAsid a s s'' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine ⟨h1.trans h1', fun p hp => ?_⟩
  obtain ⟨h3, h4⟩ := h2 p hp
  obtain ⟨h3', h4'⟩ := h2' p (h1 ▸ hp)
  refine ⟨h3.trans h3', fun q q'' hq hq'' => ?_⟩
  obtain ⟨q', hq'⟩ := h3.1 ⟨q, hq⟩
  exact (h4 q q' hq hq').trans (h4' q' q'' hq' hq'')

end EquivAsid

namespace StatesEquivFor

variable {P P' : ObjRef → Prop} {Q Q' : Irq → Prop} {R R' : Asid → Prop} {S S' : Domain → Prop} {s s' s'' : State Z}

theorem refl (P Q R S) (s : State Z) : StatesEquivFor P Q R S s s where
  kheap := EquivFor.refl _
  machine := ⟨EquivFor.refl _, EquivFor.refl _⟩
  cdt := EquivFor.refl _
  cdtList := EquivFor.refl _
  isOriginal := EquivFor.refl _
  irqStates := EquivFor.refl _
  irqNode := EquivFor.refl _
  readyQueues := EquivFor.refl _
  asids := fun a _ _ => EquivAsid.refl a s
  hyp := fun _ _ => ⟨rfl, rfl, rfl⟩
  fpu := EquivFor.refl _
  releaseQueue := rfl

theorem symm (h : StatesEquivFor P Q R S s s') : StatesEquivFor P Q R S s' s where
  kheap := h.kheap.symm
  machine := ⟨h.machine.1.symm, h.machine.2.symm⟩
  cdt := h.cdt.symm
  cdtList := h.cdtList.symm
  isOriginal := h.isOriginal.symm
  irqStates := h.irqStates.symm
  irqNode := h.irqNode.symm
  readyQueues := h.readyQueues.symm
  asids := fun a ha hr => (h.asids a ha hr).symm
  hyp := fun x hx => by obtain ⟨a, b, c⟩ := h.hyp x hx; exact ⟨a.symm, b.symm, c.symm⟩
  fpu := h.fpu.symm
  releaseQueue := h.releaseQueue.symm

theorem trans (h : StatesEquivFor P Q R S s s') (h' : StatesEquivFor P Q R S s' s'') : StatesEquivFor P Q R S s s'' where
  kheap := h.kheap.trans h'.kheap
  machine := ⟨h.machine.1.trans h'.machine.1, h.machine.2.trans h'.machine.2⟩
  cdt := h.cdt.trans h'.cdt
  cdtList := h.cdtList.trans h'.cdtList
  isOriginal := h.isOriginal.trans h'.isOriginal
  irqStates := h.irqStates.trans h'.irqStates
  irqNode := h.irqNode.trans h'.irqNode
  readyQueues := h.readyQueues.trans h'.readyQueues
  asids := fun a ha hr => (h.asids a ha hr).trans (h'.asids a ha hr)
  hyp := fun x hx => by
    obtain ⟨a, b, c⟩ := h.hyp x hx; obtain ⟨a', b', c'⟩ := h'.hyp x hx; exact ⟨a.trans a', b.trans b', c.trans c'⟩
  fpu := h.fpu.trans h'.fpu
  releaseQueue := h.releaseQueue.trans h'.releaseQueue

/-- Equality on a larger set of objects, IRQs, ASIDs and domains implies equality on a smaller one. -/
theorem mono (h : StatesEquivFor P Q R S s s') (hP : ∀ x, P' x → P x) (hQ : ∀ x, Q' x → Q x) (hR : ∀ x, R' x → R x)
    (hS : ∀ x, S' x → S x) : StatesEquivFor P' Q' R' S' s s' where
  kheap := h.kheap.mono hP
  machine := ⟨h.machine.1.mono hP, h.machine.2.mono hP⟩
  cdt := h.cdt.mono fun x hx => hP _ hx
  cdtList := h.cdtList.mono fun x hx => hP _ hx
  isOriginal := h.isOriginal.mono fun x hx => hP _ hx
  irqStates := h.irqStates.mono hQ
  irqNode := h.irqNode.mono hQ
  readyQueues := h.readyQueues.mono hS
  asids := fun a ha hr => h.asids a ha (hR a hr)
  hyp := fun x hx => h.hyp x (hP x hx)
  fpu := h.fpu.mono hP
  releaseQueue := by
    have := h.releaseQueue
    have key : ∀ (l l' : List ObjRef), l.filter (fun t => decide (P t)) = l'.filter (fun t => decide (P t)) →
        l.filter (fun t => decide (P' t)) = l'.filter (fun t => decide (P' t)) := by
      intro l l' e
      have e1 : l.filter (fun t => decide (P' t)) = (l.filter (fun t => decide (P t))).filter (fun t => decide (P' t)) := by
        rw [List.filter_filter]; apply List.filter_congr; intro x _
        by_cases hx : P' x <;> simp [hx, hP x]
      have e2 : l'.filter (fun t => decide (P' t)) = (l'.filter (fun t => decide (P t))).filter (fun t => decide (P' t)) := by
        rw [List.filter_filter]; apply List.filter_congr; intro x _
        by_cases hx : P' x <;> simp [hx, hP x]
      rw [e1, e2, e]
    exact key _ _ this

end StatesEquivFor

/-- l4v `states_equiv_for_labels`: equality on everything labelled in `P`. -/
def StatesEquivForLabels (aag : PASA L) (P : L → Prop) (s s' : State Z) : Prop :=
  StatesEquivFor (fun x => P (aag.objAbs x)) (fun i => P (aag.irqAbs i)) (fun a => P (aag.asidAbs a))
    (fun d => ∃ l ∈ aag.domainAbs d, P l) s s'

theorem StatesEquivForLabels.refl (aag : PASA L) (P : L → Prop) (s : State Z) : StatesEquivForLabels aag P s s := StatesEquivFor.refl _ _ _ _ s
theorem StatesEquivForLabels.symm {aag : PASA L} {P : L → Prop} {s s' : State Z} (h : StatesEquivForLabels aag P s s') :
    StatesEquivForLabels aag P s' s := StatesEquivFor.symm h
theorem StatesEquivForLabels.trans {aag : PASA L} {P : L → Prop} {s s' s'' : State Z} (h : StatesEquivForLabels aag P s s')
    (h' : StatesEquivForLabels aag P s' s'') : StatesEquivForLabels aag P s s'' := StatesEquivFor.trans h h'

/-- Equality on the labels of `P` implies equality on the labels of `P' ⊆ P`. -/
theorem StatesEquivForLabels.mono {aag : PASA L} {P P' : L → Prop} {s s' : State Z} (h : StatesEquivForLabels aag P s s')
    (hP : ∀ l, P' l → P l) : StatesEquivForLabels aag P' s s' :=
  StatesEquivFor.mono h (fun _ hx => hP _ hx) (fun _ hx => hP _ hx) (fun _ hx => hP _ hx)
    (fun _ ⟨l, hl, hx⟩ => ⟨l, hl, hP _ hx⟩)

/-! ### Idle thread, globals, `reads_equiv`, `affects_equiv` -/

/-- l4v `idle_equiv`. -/
def IdleEquiv (s s' : State Z) : Prop :=
  s.idleThread = s'.idleThread ∧
  (∀ t t', tcbOf s s.idleThread = some t → tcbOf s' s.idleThread = some t' → t.tcbArch.tcbContext = t'.tcbArch.tcbContext) ∧
  ((∃ t, tcbOf s s.idleThread = some t) ↔ ∃ t, tcbOf s' s.idleThread = some t)

/-- l4v `globals_equiv`: the global VSpace, the idle thread, the current thread and the set of device addresses. -/
def GlobalsEquiv (s s' : State Z) : Prop :=
  s.archState.armUsGlobalVspace = s'.archState.armUsGlobalVspace ∧
  s.kheap s.archState.armUsGlobalVspace = s'.kheap s.archState.armUsGlobalVspace ∧
  IdleEquiv s s' ∧ s.curThread = s'.curThread ∧
  ∀ x, (s.machineState.deviceState x).isSome = (s'.machineState.deviceState x).isSome

/-- The domain schedule: list, current index, start index. -/
abbrev DomKey (σ : State Z) : List (Domain × DomainDuration) × Nat × Nat := (σ.domainList, σ.domainIndex, σ.domainStartIndex)

/-- l4v `reads_equiv`: equal on every label the subject can read, and on the scheduler-visible globals
(`cur_thread`, `cur_domain`, `scheduler_action`, `irq_state`), with the clock (`curTime`, `consumedTime`, `domainTime`) a shared
input and `curSc` equal when readable. -/
structure ReadsEquiv (aag : PASA L) (s s' : State Z) : Prop where
  states : ∀ d, SubjectReads aag.policy aag.subject d → StatesEquivForLabels aag (· = d) s s'
  curThread : s.curThread = s'.curThread
  curDomain : s.curDomain = s'.curDomain
  schedulerAction : s.schedulerAction = s'.schedulerAction
  irqState : s.machineState.irqState = s'.machineState.irqState
  curTime : s.curTime = s'.curTime
  consumedTime : s.consumedTime = s'.consumedTime
  domainTime : s.domainTime = s'.domainTime
  /-- The domain schedule (`domainList`, `domainIndex`, `domainStartIndex`): state-independent, a shared input of the two runs (C5). -/
  domSched : DomKey s = DomKey s'
  curSc : (SubjectReads aag.policy aag.subject (aag.objAbs s.curSc) ∨ SubjectReads aag.policy aag.subject (aag.objAbs s'.curSc)) →
    s.curSc = s'.curSc
  workUnits : ExtView.work s.exst = ExtView.work s'.exst
  /-- The machine clock (`getCurrentTime` reads and writes both fields): an environment input shared by the two runs. -/
  timeState : s.machineState.timeState = s'.machineState.timeState
  lastMachineTime : s.machineState.lastMachineTime = s'.machineState.lastMachineTime
  /-- The IRQ masks (`getActiveIRQ` reads them: whether a pending interrupt preempts is the same decision in both runs). -/
  irqMasks : s.machineState.irqMasks = s'.machineState.irqMasks
  releaseQueue : s.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t))) =
    s'.releaseQueue.filter (fun t => decide (SubjectReads aag.policy aag.subject (aag.objAbs t)))

/-- l4v `reads_equiv_g`. -/
def ReadsEquivG (aag : PASA L) (s s' : State Z) : Prop := ReadsEquiv aag s s' ∧ GlobalsEquiv s s'

/-- l4v `affects_equiv aag l`: when the subject can affect `l`, equal on everything `l` reads. -/
def AffectsEquiv (aag : PASA L) (l : L) (s s' : State Z) : Prop :=
  aag.canAffectLabel l → StatesEquivForLabels aag (fun l' => SubjectReads aag.policy l l') s s'

theorem ReadsEquiv.refl (aag : PASA L) (s : State Z) : ReadsEquiv aag s s where
  states := fun _ _ => StatesEquivForLabels.refl _ _ _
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
  irqMasks := rfl
  releaseQueue := rfl

theorem ReadsEquiv.symm {aag : PASA L} {s s' : State Z} (h : ReadsEquiv aag s s') : ReadsEquiv aag s' s where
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
  irqMasks := h.irqMasks.symm
  releaseQueue := h.releaseQueue.symm

theorem ReadsEquiv.trans {aag : PASA L} {s s' s'' : State Z} (h : ReadsEquiv aag s s') (h' : ReadsEquiv aag s' s'') :
    ReadsEquiv aag s s'' where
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
  irqMasks := h.irqMasks.trans h'.irqMasks
  releaseQueue := h.releaseQueue.trans h'.releaseQueue

theorem AffectsEquiv.refl (aag : PASA L) (l : L) (s : State Z) : AffectsEquiv aag l s s := fun _ => StatesEquivForLabels.refl _ _ _

theorem AffectsEquiv.symm {aag : PASA L} {l : L} {s s' : State Z} (h : AffectsEquiv aag l s s') : AffectsEquiv aag l s' s :=
  fun hc => (h hc).symm

theorem AffectsEquiv.trans {aag : PASA L} {l : L} {s s' s'' : State Z} (h : AffectsEquiv aag l s s')
    (h' : AffectsEquiv aag l s' s'') : AffectsEquiv aag l s s'' := fun hc => (h hc).trans (h' hc)

theorem GlobalsEquiv.refl (s : State Z) : GlobalsEquiv s s :=
  ⟨rfl, rfl, ⟨rfl, fun t t' h h' => by rw [h] at h'; cases h'; rfl, Iff.rfl⟩, rfl, fun _ => rfl⟩

theorem GlobalsEquiv.symm {s s' : State Z} (h : GlobalsEquiv s s') : GlobalsEquiv s' s := by
  obtain ⟨h1, h2, ⟨i1, i2, i3⟩, h4, h5⟩ := h
  refine ⟨h1.symm, ?_, ⟨i1.symm, ?_, ?_⟩, h4.symm, fun x => (h5 x).symm⟩
  · rw [← h1, ← h2]
  · intro t t' ht ht'; rw [← i1] at ht ht'; exact (i2 t' t ht' ht).symm
  · rw [← i1]; exact i3.symm

theorem ReadsEquivG.refl (aag : PASA L) (s : State Z) : ReadsEquivG aag s s := ⟨ReadsEquiv.refl _ _, GlobalsEquiv.refl _⟩

theorem ReadsEquivG.symm {aag : PASA L} {s s' : State Z} (h : ReadsEquivG aag s s') : ReadsEquivG aag s' s :=
  ⟨h.1.symm, h.2.symm⟩

/-! ### `reads_respects` -/

/-- l4v `reads_respects aag l P f`: the confidentiality unwinding condition. -/
abbrev ReadsRespects {α : Type} (aag : PASA L) (l : L) (P : State Z → Prop) (f : NonDet (State Z) α) : Prop :=
  EquivValidInv (ReadsEquiv aag) (AffectsEquiv aag l) P f

/-- l4v `reads_respects_g`. -/
abbrev ReadsRespectsG {α : Type} (aag : PASA L) (l : L) (P : State Z → Prop) (f : NonDet (State Z) α) : Prop :=
  EquivValidInv (ReadsEquivG aag) (AffectsEquiv aag l) P f

/-- The first `reads_respects` lemmas, from `ReadsEquiv` alone: the current thread and the current domain are readable by every
subject (l4v `gets_cur_thread_revrp`, `gets_cur_domain_rev`). -/
theorem readsRespects_getCurThread (aag : PASA L) (l : L) :
    ReadsRespects aag l (fun _ : State Z => True) (NonDet.gets fun s : State Z => s.curThread) :=
  EquivValid.gets fun _ _ hI _ _ _ => hI.curThread

theorem readsRespects_getCurDomain (aag : PASA L) (l : L) :
    ReadsRespects aag l (fun _ : State Z => True) (NonDet.gets fun s : State Z => s.curDomain) :=
  EquivValid.gets fun _ _ hI _ _ _ => hI.curDomain

/-! ### No cross-label capability transfer (the C1 design check of `cdt_same_label`) -/

/-- A `Grant` edge to an endpoint that a receiver of another label listens on cannot exist: `PolicyWf`'s `grant`/`receive` clause
gives `control` both ways, and `control` stays within a label. So a capability transfer by `Grant` never crosses labels, and no
cross-label CDT edge can arise: `cdt_same_label`'s premise (`PasRefined ∧ PolicyWfNI`) is all that is needed for derivation edges. (Cross-label
*finality* is a separate, open obligation of the cap-delete stage.) -/
theorem PolicyWfNI.grant_same {O I A D : Type} {aag : PAS L O I A D} (h : PolicyWfNI aag) {s r ep : L}
    (hs : s ∈ aag.labels) (hg : (s, .grant, ep) ∈ aag.policy) (hr : (r, .receive, ep) ∈ aag.policy) : s = r :=
  h.control_same hs ((h.wfAll s hs).2.2.1 s r ep hg hr).1

/-- A `Call` through an endpoint whose receiver holds `Grant` (it may be handed a Grant reply cap) stays within one label. -/
theorem PolicyWfNI.call_grant_same {O I A D : Type} {aag : PAS L O I A D} (h : PolicyWfNI aag) {s r ep : L}
    (hs : s ∈ aag.labels) (hc : (s, .call, ep) ∈ aag.policy) (hr : (r, .receive, ep) ∈ aag.policy)
    (hg : (r, .grant, ep) ∈ aag.policy) : s = r :=
  h.control_same hs ((h.wfAll s hs).2.2.2.2.2.2.2.2.1 s r ep hc hr hg).1

/-! ### Non-vacuity: a pair of states one label cannot tell apart and another can

`exAag sub` is a two-level policy with no flow edges at all: object `0` is `hi`, every other object is `lo`. States `exS` (the
object at `0` is present) and `exT` (it is absent) agree everywhere else. The `lo` subject cannot tell them apart; the `hi`
subject can: `ReadsEquiv` is neither equality nor trivially true. -/

section Example

open ExL

/-- The two-label policy of the example, with subject `sub` and no flow edges. -/
def exAag (sub : ExL) : PASA ExL where
  objAbs := fun p => if p = 0 then ExL.hi else ExL.lo
  asidAbs := fun _ => ExL.lo
  irqAbs := fun _ => ExL.lo
  policy := gOf []
  subject := sub
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => {sub}
  replyGrantLabels := ∅

/-- With no edges a subject reads only itself. -/
theorem exReads {l d : ExL} (h : SubjectReads (gOf []) l d) : d = l := by
  induction h <;> simp_all [gOf]

/-- A state with the object at `0`, no ASIDs, no current VCPU or FPU owner. -/
def exS : State Unit :=
  let s0 : State Unit := Classical.choice inferInstance
  { s0 with
    kheap := fun x => if x = 0 then some default else none
    archState := { s0.archState with armAsidTable := fun _ => none, armCurrentVcpu := none, armCurrentFpuOwner := none } }

/-- The same state without any object. -/
def exT : State Unit := { exS with kheap := fun _ => none }

theorem exS_kheap_ne {x : ObjRef} (h : x ≠ 0) : exS.kheap x = none := by
  show (if x = 0 then some default else none) = none
  exact if_neg h

theorem exLo : ReadsEquiv (exAag ExL.lo) exS exT := by
  refine
    { states := ?_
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
      irqMasks := rfl
      releaseQueue := rfl }
  intro d hd
  have hd' : d = ExL.lo := exReads hd
  subst hd'
  have hne : ∀ x : ObjRef, (exAag ExL.lo).objAbs x = ExL.lo → x ≠ 0 := fun x hx h => by simp [exAag, h] at hx
  refine
    { kheap := ?_
      machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      cdt := fun _ _ => rfl
      isOriginal := fun _ _ => rfl
      irqStates := fun _ _ => rfl
      irqNode := fun _ _ => rfl
      readyQueues := fun _ _ => rfl
      asids := ?_
      hyp := ?_
      fpu := fun _ _ => rfl
      cdtList := fun _ _ => rfl
      releaseQueue := rfl }
  · intro x hx; simp [exT, exS_kheap_ne (hne x hx)]
  · intro a _ _; exact ⟨rfl, fun p hp => by simp [exS] at hp⟩
  · intro x hx
    refine ⟨rfl, rfl, ?_⟩
    simp [hwVcpuOf, vcpuAt, exT, exS_kheap_ne (hne x hx)]

theorem exNe : exS ≠ exT := fun h => by
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [exT, exS] at this

theorem exHi : ¬ ReadsEquiv (exAag ExL.hi) exS exT := fun h => by
  have := (h.states ExL.hi SubjectReads.lrefl).kheap 0 (by simp [exAag])
  simp [exT, exS] at this

/-- `ReadsEquiv` separates the two subjects: a pair `lo` cannot distinguish, `hi` can. -/
theorem readsEquiv_nonvacuous :
    ∃ s t : State Unit, ReadsEquiv (exAag ExL.lo) s t ∧ s ≠ t ∧ ¬ ReadsEquiv (exAag ExL.hi) s t :=
  ⟨exS, exT, exLo, exNe, exHi⟩

end Example

end

end Fl4ProofsA64.P4

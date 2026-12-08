/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C3a: `schedule`** (`chooseThread`, `guardedSwitchTo`, `scheduleChooseNewThread`, `schedule`).

The explicit one-run forms (`guardedSwitchTo_eval`, `chooseThread_eval`) turn every arm into a state of the shape "unobserved arch plumbing + one ready-queue change + `curThread := p`".
Two runs are then related either **in lock-step** (the current domain is readable: the queues are equal, so the same thread is picked) or **each to its own start** (the current domain is silent:
`SchedEq` is an equivalence, so the two silent results are related by transitivity), with no case split on which of the two runs finds its queue empty.

Premises of the C3 stage (single-state, named): F1 `idleThread` the same in both runs and silent together with `idleScPtr`; F2 `curThread` is in `curDomain`; F3 a ready queue's members are in its
domain; F4 context readability both ways; the arch scope (`SwScope`, `armCurrentVcpu = none`) of `ConfSchedArch`/`ConfSchedArchSw`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedSc
import Fl4ProofsA64.P4.ConfSchedArchSw

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-! ### Lifts of the arch steps to `SchedEq`, and their one-sided forms -/

theorem SchedEq.restSet {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) (mr mr' : MachineStateRest) :
    SchedEq aag (Fl4ProofsA64.P4.restSet s mr) (Fl4ProofsA64.P4.restSet t mr') := fun c a => (h c a).restSet mr mr'

/-- `restSet` against its own start (the identity instance is `restSet σ σ.machineStateRest = σ`). -/
theorem restSet_selfX (aag : PASA L) (l : L) (σ : State DetExt) (mr : MachineStateRest) :
    SchedEq aag σ (restSet σ mr) ∧ AffectsEquiv aag l σ (restSet σ mr) :=
  ⟨(SchedEq.refl aag σ).restSet σ.machineState.machineStateRest mr, (AffectsEquiv.refl aag l σ).restSet σ.machineState.machineStateRest mr⟩

theorem SchedEq.swF {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) {a a' : ArchState} {mr mr' : MachineStateRest}
    (ka : ArchKeep a s) (ka' : ArchKeep a' t) :
    SchedEq aag (Fl4ProofsA64.P4.swF s a mr false) (Fl4ProofsA64.P4.swF t a' mr' false) :=
  fun c a0 => { h c a0 with
    states := fun d hd => StatesEquivFor.swF ((h c a0).states d hd) (a := a) (a' := a') (mr := mr) (mr' := mr')
      ⟨ka.tbl, ka.vcpu, ka.nlr, ka.own⟩ ⟨ka'.tbl, ka'.vcpu, ka'.nlr, ka'.own⟩ }

theorem AffectsEquiv.swF {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) {a a' : ArchState} {mr mr' : MachineStateRest}
    (ka : ArchKeep a s) (ka' : ArchKeep a' t) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.swF s a mr false) (Fl4ProofsA64.P4.swF t a' mr' false) :=
  fun hc => StatesEquivFor.swF (h hc) ka ka'

/-- The FPU owner is not observed by `P`. -/
def OwnerOff (σ : State DetExt) (P : ObjRef → Prop) : Prop := ∀ o, σ.archState.armCurrentFpuOwner = some o → ¬ P o

theorem StatesEquivFor.swF_self {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {σ : State DetExt} {a : ArchState}
    {mr : MachineStateRest} (ka : ArchKeep a σ) (hown : OwnerOff σ P) : StatesEquivFor P Q R S σ (Fl4ProofsA64.P4.swF σ a mr false) where
  kheap := fun _ _ => rfl
  machine := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  cdt := fun _ _ => rfl
  cdtList := fun _ _ => rfl
  isOriginal := fun _ _ => rfl
  irqStates := fun _ _ => rfl
  irqNode := fun _ _ => rfl
  readyQueues := fun _ _ => rfl
  asids := fun b _ _ => by
    obtain ⟨e1, e2⟩ := EquivAsid.refl b σ
    refine ⟨by simpa only [Fl4ProofsA64.P4.swF, ka.tbl] using e1, fun p hp => ?_⟩
    have := e2 p (by simpa only [Fl4ProofsA64.P4.swF, ka.tbl] using hp)
    simpa only [asidPoolOf, Fl4ProofsA64.P4.swF] using this
  hyp := fun x _ => by
    refine ⟨by simp only [Fl4ProofsA64.P4.swF, ka.nlr], by simp only [Fl4ProofsA64.P4.swF, ka.vcpu], ?_⟩
    simp only [hwVcpuOf, vcpuAt, curVcpuOf, Fl4ProofsA64.P4.swF, ka.vcpu, ka.nlr]
  fpu := fun x hx => by
    simp only [hwFpuOf, Fl4ProofsA64.P4.swF, ka.own]
    by_cases h : σ.archState.armCurrentFpuOwner = some x
    · exact absurd hx (hown x h)
    · simp [h]
  releaseQueue := rfl

/-- `swF` against its own start, when the FPU owner is silent. -/
theorem swF_self (aag : PASA L) (l : L) (σ : State DetExt) {a : ArchState} (mr : MachineStateRest) (ka : ArchKeep a σ)
    (hsil : ∀ o, σ.archState.armCurrentFpuOwner = some o → Silent aag l o) :
    SchedEq aag σ (swF σ a mr false) ∧ AffectsEquiv aag l σ (swF σ a mr false) := by
  refine ⟨fun c a0 => ?_, fun hc => StatesEquivFor.swF_self (P := fun x => SubjectReads aag.policy l (aag.objAbs x)) ka
    (fun o ho h => (hsil o ho).2 ⟨hc, h⟩)⟩
  exact
    { states := fun d hd => StatesEquivFor.swF_self (P := fun x => aag.objAbs x = d) (σ := setCA σ c a0)
        ⟨ka.tbl, ka.vcpu, ka.nlr, ka.own⟩ (fun o ho h => (hsil o ho).1 (by
          have e' : aag.objAbs o = d := h
          show SubjectReads aag.policy aag.subject (aag.objAbs o)
          rw [e']; exact hd))
      curThread := rfl, curDomain := rfl, schedulerAction := rfl, irqState := rfl, curTime := rfl, consumedTime := rfl, domainTime := rfl
      domSched := rfl, curSc := fun _ => rfl, workUnits := rfl, timeState := rfl, lastMachineTime := rfl, irqMasks := rfl
      releaseQueue := rfl }

/-! ### The explicit one-run forms -/

/-- The state after `guardedSwitchTo t` (candidate TCB `x`): arch plumbing, the candidate off its ready queue, `curThread := t`. -/
def gsF (σ : State DetExt) (t : ObjRef) (x : Tcb) (a : ArchState) (mr : MachineStateRest) : State DetExt :=
  { rqMap (Fl4ProofsA64.P4.swF σ a mr false) x.tcbDomain x.tcbPriority (tcbSchedDequeue t) with curThread := t }

theorem guardedSwitchTo_eval {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hsw : SwScope σ t)
    {r : Unit × State DetExt} (hr : r ∈ ((guardedSwitchTo t : SMonad DetExt Unit) σ).1) :
    x.tcbDomain = σ.curDomain ∧ ∃ a mr, ArchKeep a σ ∧ r.2 = gsF σ t x a mr := by
  unfold guardedSwitchTo at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  obtain ⟨x1, hk1, e1⟩ := threadGet_memZ hy1
  have hx1 : x1 = x := KernelObject.tcb.inj (Option.some.inj (hk1.symm.trans hk))
  subst hx1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, hs2⟩ := assertOpt_memZ hy2
  have e2 : y2 = (y2.1, σ) := Prod.ext rfl hs2
  rw [e2] at h2
  dsimp only at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = (schedulable t σ, σ) := hy3
  rw [e3] at h3
  dsimp only at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 : y4 = ((), σ) := hy4.2
  rw [e4] at h4
  dsimp only at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have e5 : y5 = (σ.curDomain, σ) := hy5
  rw [e5] at h5
  dsimp only at h5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  obtain ⟨x6, hk6, e6⟩ := threadGet_memZ hy6
  have hx6 : x6 = x1 := KernelObject.tcb.inj (Option.some.inj (hk6.symm.trans hk))
  subst hx6
  rw [e6] at h6
  dsimp only at h6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have hd : x6.tcbDomain = σ.curDomain := hy7.1
  have e7 : y7 = ((), σ) := hy7.2
  rw [e7] at h7
  dsimp only at h7
  refine ⟨hd, ?_⟩
  unfold switchToThread at h7
  obtain ⟨z1, hz1, g1⟩ := bind_mem h7
  have f1 : z1 = (σ, σ) := hz1
  rw [f1] at g1
  dsimp only at g1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  have f2 : z2 = ((), σ) := hz2.2
  rw [f2] at g2
  dsimp only at g2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  obtain ⟨a, mr, ka, ez3⟩ := archSwitchToThread_eval hsw hz3
  obtain ⟨z4, hz4, g4⟩ := bind_mem g3
  have hk' : z3.2.kheap t = some (.tcb x6) := by rw [ez3]; exact hk
  rw [tcbSchedAction_eq _ hk'] at hz4
  have ez4 : z4 = ((), rqMap z3.2 x6.tcbDomain x6.tcbPriority (tcbSchedDequeue t)) := Set.mem_singleton_iff.mp hz4
  have er : r = ((), { z4.2 with curThread := t }) := g4
  refine ⟨a, mr, ka, ?_⟩
  rw [er, ez4, ez3]
  rfl

/-- `switchToIdleThread` in a state without a current VCPU: the opaque rest changes and `curThread := idleThread`. -/
theorem idle_eval {σ : State DetExt} (hc : σ.archState.armCurrentVcpu = none) {r : Unit × State DetExt}
    (hr : r ∈ ((switchToIdleThread : SMonad DetExt Unit) σ).1) : ∃ mr, r.2 = { restSet σ mr with curThread := σ.idleThread } := by
  unfold switchToIdleThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.idleThread, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨mr, e2⟩ := archSwitchToIdle_eval hc hy2
  have er : r = ((), { y2.2 with curThread := σ.idleThread }) := h2
  exact ⟨mr, by rw [er, e2]⟩

/-- `chooseThread`: the idle thread when the current domain's queues are empty, else `guardedSwitchTo` of the head of the highest non-empty queue. -/
theorem chooseThread_cases {σ : State DetExt} {r : Unit × State DetExt} (hr : r ∈ ((chooseThread : SMonad DetExt Unit) σ).1) :
    ((∀ prio, σ.readyQueues σ.curDomain prio = []) ∧ r ∈ ((switchToIdleThread : SMonad DetExt Unit) σ).1) ∨
    ((¬ ∀ prio, σ.readyQueues σ.curDomain prio = []) ∧
      r ∈ ((guardedSwitchTo (the (maxNonEmptyQueue (σ.readyQueues σ.curDomain)).head?) : SMonad DetExt Unit) σ).1) := by
  unfold chooseThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  have e1 : y1 = (σ.curDomain, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.readyQueues σ.curDomain, σ) := hy2
  rw [e2] at h2
  dsimp only at h2
  by_cases hq : ∀ prio, σ.readyQueues σ.curDomain prio = []
  · rw [if_pos hq] at h2
    exact Or.inl ⟨hq, h2⟩
  · rw [if_neg hq] at h2
    exact Or.inr ⟨hq, h2⟩

/-! ### The domain switch of `scheduleChooseNewThread`: `fpuOff` and `ndF` in lock-step, and `ChIn` surviving them -/

theorem ReadsEquiv.nd2 {aag : PASA L} {s t : State DetExt} (hI : ReadsEquiv aag s t) :
    ReadsEquiv aag (wuReset (ndF s)) (wuReset (ndF t)) := by
  have hk := hI.domSched
  show ReadsEquiv aag (Fl4ProofsA64.P4.domSet s _ _ _ 0) (Fl4ProofsA64.P4.domSet t _ _ _ 0)
  rw [← hk]
  exact hI.domSet _ _ _ _ (by have := hk; unfold DomKey at this; simp only [Prod.mk.injEq] at this; exact Prod.ext this.1 (Prod.ext rfl this.2.2))

theorem SchedEq.nd2 {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) : SchedEq aag (wuReset (ndF s)) (wuReset (ndF t)) :=
  fun c a => (h c a).nd2

theorem AffectsEquiv.nd2 {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) :
    AffectsEquiv aag l (wuReset (ndF s)) (wuReset (ndF t)) := h.domSet _ _ _ _ _ _ _ _

theorem SchedEq.fpuOff {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) (mr mr' : MachineStateRest) :
    SchedEq aag (Fl4ProofsA64.P4.fpuOff s mr) (Fl4ProofsA64.P4.fpuOff t mr') := fun c a => (h c a).fpuOff mr mr'

/-- `fpuKh` rewrites only the owner TCB's FPU fields (same domain, priority, VCPU, flags). -/
theorem fpuKh_inv {σ : State DetExt} {p : ObjRef} {x' : Tcb} (h : fpuKh σ p = some (.tcb x')) :
    ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbArch.tcbVcpu = x.tcbArch.tcbVcpu ∧ x'.tcbFlags = x.tcbFlags := by
  rcases ho : σ.archState.armCurrentFpuOwner with _ | a
  · simp only [fpuKh, ho] at h
    exact ⟨x', h, rfl, rfl, rfl⟩
  · rcases hka : σ.kheap a with _ | ko
    · simp only [fpuKh, ho, hka] at h
      exact ⟨x', h, rfl, rfl, rfl⟩
    · cases ko <;> first | (simp only [fpuKh, ho, hka] at h; exact ⟨x', h, rfl, rfl, rfl⟩) | skip
      rename_i t0
      simp only [fpuKh, ho, hka] at h
      by_cases hp : p = a
      · subst hp
        simp only [Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at h
        subst h
        exact ⟨t0, hka, rfl, rfl, rfl⟩
      · rw [Function.update_of_ne hp] at h
        exact ⟨x', h, rfl, rfl, rfl⟩

theorem fpuKh_fwd {σ : State DetExt} {p : ObjRef} {x : Tcb} (h : σ.kheap p = some (.tcb x)) :
    ∃ x', fpuKh σ p = some (.tcb x') ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority := by
  rcases ho : σ.archState.armCurrentFpuOwner with _ | a
  · simp only [fpuKh, ho]
    exact ⟨x, h, rfl, rfl⟩
  · rcases hka : σ.kheap a with _ | ko
    · simp only [fpuKh, ho, hka]
      exact ⟨x, h, rfl, rfl⟩
    · cases ko <;> first | (simp only [fpuKh, ho, hka]; exact ⟨x, h, rfl, rfl⟩) | skip
      rename_i t0
      simp only [fpuKh, ho, hka]
      by_cases hp : p = a
      · subst hp
        rw [hka] at h
        simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
        subst h
        exact ⟨fpuTcb σ.machineState.fpuState t0, by simp, rfl, rfl⟩
      · exact ⟨x, by rw [Function.update_of_ne hp]; exact h, rfl, rfl⟩

/-! ### `chooseThread` -/

theorem StatesEquivFor.ctR {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (c : ObjRef) : StatesEquivFor P Q R S s { t with curThread := c } where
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

theorem SchedEq.ctR {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) (c : ObjRef) : SchedEq aag s { t with curThread := c } :=
  fun c0 a0 => h c0 a0

theorem AffectsEquiv.ctR {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (c : ObjRef) :
    AffectsEquiv aag l s { t with curThread := c } := fun hc => StatesEquivFor.ctR (h hc) c

/-- A thread of a silent domain is silent. -/
theorem silent_of_dom {aag : PASA L} {l : L} {σ : State DetExt} {d : Domain}
    (hdm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain) (hd : DomSil aag l d) {p : ObjRef} {x : Tcb}
    (hk : σ.kheap p = some (.tcb x)) (hx : x.tcbDomain = d) : Silent aag l p :=
  ⟨fun hr => hd.1 ⟨_, hx ▸ hdm p x hk, hr⟩, fun ⟨hc, hr⟩ => hd.2 ⟨hc, _, hx ▸ hdm p x hk, hr⟩⟩

/-- The thread `chooseThread` picks (when a queue of the current domain is not empty) is a TCB of that domain (`valid_queues` + `Max`). -/
def PickDom (σ : State DetExt) (d : Domain) : Prop :=
  ¬ (∀ prio, σ.readyQueues d prio = []) →
    ∃ x, σ.kheap (the (maxNonEmptyQueue (σ.readyQueues d)).head?) = some (.tcb x) ∧ x.tcbDomain = d

/-- The single-state facts the `chooseThread` step needs (F1–F3 and the arch scope). -/
structure ChIn (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  pick : ∀ d, PickDom σ d
  sw : σ.archState.armCurrentVcpu = none ∧ ∀ a x, σ.kheap a = some (.tcb x) → x.tcbArch.tcbVcpu = none ∧ TcbFlag.fpuDisabled ∈ x.tcbFlags
  fpu : FpuDom σ
  idle : Silent aag l σ.idleThread

theorem ChIn.swScope {aag : PASA L} {l : L} {σ : State DetExt} (h : ChIn aag l σ) {a : ObjRef} {x : Tcb} (hk : σ.kheap a = some (.tcb x)) : SwScope σ a :=
  ⟨h.sw.1, x, hk, (h.sw.2 a x hk).1, (h.sw.2 a x hk).2⟩

/-- **`chooseThread` in a silent domain, one run**: its own start up to `SchedEq`, and the new current thread is silent. -/
theorem choose_unary (aag : PASA L) (l : L) {σ : State DetExt} (hI : ChIn aag l σ) (hd : DomSil aag l σ.curDomain) {r : Unit × State DetExt}
    (hr : r ∈ ((chooseThread : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ r.2 ∧ AffectsEquiv aag l σ r.2 ∧ Silent aag l r.2.curThread ∧ r.2.curDomain = σ.curDomain ∧ r.2.curSc = σ.curSc ∧
      r.2.consumedTime = σ.consumedTime ∧ r.2.schedulerAction = σ.schedulerAction ∧ r.2.reprogramTimer = σ.reprogramTimer := by
  rcases chooseThread_cases hr with ⟨-, h⟩ | ⟨hne, h⟩
  · obtain ⟨mr, e⟩ := idle_eval hI.sw.1 h
    rw [e]
    obtain ⟨a, b⟩ := restSet_selfX aag l σ mr
    exact ⟨a.ctR _, b.ctR _, hI.idle, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨x, hk, hdx⟩ := hI.pick _ hne
    obtain ⟨-, a, mr, ka, e⟩ := guardedSwitchTo_eval hk (hI.swScope hk) h
    rw [e]
    have hs := silent_of_dom hI.dom hd hk hdx
    have hown : ∀ o, σ.archState.armCurrentFpuOwner = some o → Silent aag l o := fun o ho => by
      obtain ⟨tcb, hk', hd'⟩ := hI.fpu o ho
      exact silent_of_dom hI.dom hd hk' hd'
    obtain ⟨a1, b1⟩ := swF_self aag l σ mr ka hown
    obtain ⟨a2, b2⟩ := rqMap_silent (aag := aag) (l := l) (σ := swF σ a mr false) (d := x.tcbDomain) (by rw [hdx]; exact hd.1)
      (by rw [hdx]; exact hd.2) x.tcbPriority (tcbSchedDequeue _)
    exact ⟨(a1.trans a2).ctR _, (b1.trans b2).ctR _, hs, rfl, rfl, rfl, rfl, rfl⟩

theorem SchedEq.ctBoth {aag : PASA L} {s t : State DetExt} (h : SchedEq aag s t) (c c' : ObjRef) : SchedEq aag { s with curThread := c } { t with curThread := c' } :=
  ((h.ctR c').symm.ctR c).symm

theorem AffectsEquiv.ctBoth {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (c c' : ObjRef) :
    AffectsEquiv aag l { s with curThread := c } { t with curThread := c' } := ((h.ctR c').symm.ctR c).symm

/-- **`chooseThread` in a readable domain, two runs**: the queues are equal, so both runs pick the same thread, or both pick the (same) idle thread. -/
theorem choose_lock (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hIs : ChIn aag l s)
    (hIt : ChIn aag l t) (hd : aag.DomainsDistinct) (hdr : aag.canReadDomain s.curDomain) (hidle : s.idleThread = t.idleThread)
    {x y : Unit × State DetExt} (hx : x ∈ ((chooseThread : SMonad DetExt Unit) s).1) (hy : y ∈ ((chooseThread : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ (x.2.curThread = y.2.curThread ∧ (aag.canRead x.2.curThread ∨ Silent aag l x.2.curThread)) ∧
      x.2.curDomain = s.curDomain ∧ y.2.curDomain = t.curDomain ∧
      x.2.curSc = s.curSc ∧ y.2.curSc = t.curSc ∧ x.2.consumedTime = s.consumedTime ∧ y.2.consumedTime = t.consumedTime ∧
      x.2.schedulerAction = s.schedulerAction ∧ y.2.schedulerAction = t.schedulerAction ∧ x.2.reprogramTimer = s.reprogramTimer ∧
      y.2.reprogramTimer = t.reprogramTimer := by
  have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
  have hq : s.readyQueues s.curDomain = t.readyQueues t.curDomain := by
    obtain ⟨l', hm, hr'⟩ := hdr
    rw [← hdt]
    exact ((hS 0 .resumeCurThread).states l' hr').readyQueues s.curDomain ⟨l', hm, rfl⟩
  rcases chooseThread_cases hx with ⟨he, h1⟩ | ⟨hne, h1⟩ <;> rcases chooseThread_cases hy with ⟨he', h2⟩ | ⟨hne', h2⟩
  · obtain ⟨mr, e1⟩ := idle_eval hIs.sw.1 h1
    obtain ⟨mr', e2⟩ := idle_eval hIt.sw.1 h2
    rw [e1, e2]
    exact ⟨(hS.restSet mr mr').ctBoth _ _, (hA.restSet mr mr').ctBoth _ _, ⟨hidle, Or.inr hIs.idle⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd (fun prio => by rw [← hq]; exact he prio) hne'
  · exact absurd (fun prio => by rw [hq]; exact he' prio) hne
  · obtain ⟨xs, hks, hdxs⟩ := hIs.pick _ hne
    obtain ⟨xt, hkt, hdxt⟩ := hIt.pick _ hne'
    have hp : the (maxNonEmptyQueue (s.readyQueues s.curDomain)).head? = the (maxNonEmptyQueue (t.readyQueues t.curDomain)).head? := by rw [hq]
    rw [hp] at hks h1
    have hrd : aag.canRead (the (maxNonEmptyQueue (t.readyQueues t.curDomain)).head?) := by
      obtain ⟨l0, e0⟩ := hd s.curDomain
      obtain ⟨l', hm, hr'⟩ := hdr
      have m1 := hIs.dom _ xs hks
      rw [hdxs, e0] at m1
      rw [e0] at hm
      show SubjectReads aag.policy aag.subject _
      rw [Set.mem_singleton_iff.mp m1, ← Set.mem_singleton_iff.mp hm]
      exact hr'
    have hxx : xs = xt := by
      have e := kheap_eq_sched hS hrd
      rw [hks, hkt] at e
      exact KernelObject.tcb.inj (Option.some.inj e)
    subst hxx
    obtain ⟨-, a, mr, ka, e1⟩ := guardedSwitchTo_eval hks (hIs.swScope hks) h1
    obtain ⟨-, a', mr', ka', e2⟩ := guardedSwitchTo_eval hkt (hIt.swScope hkt) h2
    rw [e1, e2]
    unfold gsF
    have hsw := hS.swF (mr := mr) (mr' := mr') ka ka'
    have hAsw := hA.swF (mr := mr) (mr' := mr') ka ka'
    refine ⟨(show SchedEq aag _ _ from fun c0 a0 => (rqMap_equiv (hsw c0 a0) (hAsw.setCA c0 a0) xs.tcbDomain xs.tcbPriority (tcbSchedDequeue _)).1).ctBoth _ _,
      (hAsw.rqMapA xs.tcbDomain xs.tcbPriority (tcbSchedDequeue _)).ctBoth _ _, ⟨rfl, Or.inl hrd⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The current thread after a scheduling step: the same readable-or-silent thread in both runs, or silent in both. -/
def CtOut (aag : PASA L) (l : L) (a b : ObjRef) : Prop := (a = b ∧ (aag.canRead a ∨ Silent aag l a)) ∨ (Silent aag l a ∧ Silent aag l b)

theorem ChIn.nd2 {aag : PASA L} {l : L} {σ : State DetExt} (h : ChIn aag l σ) (mr : MachineStateRest) :
    ChIn aag l (wuReset (ndF (Fl4ProofsA64.P4.fpuOff σ mr))) where
  dom := fun p x' hk => by
    obtain ⟨x, hx, hd, -⟩ := fpuKh_inv (σ := σ) (p := p) (x' := x') hk
    rw [hd]
    exact h.dom p x hx
  pick := fun d hne => by
    obtain ⟨x, hx, hdx⟩ := h.pick d hne
    obtain ⟨x', hx', hd', -⟩ := fpuKh_fwd hx
    exact ⟨x', hx', hd'.trans hdx⟩
  sw := ⟨h.sw.1, fun a x' hk => by
    obtain ⟨x, hx, -, hv, hf⟩ := fpuKh_inv (σ := σ) (p := a) (x' := x') hk
    rw [hv, hf]
    exact h.sw.2 a x hx⟩
  fpu := fun o ho => absurd ho (by simp [wuReset, ndF, Fl4ProofsA64.P4.fpuOff])
  idle := h.idle

/-- **`chooseThread` in two runs**: lock-step in a readable domain, each run to its own start in a silent one (`hcls`: every domain is one or the other). -/
theorem choose_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hIs : ChIn aag l s)
    (hIt : ChIn aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hidle : s.idleThread = t.idleThread)
    {c c' : Unit × State DetExt} (hc : c ∈ ((chooseThread : SMonad DetExt Unit) s).1) (hc' : c' ∈ ((chooseThread : SMonad DetExt Unit) t).1) :
    SchedEq aag c.2 c'.2 ∧ AffectsEquiv aag l c.2 c'.2 ∧ CtOut aag l c.2.curThread c'.2.curThread ∧ c.2.curSc = s.curSc ∧ c'.2.curSc = t.curSc ∧
      c.2.consumedTime = s.consumedTime ∧ c'.2.consumedTime = t.consumedTime ∧ c.2.reprogramTimer = s.reprogramTimer ∧
      c'.2.reprogramTimer = t.reprogramTimer := by
  rcases hcls s.curDomain with hr | hsil
  · obtain ⟨e, a, ct, -, -, cs, cs', cn, cn', -, -, rp, rp'⟩ := choose_lock aag l hS hA hIs hIt hd hr hidle hc hc'
    exact ⟨e, a, Or.inl ct, cs, cs', cn, cn', rp, rp'⟩
  · have hdt : s.curDomain = t.curDomain := (hS 0 .resumeCurThread).curDomain
    have hsil' : DomSil aag l t.curDomain := by rw [← hdt]; exact hsil
    obtain ⟨e1, a1, s1, -, cs1, cn1, -, rp1⟩ := choose_unary aag l hIs hsil hc
    obtain ⟨e2, a2, s2, -, cs2, cn2, -, rp2⟩ := choose_unary aag l hIt hsil' hc'
    exact ⟨(e1.symm.trans hS).trans e2, (a1.symm.trans hA).trans a2, Or.inr ⟨s1, s2⟩, cs1, cs2, cn1, cn2, rp1, rp2⟩

/-- **`scheduleChooseNewThread` in two runs**: when the domain time is up (equal in both runs) `archPrepareNextDomain` and `nextDomain` run in lock-step (the schedule
key is equal), then `chooseThread` in the new domain (`choose_rr`), then the action is `resumeCurThread`. -/
theorem scn_rr (aag : PASA L) (l : L) {s t : State DetExt} (hS : SchedEq aag s t) (hA : AffectsEquiv aag l s t) (hIs : ChIn aag l s)
    (hIt : ChIn aag l t) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) (hidle : s.idleThread = t.idleThread)
    {x y : Unit × State DetExt} (hx : x ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((scheduleChooseNewThread : SMonad DetExt Unit) t).1) :
    SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ CtOut aag l x.2.curThread y.2.curThread ∧ x.2.schedulerAction = .resumeCurThread ∧
      y.2.schedulerAction = .resumeCurThread ∧ x.2.curSc = s.curSc ∧ y.2.curSc = t.curSc ∧ x.2.consumedTime = s.consumedTime ∧
      y.2.consumedTime = t.consumedTime ∧ x.2.reprogramTimer = (if s.domainTime = 0 then true else s.reprogramTimer) ∧
      y.2.reprogramTimer = (if t.domainTime = 0 then true else t.reprogramTimer) := by
  have hdtm : s.domainTime = t.domainTime := (hS 0 .resumeCurThread).domainTime
  unfold scheduleChooseNewThread at hx hy
  obtain ⟨a1, ha1, h1⟩ := bind_mem hx
  obtain ⟨b1, hb1, g1⟩ := bind_mem hy
  have e1 : a1 = (s.domainTime, s) := ha1
  have f1 : b1 = (t.domainTime, t) := hb1
  rw [e1] at h1
  rw [f1] at g1
  dsimp only at h1 g1
  obtain ⟨a2, ha2, h2⟩ := bind_mem h1
  obtain ⟨b2, hb2, g2⟩ := bind_mem g1
  obtain ⟨c, hc, h3⟩ := bind_mem h2
  obtain ⟨c', hc', g3⟩ := bind_mem g2
  have ex : x = ((), { c.2 with schedulerAction := .resumeCurThread }) := h3
  have ey : y = ((), { c'.2 with schedulerAction := .resumeCurThread }) := g3
  have fin : SchedEq aag c.2 c'.2 → AffectsEquiv aag l c.2 c'.2 → SchedEq aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := fun e a => by
    rw [ex, ey]
    exact ⟨((e.actUpd _).symm.actUpd _).symm, a.schedUpd_any _ _⟩
  by_cases hz : s.domainTime = 0
  · have hz' : t.domainTime = 0 := hdtm ▸ hz
    obtain ⟨-, hb⟩ := (when_memS ha2).resolve_right (fun h => h.1 hz)
    obtain ⟨-, hb'⟩ := (when_memS hb2).resolve_right (fun h => h.1 hz')
    obtain ⟨p1, hp1, hp2⟩ := bind_mem hb
    obtain ⟨q1, hq1, hq2⟩ := bind_mem hb'
    obtain ⟨mr, ep⟩ := archPrepareNextDomain_eval hIs.sw.1 hp1
    obtain ⟨mr', eq⟩ := archPrepareNextDomain_eval hIt.sw.1 hq1
    rw [ep] at hp2
    rw [eq] at hq2
    have en := nextDomain_eval hp2
    have en' := nextDomain_eval hq2
    rw [en] at hc
    rw [en'] at hc'
    obtain ⟨e, a, ct, cs, cs', cn, cn', rp, rp'⟩ := choose_rr aag l ((hS.fpuOff mr mr').nd2) ((hA.fpuOff mr mr').nd2) (hIs.nd2 mr) (hIt.nd2 mr')
      hd hcls hidle hc hc'
    obtain ⟨f1, f2⟩ := fin e a
    rw [if_pos hz, if_pos hz']
    refine ⟨f1, f2, ?_, by rw [ex], by rw [ey], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ex, ey]; exact ct
    · rw [ex]; exact cs
    · rw [ey]; exact cs'
    · rw [ex]; exact cn
    · rw [ey]; exact cn'
    · rw [ex]; exact rp
    · rw [ey]; exact rp'
  · have hz' : ¬ t.domainTime = 0 := fun h => hz (hdtm ▸ h)
    obtain ⟨-, e2⟩ := (when_memS ha2).resolve_left (fun h => hz h.1)
    obtain ⟨-, e2'⟩ := (when_memS hb2).resolve_left (fun h => hz' h.1)
    rw [e2] at hc
    rw [e2'] at hc'
    obtain ⟨e, a, ct, cs, cs', cn, cn', rp, rp'⟩ := choose_rr aag l hS hA hIs hIt hd hcls hidle hc hc'
    obtain ⟨f1, f2⟩ := fin e a
    rw [if_neg hz, if_neg hz']
    refine ⟨f1, f2, ?_, by rw [ex], by rw [ey], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ex, ey]; exact ct
    · rw [ex]; exact cs
    · rw [ey]; exact cs'
    · rw [ex]; exact cn
    · rw [ey]; exact cn'
    · rw [ex]; exact rp
    · rw [ey]; exact rp'

end

end Fl4ProofsA64.P4

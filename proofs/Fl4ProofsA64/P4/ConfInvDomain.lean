/-
P4 (DESIGN.md §9), confidentiality **C4, the domain-schedule invocations** (`domainScheduleConfigure`, `domainSetStart`; l4v `invoke_domain_reads_respects`' schedule cases).

`domainScheduleConfigure` rewrites `domainList`, which `ReadsEquiv` does not compare (the schedule is state-independent, settled with the scheduler stage C5). `domainSetStart` also sets `domainStartIndex`, `domainIndex`
(not compared) and `domainTime := 0` (the same in both runs), then `rescheduleRequired`, whose explicit outcome needs the scope premise **[S] `NoSwitch`** of C3d (the scheduler action is not `switchThread`).
`invokeDomainSet` (`setDomain`: ready-queue moves) is not in this module. No `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvCapInsert
import Fl4ProofsA64.P4.ConfDonate
import Fl4ProofsA64.P4.ConfSwitch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The state with the schedule list replaced. -/
def dlSt (σ : State DetExt) (dl : List (Domain × DomainDuration)) : State DetExt := { σ with domainList := dl }

/-- The state after `domainSetStart index`'s three field writes. -/
def dsSt (σ : State DetExt) (index : Nat) : State DetExt :=
  { σ with domainStartIndex := index, domainTime := 0, domainIndex := σ.domainList.length - 2 }

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem dlSt (h : StatesEquivFor P Q R S s t) (a b : List (Domain × DomainDuration)) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.dlSt s a) (Fl4ProofsA64.P4.dlSt t b) where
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

theorem dsSt (h : StatesEquivFor P Q R S s t) (i : Nat) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.dsSt s i) (Fl4ProofsA64.P4.dsSt t i) where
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

theorem ReadsEquiv.dlSt {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (a b : List (Domain × DomainDuration))
    (e : a = b) : ReadsEquiv aag (dlSt s a) (dlSt t b) where
  states := fun P hP => (h.states P hP).dlSt a b
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curSc := h.curSc
  curTime := h.curTime
  consumedTime := h.consumedTime
  domainTime := h.domainTime
  domSched := by
    have := h.domSched
    show (a, s.domainIndex, s.domainStartIndex) = (b, t.domainIndex, t.domainStartIndex)
    simp only [DomKey, Prod.mk.injEq] at this ⊢
    exact ⟨e, this.2⟩
  workUnits := h.workUnits
  timeState := h.timeState
  lastMachineTime := h.lastMachineTime
  irqMasks := h.irqMasks
  releaseQueue := h.releaseQueue

theorem AffectsEquiv.dlSt {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (a b : List (Domain × DomainDuration)) :
    AffectsEquiv aag l (dlSt s a) (dlSt t b) := fun hc => StatesEquivFor.dlSt (h hc) a b

theorem ReadsEquiv.dsSt {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (i : Nat) :
    ReadsEquiv aag (dsSt s i) (dsSt t i) where
  states := fun P hP => (h.states P hP).dsSt i
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curSc := h.curSc
  curTime := h.curTime
  consumedTime := h.consumedTime
  domainTime := rfl
  domSched := by
    have := (Prod.mk.inj h.domSched).1
    show (s.domainList, s.domainList.length - 2, i) = (t.domainList, t.domainList.length - 2, i)
    rw [this]
  workUnits := h.workUnits
  timeState := h.timeState
  lastMachineTime := h.lastMachineTime
  irqMasks := h.irqMasks
  releaseQueue := h.releaseQueue

theorem AffectsEquiv.dsSt {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (i : Nat) :
    AffectsEquiv aag l (dsSt s i) (dsSt t i) := fun hc => StatesEquivFor.dsSt (h hc) i

theorem domainScheduleConfigure_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {index : Nat}
    {domain : Domain} {duration : DomainDuration} {x y : Unit × State DetExt}
    (hx : x ∈ ((domainScheduleConfigure index domain duration : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((domainScheduleConfigure index domain duration : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have e1 : x = ((), dlSt s (s.domainList.set index (domain, duration))) := hx
  have e2 : y = ((), dlSt t (t.domainList.set index (domain, duration))) := hy
  rw [e1, e2]
  exact ⟨hI.dlSt _ _ (by rw [(Prod.mk.inj hI.domSched).1]), hA.dlSt _ _⟩

theorem domainSetStart_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : NoSwitch s)
    (ht : NoSwitch t) {index : Nat} {x y : Unit × State DetExt} (hx : x ∈ ((domainSetStart index : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((domainSetStart index : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold domainSetStart at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨z4, hz4, g4⟩ := bind_mem g3
  have e1 : y1 = ((), { s with domainStartIndex := index }) := hy1
  have f1 : z1 = ((), { t with domainStartIndex := index }) := hz1
  subst e1 f1
  have e2 : y2 = ((), { { s with domainStartIndex := index } with domainTime := 0 }) := hy2
  have f2 : z2 = ((), { { t with domainStartIndex := index } with domainTime := 0 }) := hz2
  subst e2 f2
  have e3 : y3 = (s.domainList.length, { { s with domainStartIndex := index } with domainTime := 0 }) := hy3
  have f3 : z3 = (t.domainList.length, { { t with domainStartIndex := index } with domainTime := 0 }) := hz3
  subst e3 f3
  have e4 : y4 = ((), dsSt s index) := hy4
  have f4 : z4 = ((), dsSt t index) := hz4
  subst e4 f4
  have hs' : NoSwitch (dsSt s index) := hs
  have ht' : NoSwitch (dsSt t index) := ht
  have ex := rescheduleRequired_eq hs'
  have ey := rescheduleRequired_eq ht'
  have hxm : x ∈ (rescheduleRequired (Z := DetExt) (dsSt s index)).1 := h4
  have hym : y ∈ (rescheduleRequired (Z := DetExt) (dsSt t index)).1 := g4
  rw [ex] at hxm
  rw [ey] at hym
  rw [Set.mem_singleton_iff.mp hxm, Set.mem_singleton_iff.mp hym]
  exact ⟨(hI.dsSt index).schedUpd_same _, (hA.dsSt index).schedUpd_any _ _⟩

end

end Fl4ProofsA64.P4

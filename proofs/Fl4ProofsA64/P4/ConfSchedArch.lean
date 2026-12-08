/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C2a: the architecture steps of the scheduler** (`next_domain`, `arch_switch_to_idle_thread`,
`arch_prepare_next_domain`, `arch_switch_to_thread`).

WIP.
-/
import Fl4ProofsA64.P4.ConfSchedChk
import Fl4ProofsA64.P4.ConfInvExtCdt
import Fl4ProofsA64.P4.AcUtMach

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-! ### `nextDomain` -/

/-- The index of the next domain entry, from the schedule key `(domainList, domainIndex, domainStartIndex)`. -/
def ndIdx (k : List (Domain × DomainDuration) × Nat × Nat) : Nat :=
  if the k.1[k.2.1 + 1]? = domainEndMarker then k.2.2 else k.2.1 + 1

/-- The domain schedule step of `nextDomain` (its first `modify`), written through the key. -/
def ndF (s : State DetExt) : State DetExt :=
  { s with domainIndex := ndIdx (DomKey s),
           curDomain := (the (DomKey s).1[ndIdx (DomKey s)]?).1,
           domainTime := ucast 64 (the (DomKey s).1[ndIdx (DomKey s)]?).2,
           reprogramTimer := true }

/-- The work counter reset (its second step). -/
def wuReset (s : State DetExt) : State DetExt := { s with exst := { s.exst with workUnitsCompletedInternal := 0 } }

/-- The state with the schedule fields set and the work counter set to `w` (the fields no equivalence compares apart from those it needs equal). -/
def domSet (s : State DetExt) (i : Nat) (c : Domain) (tm : Word) (w : Word) : State DetExt :=
  { s with domainIndex := i, curDomain := c, domainTime := tm, reprogramTimer := true,
           exst := { s.exst with workUnitsCompletedInternal := w } }

theorem doExtendedOp_modify_mem {σ : State DetExt} {g : DetState → DetState} {x : Unit × State DetExt}
    (h : x ∈ ((doExtendedOp (NonDet.modify g) : SMonad DetExt Unit) σ).1) : x = ((), { σ with exst := (g σ).exst }) := by
  unfold doExtendedOp at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have e : y = (σ, σ) := hy
  subst e
  obtain ⟨⟨⟨a, es⟩, s2⟩, hz, h2⟩ := bind_mem h1
  obtain ⟨hz1, hz2⟩ := hz
  have hz1' : (a, es) ∈ ((NonDet.modify g : NonDet DetState Unit) σ).1 := by
    simpa only [NonDet.mkEf, StateExt.wrapExtOp] using hz1
  have hes : es = g σ := (Prod.mk.inj (Set.mem_singleton_iff.mp hz1')).2
  have hs2 : s2 = σ := hz2
  subst hs2 hes
  exact h2

theorem nextDomain_eval {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((nextDomain : SMonad DetExt Unit) σ).1) :
    x = ((), wuReset (ndF σ)) := by
  unfold nextDomain at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = ((), ndF σ) := hy1
  subst e1
  exact doExtendedOp_modify_mem h1

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem domSet (h : StatesEquivFor P Q R S s t) (i i' : Nat) (c c' : Domain) (tm tm' w w' : Word) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.domSet s i c tm w) (Fl4ProofsA64.P4.domSet t i' c' tm' w') where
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

/-- Setting the same schedule fields in both runs. -/
theorem ReadsEquiv.domSet {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (i : Nat) (c : Domain) (tm w : Word)
    (hk : (s.domainList, i, s.domainStartIndex) = (t.domainList, i, t.domainStartIndex)) :
    ReadsEquiv aag (domSet s i c tm w) (domSet t i c tm w) :=
  { h with
    states := fun d hd => StatesEquivFor.domSet (h.states d hd) i i c c tm tm w w
    curDomain := rfl
    domainTime := rfl
    domSched := hk
    workUnits := rfl }

theorem AffectsEquiv.domSet {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (i i' : Nat) (c c' : Domain)
    (tm tm' w w' : Word) : AffectsEquiv aag l (domSet s i c tm w) (domSet t i' c' tm' w') :=
  fun hc => StatesEquivFor.domSet (h hc) i i' c c' tm tm' w w'

/-- **`nextDomain`** respects `ReadsEquiv`: the schedule key is equal in both runs (`ReadsEquiv.domSched`). -/
theorem nextDomain_rr (aag : PASA L) (l : L) : ReadsRespects aag l (fun _ : State DetExt => True) (nextDomain : SMonad DetExt Unit) := by
  intro s t hI hA _ _ p hp q hq
  have ep := nextDomain_eval hp
  have eq := nextDomain_eval hq
  rw [ep, eq]
  have hk := hI.domSched
  refine ⟨rfl, ?_, ?_⟩
  · show ReadsEquiv aag (domSet s _ _ _ 0) (domSet t _ _ _ 0)
    rw [← hk]
    exact hI.domSet _ _ _ _ (by have := hk; unfold DomKey at this; simp only [Prod.mk.injEq] at this; exact Prod.ext this.1 (Prod.ext rfl this.2.2))
  · exact hA.domSet _ _ _ _ _ _ _ _

/-! ### `archSwitchToIdleThread` (no current VCPU: **[S]**, the VCPU-free scope; the full VCPU save/restore is C6) -/

/-- The state with the opaque rest of the machine state replaced (no equivalence compares it). -/
def restSet (s : State DetExt) (mr : MachineStateRest) : State DetExt :=
  { s with machineState := { s.machineState with machineStateRest := mr } }

theorem machineOpLift_rest (f : MachineRestMonad Unit) {ms ms' : MachineState} {a : Unit}
    (h : (a, ms') ∈ (machineOpLift f ms).1) : ∃ mr, ms' = { ms with machineStateRest := mr } := by
  unfold machineOpLift machineRestLift at h
  obtain ⟨y1, hy1, h1⟩ := nbind_mem h
  have e1 : y1 = (ms.machineStateRest, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := nbind_mem h1
  have e2 : y2.2 = ms := hy2.2
  obtain ⟨y3, hy3, h3⟩ := nbind_mem h2
  have e3 : y3 = ((), { y2.2 with machineStateRest := y2.1.2 }) := hy3
  subst e3
  have e4 : (a, ms') = (y2.1.1, { y2.2 with machineStateRest := y2.1.2 }) := h3
  exact ⟨y2.1.2, by rw [(Prod.mk.inj e4).2, e2]⟩

theorem doMachineOp_lift_rest (f : MachineRestMonad Unit) {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((doMachineOp (machineOpLift f) : SMonad DetExt Unit) σ).1) : ∃ mr, x.2 = restSet σ mr := by
  obtain ⟨ms', e, hm⟩ := doMachineOp_mem h
  obtain ⟨mr, hr⟩ := machineOpLift_rest f hm
  exact ⟨mr, by rw [e, hr]; rfl⟩

theorem vcpuSwitch_none_eval {σ : State DetExt} (hc : σ.archState.armCurrentVcpu = none) {x : Unit × State DetExt}
    (h : x ∈ ((vcpuSwitch none : SMonad DetExt Unit) σ).1) : x = ((), σ) := by
  unfold vcpuSwitch at h
  obtain ⟨y, hy, h2⟩ := bind_mem h
  have e : y = (σ.archState.armCurrentVcpu, σ) := hy
  subst e
  simp only [hc] at h2
  exact h2

theorem archSwitchToIdle_eval {σ : State DetExt} (hc : σ.archState.armCurrentVcpu = none) {x : Unit × State DetExt}
    (h : x ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) σ).1) : ∃ mr, x = ((), restSet σ mr) := by
  unfold archSwitchToIdleThread at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = ((), σ) := vcpuSwitch_none_eval hc hy1
  subst e1
  unfold setGlobalUserVspace at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.archState.armUsGlobalVspace, σ) := hy2
  subst e2
  unfold setVSpaceRoot at h2
  obtain ⟨mr, hmr⟩ := doMachineOp_lift_rest _ h2
  exact ⟨mr, Prod.ext (by cases x; rfl) hmr⟩

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem restSet (h : StatesEquivFor P Q R S s t) (mr mr' : MachineStateRest) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.restSet s mr) (Fl4ProofsA64.P4.restSet t mr') where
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

theorem ReadsEquiv.restSet {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (mr mr' : MachineStateRest) :
    ReadsEquiv aag (restSet s mr) (restSet t mr') :=
  { h with states := fun d hd => StatesEquivFor.restSet (h.states d hd) mr mr' }

theorem AffectsEquiv.restSet {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (mr mr' : MachineStateRest) :
    AffectsEquiv aag l (restSet s mr) (restSet t mr') := fun hc => StatesEquivFor.restSet (h hc) mr mr'

/-- **`archSwitchToIdleThread`** respects `ReadsEquiv` (**[S]**: no VCPU is current). -/
theorem archSwitchToIdleThread_rr (aag : PASA L) (l : L) :
    ReadsRespects aag l (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (archSwitchToIdleThread : SMonad DetExt Unit) := by
  intro s t hI hA hs ht p hp q hq
  obtain ⟨mr, ep⟩ := archSwitchToIdle_eval hs hp
  obtain ⟨mr', eq⟩ := archSwitchToIdle_eval ht hq
  rw [ep, eq]
  exact ⟨rfl, hI.restSet mr mr', hA.restSet mr mr'⟩

end

end Fl4ProofsA64.P4

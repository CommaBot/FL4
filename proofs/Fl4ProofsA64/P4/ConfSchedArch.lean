/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C2a: the architecture steps of the scheduler** (`next_domain`, `arch_switch_to_idle_thread`,
`arch_prepare_next_domain`, `arch_switch_to_thread`).

WIP.
-/
import Fl4ProofsA64.P4.ConfSchedChk
import Fl4ProofsA64.P4.ConfInvExtCdt
import Fl4ProofsA64.P4.AcUtMach
import Fl4ProofsA64.P4.AcIpcXfer
import Fl4ProofsA64.P4.AcTcbBase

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

/-! ### `archPrepareNextDomain` = `vcpuFlush` (no VCPU: no-op) and `switchLocalFpuOwner none` -/

/-- The TCB of the former FPU owner: the hardware FPU state saved into its context, its `tcbCurFpu` flag cleared. -/
def fpuSv (fpu : FpuState) (tcb : Tcb) : Tcb :=
  { tcb with tcbArch := archTcbContextSet ⟨fpu, (archTcbContextGet tcb.tcbArch).userRegs⟩ tcb.tcbArch }

def fpuTcb (fpu : FpuState) (tcb : Tcb) : Tcb := { fpuSv fpu tcb with tcbArch := { (fpuSv fpu tcb).tcbArch with tcbCurFpu := false } }

/-- The heap after `switchLocalFpuOwner none`: the owner's TCB is rewritten (`saveFpuState`, then `tcbCurFpu := false`). -/
def fpuKh (σ : State DetExt) : ObjRef → Option KernelObject :=
  match σ.archState.armCurrentFpuOwner with
  | none => σ.kheap
  | some a =>
    match σ.kheap a with
    | some (.tcb tcb) => Function.update σ.kheap a (some (.tcb (fpuTcb σ.machineState.fpuState tcb)))
    | _ => σ.kheap

/-- The state after `switchLocalFpuOwner none`: no owner, the FPU disabled, the opaque machine rest changed. -/
def fpuOff (σ : State DetExt) (mr : MachineStateRest) : State DetExt :=
  { σ with kheap := fpuKh σ,
           machineState := { σ.machineState with machineStateRest := mr, fpuEnabled := false },
           archState := { σ.archState with armCurrentFpuOwner := none } }

theorem fpuToggle_eval (b : Bool) {mop : MachineMonad Unit} {ms ms' : MachineState} {a : Unit}
    (hmop : mop = (do machineOpLift enableFpuImpl; NonDet.modify fun s => { s with fpuEnabled := b })
      ∨ mop = (do machineOpLift disableFpuImpl; NonDet.modify fun s => { s with fpuEnabled := b }))
    (h : (a, ms') ∈ (mop ms).1) : ∃ mr, ms' = { ms with machineStateRest := mr, fpuEnabled := b } := by
  rcases hmop with rfl | rfl <;>
  · obtain ⟨y, hy, h2⟩ := nbind_mem h
    obtain ⟨mr, hmr⟩ := machineOpLift_rest _ hy
    have e : ms' = { y.2 with fpuEnabled := b } := (Prod.mk.inj h2).2
    exact ⟨mr, by rw [e, hmr]⟩

theorem readFpuState_eval {ms ms' : MachineState} {a : FpuState} (h : (a, ms') ∈ (readFpuState ms).1) :
    ms' = ms ∧ a = ms.fpuState := by
  unfold readFpuState at h
  obtain ⟨z, hz, h2⟩ := nbind_mem h
  have hz' : z = ((), ms) := hz.2
  subst hz'
  have h3 : (a, ms') = (ms.fpuState, ms) := h2
  exact ⟨(Prod.mk.inj h3).2, (Prod.mk.inj h3).1⟩

/-- `saveFpuState a`: the hardware FPU state (the FPU being enabled) is written into `a`'s context. -/
theorem saveFpuState_eval {σ : State DetExt} {a : ObjRef} {x : Unit × State DetExt} (he : σ.machineState.fpuEnabled = true)
    (h : x ∈ ((saveFpuState a : SMonad DetExt Unit) σ).1) :
    ∃ tcb, σ.kheap a = some (.tcb tcb) ∧
      x.2 = { σ with kheap := Function.update σ.kheap a (some (.tcb (fpuSv σ.machineState.fpuState tcb))) } := by
  unfold saveFpuState at h
  obtain ⟨y, hy, h2⟩ := bind_mem h
  obtain ⟨ms', ey, hm⟩ := doMachineOp_mem hy
  obtain ⟨e1, e2⟩ := readFpuState_eval hm
  subst e1
  have ey2 : y.2 = σ := by rw [ey]
  obtain ⟨tcb, uc', hk, hu, hkh, hs⟩ := asUser_memX h2
  rw [ey2] at hk hkh hs
  have huc : uc' = ⟨σ.machineState.fpuState, (archTcbContextGet tcb.tcbArch).userRegs⟩ := by
    rw [e2] at hu
    exact (Prod.mk.inj (Set.mem_singleton_iff.mp hu)).2
  refine ⟨tcb, hk, ?_⟩
  rw [hs, hkh, huc]
  rfl

/-- `setArmCurrentFpuOwner none`: the former owner's `tcbCurFpu` is cleared, the owner field is `none`. -/
theorem setOwnerNone_eval {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((setArmCurrentFpuOwner none : SMonad DetExt Unit) σ).1) :
    ∃ kh, x = ((), { σ with kheap := kh, archState := { σ.archState with armCurrentFpuOwner := none } }) ∧
      (∀ a, σ.archState.armCurrentFpuOwner = some a → ∃ tcb, σ.kheap a = some (.tcb tcb) ∧
        kh = Function.update σ.kheap a (some (.tcb { tcb with tcbArch := { tcb.tcbArch with tcbCurFpu := false } }))) ∧
      (σ.archState.armCurrentFpuOwner = none → kh = σ.kheap) := by
  unfold setArmCurrentFpuOwner at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.archState.armCurrentFpuOwner, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = ((), { y2.2 with archState := { y2.2.archState with armCurrentFpuOwner := none } }) := hy3
  subst e3
  have e4 : x = ((), { y2.2 with archState := { y2.2.archState with armCurrentFpuOwner := none } }) := h3
  rcases ho : σ.archState.armCurrentFpuOwner with _ | a
  · rw [ho] at hy2
    have e2 : y2 = ((), σ) := hy2
    subst e2
    exact ⟨σ.kheap, e4, fun a h => by simp [ho] at h, fun _ => rfl⟩
  · rw [ho] at hy2
    have hy2' : y2 ∈ ((archThreadSet (fun a : ArchTcb => { a with tcbCurFpu := false }) a : SMonad DetExt Unit) σ).1 := hy2
    have hth : (archThreadSet (fun a : ArchTcb => { a with tcbCurFpu := false }) a : SMonad DetExt Unit) =
        threadSet (fun x => { x with tcbArch := { x.tcbArch with tcbCurFpu := false } }) a := rfl
    rw [hth] at hy2'
    obtain ⟨tcb, hk, e2⟩ := threadSet_memT hy2'
    subst e2
    refine ⟨Function.update σ.kheap a (some (.tcb { tcb with tcbArch := { tcb.tcbArch with tcbCurFpu := false } })), e4, fun a' h => ?_, fun h => by simp [ho] at h⟩
    obtain rfl : a = a' := by simpa [ho] using h
    exact ⟨tcb, hk, rfl⟩

theorem switchLocalFpuOwner_none_eval {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((switchLocalFpuOwner none : SMonad DetExt Unit) σ).1) : ∃ mr, x = ((), fpuOff σ mr) := by
  unfold switchLocalFpuOwner at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.archState.armCurrentFpuOwner, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨ms1, es1, hm1⟩ := doMachineOp_mem hy2
  obtain ⟨mr1, hmr1⟩ := fpuToggle_eval true (Or.inl rfl) hm1
  have hσ1 : y2.2 = { σ with machineState := { σ.machineState with machineStateRest := mr1, fpuEnabled := true } } := by
    rw [es1, hmr1]
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨ms2, es2, hm2⟩ := doMachineOp_mem hy4
  obtain ⟨mr2, hmr2⟩ := fpuToggle_eval false (Or.inr rfl) hm2
  obtain ⟨kh, hx, hk1, hk2⟩ := setOwnerNone_eval h4
  refine ⟨mr2, ?_⟩
  rcases ho : σ.archState.armCurrentFpuOwner with _ | a
  · rw [ho] at hy3
    have e3 : y3 = ((), y2.2) := hy3
    have hy4s : y4.2 = { y3.2 with machineState := ms2 } := es2
    have hkh : kh = y4.2.kheap := hk2 (by rw [hy4s, e3, hσ1]; exact ho)
    rw [hx, hkh, hy4s, hmr2, e3, hσ1]
    simp [fpuOff, fpuKh, ho]
  · rw [ho] at hy3
    obtain ⟨tcb, hk, e3⟩ := saveFpuState_eval (by rw [hσ1]) hy3
    have hy4s : y4.2 = { y3.2 with machineState := ms2 } := es2
    have hk0 : σ.kheap a = some (.tcb tcb) := by rw [hσ1] at hk; exact hk
    have hkhy : y4.2.kheap = Function.update σ.kheap a (some (.tcb (fpuSv σ.machineState.fpuState tcb))) := by
      rw [hy4s, e3, hσ1]
    obtain ⟨tcb', hk', hkh⟩ := hk1 a (by rw [hy4s, e3, hσ1]; exact ho)
    rw [hkhy] at hk' hkh
    simp only [Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at hk'
    subst hk'
    rw [hx, hkh, hy4s, hmr2, e3, hσ1]
    simp [fpuOff, fpuKh, ho, hk0, fpuTcb]

theorem fpuKh_other (σ : State DetExt) {x : ObjRef} (ho : σ.archState.armCurrentFpuOwner ≠ some x) : fpuKh σ x = σ.kheap x := by
  unfold fpuKh
  cases hA : σ.archState.armCurrentFpuOwner with
  | none => rfl
  | some a =>
    have hne : x ≠ a := fun e => ho (by rw [hA, e])
    rcases hk : σ.kheap a with _ | ko
    · simp [hk]
    · cases ko <;> simp [hk, Function.update_of_ne hne]

theorem fpuKh_owner (σ : State DetExt) {x : ObjRef} (ho : σ.archState.armCurrentFpuOwner = some x) :
    fpuKh σ x = match σ.kheap x with
      | some (.tcb tcb) => some (.tcb (fpuTcb σ.machineState.fpuState tcb))
      | _ => σ.kheap x := by
  unfold fpuKh
  cases hA : σ.archState.armCurrentFpuOwner with
  | none => rw [hA] at ho; cases ho
  | some a =>
    rw [hA] at ho
    obtain rfl : a = x := Option.some.inj ho
    rcases hk : σ.kheap a with _ | ko
    · simp [hk]
    · cases ko <;> simp [hk]

theorem fpuKh_cases (σ : State DetExt) (p : ObjRef) :
    fpuKh σ p = σ.kheap p ∨ ∃ tcb tcb', σ.kheap p = some (.tcb tcb) ∧ fpuKh σ p = some (.tcb tcb') := by
  by_cases ho : σ.archState.armCurrentFpuOwner = some p
  · rw [fpuKh_owner σ ho]
    rcases hk : σ.kheap p with _ | ko
    · exact Or.inl rfl
    · cases ko <;> first | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl, rfl⟩
  · exact Or.inl (fpuKh_other σ ho)

theorem vcpuAt_fpuOff (σ : State DetExt) (mr : MachineStateRest) (x : ObjRef) : vcpuAt (fpuOff σ mr) x = vcpuAt σ x := by
  rcases fpuKh_cases σ x with h | ⟨tcb, tcb', h1, h2⟩
  · simp [vcpuAt, fpuOff, h]
  · simp [vcpuAt, fpuOff, h1, h2]

theorem asidPoolOf_fpuOff (σ : State DetExt) (mr : MachineStateRest) (x : ObjRef) : asidPoolOf (fpuOff σ mr) x = asidPoolOf σ x := by
  rcases fpuKh_cases σ x with h | ⟨tcb, tcb', h1, h2⟩
  · simp [asidPoolOf, fpuOff, h]
  · simp [asidPoolOf, fpuOff, h1, h2]

theorem hwVcpuOf_fpuOff (σ : State DetExt) (mr : MachineStateRest) (x : ObjRef) : hwVcpuOf (fpuOff σ mr) x = hwVcpuOf σ x := by
  unfold hwVcpuOf
  rw [vcpuAt_fpuOff]
  rfl

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

/-- The FPU owners agree on the observed objects (`EquivFpu`), and then so do the rewritten heaps. -/
theorem fpuKh_eq (h : StatesEquivFor P Q R S s t) {x : ObjRef} (hx : P x) : fpuKh s x = fpuKh t x := by
  have hf := h.fpu x hx
  have hk := h.kheap x hx
  by_cases hs : s.archState.armCurrentFpuOwner = some x
  · have ht : t.archState.armCurrentFpuOwner = some x := by
      by_contra ht
      simp [hwFpuOf, hs, ht] at hf
    have hfs : s.machineState.fpuState = t.machineState.fpuState := by
      simp [hwFpuOf, hs, ht] at hf
      exact hf.1
    rw [fpuKh_owner s hs, fpuKh_owner t ht]
    simp only [] at hk
    rw [hk, hfs]
  · have ht : ¬ t.archState.armCurrentFpuOwner = some x := by
      intro ht
      simp [hwFpuOf, hs, ht] at hf
    rw [fpuKh_other s hs, fpuKh_other t ht]
    exact hk

/-- **`switchLocalFpuOwner none`** in both runs: no equivalence is disturbed (the former owner is observed in both runs and rewritten
identically, or it is unobserved in both, and afterwards nobody owns the FPU). -/
theorem fpuOff (h : StatesEquivFor P Q R S s t) (mr mr' : MachineStateRest) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.fpuOff s mr) (Fl4ProofsA64.P4.fpuOff t mr') where
  kheap := fun x hx => fpuKh_eq h hx
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := fun a ha hr => by
    obtain ⟨e1, e2⟩ := h.asids a ha hr
    refine ⟨e1, fun p hp => ?_⟩
    have := e2 p hp
    simp only [asidPoolOf_fpuOff]
    exact this
  hyp := fun x hx => by
    obtain ⟨e1, e2, e3⟩ := h.hyp x hx
    exact ⟨e1, e2, by rw [hwVcpuOf_fpuOff, hwVcpuOf_fpuOff]; exact e3⟩
  fpu := fun x _ => by simp [hwFpuOf, Fl4ProofsA64.P4.fpuOff]
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.fpuOff {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (mr mr' : MachineStateRest) :
    ReadsEquiv aag (fpuOff s mr) (fpuOff t mr') :=
  { h with states := fun d hd => StatesEquivFor.fpuOff (h.states d hd) mr mr' }

theorem AffectsEquiv.fpuOff {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (mr mr' : MachineStateRest) :
    AffectsEquiv aag l (fpuOff s mr) (fpuOff t mr') := fun hc => StatesEquivFor.fpuOff (h hc) mr mr'

theorem archPrepareNextDomain_eval {σ : State DetExt} (hc : σ.archState.armCurrentVcpu = none) {x : Unit × State DetExt}
    (h : x ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) : ∃ mr, x = ((), fpuOff σ mr) := by
  unfold archPrepareNextDomain at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = ((), σ) := by
    unfold vcpuFlush at hy1
    obtain ⟨y, hy, h2⟩ := bind_mem hy1
    have e : y = (σ.archState.armCurrentVcpu, σ) := hy
    subst e
    rcases when_memS h2 with ⟨hc', -⟩ | ⟨-, e'⟩
    · exact absurd hc hc'
    · exact e'
  subst e1
  exact switchLocalFpuOwner_none_eval h1

/-- **`archPrepareNextDomain`** respects `ReadsEquiv` (**[S]**: no VCPU is current). No other premise. -/
theorem archPrepareNextDomain_rr (aag : PASA L) (l : L) :
    ReadsRespects aag l (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (archPrepareNextDomain : SMonad DetExt Unit) := by
  intro s t hI hA hs ht p hp q hq
  obtain ⟨mr, ep⟩ := archPrepareNextDomain_eval hs hp
  obtain ⟨mr', eq⟩ := archPrepareNextDomain_eval ht hq
  rw [ep, eq]
  exact ⟨rfl, hI.fpuOff mr mr', hA.fpuOff mr mr'⟩

end

end Fl4ProofsA64.P4

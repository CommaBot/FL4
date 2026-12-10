/-
P4 (DESIGN.md §9), confidentiality **C5 Slice C, stage C2a-sw: `archSwitchToThread`** (l4v `arch_switch_to_thread`; `ConfSchedArch` has the other three).

`archSwitchToThread t` = `vcpuSwitch` (**[S]**: no current VCPU and `t` has none: a no-op, the full VCPU save/restore is C6), `setVmRoot t`, `lazyFpuRestore t`.
`setVmRoot` reads the cap and the address space and writes only the VMID plumbing of the arch state (`armAsidMap`, `armVmidTable`, `armNextVmid`) and the opaque machine
rest, which no equivalence compares (`SwM`, the monadic frame predicate, copied from `AcFinVsFv`'s `FVm` with the stronger post-state `SwR`).

**[S] FPU scope**: `lazyFpuRestore t` is taken in its `fpuDisabled` branch (**the candidate's flags contain `fpuDisabled`**), which only runs `disableFpu`: it writes `fpuEnabled := false` and
the opaque rest, in both runs alike, and never touches the FPU owner or any TCB. So the step respects `ReadsEquiv`/`AffectsEquiv` for **any** two candidates (readable or silent), with no `FpuDom`.
The FPU-enabled branch (`switchLocalFpuOwner (some t)`: save the old owner, load `t`) needs `FpuDom` and the domain facts, and is a separate item.

No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedArch
import Fl4ProofsA64.P4.AcFinVsFv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The state with the arch state replaced, the opaque machine rest replaced and `fpuEnabled` set. -/
def swF (σ : State DetExt) (a : ArchState) (mr : MachineStateRest) (b : Bool) : State DetExt :=
  { σ with archState := a, machineState := { σ.machineState with machineStateRest := mr, fpuEnabled := b } }

/-- A step that only rewrites arch-state fields no equivalence compares (the VMID plumbing) and the opaque machine rest. -/
def SwR (σ σ' : State DetExt) : Prop :=
  ∃ a mr, a.armAsidTable = σ.archState.armAsidTable ∧ a.armCurrentVcpu = σ.archState.armCurrentVcpu ∧
    a.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs ∧ a.armCurrentFpuOwner = σ.archState.armCurrentFpuOwner ∧
    σ' = swF σ a mr σ.machineState.fpuEnabled

theorem SwR.refl (σ : State DetExt) : SwR σ σ := ⟨σ.archState, σ.machineState.machineStateRest, rfl, rfl, rfl, rfl, rfl⟩

theorem SwR.trans {σ σ' σ'' : State DetExt} (h1 : SwR σ σ') (h2 : SwR σ' σ'') : SwR σ σ'' := by
  obtain ⟨a1, m1, t1, v1, n1, o1, rfl⟩ := h1
  obtain ⟨a2, m2, t2, v2, n2, o2, rfl⟩ := h2
  exact ⟨a2, m2, t2.trans t1, v2.trans v1, n2.trans n1, o2.trans o1, rfl⟩

theorem SwR.of_archUpd {σ : State DetExt} {a : ArchState} (ht : a.armAsidTable = σ.archState.armAsidTable)
    (hv : a.armCurrentVcpu = σ.archState.armCurrentVcpu) (hn : a.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs)
    (ho : a.armCurrentFpuOwner = σ.archState.armCurrentFpuOwner) : SwR σ { σ with archState := a } :=
  ⟨a, σ.machineState.machineStateRest, ht, hv, hn, ho, rfl⟩

/-! ### The monadic predicate -/


def SwM {α : Type} (m : SMonad DetExt α) : Prop := ∀ σ : State DetExt, ∀ y ∈ (m σ).1, SwR σ y.2

def SwE {ε α : Type} (m : NonDetE (State DetExt) ε α) : Prop := ∀ σ : State DetExt, ∀ y ∈ (m σ).1, SwR σ y.2

theorem SwM.ro {α : Type} {m : SMonad DetExt α} (h : ∀ σ y, y ∈ (m σ).1 → y.2 = σ) : SwM m := fun σ y hy => by
  rw [h σ y hy]; exact SwR.refl _

theorem SwM.pure {α : Type} (a : α) : SwM (Pure.pure a : SMonad DetExt α) := SwM.ro fun σ y hy => by rw [pure_mem hy]

theorem SwM.gets {α : Type} (f : State DetExt → α) : SwM (NonDet.gets f : SMonad DetExt α) :=
  SwM.ro fun σ y hy => by
    have : y = (f σ, σ) := hy
    rw [this]

theorem SwM.bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (h1 : SwM m) (h2 : ∀ a, SwM (f a)) :
    SwM (m >>= f) := by
  intro σ y hy
  obtain ⟨z, hz, hy'⟩ := bind_mem hy
  exact (h1 σ z hz).trans (h2 z.1 z.2 y hy')

theorem SwM.modify (f : State DetExt → State DetExt) (hF : ∀ s, SwR s (f s)) : SwM (NonDet.modify f : SMonad DetExt Unit) := by
  intro σ y hy
  have : y = ((), f σ) := hy
  rw [this]
  exact hF σ

theorem SwM.ite {α : Type} (c : Prop) {_i : Decidable c} {m1 m2 : SMonad DetExt α} (h1 : SwM m1) (h2 : SwM m2) :
    SwM (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

theorem SwM.when (c : Prop) {_i : Decidable c} {m : SMonad DetExt Unit} (h : SwM m) : SwM (NonDet.when c m) := by
  unfold NonDet.when
  exact SwM.ite c h (SwM.pure _)

theorem SwM.lift (f : MachineRestMonad Unit) : SwM (doMachineOp (machineOpLift f) : SMonad DetExt Unit) := by
  intro σ y hy
  obtain ⟨mr, e⟩ := doMachineOp_lift_rest f hy
  exact ⟨σ.archState, mr, rfl, rfl, rfl, rfl, by rw [e]; rfl⟩


theorem SwE.liftE {ε α : Type} {m : SMonad DetExt α} (h : SwM m) : SwE (NonDetE.liftE m : NonDetE (State DetExt) ε α) := by
  intro s y hy
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hy
  exact h s (a, s') ha

theorem SwE.returnOk {ε α : Type} (a : α) : SwE (NonDetE.returnOk a : NonDetE (State DetExt) ε α) := by
  intro s y hy
  have := returnOkE_mem hy
  subst this
  exact SwR.refl _

theorem SwE.throwError {ε α : Type} (e : ε) : SwE (NonDetE.throwError e : NonDetE (State DetExt) ε α) := by
  intro s y hy
  have := throwE_mem hy
  subst this
  exact SwR.refl _

theorem SwE.bind {ε α β : Type} {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β} (h1 : SwE m)
    (h2 : ∀ a, SwE (f a)) : SwE (m >>= f) := by
  intro s y hy
  rcases bindE_mem hy with ⟨a, s', h1', h2'⟩ | ⟨e, s', h1', h2'⟩
  · exact (h1 s _ h1').trans (h2 a s' y h2')
  · subst h2'
    exact h1 s _ h1'

theorem SwE.ite {ε α : Type} (c : Prop) {_i : Decidable c} {m1 m2 : NonDetE (State DetExt) ε α} (h1 : SwE m1) (h2 : SwE m2) :
    SwE (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

theorem SwE.whenE {ε : Type} (c : Prop) {_i : Decidable c} {m : NonDetE (State DetExt) ε Unit} (h : SwE m) :
    SwE (NonDetE.whenE c m) := by
  unfold NonDetE.whenE
  exact SwE.ite c h (SwE.returnOk _)

theorem SwE.catch {ε α : Type} {m : NonDetE (State DetExt) ε α} {h : ε → SMonad DetExt α} (hm : SwE m)
    (hh : ∀ e, SwM (h e)) : SwM (NonDetE.catch m h) := by
  intro σ y hy
  unfold NonDetE.catch at hy
  obtain ⟨⟨r, s'⟩, hr, h2⟩ := bind_mem hy
  have f1 := hm σ _ hr
  cases r with
  | ok a =>
    have : y = (a, s') := h2
    rw [this]
    exact f1
  | error e => exact f1.trans (hh e s' y h2)

theorem updateAsidMap_sw (asid : Asid) (v : Option Vmid) : SwM (updateAsidMap asid v : SMonad DetExt Unit) := by
  unfold updateAsidMap
  exact SwM.bind (SwM.gets _) fun _ => SwM.bind (SwM.pure _) fun _ => SwM.modify _ fun s => SwR.of_archUpd rfl rfl rfl rfl

theorem loadVmid_sw (asid : Asid) : SwM (loadVmid asid : SMonad DetExt (Option Vmid)) := by
  unfold loadVmid
  exact SwM.bind (SwM.gets _) fun _ => SwM.pure _

theorem invalidateVmidEntry_sw (v : Vmid) : SwM (invalidateVmidEntry v : SMonad DetExt Unit) := by
  unfold invalidateVmidEntry
  exact SwM.bind (SwM.gets _) fun _ => SwM.bind (SwM.pure _) fun _ => SwM.modify _ fun s => SwR.of_archUpd rfl rfl rfl rfl

theorem invalidateAsid_sw (asid : Asid) : SwM (invalidateAsid asid : SMonad DetExt Unit) := updateAsidMap_sw _ _

theorem storeVmid_sw (asid : Asid) (v : Vmid) : SwM (storeVmid asid v : SMonad DetExt Unit) := by
  unfold storeVmid
  exact SwM.bind (updateAsidMap_sw _ _) fun _ => SwM.bind (SwM.gets _) fun _ => SwM.bind (SwM.pure _) fun _ =>
    SwM.modify _ fun s => SwR.of_archUpd rfl rfl rfl rfl

theorem findFreeVmid_sw : SwM (findFreeVmid : SMonad DetExt Vmid) := by
  unfold findFreeVmid
  refine SwM.bind (SwM.gets _) fun _ => SwM.bind (SwM.gets _) fun _ => SwM.bind (SwM.pure _) fun mv => ?_
  cases mv with
  | some v => exact SwM.pure _
  | none =>
    exact SwM.bind (invalidateAsid_sw _) fun _ => SwM.bind (SwM.lift _) fun _ =>
      SwM.bind (invalidateVmidEntry_sw _) fun _ => SwM.bind (SwM.pure _) fun _ =>
      SwM.bind (SwM.modify _ fun s => SwR.of_archUpd rfl rfl rfl rfl) fun _ => SwM.pure _

theorem getVmid_sw (asid : Asid) : SwM (getVmid asid : SMonad DetExt Vmid) := by
  unfold getVmid
  refine SwM.bind (loadVmid_sw _) fun mv => ?_
  cases mv with
  | some v => exact SwM.pure _
  | none => exact SwM.bind findFreeVmid_sw fun _ => SwM.bind (storeVmid_sw _ _) fun _ => SwM.pure _

theorem armContextSwitch_sw (vs : ObjRef) (asid : Asid) : SwM (armContextSwitch vs asid : SMonad DetExt Unit) := by
  unfold armContextSwitch
  exact SwM.bind (getVmid_sw _) fun _ => SwM.lift _

theorem setGlobalUserVspace_sw : SwM (setGlobalUserVspace : SMonad DetExt Unit) := by
  unfold setGlobalUserVspace
  exact SwM.bind (SwM.gets _) fun _ => SwM.lift _

theorem getCap_sw (p : CslotPtr) : SwM (getCap p : SMonad DetExt Cap) :=
  SwM.ro fun σ y hy => (getCap_memC hy).2

theorem findVspaceForAsid_sw (asid : Asid) : SwE (findVspaceForAsid asid : LFMonad DetExt ObjRef) :=
  fun σ y hy => by rw [(findVspaceForAsid_mem hy).1]; exact SwR.refl _

/-- **`setVmRoot`** only reads the cap and the VSpace, and switches the hardware address space. -/
theorem setVmRoot_sw (tcb : ObjRef) : SwM (setVmRoot tcb : SMonad DetExt Unit) := by
  unfold setVmRoot
  refine SwM.bind (SwM.pure _) fun _ => SwM.bind (getCap_sw _) fun cap => SwE.catch ?_ fun _ => setGlobalUserVspace_sw
  split
  · exact SwE.bind (findVspaceForAsid_sw _) fun _ => SwE.bind (SwE.whenE _ (SwE.throwError _)) fun _ =>
      SwE.liftE (armContextSwitch_sw _ _)
  · exact SwE.throwError _


/-! ### `archSwitchToThread` -/

/-- The arch state `a` keeps the four fields the equivalences read. -/
structure ArchKeep (a : ArchState) (σ : State DetExt) : Prop where
  tbl : a.armAsidTable = σ.archState.armAsidTable
  vcpu : a.armCurrentVcpu = σ.archState.armCurrentVcpu
  nlr : a.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs
  own : a.armCurrentFpuOwner = σ.archState.armCurrentFpuOwner

/-- **[S]** The scope of `archSwitchToThread_eval`: no current VCPU, and the candidate is a TCB without a VCPU and with the FPU disabled. -/
def SwScope (σ : State DetExt) (a : ObjRef) : Prop :=
  σ.archState.armCurrentVcpu = none ∧ ∃ tcb, σ.kheap a = some (.tcb tcb) ∧ tcb.tcbArch.tcbVcpu = none ∧ TcbFlag.fpuDisabled ∈ tcb.tcbFlags

theorem archSwitchToThread_eval {σ : State DetExt} {a : ObjRef} (hok : SwScope σ a) {x : Unit × State DetExt}
    (h : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) : ∃ a' mr, ArchKeep a' σ ∧ x.2 = swF σ a' mr false := by
  obtain ⟨hc, tcb, hk, hv, hf⟩ := hok
  unfold archSwitchToThread at h
  obtain ⟨⟨t1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hg, hs⟩ := getsThe_mem' hy1
  simp only at hg hs
  have ht1 : t1 = tcb := by
    have : getTcb a σ = some tcb := by simp [getTcb, readObject, hk]
    rw [this] at hg
    exact (Option.some.inj hg).symm
  rw [hs, ht1, hv] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = ((), σ) := vcpuSwitch_none_eval hc hy2
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨a', mr', t', v', n', o', e3⟩ := setVmRoot_sw a σ y3 hy3
  unfold lazyFpuRestore at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨tcb4, hk4, e4⟩ := threadGet_memZ hy4
  rw [e3] at hk4
  have ht4 : tcb4 = tcb := by
    have : σ.kheap a = some (.tcb tcb4) := hk4
    rw [hk] at this
    exact (KernelObject.tcb.inj (Option.some.inj this)).symm
  rw [e4, ht4, if_pos hf] at h4
  obtain ⟨ms2, es2, hm2⟩ := doMachineOp_mem h4
  obtain ⟨mr2, hmr2⟩ := fpuToggle_eval false (Or.inr rfl) hm2
  exact ⟨a', mr2, ⟨t', v', n', o'⟩, by rw [es2, hmr2, e3]; rfl⟩

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

/-- The VMID plumbing and `disableFpu` in both runs: the FPU is disabled in both, the owner is the old one. -/
theorem swF (h : StatesEquivFor P Q R S s t) {a a' : ArchState} {mr mr' : MachineStateRest} (ka : ArchKeep a s)
    (ka' : ArchKeep a' t) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.swF s a mr false) (Fl4ProofsA64.P4.swF t a' mr' false) where
  kheap := h.kheap
  machine := h.machine
  cdt := h.cdt
  cdtList := h.cdtList
  isOriginal := h.isOriginal
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := fun b hb hr => by
    obtain ⟨e1, e2⟩ := h.asids b hb hr
    refine ⟨by simpa only [Fl4ProofsA64.P4.swF, ka.tbl, ka'.tbl] using e1, fun p hp => ?_⟩
    have := e2 p (by simpa only [Fl4ProofsA64.P4.swF, ka.tbl] using hp)
    simpa only [asidPoolOf, Fl4ProofsA64.P4.swF] using this
  hyp := fun x hx => by
    obtain ⟨e1, e2, e3⟩ := h.hyp x hx
    refine ⟨by simpa only [Fl4ProofsA64.P4.swF, ka.nlr, ka'.nlr] using e1, by simpa only [Fl4ProofsA64.P4.swF, ka.vcpu, ka'.vcpu] using e2, ?_⟩
    simpa only [hwVcpuOf, vcpuAt, curVcpuOf, Fl4ProofsA64.P4.swF, ka.vcpu, ka'.vcpu, ka.nlr, ka'.nlr] using e3
  fpu := fun x hx => by
    have hf := h.fpu x hx
    simp only [hwFpuOf, Fl4ProofsA64.P4.swF, ka.own, ka'.own]
    by_cases hs : s.archState.armCurrentFpuOwner = some x
    · have ht : t.archState.armCurrentFpuOwner = some x := by
        by_contra ht
        simp [hwFpuOf, hs, ht] at hf
      simp [hs, ht]
      simp [hwFpuOf, hs, ht] at hf
      exact hf.1
    · have ht : ¬ t.archState.armCurrentFpuOwner = some x := fun ht => by simp [hwFpuOf, hs, ht] at hf
      simp [hs, ht]
  releaseQueue := h.releaseQueue

end StatesEquivFor

/-- **`archSwitchToThread`** respects the equivalences, for **any** two candidates (readable or silent): in the **[S]** scope (`SwScope`) it writes
only the unobserved VMID plumbing, the opaque machine rest and `fpuEnabled := false`, alike in both runs. -/
theorem archSwitchToThread_rr {aag : PASA L} {l : L} {s t : State DetExt} {a b : ObjRef} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hs : SwScope s a) (ht : SwScope t b) {p q : Unit × State DetExt}
    (hp : p ∈ ((archSwitchToThread a : SMonad DetExt Unit) s).1) (hq : q ∈ ((archSwitchToThread b : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag p.2 q.2 ∧ AffectsEquiv aag l p.2 q.2 := by
  obtain ⟨a1, m1, k1, e1⟩ := archSwitchToThread_eval hs hp
  obtain ⟨a2, m2, k2, e2⟩ := archSwitchToThread_eval ht hq
  rw [e1, e2]
  exact ⟨{ hI with states := fun d hd => StatesEquivFor.swF (hI.states d hd) k1 k2 }, fun hc => StatesEquivFor.swF (hA hc) k1 k2⟩

/-! ### `FpuDom`: the FPU owner belongs to the current domain (the invariant `TopInv` keeps for the scheduler) -/

/-- The FPU owner, if any, is a TCB of the current domain. -/
def FpuDom (σ : State DetExt) : Prop :=
  ∀ x, σ.archState.armCurrentFpuOwner = some x → ∃ tcb, σ.kheap x = some (.tcb tcb) ∧ tcb.tcbDomain = σ.curDomain

/-- `nextDomain` changes the current domain: `FpuDom` survives because it runs with no FPU owner (`archPrepareNextDomain` cleared it). -/
theorem FpuDom.nextDomain {σ : State DetExt} (ho : σ.archState.armCurrentFpuOwner = none) {x : Unit × State DetExt}
    (h : x ∈ ((nextDomain : SMonad DetExt Unit) σ).1) : FpuDom x.2 := by
  rw [nextDomain_eval h]
  intro y hy
  exact absurd hy (by simp [wuReset, ndF, ho])

theorem FpuDom.idle {σ : State DetExt} (hf : FpuDom σ) (hc : σ.archState.armCurrentVcpu = none) {x : Unit × State DetExt}
    (h : x ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) σ).1) : FpuDom x.2 := by
  obtain ⟨mr, e⟩ := archSwitchToIdle_eval hc h
  rw [e]
  exact fun y hy => hf y hy

theorem FpuDom.prepare {σ : State DetExt} (hc : σ.archState.armCurrentVcpu = none) {x : Unit × State DetExt}
    (h : x ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) : FpuDom x.2 := by
  obtain ⟨mr, e⟩ := archPrepareNextDomain_eval hc h
  rw [e]
  exact fun y hy => absurd hy (by simp [fpuOff])

theorem FpuDom.switch {σ : State DetExt} {a : ObjRef} (hf : FpuDom σ) (hok : SwScope σ a) {x : Unit × State DetExt}
    (h : x ∈ ((archSwitchToThread a : SMonad DetExt Unit) σ).1) : FpuDom x.2 := by
  obtain ⟨a', mr, k, e⟩ := archSwitchToThread_eval hok h
  rw [e]
  exact fun y hy => hf y (by rw [← k.own]; exact hy)

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), S4e, AArch64: **the VMID / ASID-map / address-space-switch plumbing keeps `Integrity` and `PasRefined`**.

`deleteAsid` and `deleteAsidPool` (and `setVmRoot` they end with) write the arch state's `armAsidMap`, `armVmidTable` and
`armNextVmid`, which no integrity clause reads, and machine state `Integrity` keeps (`MachineKeep`).

* `FrameV σ σ'`: `Frame` with the ASID map / VMID table / next VMID free to change (`armAsidTable`, current VCPU and
  `armGicvcpuNumlistregs`, which `Integrity` reads, kept); `FrameV.integrity`, `FrameV.pas`, `FrameV.vsStep`.
* `FVm m` / `FVE m`: every outcome of `m` is a `FrameV` step. State-independent, no premises.
* `setVmRoot_fv`, `invalidateTlbByAsid_fv`, `invalidateAsidEntry_fv`.
-/
import Fl4ProofsA64.P4.AcFinVsK
import Fl4ProofsA64.P4.AcVsExtPerform
import Fl4ProofsA64.P4.AcVsPool
import Fl4ProofsA64.P4.AcTcbFpu

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

structure FrameV (σ σ' : State Z) : Prop where
  kheap : σ'.kheap = σ.kheap
  cdt : σ'.cdt = σ.cdt
  orig : σ'.isOriginalCap = σ.isOriginalCap
  irqNode : σ'.interruptIrqNode = σ.interruptIrqNode
  irqState : σ'.interruptStates = σ.interruptStates
  rq : σ'.readyQueues = σ.readyQueues
  relq : σ'.releaseQueue = σ.releaseQueue
  machine : MachineKeep σ.machineState σ'.machineState
  tbl : σ'.archState.armAsidTable = σ.archState.armAsidTable
  vcpu : σ'.archState.armCurrentVcpu = σ.archState.armCurrentVcpu
  nlr : σ'.archState.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs

theorem FrameV.refl (σ : State Z) : FrameV σ σ where
  kheap := rfl
  cdt := rfl
  orig := rfl
  irqNode := rfl
  irqState := rfl
  rq := rfl
  relq := rfl
  machine := MachineKeep.refl _
  tbl := rfl
  vcpu := rfl
  nlr := rfl

theorem FrameV.trans {σ σ' σ'' : State Z} (h1 : FrameV σ σ') (h2 : FrameV σ' σ'') : FrameV σ σ'' where
  kheap := h2.kheap.trans h1.kheap
  cdt := h2.cdt.trans h1.cdt
  orig := h2.orig.trans h1.orig
  irqNode := h2.irqNode.trans h1.irqNode
  irqState := h2.irqState.trans h1.irqState
  rq := h2.rq.trans h1.rq
  relq := h2.relq.trans h1.relq
  machine := MachineKeep.transU h1.machine h2.machine
  tbl := h2.tbl.trans h1.tbl
  vcpu := h2.vcpu.trans h1.vcpu
  nlr := h2.nlr.trans h1.nlr

/-- An arch-state update that keeps the three fields `Integrity` reads. -/
theorem FrameV.of_archUpd {σ : State Z} {a : ArchState} (ht : a.armAsidTable = σ.archState.armAsidTable)
    (hv : a.armCurrentVcpu = σ.archState.armCurrentVcpu)
    (hn : a.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs) : FrameV σ { σ with archState := a } where
  kheap := rfl
  cdt := rfl
  orig := rfl
  irqNode := rfl
  irqState := rfl
  rq := rfl
  relq := rfl
  machine := MachineKeep.refl _
  tbl := ht
  vcpu := hv
  nlr := hn

theorem IntegrityAsids.of_tbl {σ σ' : State Z} {subjects : Set L} (hk : σ'.kheap = σ.kheap)
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable) (x : ObjRef) (a : Asid) :
    IntegrityAsids aag subjects x a σ σ' := by
  unfold IntegrityAsids
  rw [hk, ht]
  refine ⟨fun h => absurd rfl h, fun _ pool hy => ⟨⟨pool, hy⟩, fun pool' h hne => ?_⟩⟩
  rw [hy] at h
  simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at h
  exact absurd h hne

theorem FrameV.integrity {σ σ' : State Z} (h : FrameV σ σ') : Integrity aag σ σ' where
  obj x := by rw [h.kheap] <;> exact IntegrityObj.refl _ _
  cdt q := Or.inl (by simp [cdtView, h.cdt, h.orig])
  irq i := by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := by rw [h.rq] <;> exact IntegrityRq.refl _ _ _ _
  relq := by rw [h.relq] <;> exact IntegrityRelQ.refl _ _ _ _
  mem x := .orefl (by rw [h.machine.mem])
  dev x := .orefl (by rw [h.machine.dev])
  asids x a := IntegrityAsids.of_tbl h.kheap h.tbl x a
  hyp x := by
    refine ⟨by rw [h.nlr], fun _ => ?_⟩
    have hv : vcpuAt σ' x = vcpuAt σ x := by simp [vcpuAt, h.kheap]
    rw [hv, h.nlr, h.vcpu, h.machine.vcpu]
    exact ⟨rfl, VcpuRunRel.refl _ _⟩
  fpu x := fun _ => by
    have : tcbOf σ' = tcbOf σ := by funext p; simp [tcbOf, h.kheap]
    simp [fpuOfState, this, h.machine.fpu]

theorem FrameV.pas {σ σ' : State Z} (hp : PasRefined aag σ) (h : FrameV σ σ') : PasRefined aag σ' :=
  PasRefined.of_same hp h.kheap h.cdt h.irqNode h.tbl

theorem FrameV.vsStep {σ σ' : State Z} (h : FrameV σ σ') : VsStep σ σ' where
  nv q ko _ := by rw [h.kheap]
  cdt := h.cdt
  orig := h.orig
  irq := h.irqNode
  asid := h.tbl
  ra := RootAlignedA.of_diff (fun x => Or.inl (by rw [h.kheap])) h.tbl

/-! ### The monadic predicate -/

def FVm {α : Type} (m : SMonad Z α) : Prop := ∀ σ : State Z, ∀ y ∈ (m σ).1, FrameV σ y.2

def FVE {ε α : Type} (m : NonDetE (State Z) ε α) : Prop := ∀ σ : State Z, ∀ y ∈ (m σ).1, FrameV σ y.2

theorem FVm.ro {α : Type} {m : SMonad Z α} (h : ∀ σ y, y ∈ (m σ).1 → y.2 = σ) : FVm m := fun σ y hy => by
  rw [h σ y hy]; exact FrameV.refl _

theorem FVm.pure {α : Type} (a : α) : FVm (Pure.pure a : SMonad Z α) := FVm.ro fun σ y hy => by rw [pure_mem hy]

theorem FVm.gets {α : Type} (f : State Z → α) : FVm (NonDet.gets f : SMonad Z α) :=
  FVm.ro fun σ y hy => by
    have : y = (f σ, σ) := hy
    rw [this]

theorem FVm.bind {α β : Type} {m : SMonad Z α} {f : α → SMonad Z β} (h1 : FVm m) (h2 : ∀ a, FVm (f a)) :
    FVm (m >>= f) := by
  intro σ y hy
  obtain ⟨z, hz, hy'⟩ := bind_mem hy
  exact (h1 σ z hz).trans (h2 z.1 z.2 y hy')

theorem FVm.modify (f : State Z → State Z) (hF : ∀ s, FrameV s (f s)) : FVm (NonDet.modify f : SMonad Z Unit) := by
  intro σ y hy
  have : y = ((), f σ) := hy
  rw [this]
  exact hF σ

theorem FVm.ite {α : Type} (c : Prop) {_i : Decidable c} {m1 m2 : SMonad Z α} (h1 : FVm m1) (h2 : FVm m2) :
    FVm (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

theorem FVm.when (c : Prop) {_i : Decidable c} {m : SMonad Z Unit} (h : FVm m) : FVm (NonDet.when c m) := by
  unfold NonDet.when
  exact FVm.ite c h (FVm.pure _)

theorem FVm.mapM {α β : Type} {f : α → SMonad Z β} (h : ∀ a, FVm (f a)) :
    ∀ l : List α, FVm (NonDet.mapM f l : SMonad Z (List β))
  | [] => by unfold NonDet.mapM; exact FVm.pure _
  | a :: l => by
    unfold NonDet.mapM
    exact FVm.bind (h a) fun _ => FVm.bind (FVm.mapM h l) fun _ => FVm.pure _

theorem FVm.doMachineOp {α : Type} {mop : NonDet MachineState α} (hk : MKp mop) :
    FVm (doMachineOp mop : SMonad Z α) := by
  intro s x hx
  obtain ⟨y, hy, hx1⟩ := hx
  have hy' : y = (s.machineState, s) := hy
  subst hy'
  obtain ⟨z, hz, hx2⟩ := hx1
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨w, hw, hx3⟩ := hx2
  have hw' : w = ((), { s with machineState := z.1.2 }) := by
    have : z.2 = s := hz2
    simpa [NonDet.modify, this] using hw
  subst hw'
  have hx3' : x = (z.1.1, { s with machineState := z.1.2 }) := hx3
  subst hx3'
  have hmem : (z.1.1, z.1.2) ∈ (mop s.machineState).1 := hz1
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hk _ _ hmem, rfl, rfl, rfl⟩

theorem FVE.liftE {ε α : Type} {m : SMonad Z α} (h : FVm m) : FVE (NonDetE.liftE m : NonDetE (State Z) ε α) := by
  intro s y hy
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hy
  exact h s (a, s') ha

theorem FVE.returnOk {ε α : Type} (a : α) : FVE (NonDetE.returnOk a : NonDetE (State Z) ε α) := by
  intro s y hy
  have := returnOkE_mem hy
  subst this
  exact FrameV.refl _

theorem FVE.throwError {ε α : Type} (e : ε) : FVE (NonDetE.throwError e : NonDetE (State Z) ε α) := by
  intro s y hy
  have := throwE_mem hy
  subst this
  exact FrameV.refl _

theorem FVE.bind {ε α β : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} (h1 : FVE m)
    (h2 : ∀ a, FVE (f a)) : FVE (m >>= f) := by
  intro s y hy
  rcases bindE_mem hy with ⟨a, s', h1', h2'⟩ | ⟨e, s', h1', h2'⟩
  · exact (h1 s _ h1').trans (h2 a s' y h2')
  · subst h2'
    exact h1 s _ h1'

theorem FVE.ite {ε α : Type} (c : Prop) {_i : Decidable c} {m1 m2 : NonDetE (State Z) ε α} (h1 : FVE m1) (h2 : FVE m2) :
    FVE (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]; exact h2

theorem FVE.whenE {ε : Type} (c : Prop) {_i : Decidable c} {m : NonDetE (State Z) ε Unit} (h : FVE m) :
    FVE (NonDetE.whenE c m) := by
  unfold NonDetE.whenE
  exact FVE.ite c h (FVE.returnOk _)

theorem FVE.catch {ε α : Type} {m : NonDetE (State Z) ε α} {h : ε → SMonad Z α} (hm : FVE m)
    (hh : ∀ e, FVm (h e)) : FVm (NonDetE.catch m h) := by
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

/-! ### The address-space plumbing -/

theorem FrameV.asidMap (σ : State Z) (f : (Asid → Option Vmid)) :
    FrameV σ { σ with archState := { σ.archState with armAsidMap := f } } :=
  FrameV.of_archUpd rfl rfl rfl

theorem updateAsidMap_fv (asid : Asid) (v : Option Vmid) : FVm (updateAsidMap asid v : SMonad Z Unit) := by
  unfold updateAsidMap
  exact FVm.bind (FVm.gets _) fun _ => FVm.bind (FVm.pure _) fun _ => FVm.modify _ fun s => FrameV.of_archUpd rfl rfl rfl

theorem loadVmid_fv (asid : Asid) : FVm (loadVmid asid : SMonad Z (Option Vmid)) := by
  unfold loadVmid
  exact FVm.bind (FVm.gets _) fun _ => FVm.pure _

theorem invalidateVmidEntry_fv (v : Vmid) : FVm (invalidateVmidEntry v : SMonad Z Unit) := by
  unfold invalidateVmidEntry
  exact FVm.bind (FVm.gets _) fun _ => FVm.bind (FVm.pure _) fun _ => FVm.modify _ fun s => FrameV.of_archUpd rfl rfl rfl

theorem invalidateAsid_fv (asid : Asid) : FVm (invalidateAsid asid : SMonad Z Unit) := updateAsidMap_fv _ _

theorem invalidateTlbByAsid_fv (asid : Asid) : FVm (invalidateTlbByAsid asid : SMonad Z Unit) := by
  unfold invalidateTlbByAsid
  refine FVm.bind (loadVmid_fv _) fun mv => ?_
  cases mv with
  | none => exact FVm.pure _
  | some v => exact FVm.doMachineOp (MKp.machineOpLift _)

theorem invalidateAsidEntry_fv (asid : Asid) : FVm (invalidateAsidEntry asid : SMonad Z Unit) := by
  unfold invalidateAsidEntry
  refine FVm.bind (loadVmid_fv _) fun mv => FVm.bind (FVm.when _ (invalidateVmidEntry_fv _)) fun _ =>
    invalidateAsid_fv _

theorem storeVmid_fv (asid : Asid) (v : Vmid) : FVm (storeVmid asid v : SMonad Z Unit) := by
  unfold storeVmid
  exact FVm.bind (updateAsidMap_fv _ _) fun _ => FVm.bind (FVm.gets _) fun _ => FVm.bind (FVm.pure _) fun _ =>
    FVm.modify _ fun s => FrameV.of_archUpd rfl rfl rfl

theorem findFreeVmid_fv : FVm (findFreeVmid : SMonad Z Vmid) := by
  unfold findFreeVmid
  refine FVm.bind (FVm.gets _) fun _ => FVm.bind (FVm.gets _) fun _ => FVm.bind (FVm.pure _) fun mv => ?_
  cases mv with
  | some v => exact FVm.pure _
  | none =>
    exact FVm.bind (invalidateAsid_fv _) fun _ => FVm.bind (FVm.doMachineOp (MKp.machineOpLift _)) fun _ =>
      FVm.bind (invalidateVmidEntry_fv _) fun _ => FVm.bind (FVm.pure _) fun _ =>
      FVm.bind (FVm.modify _ fun s => FrameV.of_archUpd rfl rfl rfl) fun _ => FVm.pure _

theorem getVmid_fv (asid : Asid) : FVm (getVmid asid : SMonad Z Vmid) := by
  unfold getVmid
  refine FVm.bind (loadVmid_fv _) fun mv => ?_
  cases mv with
  | some v => exact FVm.pure _
  | none => exact FVm.bind findFreeVmid_fv fun _ => FVm.bind (storeVmid_fv _ _) fun _ => FVm.pure _

theorem armContextSwitch_fv (vs : ObjRef) (asid : Asid) : FVm (armContextSwitch vs asid : SMonad Z Unit) := by
  unfold armContextSwitch
  exact FVm.bind (getVmid_fv _) fun _ => FVm.doMachineOp (MKp.machineOpLift _)

theorem setGlobalUserVspace_fv : FVm (setGlobalUserVspace : SMonad Z Unit) := by
  unfold setGlobalUserVspace
  exact FVm.bind (FVm.gets _) fun _ => FVm.doMachineOp (MKp.machineOpLift _)

theorem getCap_fv (p : CslotPtr) : FVm (getCap p : SMonad Z Cap) :=
  FVm.ro fun σ y hy => (getCap_memC hy).2

theorem findVspaceForAsid_fv (asid : Asid) : FVE (findVspaceForAsid asid : LFMonad Z ObjRef) :=
  fun σ y hy => by rw [(findVspaceForAsid_mem hy).1]; exact FrameV.refl _

/-- **`setVmRoot`** only reads the cap and the VSpace, and switches the hardware address space. -/
theorem setVmRoot_fv (tcb : ObjRef) : FVm (setVmRoot tcb : SMonad Z Unit) := by
  unfold setVmRoot
  refine FVm.bind (FVm.pure _) fun _ => FVm.bind (getCap_fv _) fun cap => FVE.catch ?_ fun _ => setGlobalUserVspace_fv
  split
  · exact FVE.bind (findVspaceForAsid_fv _) fun _ => FVE.bind (FVE.whenE _ (FVE.throwError _)) fun _ =>
      FVE.liftE (armContextSwitch_fv _ _)
  · exact FVE.throwError _

end

end Fl4ProofsA64.P4

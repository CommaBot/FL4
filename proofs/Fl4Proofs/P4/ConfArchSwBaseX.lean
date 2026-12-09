/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1d: the address-space switch and the one-run frame** (l4v `ArchSchedule_IF`,
`set_vm_root_reads_respects`).

`setVmRoot` writes only `x64CurrentCr3`, which the equivalences do not compare, so it respects them for any two threads, as does
`archSwitchToThread`'s idle counterpart. `xas_silent` says a step that only changes unobserved state is equivalent to its own start.
No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfBaseX
import Fl4Proofs.P4.AcVsDel

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Every outcome differs from the start only in `x64CurrentCr3`. -/
def XasC3 {α : Type} (m : SMonad DetExt α) : Prop := ∀ s y, y ∈ (m s).1 → ∃ c, y.2 = xcb_setCr3 s c

theorem XasC3.ro {α : Type} {m : SMonad DetExt α} (h : ∀ s y, y ∈ (m s).1 → y.2 = s) : XasC3 m :=
  fun s y hy => ⟨s.archState.x64CurrentCr3, by rw [h s y hy]⟩

theorem XasC3.bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : XasC3 m) (hf : ∀ a, XasC3 (f a)) :
    XasC3 (m >>= f) := by
  intro s x hx
  obtain ⟨y, h1, h2⟩ := bind_mem hx
  obtain ⟨c, e⟩ := hm s y h1
  obtain ⟨d, e'⟩ := hf y.1 y.2 x h2
  exact ⟨d, by rw [e', e]⟩

theorem XasC3.bindE {ε α β : Type} {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β}
    (hm : XasC3 (ExceptT.run m)) (hf : ∀ a, XasC3 (ExceptT.run (f a))) : XasC3 (ExceptT.run (m >>= f)) :=
  XasC3.bind hm fun r => by
    cases r with
    | ok a => exact hf a
    | error e => exact XasC3.ro fun _ _ hy => by rw [pure_mem hy]

theorem XasC3.liftE {ε α : Type} {m : SMonad DetExt α} (h : XasC3 m) :
    XasC3 (ExceptT.run (NonDetE.liftE m : NonDetE (State DetExt) ε α)) :=
  XasC3.bind h fun _ => XasC3.ro fun _ _ hy => by rw [pure_mem hy]

theorem XasC3.returnOk {ε α : Type} (a : α) : XasC3 (ExceptT.run (NonDetE.returnOk a : NonDetE (State DetExt) ε α)) :=
  XasC3.ro fun _ _ hy => (Prod.mk.inj (returnOkE_mem hy)).2

theorem XasC3.throwError {ε α : Type} (e : ε) : XasC3 (ExceptT.run (NonDetE.throwError e : NonDetE (State DetExt) ε α)) :=
  XasC3.ro fun _ _ hy => (Prod.mk.inj (throwE_mem hy)).2

theorem XasC3.whenE {ε : Type} (c : Prop) [Decidable c] {m : NonDetE (State DetExt) ε Unit} (h : XasC3 (ExceptT.run m)) :
    XasC3 (ExceptT.run (NonDetE.whenE c m)) := by
  unfold NonDetE.whenE
  split
  · exact h
  · exact XasC3.returnOk _

theorem XasC3.catch {ε α : Type} {m : NonDetE (State DetExt) ε α} {h : ε → SMonad DetExt α} (hm : XasC3 (ExceptT.run m))
    (hh : ∀ e, XasC3 (h e)) : XasC3 (NonDetE.catch m h) :=
  XasC3.bind hm fun r => by
    cases r with
    | ok a => exact XasC3.ro fun _ _ hy => by rw [pure_mem hy]
    | error e => exact hh e

theorem xas_findVspace (asid : Asid) :
    XasC3 (ExceptT.run (findVspaceForAsid asid : NonDetE (State DetExt) LookupFailure ObjRef)) := by
  unfold findVspaceForAsid
  dsimp only
  refine XasC3.bindE (XasC3.liftE (XasC3.ro fun _ _ hy => by rw [hy.2])) fun _ =>
    XasC3.bindE (XasC3.liftE (XasC3.ro fun _ _ hy => by rw [pure_mem hy])) fun _ =>
    XasC3.bindE (XasC3.returnOk _) fun poolPtr => ?_
  cases poolPtr with
  | some ptr =>
    refine XasC3.bindE (XasC3.liftE (XasC3.ro fun _ _ hy => (getAsidPool_mem hy).2)) fun _ =>
      XasC3.bindE (XasC3.returnOk _) fun pml4 => ?_
    cases pml4 with
    | some ptr => exact XasC3.returnOk _
    | none => exact XasC3.throwError _
  | none =>
    refine XasC3.bindE (XasC3.throwError _) fun _ => XasC3.bindE (XasC3.returnOk _) fun pml4 => ?_
    cases pml4 with
    | some ptr => exact XasC3.returnOk _
    | none => exact XasC3.throwError _

theorem xas_setCr3 (c : Cr3) : XasC3 (setCurrentCr3 c : SMonad DetExt Unit) :=
  fun _ _ hy => ⟨c, by rw [show _ = (_, _) from hy]⟩

theorem xas_setVmRoot (tcb : ObjRef) : XasC3 (setVmRoot tcb : SMonad DetExt Unit) := by
  unfold setVmRoot
  refine XasC3.bind (XasC3.ro fun _ _ hy => by rw [pure_mem hy]) fun _ =>
    XasC3.bind (XasC3.ro fun _ _ hy => (getCap_memC hy).2) fun threadRoot => XasC3.catch ?_ fun _ =>
      XasC3.bind (XasC3.ro fun _ _ hy => by rw [pure_mem hy]) fun _ => xas_setCr3 _
  split
  · refine XasC3.bindE (xas_findVspace _) fun _ => XasC3.bindE (XasC3.whenE _ (XasC3.throwError _)) fun _ =>
      XasC3.bindE (XasC3.liftE (XasC3.ro fun _ _ hy => by rw [pure_mem hy])) fun _ =>
        XasC3.whenE _ (XasC3.liftE (xas_setCr3 _))
  · exact XasC3.throwError _

theorem xas_idle : XasC3 (archSwitchToIdleThread : SMonad DetExt Unit) := by
  unfold archSwitchToIdleThread
  exact XasC3.bind (XasC3.ro fun _ _ hy => by rw [pure_mem hy]) fun _ => xas_setVmRoot _

/-- A step that changes only `x64CurrentCr3` respects the equivalences. -/
theorem xas_rr_c3 {aag : PASX L} {l : L} {m : SMonad DetExt Unit} (h : XasC3 m) : ReadsRespectsX aag l (fun _ => True) m := by
  intro s t hI hA _ _ x hx y hy
  obtain ⟨c, ex⟩ := h s x hx
  obtain ⟨d, ey⟩ := h t y hy
  rw [ex, ey]
  exact ⟨rfl, xcb_reads_cr3 hI c d, xcb_affects_cr3 hA c d⟩

theorem xas_rr_setVmRoot {aag : PASX L} {l : L} (a : ObjRef) :
    ReadsRespectsX aag l (fun _ => True) (setVmRoot a : SMonad DetExt Unit) := xas_rr_c3 (xas_setVmRoot a)

theorem xas_rr_switchToIdle {aag : PASX L} {l : L} :
    ReadsRespectsX aag l (fun _ => True) (archSwitchToIdleThread : SMonad DetExt Unit) := xas_rr_c3 xas_idle

/-- A step that only changes unobserved state: observed objects are kept, objects change only TCB to TCB, and the observed
threads' view of the FPU hardware is unchanged. -/
theorem xas_silent {aag : PASX L} {l : L} (σ : State DetExt) (K : ObjRef → Option KernelObject) (M : MachineState) (o : Option ObjRef)
    (hk : ∀ x, aag.canRead x ∨ aag.canAffect l x → K x = σ.kheap x)
    (hc : ∀ p, K p = σ.kheap p ∨ ∃ t t', σ.kheap p = some (.tcb t) ∧ K p = some (.tcb t'))
    (hm : XcbMKeep σ.machineState M)
    (hf : ∀ x, aag.canRead x ∨ aag.canAffect l x →
      hwFpuOfX { σ with kheap := K, machineState := M, archState := { σ.archState with x64CurrentFpuOwner := o } } x = hwFpuOfX σ x) :
    ReadsEquivX aag σ { σ with kheap := K, machineState := M, archState := { σ.archState with x64CurrentFpuOwner := o } } ∧
      AffectsEquivX aag l σ { σ with kheap := K, machineState := M, archState := { σ.archState with x64CurrentFpuOwner := o } } := by
  have hp : ∀ p, asidPoolOfX { σ with kheap := K, machineState := M, archState := { σ.archState with x64CurrentFpuOwner := o } } p
      = asidPoolOfX σ p := fun p => by
    rcases hc p with h | ⟨t, t', h1, h2⟩
    · simp [asidPoolOfX, h]
    · simp [asidPoolOfX, h1, h2]
  have hS : ∀ (P : ObjRef → Prop) (Q : Irq → Prop) (R : Asid → Prop) (S : Domain → Prop) (T : IoPort → Prop),
      (∀ x, P x → aag.canRead x ∨ aag.canAffect l x) →
      StatesEquivForX P Q R S T σ { σ with kheap := K, machineState := M, archState := { σ.archState with x64CurrentFpuOwner := o } } := fun P Q R S T hP =>
    { kheap := fun x hx => (hk x (hP x hx)).symm
      machine := ⟨fun _ _ => by simp [hm.mem], fun _ _ => by simp [hm.dev]⟩
      cdt := fun _ _ => rfl
      cdtList := fun _ _ => rfl
      isOriginal := fun _ _ => rfl
      irqStates := fun _ _ => rfl
      irqNode := fun _ _ => rfl
      x64Irq := fun _ _ => rfl
      irqMasks := hm.masks.symm
      ioPorts := fun _ _ => rfl
      readyQueues := fun _ _ => rfl
      asids := fun a _ _ => ⟨rfl, fun p _ => ⟨by rw [hp], fun q q' h1 h2 => by
        rw [hp, h1] at h2
        cases h2
        rfl⟩⟩
      fpu := fun x hx => (hf x (hP x hx)).symm
      releaseQueue := rfl }
  refine ⟨{ ReadsEquivX.refl aag σ with
    states := fun d hd => hS _ _ _ _ _ fun x e => Or.inl (show SubjectReads aag.policy aag.subject (aag.objAbs x) by
      rw [show aag.objAbs x = d from e]
      exact hd)
    irqState := hm.irqState.symm
    timeState := hm.timeState.symm
    lastMachineTime := hm.lastTime.symm }, fun h => hS _ _ _ _ _ fun x e => Or.inr ⟨h, e⟩⟩

end

end Fl4Proofs.P4

/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V3c: `VTimerIdle` and `VcpuLink` across the VCPU flush and domain-switch steps**.
`vcpuDisable` ends with the virtual-timer interrupt masked, so `vcpuInvalidateActive`, `vcpuFlush`, `archPrepareNextDomain` and `vcpuSwitch` keep `VTimerIdle`;
`vcpuFlush` and `archPrepareSetDomain` keep `VcpuLink`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuDomPres
import Fl4ProofsA64.P4.ConfVcpuSwitch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- The virtual-timer interrupt is masked. -/
def VtM (σ : State DetExt) : Prop := σ.machineState.irqMasks irqVTimerEvent = true

/-- A machine operation that leaves the interrupt masks alone. -/
def MaskKeep {α : Type} (m : MachineMonad α) : Prop := ∀ ms, ∀ w ∈ (m ms).1, w.2.irqMasks = ms.irqMasks

theorem MaskKeep.bind {α β : Type} {a : MachineMonad α} {b : α → MachineMonad β} (ha : MaskKeep a) (hb : ∀ x, MaskKeep (b x)) :
    MaskKeep (a >>= b) := fun ms w h => by
  obtain ⟨z, h1, h2⟩ := nbind_mem h
  exact (hb z.1 z.2 w h2).trans (ha ms z h1)

theorem MaskKeep.gets {α : Type} (f : MachineState → α) : MaskKeep (NonDet.gets f) := fun ms w h => by
  obtain rfl : w = (f ms, ms) := h; rfl

theorem MaskKeep.lift (f : MachineRestMonad Unit) : MaskKeep (machineOpLift f) := fun ms w h => by
  obtain ⟨mr, e⟩ := HwF.lift f ms w h; rw [e]

theorem vt_mop {α : Type} {m : MachineMonad α} (hm : MaskKeep m) : Kp VtM (doMachineOp m : SMonad DetExt α) :=
  fun σ h y hy => by obtain ⟨ms, e, hx⟩ := doMachineOp_mem hy; rw [e]; exact (congrFun (hm _ _ hx) irqVTimerEvent).trans h

theorem mk_dsb : MaskKeep dsb := MaskKeep.lift dsbImpl
theorem mk_lr (n : Word) : MaskKeep (getGicVcpuCtrlLr n) := MaskKeep.bind (MaskKeep.lift _) fun _ => MaskKeep.gets (fun ms => ms.vcpuState.vcpuVgic.vgicLr (unat n))

/-- Saving an inactive VCPU keeps the interrupt masks. -/
theorem vt_save (vr : ObjRef) : Kp VtM (vcpuSave (some (vr, false)) : SMonad DetExt Unit) := by
  have sv : ∀ reg, Kp VtM (vcpuSaveReg vr reg : SMonad DetExt Unit) := fun reg =>
    Kp.bind (vt_mop (MaskKeep.gets (fun ms => ms.vcpuState.vcpuRegs reg))) fun _ => Kp.upd fun _ _ h => h
  unfold vcpuSave
  simp only [NonDet.when, Bool.false_eq_true, ite_false]
  repeat' first
    | exact vt_mop mk_dsb | exact vt_mop (MaskKeep.gets (fun ms => ms.vcpuState.vcpuVgic.vgicVmcr))
    | exact vt_mop (MaskKeep.gets (fun ms => ms.vcpuState.vcpuVgic.vgicApr)) | exact vt_mop (mk_lr _)
    | exact Kp.upd fun _ _ h => h | exact sv _ | exact Kp.pure _ | exact Kp.gets _
    | apply Kp.bind | apply Kp.mapMx | apply Kp.mapM | intro _

theorem vt_fin {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((doMachineOp (maskInterrupt true irqVTimerEvent) : SMonad DetExt Unit) σ).1) : VtM x.2 := by
  obtain ⟨ms, e, hm⟩ := doMachineOp_mem h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (show (x.1, ms) = ((), _) from hm)
  rw [e]; simp [VtM]

/-- `vcpuDisable` ends with the virtual-timer interrupt masked. -/
theorem vt_disable {σ : State DetExt} {o : Option ObjRef} {x : Unit × State DetExt}
    (h : x ∈ ((vcpuDisable o : SMonad DetExt Unit) σ).1) : VtM x.2 := by
  unfold vcpuDisable at h
  rcases o with _ | vr <;> dsimp only at h <;>
    repeat (first | exact vt_fin h | (obtain ⟨_, _, h⟩ := bind_mem h))

theorem VTimerIdle.inval {σ : State DetExt} (hV : VTimerIdle σ) {y : Unit × State DetExt}
    (h : y ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) σ).1) : VTimerIdle y.2 := by
  intro _
  unfold vcpuInvalidateActive at h
  obtain ⟨a, ha, h1⟩ := bind_mem h
  obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
  obtain ⟨c, hc⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
  rw [hc] at h1
  rcases c with _ | ⟨w, _ | _⟩
  pick_goal 3
  · dsimp only at h1
    obtain ⟨u, hu, h2⟩ := bind_mem h1
    have hv := vt_disable hu
    have e : y = ((), { u.2 with archState := { u.2.archState with armCurrentVcpu := none } }) := h2
    subst e; exact hv
  all_goals
    dsimp only at h1
    obtain rfl : y = ((), { σ with archState := { σ.archState with armCurrentVcpu := none } }) := h1
    exact hV (by simp [hc])

theorem VTimerIdle.flush {σ : State DetExt} (hV : VTimerIdle σ) {x : Unit × State DetExt}
    (h : x ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1) : VTimerIdle x.2 := by
  unfold vcpuFlush at h
  obtain ⟨a, ha, h1⟩ := bind_mem h
  obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
  unfold NonDet.when at h1
  by_cases e : σ.archState.armCurrentVcpu ≠ none
  · rw [if_pos e] at h1
    obtain ⟨u, hu, h2⟩ := bind_mem h1
    obtain ⟨c, hc0⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
    rw [hc0] at hu e
    have hc : u.2.archState.armCurrentVcpu = c := (Stab.ops (P := fun s : State DetExt => s.archState.armCurrentVcpu = c)
      ⟨fun _ _ h => h, fun _ _ _ _ _ h _ => h⟩).1 c σ hc0 u hu
    refine VTimerIdle.inval ?_ h2
    rcases c with _ | ⟨vr, _ | _⟩
    · exact absurd rfl e
    · exact fun _ => vt_save vr σ (hV fun v => by simp [hc0]) u hu
    · exact fun hn => absurd hc (hn vr)
  · rw [if_neg e] at h1; obtain rfl : x = ((), σ) := h1; exact hV

theorem VTimerIdle.prepare {σ : State DetExt} (hV : VTimerIdle σ) {y : Unit × State DetExt}
    (h : y ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) : VTimerIdle y.2 := by
  unfold archPrepareNextDomain at h
  obtain ⟨u, hu, h2⟩ := bind_mem h
  obtain ⟨mr, e⟩ := switchLocalFpuOwner_none_eval h2
  have hf := VTimerIdle.flush hV hu
  rw [e]; exact hf

end

end Fl4ProofsA64.P4

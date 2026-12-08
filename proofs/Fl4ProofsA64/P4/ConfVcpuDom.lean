/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V3a: the one-state VCPU invariants and their preservation**.
`VcpuLink`: a TCB's VCPU word and a VCPU's TCB word are inverse. `VcpuDom`: the current VCPU is linked to a TCB of the current domain
(so the scheduler's switch targets are readable). Preserved by `vcpuFlush`, `archPrepareNextDomain` (they leave no current VCPU),
`vcpuDisable`, `vcpuEnable`, `vcpuSwitch`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuSwitchTop
import Fl4ProofsA64.P4.ConfSchedArch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- `vr` is a VCPU object linked to a TCB of the current domain. -/
def VcpuIn (σ : State DetExt) (vr : ObjRef) : Prop :=
  ∃ g t tcb, vcpuAt σ vr = some g ∧ g.vcpuTcb = some t ∧ σ.kheap t = some (.tcb tcb) ∧ tcb.tcbDomain = σ.curDomain

/-- The current VCPU, if any, is linked to a TCB of the current domain. -/
def VcpuDom (σ : State DetExt) : Prop := ∀ vr a, σ.archState.armCurrentVcpu = some (vr, a) → VcpuIn σ vr

/-- TCB ↔ VCPU links are inverse. -/
def VcpuLink (σ : State DetExt) : Prop :=
  (∀ t tcb v, σ.kheap t = some (.tcb tcb) → tcb.tcbArch.tcbVcpu = some v → ∃ g, vcpuAt σ v = some g ∧ g.vcpuTcb = some t) ∧
  ∀ v g t, vcpuAt σ v = some g → g.vcpuTcb = some t → ∃ tcb, σ.kheap t = some (.tcb tcb) ∧ tcb.tcbArch.tcbVcpu = some v

/-- With no active VCPU the virtual-timer interrupt is masked. -/
def VTimerIdle (σ : State DetExt) : Prop :=
  (∀ vr, σ.archState.armCurrentVcpu ≠ some (vr, true)) → σ.machineState.irqMasks irqVTimerEvent = true

theorem vcpuAt_upd {σ : State DetExt} {p : ObjRef} {g : Vcpu} (x : ObjRef) :
    vcpuAt (updHeap σ p (.archObj (.vcpu g))) x = if x = p then some g else vcpuAt σ x := by
  by_cases e : x = p <;> simp [vcpuAt, updHeap, Function.update_apply, e]

theorem VcpuIn.upd {σ : State DetExt} {vr vr' : ObjRef} {f : Vcpu → Vcpu} {g' : Vcpu} (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb)
    (hg : vcpuAt σ vr' = some g') (h : VcpuIn σ vr) : VcpuIn (updHeap σ vr' (.archObj (.vcpu (f g')))) vr := by
  obtain ⟨g, t, tcb, h1, h2, h3, h4⟩ := h
  have ht : t ≠ vr' := fun e => by subst e; simp [vcpuAt, h3] at hg
  by_cases e : vr = vr'
  · subst e
    obtain rfl : g = g' := Option.some.inj (h1.symm.trans hg)
    exact ⟨f g, t, tcb, by simp [vcpuAt_upd], by rw [hf]; exact h2, by simp [updHeap, Function.update_apply, ht, h3], h4⟩
  · exact ⟨g, t, tcb, by simp [vcpuAt_upd, e, h1], h2, by simp [updHeap, Function.update_apply, ht, h3], h4⟩

/-- `P` survives machine-state changes and VCPU updates that keep the TCB link. -/
def Stab (P : State DetExt → Prop) : Prop :=
  (∀ σ ms, P σ → P { σ with machineState := ms }) ∧
  ∀ (vr : ObjRef) (f : Vcpu → Vcpu) σ g, (∀ v, (f v).vcpuTcb = v.vcpuTcb) → P σ → vcpuAt σ vr = some g →
    P (updHeap σ vr (.archObj (.vcpu (f g))))

theorem Stab.dom : Stab VcpuDom := ⟨fun _ _ h => h, fun vr f σ g hf h hg c a e => VcpuIn.upd hf hg (h c a e)⟩

theorem Stab.inn (r : ObjRef) : Stab (fun σ => VcpuIn σ r) := ⟨fun _ _ h => h, fun _ _ _ _ hf h hg => VcpuIn.upd hf hg h⟩

variable {P : State DetExt → Prop}

theorem Kp.getV {vr : ObjRef} : Kp P (getVcpu vr : SMonad DetExt Vcpu) :=
  fun σ h y hy => by rw [(getVcpu_mem hy).2]; exact h

theorem Kp.updS (hS : Stab P) {vr : ObjRef} {f : Vcpu → Vcpu} (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb) :
    Kp P (vcpuUpdate vr f : SMonad DetExt Unit) :=
  fun σ h y hy => by
    unfold vcpuUpdate setVcpu at hy
    obtain ⟨a, ha, h1⟩ := bind_mem hy
    obtain ⟨hk, e⟩ := getVcpu_mem ha
    rw [e] at h1
    obtain ⟨_, _, e2⟩ := setObject_memC h1
    rw [e2]; exact hS.2 vr f σ a.1 hf h (by simp [vcpuAt, hk])

/-- Saving, restoring, enabling and disabling a VCPU keep every `Stab` invariant (they only touch the machine and VCPU registers). -/
theorem Stab.ops (hS : Stab P) :
    (∀ c, Kp P (vcpuSave c : SMonad DetExt Unit)) ∧ (∀ vr, Kp P (vcpuRestore vr : SMonad DetExt Unit)) ∧
    (∀ vr, Kp P (vcpuEnable vr : SMonad DetExt Unit)) ∧ ∀ o, Kp P (vcpuDisable o : SMonad DetExt Unit) := by
  have hm : ∀ {γ : Type} (m : MachineMonad γ), Kp P (doMachineOp m : SMonad DetExt γ) := fun _ => Kp.mop hS.1
  have up : ∀ {vr : ObjRef} {f : Vcpu → Vcpu}, (∀ v, (f v).vcpuTcb = v.vcpuTcb) → Kp P (vcpuUpdate vr f : SMonad DetExt Unit) := fun hf => Kp.updS hS hf
  have sv : ∀ {vr : ObjRef} reg, Kp P (vcpuSaveReg vr reg : SMonad DetExt Unit) := fun _ => Kp.bind (hm _) fun _ => up fun _ => rfl
  have rs : ∀ {vr : ObjRef} reg, Kp P (vcpuRestoreReg vr reg : SMonad DetExt Unit) := fun _ => Kp.bind Kp.getV fun _ => hm _
  have tc : ∀ {γ : Type} {m : SMonad DetExt γ}, Kp P m → Kp P m := id
  have en : ∀ vr, Kp P (vcpuEnable vr : SMonad DetExt Unit) := by
    intro vr
    unfold vcpuEnable restoreVirtTimer
    repeat' first | exact hm _ | exact up fun _ => rfl | exact rs _ | exact Kp.getV | exact Kp.pure _ | exact Kp.gets _ | apply Kp.bind | apply Kp.when | intro _
  refine ⟨?_, ?_, en, ?_⟩
  · intro c
    unfold vcpuSave
    cases c with
    | none => exact fun _ _ y hy => absurd hy (by simp [NonDet.fail])
    | some p =>
      obtain ⟨vr, en⟩ := p
      dsimp only
      repeat' first | exact hm _ | exact up fun _ => rfl | exact sv _ | exact Kp.pure _ | exact Kp.gets _ | apply Kp.bind | apply Kp.when | apply Kp.mapMx | apply Kp.mapM | intro _
  · intro vr
    unfold vcpuRestore
    exact Kp.bind (hm _) fun _ => Kp.bind (hm _) fun _ => Kp.bind Kp.getV fun _ => Kp.bind (Kp.pure _) fun _ => Kp.bind (Kp.gets _) fun _ =>
      Kp.bind (Kp.pure _) fun _ => Kp.bind (hm _) fun _ => Kp.bind (Kp.mapMx _ fun _ _ => rs _) fun _ => en _
  · intro o
    unfold vcpuDisable disableVirtTimer
    cases o with
    | none => repeat' first | exact hm _ | exact Kp.pure _ | apply Kp.bind | intro _
    | some vr =>
      dsimp only
      repeat' first | exact hm _ | exact up fun _ => rfl | exact sv _ | exact Kp.pure _ | apply Kp.bind | intro _

end

end Fl4ProofsA64.P4

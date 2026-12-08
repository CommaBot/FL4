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

theorem Stab.link : Stab VcpuLink := by
  refine ⟨fun _ _ h => h, fun vr f σ g hf h hg => ?_⟩
  have key : ∀ t tcb, σ.kheap t = some (.tcb tcb) → t ≠ vr := fun t tcb e r => by subst r; simp [vcpuAt, e] at hg
  have hk : ∀ t, t ≠ vr → (updHeap σ vr (.archObj (.vcpu (f g)))).kheap t = σ.kheap t := fun t e => by
    simp [updHeap, Function.update_apply, e]
  refine ⟨fun t tcb v e1 e2 => ?_, fun v g2 t e1 e2 => ?_⟩
  · have ht : t ≠ vr := fun r => by subst r; simp [updHeap] at e1
    rw [hk t ht] at e1
    obtain ⟨g', a1, a2⟩ := h.1 t tcb v e1 e2
    by_cases r : v = vr
    · subst r; obtain rfl : g' = g := Option.some.inj (a1.symm.trans hg)
      exact ⟨f g', by simp [vcpuAt_upd], by rw [hf]; exact a2⟩
    · exact ⟨g', by simp [vcpuAt_upd, r, a1], a2⟩
  · by_cases r : v = vr
    · subst r; simp [vcpuAt_upd] at e1; subst e1; rw [hf] at e2
      obtain ⟨tcb, b1, b2⟩ := h.2 v g t hg e2
      exact ⟨tcb, by rw [hk t (key t tcb b1)]; exact b1, b2⟩
    · simp [vcpuAt_upd, r] at e1
      obtain ⟨tcb, b1, b2⟩ := h.2 v g2 t e1 e2
      exact ⟨tcb, by rw [hk t (key t tcb b1)]; exact b1, b2⟩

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

theorem inval_cur {σ : State DetExt} {y : Unit × State DetExt} (h : y ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) σ).1) :
    y.2.archState.armCurrentVcpu = none := by
  unfold vcpuInvalidateActive at h
  obtain ⟨a, ha, h1⟩ := bind_mem h
  obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
  obtain ⟨c, hc⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
  rw [hc] at h1
  rcases c with _ | ⟨_, _ | _⟩
  all_goals
    dsimp only at h1
    first
      | (obtain ⟨u, _, h2⟩ := bind_mem h1
         obtain rfl : y = ((), { u.2 with archState := { u.2.archState with armCurrentVcpu := none } }) := h2
         rfl)
      | (obtain rfl : y = ((), { σ with archState := { σ.archState with armCurrentVcpu := none } }) := h1
         rfl)

theorem flush_cur {σ : State DetExt} {y : Unit × State DetExt} (h : y ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1) :
    y.2.archState.armCurrentVcpu = none := by
  unfold vcpuFlush at h
  obtain ⟨a, ha, h1⟩ := bind_mem h
  obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
  unfold NonDet.when at h1
  by_cases e : σ.archState.armCurrentVcpu ≠ none
  · rw [if_pos e] at h1
    obtain ⟨u, _, h2⟩ := bind_mem h1
    exact inval_cur h2
  · rw [if_neg e] at h1
    obtain rfl : y = ((), σ) := h1
    exact not_not.1 e

theorem VcpuDom.ofNone {σ : State DetExt} (h : σ.archState.armCurrentVcpu = none) : VcpuDom σ := fun _ _ e => by rw [h] at e; cases e

theorem VcpuDom.set {σ : State DetExt} {w : ObjRef} (b : Bool) (h : VcpuIn σ w) :
    VcpuDom { σ with archState := { σ.archState with armCurrentVcpu := some (w, b) } } := fun vr a e => by
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj e); exact h

theorem VcpuDom.flush {σ : State DetExt} {y : Unit × State DetExt} (h : y ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1) : VcpuDom y.2 :=
  VcpuDom.ofNone (flush_cur h)

theorem VcpuDom.prepare {σ : State DetExt} {y : Unit × State DetExt} (h : y ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) : VcpuDom y.2 := by
  unfold archPrepareNextDomain at h
  obtain ⟨u, hu, h2⟩ := bind_mem h
  obtain ⟨mr, e⟩ := switchLocalFpuOwner_none_eval h2
  rw [e]; have := flush_cur hu; exact VcpuDom.ofNone this

/-- `vcpuSwitch` keeps `VcpuDom` when its target is linked to a TCB of the current domain. -/
theorem VcpuDom.switch {σ : State DetExt} {v : Option ObjRef} (hD : VcpuDom σ) (hn : ∀ new, v = some new → VcpuIn σ new)
    {x : Unit × State DetExt} (hx : x ∈ ((vcpuSwitch v : SMonad DetExt Unit) σ).1) : VcpuDom x.2 := by
  obtain ⟨c, hc⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
  unfold vcpuSwitch at hx
  rcases v with _ | new <;> rcases c with _ | ⟨vr, en⟩
  all_goals
    dsimp only at hx
    obtain ⟨a, ha, hx1⟩ := bind_mem hx
    obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
    rw [hc] at hx1
    dsimp only at hx1
  · obtain rfl : x = ((), σ) := hx1
    exact hD
  · by_cases e : en = true
    · subst e; unfold NonDet.when at hx1; rw [if_pos rfl] at hx1
      obtain ⟨u, hu, hx2⟩ := bind_mem hx1; obtain rfl : x = ((), u.2) := hx2
      obtain ⟨d, hd, hm⟩ := bind_mem hu
      obtain rfl : u = ((), { d.2 with archState := { d.2.archState with armCurrentVcpu := some (vr, false) } }) := hm
      exact VcpuDom.set _ ((Stab.ops (Stab.inn vr)).2.2.2 (some vr) σ (hD vr true hc) d hd)
    · unfold NonDet.when at hx1; rw [if_neg e] at hx1
      obtain ⟨u, hu, hx2⟩ := bind_mem hx1
      obtain rfl : u = ((), σ) := hu
      obtain rfl : x = ((), σ) := hx2
      exact hD
  · obtain ⟨d, hd, hm⟩ := bind_mem hx1
    obtain rfl : x = ((), { d.2 with archState := { d.2.archState with armCurrentVcpu := some (new, true) } }) := hm
    exact VcpuDom.set _ ((Stab.ops (Stab.inn new)).2.1 new σ (hn new rfl) d hd)
  · by_cases e : vr = new
    · subst e; rw [if_neg (by simp)] at hx1
      by_cases b : en = true
      · unfold NonDet.when at hx1; rw [if_neg (by simp [b])] at hx1
        obtain rfl : x = ((), σ) := hx1
        exact hD
      · unfold NonDet.when at hx1; rw [if_pos (by simp [b])] at hx1
        obtain ⟨i, hi, h2⟩ := bind_mem hx1
        obtain ⟨d, hd, hm⟩ := bind_mem h2
        obtain rfl : x = ((), { d.2 with archState := { d.2.archState with armCurrentVcpu := some (vr, true) } }) := hm
        have h0 := hD vr en hc
        exact VcpuDom.set _ ((Stab.ops (Stab.inn vr)).2.2.1 vr i.2 (Kp.mop (Stab.inn vr).1 σ h0 i hi) d hd)
    · rw [if_pos e] at hx1
      obtain ⟨s1, hs1, h2⟩ := bind_mem hx1
      obtain ⟨r, hr, h3⟩ := bind_mem h2
      obtain rfl : x = ((), { r.2 with archState := { r.2.archState with armCurrentVcpu := some (new, true) } }) := h3
      have k1 := (Stab.ops (Stab.inn new)).1 (some (vr, en)) σ (hn new rfl) s1 hs1
      exact VcpuDom.set _ ((Stab.ops (Stab.inn new)).2.1 new s1.2 k1 r hr)

end

end Fl4ProofsA64.P4

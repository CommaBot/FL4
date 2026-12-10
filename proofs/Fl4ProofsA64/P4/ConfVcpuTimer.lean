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
  obtain ⟨ms, e, hm⟩ := doMachineOp_mem h; obtain ⟨_, rfl⟩ := Prod.mk.inj (show (x.1, ms) = ((), _) from hm)
  rw [e]; simp [VtM]
/-- `vcpuDisable` ends with the virtual-timer interrupt masked. -/
theorem vt_disable {σ : State DetExt} {o : Option ObjRef} {x : Unit × State DetExt}
    (h : x ∈ ((vcpuDisable o : SMonad DetExt Unit) σ).1) : VtM x.2 := by
  unfold vcpuDisable at h
  rcases o with _ | vr <;> dsimp only at h <;>
    repeat (first | exact vt_fin h | (obtain ⟨_, _, h⟩ := bind_mem h))
/-- `vcpuInvalidateActive` either disables a live VCPU first, or finds none live. -/
theorem vt_inval {σ : State DetExt} {y : Unit × State DetExt} (h : y ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) σ).1) :
    (∃ u ∈ (vcpuDisable none : SMonad DetExt Unit) σ |>.1, y = ((), { u.2 with archState := { u.2.archState with armCurrentVcpu := none } })) ∨
    (y = ((), { σ with archState := { σ.archState with armCurrentVcpu := none } }) ∧ ∀ w, σ.archState.armCurrentVcpu ≠ some (w, true)) := by
  unfold vcpuInvalidateActive at h
  obtain ⟨a, ha, h1⟩ := bind_mem h; obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha; obtain ⟨c, hc⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
  rw [hc] at h1
  rcases c with _ | ⟨w, _ | _⟩
  pick_goal 3
  · dsimp only at h1
    obtain ⟨u, hu, h2⟩ := bind_mem h1
    exact Or.inl ⟨u, hu, h2⟩
  all_goals
    dsimp only at h1
    exact Or.inr ⟨h1, by simp [hc]⟩
theorem VTimerIdle.inval {σ : State DetExt} (hV : VTimerIdle σ) {y : Unit × State DetExt}
    (h : y ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) σ).1) : VTimerIdle y.2 := by
  intro _
  rcases vt_inval h with ⟨u, hu, e⟩ | ⟨e, hn⟩
  · have hv := vt_disable hu; rw [e]; exact hv
  · rw [e]; exact hV hn
theorem VTimerIdle.flush {σ : State DetExt} (hV : VTimerIdle σ) {x : Unit × State DetExt}
    (h : x ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1) : VTimerIdle x.2 := by
  unfold vcpuFlush at h
  obtain ⟨a, ha, h1⟩ := bind_mem h; obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
  unfold NonDet.when at h1
  by_cases e : σ.archState.armCurrentVcpu ≠ none
  · rw [if_pos e] at h1
    obtain ⟨u, hu, h2⟩ := bind_mem h1; obtain ⟨c, hc0⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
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
  obtain ⟨u, hu, h2⟩ := bind_mem h; obtain ⟨mr, e⟩ := switchLocalFpuOwner_none_eval h2
  have hf := VTimerIdle.flush hV hu
  rw [e]; exact hf
/-- `vcpuSwitch` keeps `VTimerIdle`: a newly active VCPU makes the premise void, a disabled one was masked by `vcpuDisable`. -/
theorem VTimerIdle.switch {σ : State DetExt} (hV : VTimerIdle σ) (v : Option ObjRef) {x : Unit × State DetExt}
    (hx : x ∈ ((vcpuSwitch v : SMonad DetExt Unit) σ).1) : VTimerIdle x.2 := by
  have vac : ∀ (s : State DetExt) w, VTimerIdle { s with archState := { s.archState with armCurrentVcpu := some (w, true) } } :=
    fun _ w hn => absurd rfl (hn w)
  obtain ⟨c, hc⟩ : ∃ c, σ.archState.armCurrentVcpu = c := ⟨_, rfl⟩
  unfold vcpuSwitch at hx
  rcases v with _ | new <;> rcases c with _ | ⟨vr, en⟩
  all_goals
    dsimp only at hx
    obtain ⟨a, ha, hx1⟩ := bind_mem hx; obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
    rw [hc] at hx1
    dsimp only at hx1
  · obtain rfl : x = ((), σ) := hx1
    exact hV
  · by_cases e : en = true
    · subst e; unfold NonDet.when at hx1; rw [if_pos rfl] at hx1
      obtain ⟨u, hu, hx2⟩ := bind_mem hx1; obtain rfl : x = ((), u.2) := hx2; obtain ⟨d, hd, hm⟩ := bind_mem hu
      obtain rfl : u = ((), { d.2 with archState := { d.2.archState with armCurrentVcpu := some (vr, false) } }) := hm
      have hv := vt_disable hd
      exact fun _ => hv
    · unfold NonDet.when at hx1; rw [if_neg e] at hx1
      obtain ⟨u, hu, hx2⟩ := bind_mem hx1; obtain rfl : u = ((), σ) := hu; obtain rfl : x = ((), σ) := hx2
      exact hV
  · obtain ⟨d, hd, hm⟩ := bind_mem hx1
    obtain rfl : x = ((), { d.2 with archState := { d.2.archState with armCurrentVcpu := some (new, true) } }) := hm
    exact vac _ _
  · by_cases e : vr = new
    · subst e; rw [if_neg (by simp)] at hx1
      by_cases b : en = true
      · unfold NonDet.when at hx1; rw [if_neg (by simp [b])] at hx1
        obtain rfl : x = ((), σ) := hx1
        exact hV
      · unfold NonDet.when at hx1; rw [if_pos (by simp [b])] at hx1
        obtain ⟨i, hi, h2⟩ := bind_mem hx1; obtain ⟨d, hd, hm⟩ := bind_mem h2
        obtain rfl : x = ((), { d.2 with archState := { d.2.archState with armCurrentVcpu := some (vr, true) } }) := hm
        exact vac _ _
    · rw [if_pos e] at hx1
      obtain ⟨s1, hs1, h2⟩ := bind_mem hx1; obtain ⟨r, hr, h3⟩ := bind_mem h2
      obtain rfl : x = ((), { r.2 with archState := { r.2.archState with armCurrentVcpu := some (new, true) } }) := h3
      exact vac _ _

theorem VcpuLink.flush {σ : State DetExt} (hL : VcpuLink σ) {y : Unit × State DetExt}
    (h : y ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1) : VcpuLink y.2 := by
  obtain ⟨sv, _, _, ds⟩ := Stab.ops Stab.link
  have inv : Kp VcpuLink (vcpuInvalidateActive : SMonad DetExt Unit) := fun s hs y hy => by
    rcases vt_inval hy with ⟨u, hu, rfl⟩ | ⟨rfl, _⟩
    · exact ds none s hs u hu
    · exact hs
  unfold vcpuFlush at h
  obtain ⟨a, ha, h1⟩ := bind_mem h; obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
  unfold NonDet.when at h1
  by_cases e : σ.archState.armCurrentVcpu ≠ none
  · rw [if_pos e] at h1
    obtain ⟨u, hu, h2⟩ := bind_mem h1
    exact inv _ (sv _ σ hL u hu) y h2
  · rw [if_neg e] at h1; obtain rfl : y = ((), σ) := h1; exact hL

theorem VcpuLink.setDomain {σ : State DetExt} (t : ObjRef) (d : Domain) (hL : VcpuLink σ) {x : Unit × State DetExt}
    (h : x ∈ ((archPrepareSetDomain t d : SMonad DetExt Unit) σ).1) : VcpuLink x.2 := by
  unfold archPrepareSetDomain at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h; obtain rfl : y1 = (σ.curDomain, σ) := hy1
  unfold NonDet.when at h1
  by_cases e : σ.curDomain ≠ d
  · rw [if_pos e] at h1
    obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    have d2 : VcpuLink y2.2 := by
      unfold vcpuFlushIfCurrent at hy2
      obtain ⟨z1, hz1, k1⟩ := bind_mem hy2; obtain rfl : z1 = (σ.archState.armCurrentVcpu, σ) := hz1; obtain ⟨z2, hz2, k2⟩ := bind_mem k1
      obtain ⟨_, _, rfl⟩ := archThreadGet_mem hz2
      unfold NonDet.when at k2
      split at k2
      · exact VcpuLink.flush hL k2
      · obtain rfl : y2 = ((), σ) := k2; exact hL
    unfold fpuRelease at h2
    obtain ⟨y3, hy3, h3⟩ := bind_mem h2; obtain rfl : y3 = (y2.2.archState.armCurrentFpuOwner, y2.2) := hy3
    unfold NonDet.when at h3
    split at h3
    · obtain ⟨mr, rfl⟩ := switchLocalFpuOwner_none_eval h3
      exact (VKeep.off _ mr).link d2
    · obtain rfl : x = ((), y2.2) := h3; exact d2
  · rw [if_neg e] at h1; obtain rfl : x = ((), σ) := h1; exact hL

end

end Fl4ProofsA64.P4

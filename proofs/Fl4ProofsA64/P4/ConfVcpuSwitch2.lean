/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V2c: what `vcpuRestore` / `vcpuEnable` establish** (l4v `vcpu_switch_reads_respects`).
`Est E m`: `m` keeps the VCPU object at `vr` and the list-register count, and maps the hardware VCPU state by `E g n` (`g` the object).
Restoring writes every compared hardware field from the object, so two runs end in agreeing hardware states.
Premise: the list registers are indexed by a 64-bit number (`n ≤ 2^64`). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuSwitch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {vr : ObjRef}

def Est (vr : ObjRef) (E : Vcpu → Nat → VcpuState → VcpuState) {α : Type} (m : SMonad DetExt α) : Prop :=
  ∀ s g, vcpuAt s vr = some g → ∀ x ∈ (m s).1, vcpuAt x.2 vr = some g ∧
    x.2.archState.armGicvcpuNumlistregs = s.archState.armGicvcpuNumlistregs ∧
    x.2.machineState.vcpuState = E g s.archState.armGicvcpuNumlistregs s.machineState.vcpuState

theorem Est.bind {α β : Type} {E1 E2 : Vcpu → Nat → VcpuState → VcpuState} {m : SMonad DetExt α} {f : α → SMonad DetExt β}
    (hm : Est vr E1 m) (hf : ∀ a, Est vr E2 (f a)) : Est vr (fun g n v => E2 g n (E1 g n v)) (m >>= f) := by
  intro s g hg x hx
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨h1, h2, h3⟩ := hm s g hg a ha
  obtain ⟨k1, k2, k3⟩ := hf a.1 a.2 g h1 x hx1
  exact ⟨k1, k2.trans h2, by rw [k3, h2, h3]⟩

theorem Est.getBind {β : Type} {E2 : Vcpu → Vcpu → Nat → VcpuState → VcpuState} {f : Vcpu → SMonad DetExt β}
    (hf : ∀ g', Est vr (E2 g') (f g')) : Est vr (fun g n v => E2 g g n v) (getVcpu vr >>= f) := by
  intro s g hg x hx
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨k, e⟩ := getVcpu_mem ha
  have : a.1 = g := by simp only [vcpuAt, k] at hg; exact Option.some.inj hg
  subst this
  rw [e] at hx1
  exact hf _ s _ hg x hx1

theorem Est.numBind {β : Type} {E2 : Nat → Vcpu → Nat → VcpuState → VcpuState} {f : Nat → SMonad DetExt β}
    (hf : ∀ k, Est vr (E2 k) (f k)) :
    Est vr (fun g n v => E2 n g n v) ((NonDet.gets fun s : State DetExt => s.archState.armGicvcpuNumlistregs) >>= f) := by
  intro s g hg x hx
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain rfl : a = (s.archState.armGicvcpuNumlistregs, s) := ha
  exact hf _ s g hg x hx1

theorem Est.pureBind {α β : Type} {E : Vcpu → Nat → VcpuState → VcpuState} (a : α) {f : α → SMonad DetExt β}
    (h : Est vr E (f a)) : Est vr E (Pure.pure a >>= f) := by
  intro s g hg x hx
  obtain ⟨u, hu, hx1⟩ := bind_mem hx
  obtain rfl : u = (a, s) := hu
  exact h s g hg x hx1

theorem Est.pure {α : Type} (a : α) : Est vr (fun _ _ v => v) (Pure.pure a : SMonad DetExt α) := by
  intro s g hg x hx
  obtain rfl : x = (a, s) := hx
  exact ⟨hg, rfl, rfl⟩

theorem Est.when {c : Prop} [Decidable c] {m : SMonad DetExt Unit} (h : Est vr (fun _ _ v => v) m) :
    Est vr (fun _ _ v => v) (NonDet.when c m : SMonad DetExt Unit) := by
  unfold NonDet.when; split
  · exact h
  · exact Est.pure ()

theorem Est.congr {E1 E2 : Vcpu → Nat → VcpuState → VcpuState} {α : Type} {m : SMonad DetExt α}
    (e : ∀ g n v, E1 g n v = E2 g n v) (h : Est vr E1 m) : Est vr E2 m := fun s g hg x hx => by
  obtain ⟨a, b, c⟩ := h s g hg x hx
  exact ⟨a, b, by rw [c, e]⟩

theorem Est.mop {F : VcpuState → VcpuState} {m : MachineMonad Unit}
    (hm : ∀ ms, ∀ w ∈ (m ms).1, w.2.vcpuState = F ms.vcpuState) : Est vr (fun _ _ => F) (doMachineOp m : SMonad DetExt Unit) := by
  intro s g hg x hx
  obtain ⟨ms, e, h⟩ := doMachineOp_mem hx
  rw [e]
  exact ⟨hg, rfl, hm _ _ h⟩

theorem Est.hw {F : VcpuState → VcpuState} {m : MachineMonad Unit} (hm : HwF F m) :
    Est vr (fun _ _ => F) (doMachineOp m : SMonad DetExt Unit) :=
  Est.mop fun ms w h => by obtain ⟨mr, e⟩ := hm ms w h; rw [e]

theorem Est.restoreReg (reg : VCPUReg) :
    Est vr (fun g _ v => regSet reg (fun _ => g.vcpuRegs reg) v) (vcpuRestoreReg vr reg) :=
  Est.getBind fun g' => Est.hw (HwF.set (regSet reg (fun _ => g'.vcpuRegs reg)) _)

theorem Est.mapMx {α : Type} {E : α → Vcpu → Nat → VcpuState → VcpuState} {f : α → SMonad DetExt Unit}
    (h : ∀ u, Est vr (E u) (f u)) : ∀ L : List α, Est vr (fun g n v => L.foldl (fun v u => E u g n v) v) (NonDet.mapMx f L)
  | [] => Est.pure ()
  | a :: r => Est.bind (h a) (fun _ => Est.mapMx h r)

theorem Est.irqActive : Est vr (fun _ _ v => v) (isIrqActive irqVTimerEvent : SMonad DetExt Bool) := by
  intro s g hg x hx
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain rfl : a = (s.interruptStates irqVTimerEvent, s) := ha
  obtain rfl : x = (decide (s.interruptStates irqVTimerEvent ≠ .irqInactive), s) := hx1
  exact ⟨hg, rfl, rfl⟩

theorem Est.mask (b : Bool) (irq : Irq) : Est vr (fun _ _ v => v) (doMachineOp (maskInterrupt b irq) : SMonad DetExt Unit) :=
  Est.mop fun ms w h => by
    have e : w = ((), { ms with irqMasks := Function.update ms.irqMasks irq b }) := h
    rw [e]

abbrev rg (r : VCPUReg) (g : Vcpu) (v : VcpuState) : VcpuState := regSet r (fun _ => g.vcpuRegs r) v

theorem est_restoreVirtTimer : Est vr (fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g v)))) (restoreVirtTimer vr : SMonad DetExt Unit) := by
  unfold restoreVirtTimer
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegCNTV_CVAL g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g v)))
    (Est.restoreReg _) fun _ => ?_
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegCNTKCTL_EL1 g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g v))
    (Est.restoreReg _) fun _ => ?_
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegCNTVOFF g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g v) (Est.restoreReg _) fun _ => ?_
  refine Est.getBind (E2 := fun _ g _ v => rg .vcpuRegCNTV_CTL g v) fun g' => ?_
  refine Est.pureBind _ ?_
  refine Est.bind (E1 := fun _ _ v => v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g v) Est.irqActive fun _ => ?_
  refine Est.bind (E1 := fun _ _ v => v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g v) (Est.when (Est.mask _ _)) fun _ => ?_
  exact Est.restoreReg _

/-- What `vcpuEnable` does to the hardware state: the registers saved when disabled and the control register come from the object. -/
def enF (g : Vcpu) (v : VcpuState) : VcpuState :=
  { v with vcpuRegs := fun r => if vcpuRegSavedWhenDisabled r = true then g.vcpuRegs r else v.vcpuRegs r,
           vcpuVgic := { v.vcpuVgic with vgicHcr := g.vcpuVgic.vgicHcr } }

theorem est_vcpuEnable : Est vr (fun g _ v => enF g v) (vcpuEnable vr : SMonad DetExt Unit) := by
  unfold vcpuEnable
  refine Est.congr (E1 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g (gicHcrSet g.vcpuVgic.vgicHcr (rg .vcpuRegSCTLR g (rg .vcpuRegTCR g v)))))))) ?_ ?_
  · intro g n v
    cases v with | mk vgic regs =>
    simp only [enF, rg, regSet, gicHcrSet]
    congr 1
    funext r
    cases r <;> simp [Function.update_apply, vcpuRegSavedWhenDisabled]
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegTCR g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g (gicHcrSet g.vcpuVgic.vgicHcr (rg .vcpuRegSCTLR g v))))))) (Est.restoreReg _) fun _ => ?_
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegSCTLR g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g (gicHcrSet g.vcpuVgic.vgicHcr v)))))) (Est.restoreReg _) fun _ => ?_
  refine Est.getBind (E2 := fun g' g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g (rg .vcpuRegCNTKCTL_EL1 g
    (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g (gicHcrSet g'.vcpuVgic.vgicHcr v)))))) fun g' => ?_
  refine Est.bind (E1 := fun _ _ v => gicHcrSet g'.vcpuVgic.vgicHcr v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g
    (rg .vcpuRegCNTKCTL_EL1 g (rg .vcpuRegCNTV_CVAL g (rg .vcpuRegCPACR g v))))) (Est.hw (HwF.bind (HwF.lift _) (fun _ => HwF.bind (HwF.lift _)
    (fun _ => hwHcr _)))) fun _ => ?_
  refine Est.bind (E1 := fun g _ v => rg .vcpuRegCPACR g v) (E2 := fun g _ v => rg .vcpuRegCNTV_CTL g (rg .vcpuRegCNTVOFF g
    (rg .vcpuRegCNTKCTL_EL1 g (rg .vcpuRegCNTV_CVAL g v)))) (Est.restoreReg _) fun _ => ?_
  exact est_restoreVirtTimer

def vmcrSet (g : Vcpu) (v : VcpuState) : VcpuState := { v with vcpuVgic := { v.vcpuVgic with vgicVmcr := g.vcpuVgic.vgicVmcr } }
def aprSet (g : Vcpu) (v : VcpuState) : VcpuState := { v with vcpuVgic := { v.vcpuVgic with vgicApr := g.vcpuVgic.vgicApr } }
def lrFold (g : Vcpu) (n : Nat) (v : VcpuState) : VcpuState :=
  ((List.range n).map fun i => (i, g.vcpuVgic.vgicLr i)).foldl (fun v p => lrSet p v) v
def blockF (g : Vcpu) (n : Nat) (v : VcpuState) : VcpuState := lrFold g n (aprSet g (vmcrSet g v))
def rangeF (g : Vcpu) (v : VcpuState) : VcpuState :=
  (VCPUReg.uptoEnum vcpuRegSaveRangeStart vcpuRegSaveRangeEnd).foldl (fun v u => rg u g v) v

theorem HwF.congr {F F' : VcpuState → VcpuState} {α : Type} {m : MachineMonad α} (e : ∀ v, F v = F' v) (h : HwF F m) : HwF F' m :=
  fun ms w hw => by obtain ⟨mr, r⟩ := h ms w hw; exact ⟨mr, by rw [r, e]⟩

theorem est_vcpuRestore : Est vr (fun g n v => enF g (rangeF g (blockF g n (gicHcrSet 0 v)))) (vcpuRestore vr : SMonad DetExt Unit) := by
  unfold vcpuRestore
  refine Est.bind (E1 := fun _ _ => gicHcrSet 0) (E2 := fun g n v => enF g (rangeF g (blockF g n v))) (Est.hw (hwHcr 0)) fun _ => ?_
  refine Est.bind (E1 := fun _ _ v => v) (E2 := fun g n v => enF g (rangeF g (blockF g n v))) (Est.hw (HwF.lift _)) fun _ => ?_
  refine Est.getBind (E2 := fun g' g n v => enF g (rangeF g (blockF g' n v))) fun g' => ?_
  refine Est.pureBind _ ?_
  refine Est.numBind (E2 := fun k g _ v => enF g (rangeF g (blockF g' k v))) fun num => ?_
  refine Est.pureBind _ ?_
  refine Est.bind (E1 := fun _ _ => blockF g' num) (E2 := fun g _ v => enF g (rangeF g v)) (Est.hw (HwF.bind (F := vmcrSet g') (G := fun v => lrFold g' num (aprSet g' v)) (HwF.set _ _)
    (fun _ => HwF.bind (F := aprSet g') (G := lrFold g' num) (HwF.set _ _)
      (fun _ => HwF.bind (F := lrFold g' num) (G := fun v => v) (HwF.mapM (G := lrSet) (fun _ => HwF.set _ _) _) (fun _ => HwF.pure ()))))) fun _ => ?_
  exact Est.bind (E1 := fun g _ v => rangeF g v) (E2 := fun g _ v => enF g v) (Est.mapMx (fun u => Est.restoreReg u) _) fun _ => est_vcpuEnable

end

end Fl4ProofsA64.P4

/-
P3 (aarch64, A64-P3 S4 VCPU): **Shared VCPU platform premises and detach spec helper**.

Definitions only (no proofs): leaf module shared by `par/a64-delhooks` and `par/a64-s4-vcpu`:
- `[P] VcpuPlatAgreeA ar`: hardware `vcpu_midr`, `vcpu_vgic_vtr`, and `vcpu_gic_version` agree
  with `Fl4SpecA64.fl4A64Platform` and `Fl4SpecA64.config_ARM_GIC_V3`.
- `[P] VcpuArchKeepsA ar AR`: pure-arch VCPU/FPU/IRQ operations preserve `AR · h`.
- `[P] VcpuVmRootA st ar AR`: `vspace.set_vm_root` leaves the store unchanged and preserves `AR`.
- `fl4VcpuUnbind` / `fl4VcpuDetach`: spec helpers matching `vcpu::unbind` and `vcpu::detach`
  (`crates/fl4-core/src/arch/aarch64/vcpu.rs:324-330`) on top of `Fl4SpecA64/Ext/ARMVCPURun`.
-/
import Fl4SpecA64.Ext.ARMVCPURun
import Fl4ProofsA64.P3.JointA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3

noncomputable section

/-- `[P]` Hardware VCPU platform constants agree with `Fl4SpecA64.fl4A64Platform` and `config_ARM_GIC_V3`. -/
structure VcpuPlatAgreeA {A : Type} (ar : machine.Arch A) : Prop where
  midr : ∀ a, ar.vcpu_midr a = ok ⟨Fl4SpecA64.fl4A64Platform.vcpuMidr⟩
  vtr : ∀ a, ar.vcpu_vgic_vtr a = ok ⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩
  gic : ∀ a, ∃ g : U64, ar.vcpu_gic_version a = ok g ∧
    decide (g = 3#u64) = Fl4SpecA64.config_ARM_GIC_V3

/-- `[P]` Pure-arch VCPU/FPU/IRQ operations preserve the hardware root relation `AR · h`. -/
structure VcpuArchKeepsA {A : Type} (ar : machine.Arch A) (AR : A → HwRootA → Prop) : Prop where
  vcpu_flush : ∀ a h vc, AR a h → ar.vcpu_flush a vc ⦃ a' => AR a' h ⦄
  vcpu_flush_state : ∀ a h vc m, AR a h → ar.vcpu_flush_state a vc m ⦃ a' => AR a' h ⦄
  fpu_flush : ∀ a h t, AR a h → ar.fpu_flush a t ⦃ a' => AR a' h ⦄
  fpu_release : ∀ a h t, AR a h → ar.fpu_release a t ⦃ a' => AR a' h ⦄
  mask_irq : ∀ a h irq m, AR a h → ar.mask_irq a irq m ⦃ a' => AR a' h ⦄

/-- `[P]` `vspace.set_vm_root` leaves the store unchanged and preserves `AR`. -/
structure VcpuVmRootA {S : Type} (st : machine.Store S) {A : Type} (ar : machine.Arch A)
    (AR : A → HwRootA → Prop) : Prop where
  set_vm_root : ∀ s a h (t : U64), AR a h →
    vspace.set_vm_root st ar s a t ⦃ r => r.1 = s ∧ ∃ h', AR r.2 h' ⦄

/-- Spec helper for `vcpu.unbind`: `fl4VcpuEndRun` followed by `dissociateVcpuTcb` on any bound TCB. -/
def fl4VcpuUnbind (vc : ObjRef) : SMonad Unit Unit := do
  fl4VcpuEndRun vc
  let v ← getVcpu vc
  match v.vcpuTcb with
  | some t => dissociateVcpuTcb vc t
  | none => pure ()

/-- Spec helper for `vcpu.detach`: `fl4CancelRun` followed by `fl4VcpuUnbind` on any bound VCPU. -/
def fl4VcpuDetach (t : ObjRef) : SMonad Unit Unit := do
  fl4CancelRun t
  let vOpt ← archThreadGet ArchTcb.tcbVcpu t
  match vOpt with
  | some vc => fl4VcpuUnbind vc
  | none => pure ()

end

end Fl4ProofsA64.P3.Vcpu

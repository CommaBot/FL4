/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **the TCB-invocation arch keep bundle**.

Definitions only. `[P] TcbArchKeepsA ar AR`: the pure-arch calls that the TCB invocations make (SetPACKeys'
`next_pac_epoch`, the FPU calls of ReadFPU / WriteFPU and of SetFlags' FPU-disable) keep the hardware-root relation
`AR · h`, in the style of `Vcpu.VcpuArchKeepsA`. Lifts take it as a property quantified over the arch op, never as a
fact at a post-state.
New module.
-/
import Fl4ProofsA64.P3.JointA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3

/-- `[P]` The arch calls of the TCB invocations keep the hardware-root relation `AR · h`. -/
structure TcbArchKeepsA {A : Type} (ar : machine.Arch A) (AR : A → HwRootA → Prop) : Prop where
  next_pac_epoch : ∀ a h, AR a h → ar.next_pac_epoch a ⦃ r => AR r.2 h ⦄
  fpu_flush : ∀ a h t, AR a h → ar.fpu_flush a t ⦃ a' => AR a' h ⦄
  fpu_sanitise : ∀ a h t, AR a h → ar.fpu_sanitise a t ⦃ a' => AR a' h ⦄
  fpu_reload : ∀ a h t, AR a h → ar.fpu_reload a t ⦃ a' => AR a' h ⦄
  fpu_release : ∀ a h t, AR a h → ar.fpu_release a t ⦃ a' => AR a' h ⦄

end Fl4ProofsA64.P3

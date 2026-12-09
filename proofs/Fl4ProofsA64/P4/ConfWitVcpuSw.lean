/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, `ConfWitVcpuSw`**: witnesses of `vcpuRestore_rrk`, `vcpuEnable_rrk` (with `VTimerSt`), `vcpuDisable_some_rrk` and `vcpuDisable_none_rrk` (`ConfVcpuSwitch`) on the two runs `hSvh o`, `hSvh o'` of `ConfWitVcpuHw`:
the current VCPU `6` is active, the runs differ only in the hidden notification `3`. `VTimerSt` holds with the interrupt state `stV` both runs share.
Outcomes exist by `Lv` (`ConfWitVcpuHw`, from the definitions of the machine operations, no hook). Each witness gives `PolicyWfNI`, `PasRefined` of both entry states and both outcomes, `s ≠ t`, equal values, related and different outcomes.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitVcpuHw
import Fl4ProofsA64.P4.ConfVcpuSwitch

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

/-- The interrupt state of the virtual timer, common to all `hSvh o`. -/
def stV : IrqState := (hSvh ⟨.idleNtfn, none, none⟩).interruptStates irqVTimerEvent

theorem hw_packK {α : Type} {Inv : State DetExt → Prop} {m : SMonad DetExt α} (hm : ∀ o, Lv (Pn o) m)
    (rk : RrK wAagS ExL.lo Inv m) (hI : ∀ o, Inv (hSvh o)) {o o' : Notification} (ho : o.ntfnSc = none)
    (ho' : o'.ntfnSc = none) (hne : o ≠ o') : HwW m o o' :=
  hw_pack hm (fun s t hI hA hs ht x hx y hy => let r := rk s t hI hA hs ht x hx y hy; ⟨r.1, r.2.1, r.2.2.1⟩) hI ho ho' hne

variable {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o')
include ho ho' hne

theorem vcpuEnable_witness : HwW (vcpuEnable 6 : SMonad DetExt Unit) o o' :=
  hw_packK (fun o => by lvt) (vcpuEnable_rrk wvc_read stV) (fun o => rfl) ho ho' hne

theorem vcpuRestore_witness : HwW (vcpuRestore 6 : SMonad DetExt Unit) o o' :=
  hw_packK (fun o => by lvt) (vcpuRestore_rrk wvc_read stV) (fun o => rfl) ho ho' hne

theorem vcpuDisable_witness : HwW (vcpuDisable (some 6) : SMonad DetExt Unit) o o' :=
  hw_packK (fun o => by lvt) (vcpuDisable_some_rrk wvc_read 2) (fun o => ⟨rfl, rfl, _, wvc_at o⟩) ho ho' hne

theorem vcpuDisableNone_witness : HwW (vcpuDisable none : SMonad DetExt Unit) o o' :=
  hw_packK (Inv := fun _ => True) (fun o => by lvt) (vcpuDisable_none_rrk (fun _ _ h => h)) (fun o => trivial) ho ho' hne


end
end Fl4ProofsA64.P4

/-
P3x for virtualization (line w10-s3, Stage D): **the x86_64 P3x closing theorem** — along every run of FL4's extended
kernel step from a state with no virtualization cap, no VCPU object and no thread running a VM, `NR` holds at every
state, with **no route scope** (DESIGN.md §9, row P3x, x86_64).

* `RunVF onCore remoteCur rep σ σ'`: a sequence of kernel steps of the FL4-faithful extended spec `fl4CallKernelVF`,
  one event each (every event: syscall, unknown syscall, interrupt, user exception, VM fault).
* **`runVF_nr`**: `NR` is kept along `RunVF` (P3/VirtNrS3Step's `nr_fl4CallKernelVF_free` at each step).
* **`p3x_x86`**: `NoVirtCaps ∧ NoVirtObjects ∧ NoRunVM` at the start (`VirtNvK2.nr_boot`) gives `NR` at every state of
  the run: the virtualization extension (VCPU, EPT, VMEnter, the guest-exit hooks) never creates a virtualization
  cap, a VCPU object or a running VM from a state without them, whatever the events, including the three inputs that
  exist without any virtualization object (label 60 on a frame cap, label 88 on a thread cap in the second phase, the
  VT-x retype gate), where the extended kernel deliberately answers with its own error (the exact exceptions of
  P3x, `Ext/VirtP3x`'s module docstring). Equality of the extended step with the ported one off those three inputs
  is `VirtScope8.fl4CallKernelV_eqNR8` + `VirtF13.fl4CallKernelVF_eq_V8` (scope `ScopeE8`, unchanged).
* **S3 outer top**: the same holds across `VEAnyX.outerS3` for eight of the nine entries
  (`VirtNrS3Outer.VEAnyX.outerS3_nr`; every entry but the VM exit `S3Ev.vcpu`).

**Scope, stated so DESIGN.md §9 does not over-claim.**
* `NR` is `NV ∧ NoRunVM`: no `IsVirtCap` slot cap (VCPU cap, EPT cap, EPT-mapped frame cap), no VCPU object, no
  `runningVM` TCB. It is the virtualization extension's conservativeness over **FL4's own non-virtualizing kernel**
  `fl4CallKernel`. The other x86 extensions (`Ext/Tdx` with `tdxControlCap`, `Ext/FrameBatch`, `Ext/Timer`, `Ext/Tick`,
  `Ext/VSpace`, `Ext/Tcb`, `Ext/TcbSize`, `Ext/IrqControl`, `Ext/IrqNode`, `Ext/ReplyError`) are part of that base spec
  (`Ext/Entry`, `Ext/Invocation`): they add cap and object kinds that are not `IsVirtCap` (the TDX control cap has no
  object), so `NR` says nothing about them, and their own conservativeness over l4v's abstract spec is outside this
  row (it is the `Fl4SpecEquivX64` line).
* Not proved here: the VM-exit entry (`S3Ev.vcpu`) at `NR`; a run of several S3 entries (each entry asks the whole
  `S3Pre` again, VmEntryS3Outer's docstring).
* Non-vacuity: `wit_route88` (a label-88 thread-cap input at the P3 root-thread state `JBootQ.σ1`, `NR` there by
  `VirtWit10.nr_σ1Q`, whose extended decoder has the single error outcome `TruncatedMessage` and leaves the state
  unchanged) and `wit_run_boot` (`p3x_x86` at that state, with `virtKind = none` from `VirtWit10.WitAgree`).

Named premises: `hvk : virtKind = .none` [S]; the boot facts [J]. No [P], no free hook, no route scope. New file only;
no existing statement changed.
-/
import Fl4Proofs.P3.VirtNrS3Outer
import Fl4Proofs.P3.VirtWit10
open Classical

namespace Fl4Proofs.P3.VirtP3xX86
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.VirtR7e Fl4Proofs.P3.VirtR7b Fl4Proofs.P3.VirtR7d Fl4Proofs.P3.VirtOffNv
  Fl4Proofs.P3.VirtNrS3Step

noncomputable section

/-- A run of FL4-faithful extended kernel steps, one event each. -/
inductive RunVF (onCore remoteCur : ObjRef → Bool) (rep : Bool) : State Unit → State Unit → Prop
  | refl (σ : State Unit) : RunVF onCore remoteCur rep σ σ
  | step {σ σ' σ'' : State Unit} (ev : Event)
      (h : ((), σ') ∈ (fl4CallKernelVF (Z := Unit) onCore remoteCur rep ev σ).1)
      (hn : RunVF onCore remoteCur rep σ' σ'') : RunVF onCore remoteCur rep σ σ''

/-- **`NR` is kept along every run of the extended step** (no route scope). -/
theorem runVF_nr (hvk : virtKind = .none) {onCore remoteCur : ObjRef → Bool} {rep : Bool} {σ σ' : State Unit}
    (h : RunVF onCore remoteCur rep σ σ') (hs : NR σ) : NR σ' := by
  induction h with
  | refl => exact hs
  | step ev h _ ih => exact ih (nr_fl4CallKernelVF_free hvk _ _ _ ev hs _ h)

/-- **x86_64 P3x** (module docstring): from a state without virtualization caps, VCPU objects or running VMs, every
state of every run of the extended kernel step is again `NR`. -/
theorem p3x_x86 (hvk : virtKind = .none) {onCore remoteCur : ObjRef → Bool} {rep : Bool} {σ σ' : State Unit}
    (hc : NoVirtCaps σ) (ho : NoVirtObjects σ) (hn : NoRunVM σ) (h : RunVF onCore remoteCur rep σ σ') : NR σ' :=
  runVF_nr hvk h (VirtNvK2.nr_boot hc ho hn)

/-! ## Non-vacuity -/

/-- **A label-88 input at the root-thread state**: `NR` holds there, the input is on a route (`Route3`), and the
extended decoder's outcome is the single error `TruncatedMessage` at the same state. -/
theorem wit_route88 (ci : CapRef) (sl : CslotPtr) (t : ObjRef) (buf : Option ObjRef) :
    NR JBootQ.σ1 ∧ Route3 false (88 : Data) [] (.threadCap t) [] ∧
      ((.error SyscallError.truncatedMessage, JBootQ.σ1) : Except SyscallError Fl4InvocationV × State Unit) ∈
        ((fl4DecodeInvocationV (Z := Unit) false (88 : Data) [] ci sl (.threadCap t) [] buf).run JBootQ.σ1).1 := by
  have h88 : dataToNat (88 : Data) = fl4SetEptRootLabel := by decide
  refine ⟨VirtWit10.nr_σ1Q, ⟨Bool.false_ne_true, h88⟩, ?_⟩
  unfold fl4DecodeInvocationV
  dsimp only
  rw [if_pos ⟨Bool.false_ne_true, h88⟩]
  unfold NonDetE.liftME decodeSetEptRoot
  simp [NonDetE.throwError, ExceptT.run_bind]

/-- **The closing theorem at the root-thread state**: every run of the extended step from `JBootQ.σ1` is `NR` (the
state has `NR`, so the boot facts of `p3x_x86` are the ones `NR` is built from), under the witness platform
agreement `virtKind = none`. -/
theorem wit_run_boot (hag : VirtWit10.WitAgree) {onCore remoteCur : ObjRef → Bool} {rep : Bool} {σ' : State Unit}
    (h : RunVF onCore remoteCur rep JBootQ.σ1 σ') : NR σ' :=
  runVF_nr (VirtWit10.hvk_iff_agree_w.2 hag) h VirtWit10.nr_σ1Q

end

end Fl4Proofs.P3.VirtP3xX86

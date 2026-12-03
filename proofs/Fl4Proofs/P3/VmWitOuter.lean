/-
P3 (line mmuAD witness): **`VEAnyX.outerS3` applies at the VM witness** `ww` / `σw` (P3/VmWit*), for the system call
entries that invoke the SchedControl cap (`SysCall`) and the Untyped cap (`SysNBSendWait`): every platform argument of
`outerS3` is instantiated at the witness platform (`wst`, `warV`, `wAR`, `ipiMR`) except the named premises below,
which are properties of opaque `Fl4Spec` constants, not of the arch.

* `warV_*`: the arch-side arguments at `warV` (`warI1` with the platform's `virtualization` code and VMX capability
  words): `ARIface`, `ZvVirtAgree` (under [P] `virtKind`), `ZvSyncKeep`, `CapAgree`, `PortInValMR` (`OpaqueWK.pin`),
  `MRKeepD` at `wAR` and at `ipiMR`, `MachPlat` / `MRKeep` at `ipiMR`, `PPPlatA`, `IrqPlatA`, `TimeAgree`
  (`OpaqueWK`), `ArchRefines`; the store's `StoreExt` (`wst_ext`). Each is the one `JBootIoa.u34_w0I1` proves at
  `warI1` (the two arches agree on every operation these read).
* **`outer_schedControl`**, **`outer_untyped`**: `outerS3`'s conclusion at the witness for the two entries.

Named premises: [P] `OpaqueWK` (one domain, `maxTicksToUs`, the kernel WCET and timer unit, the period bound,
`setDeadlineImpl` determinism, a port-read value), [P] `virtKind = .vmx ∨ virtKind = .svm`, [P]
`retypeFanOutLimit = 256`, [P] `resetChunkBits = 16`, [P] `FpuImplDet`, [P] `FpuWriteDet` (all opaque `Fl4Spec`
constants; none mentions the arch).
No sorry. New module; no existing statement changed.
-/
import Fl4Proofs.P3.VmWitS3
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.JBootQ.VWit
open Fl4Proofs.P3.JBoot
open fl4_core Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.Sched Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
  Fl4Proofs.P2.Wit Classical

noncomputable section

theorem warV_arIface : ARIface warV wAR :=
  ⟨⟨fun _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ => (WP.spec_ok _).2 trivial,
      fun _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ => (WP.spec_ok _).2 trivial,
      fun _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ => (WP.spec_ok _).2 trivial,
      fun _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ => (WP.spec_ok _).2 trivial,
      fun _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ => (WP.spec_ok _).2 trivial⟩,
    fun _ _ _ _ _ => trivial⟩

theorem warV_virtAgree (hk : virtKind = .vmx ∨ virtKind = .svm) : ZvVirtAgree warV := by
  intro _
  refine ⟨⟨BitVec.ofNat 64 virtKind.code⟩, rfl, ?_⟩
  rcases hk with h | h <;> rw [h] <;> decide

theorem warV_syncKeep : ZvSyncKeep warV wAR := fun _ _ _ _ _ => (WP.spec_ok _).2 trivial

theorem warV_capAgree (a : MachineState) : VirtSanEq.CapAgree warV a := fun _ => rfl

theorem warV_portIn (O : OpaqueWK) : PortInValMR warV ipiMR := by
  intro a a' p z v hv σ _
  have e : (ok (pinF p z, a) : Result (U64 × Fl4Spec.MachineState)) = ok (v, a') := hv
  have ev : pinF p z = v := (Prod.mk.inj (ok_inj e)).1
  rw [← ev]
  exact pinF_ok O.pin p z σ

theorem warV_mrKeepD {C : Type} (AR : MachineState → C → Prop) : MRKeepD warV AR :=
  ⟨fun a _ _ h => (WP.spec_ok _).2 h, fun a _ _ h => (WP.spec_ok _).2 h,
    fun a _ _ h => (WP.spec_ok _).2 h, fun a _ _ h => (WP.spec_ok _).2 h, fun a _ _ h => (WP.spec_ok _).2 h,
    fun a _ _ h => (WP.spec_ok _).2 h, fun a _ _ h => (WP.spec_ok _).2 h, fun a _ h => (WP.spec_ok _).2 h,
    fun a _ _ h => (WP.spec_ok _).2 h, fun a _ _ _ h => (WP.spec_ok _).2 h,
    fun a _ _ _ h => (WP.spec_ok _).2 h, fun a _ _ h => (WP.spec_ok _).2 h, fun a _ _ h => (WP.spec_ok _).2 h,
    fun a _ _ _ h => (WP.spec_ok _).2 h, fun a _ _ _ _ h => (WP.spec_ok _).2 h,
    fun a _ _ h => (WP.spec_ok _).2 h,
    fun a _ _ _ _ _ _ _ _ _ _ h => (WP.spec_ok _).2 h, fun a _ _ _ _ _ _ _ _ h => (WP.spec_ok _).2 h,
    fun a _ _ _ h => (WP.spec_ok _).2 h⟩

theorem warV_machPlat : MachPlat warV ipiMR :=
  MachPlatF.toT ⟨modelArch_machPlatF.now, modelArch_machPlatF.irqPending, modelArch_machPlatF.take,
    modelArch_machPlatF.mask1, modelArch_machPlatF.mask0, modelArch_machPlatF.ack, modelArch_machPlatF.frame⟩
    modelArch_ipiF

theorem warV_ppPlatA : PPPlatA warV wAR := ⟨fun _ _ _ => (WP.spec_ok _).2 trivial, warV_mb⟩

theorem warV_irqPlatA : IrqPlatA warV wAR :=
  ⟨fun _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ => (WP.spec_ok _).2 trivial⟩

theorem warV_timeAgree (O : OpaqueWK) : TimeAgree warV where
  maxPeriod a := warI1_max_periodK O a
  usToTicks _ _ _ := (WP.spec_ok _).2 rfl
  kernelWcet _ := (WP.spec_ok _).2 rfl
  wcetUs := O.wcet
  timerUnit := O.unit

theorem warV_archRefines : Vs.ArchRefines warV wAR :=
  ⟨fun _ _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ _ => (WP.spec_ok _).2 trivial, fun _ _ _ _ _ => (WP.spec_ok _).2 trivial,
    fun _ _ _ _ => (WP.spec_ok _).2 trivial⟩

/-- **`outerS3` at the witness, the SchedControl invocation** (module docstring's premises). -/
theorem outer_schedControl (O : OpaqueWK) (hk : virtKind = .vmx ∨ virtKind = .svm)
    (hfan : retypeFanOutLimit = 256#64) (hrcb : resetChunkBits = 16) (hFpu : Sched.FpuImplDet)
    (hFW : FpuWriteDet) :
    (S3Ev.sys (A := MachineState) fl4_abi.syscall.SysCall .sysCall).run wst warV ww σw.machineState ⦃ r =>
      ∃ σ', S3Ev.Out wst (S3Ev.sys (A := MachineState) fl4_abi.syscall.SysCall .sysCall) ww σw σ' ∧
        VEAnyX (L := wL) warV wAR r.1 r.2 σ' ⦄ :=
  VEAnyX.outerS3 (MR := ipiMR) warV_arIface warV_total (warV_virtAgree hk) warV_syncKeep warV_capAgree
    (warV_portIn O) (warV_mrKeepD _) (warV_mrKeepD _) O.nd warV_machPlat (warV_mrKeepD _).toK warV_ppPlatA
    warV_irqPlatA (fun a => (warV_timeAgree O).mrt a) warV_mb O.max (fun _ _ => (WP.spec_ok _).2 rfl) warV_virt
    hfan hrcb (warV_timeAgree O) warV_archRefines O.dl hFpu hFW wst_ext (veAnyX_ww hk _) _
    (witness_schedControl hk O.nd).2

/-- **`outerS3` at the witness, the Untyped invocation** (module docstring's premises). -/
theorem outer_untyped (O : OpaqueWK) (hk : virtKind = .vmx ∨ virtKind = .svm)
    (hfan : retypeFanOutLimit = 256#64) (hrcb : resetChunkBits = 16) (hFpu : Sched.FpuImplDet)
    (hFW : FpuWriteDet) :
    (S3Ev.sys (A := MachineState) fl4_abi.syscall.SysNBSendWait .sysNBSendWait).run wst warV ww σw.machineState ⦃ r =>
      ∃ σ', S3Ev.Out wst (S3Ev.sys (A := MachineState) fl4_abi.syscall.SysNBSendWait .sysNBSendWait) ww σw σ' ∧
        VEAnyX (L := wL) warV wAR r.1 r.2 σ' ⦄ :=
  VEAnyX.outerS3 (MR := ipiMR) warV_arIface warV_total (warV_virtAgree hk) warV_syncKeep warV_capAgree
    (warV_portIn O) (warV_mrKeepD _) (warV_mrKeepD _) O.nd warV_machPlat (warV_mrKeepD _).toK warV_ppPlatA
    warV_irqPlatA (fun a => (warV_timeAgree O).mrt a) warV_mb O.max (fun _ _ => (WP.spec_ok _).2 rfl) warV_virt
    hfan hrcb (warV_timeAgree O) warV_archRefines O.dl hFpu hFW wst_ext (veAnyX_ww hk _) _
    (witness_untyped hk O.nd).2

end

end Fl4Proofs.P3.JBootQ.VWit

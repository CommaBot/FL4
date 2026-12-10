import Fl4SpecA64.Ext.Entry
import Fl4SpecA64.Ext.ARMVCPURun
/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **the bound-VCPU guest trap entries**, the entries of a thread
bound to a VCPU that is *not* inside an `ARMVCPURun` (`crates/fl4-kernel-aarch64/src/entry.rs` `fl4_entry`, `v != 0`):

* `fl4VcpuFaultBody hsr` is FL4 `syscall::handle_vcpu_fault` before `finish`: `budget_ok`; `FaultIP := NextIP`
  (`fl4VcpuFaultIP`, the register write of FL4 `handle_vcpu_fault`); l4v's `handleHypervisorFault` **unmodified**.
  Scope [S]: `hsr ≠ 0x2000000` (`UNKNOWN_FAULT`: l4v delivers a user exception for EC = 0, FL4 delivers a `VCPUFault`;
  `handleHypervisorFault_vcpu` is the reduction under the guard; the deviation is documented in DESIGN.md §9).
* `fl4VgicMaint eisr` is FL4 `vcpu::handle_vgic_maintenance`: l4v's `vgicMaintenance` reads the GIC's EISR0/1 and MISR and
  rewrites the list register (clearing `EOIIRQEN`); FL4's entry hands the pending-EOI bits `eisr` in and delivers the
  fault with index `ctz eisr` (or none when `eisr = 0`), writing no list register. Guards, as FL4's: the current
  thread is bound to a VCPU, schedulable and in no ready queue. Scope [S]: `eisr ≠ 0` at the decode site
  (the transfer of `vgicMaintenance none` is not proved, `FaultOKA`).
* `fl4VppiEvent irq` is FL4 `vcpu::handle_vppi_event`: the same guards, the vTimer's `VPPI_MASKED` bit for the timer INTID
  (27), `mask_irq`, and the `VPPIEvent` fault. l4v's `armCurrentVcpu = some (_, true)` is FL4's "bound VCPU".

The two interrupt entries run under `fl4AcceptedIrqBody` (time stamp, `check_budget`, service), as `kOpA (.interrupt …)`.
New module.
-/
namespace Fl4SpecA64

open Fl4Spec
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- FL4 `handle_vcpu_fault`'s `FAULT_IP := NEXT_IP` register write. -/
def fl4VcpuFaultIP (thread : ObjRef) : SMonad Z Unit :=
  asUser thread (NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister n))

/-- FL4 `syscall::handle_vcpu_fault` before `finish`, at the spec's hypervisor fault of the low 32 bits of `hsr`. -/
def fl4VcpuFaultBody (hsr : Word) : SMonad Z Unit := do
  let proceed ← fl4BudgetOk
  NonDet.when proceed <| do
    let ct ← NonDet.gets fun s : State Z => s.curThread
    fl4VcpuFaultIP ct
    handleHypervisorFault ct (.armVCPUFault (ucast 32 hsr))

/-- Under the [S] guard `hsr₃₂ ≠ UNKNOWN_FAULT`, l4v's `handleHypervisorFault` is the plain `VCPUFault` delivery. -/
theorem handleHypervisorFault_vcpu (t : Word) (h : Word32) (hne : h ≠ 0x2000000) :
    handleHypervisorFault (Z := Z) t (.armVCPUFault h) = handleFault t (.archFault (.vcpuFault (ucast 64 h))) := by
  simp only [handleHypervisorFault, if_neg hne]

/-- The budget gate, the `FaultIP` write and the delivery of a fault `f` (the body of FL4 `handle_vcpu_fault` for the
fault it delivers). -/
def fl4BudgetVcpuFault (f : Fault) : SMonad Z Unit := do
  let proceed ← fl4BudgetOk
  NonDet.when proceed <| do
    let ct ← NonDet.gets fun s : State Z => s.curThread
    fl4VcpuFaultIP ct
    handleFault ct f

/-- The guarded body: `fl4VcpuFaultBody` is `fl4BudgetVcpuFault` of the plain `VCPUFault`. -/
theorem fl4VcpuFaultBody_eq (hsr : Word) (hne : (ucast 32 hsr : Word32) ≠ 0x2000000) :
    fl4VcpuFaultBody (Z := Z) hsr =
      fl4BudgetVcpuFault (.archFault (.vcpuFault (ucast 64 (ucast 32 hsr : Word32)))) := by
  unfold fl4VcpuFaultBody fl4BudgetVcpuFault
  simp only [handleHypervisorFault_vcpu _ _ hne]

/-- The guards of FL4's bound-VCPU interrupt entries: bound to a VCPU, in no ready queue, schedulable. -/
def fl4BoundSchedGuard (ct : ObjRef) : SMonad Z (Option ObjRef × Bool) := do
  let v ← archThreadGet ArchTcb.tcbVcpu ct
  let dom ← threadGet Tcb.tcbDomain ct
  let prio ← threadGet Tcb.tcbPriority ct
  let queue ← getTcbQueue dom prio
  let sch ← NonDet.gets (schedulable ct)
  pure (v, decide (v ≠ none ∧ ct ∉ queue) && sch)

/-- **`vcpu::handle_vgic_maintenance`** (module docstring). -/
def fl4VgicMaint (eisr : Word) : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let g ← fl4BoundSchedGuard ct
  NonDet.when g.2 <|
    handleFault ct (.archFault (.vgicMaintenance
      (if eisr ≠ 0 then some (BitVec.ofNat 64 (wordCtz eisr)) else none)))

/-- **`vcpu::handle_vppi_event`** (module docstring). -/
def fl4VppiEvent (irq : Word) : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  let g ← fl4BoundSchedGuard ct
  NonDet.when g.2 <| do
    match g.1 with
    | some vc => NonDet.when (irq = 27) do -- `irq::TIMER_ID`
        let v ← getVcpu vc
        setVcpu vc { v with vcpuVppiMasked := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true }
    | none => pure ()
    doMachineOp (maskInterrupt true (ucast irqLen irq))
    handleFault ct (.archFault (.vppiEvent (ucast irqLen irq)))

/-- The spec entry bodies of the three entries (`kOpA (.guest _ op)`), before `finish`. -/
def fl4VgicEntryBody (eisr : Word) : SMonad Z Unit := fl4AcceptedIrqBody (fl4VgicMaint eisr)

/-- As `fl4VgicEntryBody`, for the vPPI entry. -/
def fl4VppiEntryBody (irq : Word) : SMonad Z Unit := fl4AcceptedIrqBody (fl4VppiEvent irq)

end

end

end Fl4SpecA64

/-
P4 (DESIGN.md §9), x86_64 confidentiality **W18 S5: the closed `SysVMEnter` entry, `witPair_vmEnter_closed_x`** (`ConfEntryVmEnterX`, over `ConfEntryVmEnterPreX`;
prefix `cewn_`), in the strong form of Waves 16–17 (`ConfEntryStrongX`).

At the pair `σ1` / `σ1h` (Rust stores `w1 ≠ w1h`), `handle_syscall SysVMEnter` returns `ok` in both worlds. The platform reports no virtualization, so FL4 treats it
as an unknown syscall: the event is `.unknownSyscall`, the `FaultIP` write, `updateTimeStamp; checkBudgetRestart; handleFault root` (handler `Null`) and the finish
skeleton, exactly the unknown-syscall body (`cewk_event_pair`). The statement is the conjunction of the input facts (`cews_In`: `PasRefined aagWX` of both worlds,
`ReadsEquivX`, `AffectsEquivX` at `lo`, `w1h ≠ w1`), the `∃` two Rust runs `ok` with `RJ`, and the `∀`-pair non-interference over every pair of spec outcomes.
**Scope: the no-VCPU / non-virtualized fallback path (`virtualization = 0`); no guest VM is entered and the VM-entry arm (`vcpu.enter`) is not covered.**
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf` (as `witPair_unknown_closed_x`). No [J]/[W]/[S], no IRQ-oracle
premise. New module.
-/
import Fl4Proofs.P4.ConfEntryVmEnterPreX
import Fl4Proofs.P4.ConfEntryStrongX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000

/-- The `∀`-pair of the `SysVMEnter` entry: any two event-stage outcomes at the two worlds. -/
theorem cewn_all (O : JBoot.OpaqueWK)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit), KEvSpec (.sysU fl4_abi.syscall.SysVMEnter) true ev₁ →
      KEvSpec (.sysU fl4_abi.syscall.SysVMEnter) true ev₂ → EvOut true ev₁ JBootQ.σ1 σ₁' → EvOut true ev₂ σ1h σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) := by
  intro ev₁ ev₂ σ₁' σ₂' hk₁ hk₂ ho₁ ho₂
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨m₁, rfl⟩ : ∃ m, ev₁ = .unknownSyscall m := by cases hk₁; exact ⟨_, rfl⟩
  obtain ⟨m₂, rfl⟩ : ∃ m, ev₂ = .unknownSyscall m := by cases hk₂; exact ⟨_, rfl⟩
  obtain ⟨w, hw, ho₁'⟩ := ho₁
  obtain ⟨w', hw', ho₂'⟩ := ho₂
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewu_R cewu_E_σ1 w hw w' hw'
  exact cewv_pair_conf2 hnd (cewk_event_pair hnd m₁ m₂) hRw ⟨hEw, hSuf w hw⟩ xExt ((), σ₁') ho₁' ((), σ₂') ho₂'

/-- **The closed `SysVMEnter` entry (no-VCPU fallback)** (module docstring). -/
theorem witPair_vmEnter_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysVMEnter = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysVMEnter = ok r₂ ∧
      KEvSpec (.sysU fl4_abi.syscall.SysVMEnter) true ev₁ ∧ KEvSpec (.sysU fl4_abi.syscall.SysVMEnter) true ev₂ ∧
      EvOut true ev₁ JBootQ.σ1 σ₁' ∧ EvOut true ev₂ σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit), KEvSpec (.sysU fl4_abi.syscall.SysVMEnter) true ev₁ →
      KEvSpec (.sysU fl4_abi.syscall.SysVMEnter) true ev₂ → EvOut true ev₁ JBootQ.σ1 σ₁' → EvOut true ev₂ σ1h σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt)) := by
  obtain ⟨⟨r₁, ev₁, σ₁', hr₁, hk₁, ho₁, hj₁⟩, ⟨r₂, ev₂, σ₂', hr₂, hk₂, ho₂, hj₂⟩, -, -⟩ := w1_two_runs_vmEnter O hFpu hFW hCfg
  exact ⟨cews_in, ⟨r₁, r₂, ev₁, ev₂, σ₁', σ₂', hr₁, hr₂, hk₁, hk₂, ho₁, ho₂, hj₁, hj₂⟩, cewn_all O hSuf⟩

end

end Fl4Proofs.P4

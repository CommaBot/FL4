/-
P4 (DESIGN.md §9), x86_64 confidentiality **W17 S4a: the strong forms of the receiving-syscall closed theorems** (`ConfEntryStrongRecvX`, over `ConfEntryRecvPreX`; prefix `cews_`).

`witPair_{recvSys,recv,nbRecv,wait,nbWait}_closed_x` state `ReadsEquivX ∧ AffectsEquivX` of the two outputs of the two Rust runs only (an `∃`), and do not name the input facts. The `*_strong` forms add
* the **input conjunction** `cews_In`: `PasRefined aagWX` of both worlds `σ1`, `σ1h`, `ReadsEquivX`, `AffectsEquivX` (label `lo`) of the two inputs, and `w1h ≠ w1` (from `ConfEntryWitIrqX1`/`X0`, as `witPair_mid_closed_x`);
* the **`∀`-pair non-interference**: *every* pair of outputs of `fl4KernelEntrySyscall true (recvSysOf bl cr)` at the two worlds is `ReadsEquivX ∧ AffectsEquivX` (`cews_recv_all`, the body of `witPair_recvSys_closed_x` with the outputs universally quantified).
The `∃` part is the old theorem's. Pure additive wrappers; no statement of an existing module changes.
Named premises: as `witPair_recvSys_closed_x` ([P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryRecvPreX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000

/-- The input facts of the `σ1`/`σ1h` pair. -/
def cews_In : Prop :=
  PasRefined aagWX σ1D ∧ PasRefined aagWX σ1hD ∧ ReadsEquivX aagWX σ1D σ1hD ∧ AffectsEquivX aagWX ExL.lo σ1D σ1hD ∧ w1h ≠ JBootQ.w1

theorem cews_in : cews_In := ⟨cewx1_refined, cewx1_refinedH, cewx_readsEq, cewx_affectsEq, w1h_ne⟩

/-- **The `∀`-pair for a receiving syscall** (the proof of `witPair_recvSys_closed_x` with the outputs quantified). -/
theorem cews_recv_all (O : JBoot.OpaqueWK) (bl cr : Bool)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) JBootQ.σ1).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) σ1h).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) := by
  rintro ⟨⟨⟩, a⟩ ha ⟨⟨⟩, b⟩ hb
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  unfold fl4KernelEntrySyscall at ha hb
  obtain ⟨y1, hy1, w, hw, ho₁⟩ := ha
  obtain ⟨y2, hy2, w', hw', ho₂⟩ := hb
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewu_R cewu_E_σ1 w hw w' hw'
  have hNw : cewz_NoEp w.2 := cewz_noEp_fip cewz_noEp_σ1 hw
  exact cewv_pair_conf2 (P := fun s => cewu_P s ∧ cewz_NoEp s) hnd (cewz_event_pair hnd bl cr) hRw
    ⟨⟨hEw, hSuf w hw⟩, hNw⟩ xExt ((), a) ho₁ ((), b) ho₂

/-- **`recvSys` strong.** -/
theorem witPair_recvSys_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (n : I64) (bl cr : Bool) (hn : RecvSys n bl cr)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState n = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState n = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) JBootQ.σ1).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true (recvSysOf bl cr) σ1h).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) := by
  obtain ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂, -⟩ := witPair_recvSys_closed_x O hFpu hFW hCfg n bl cr hn hSuf
  exact ⟨cews_in, ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂⟩, cews_recv_all O bl cr hSuf⟩

theorem witPair_recv_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysRecv = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysRecv = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysRecv JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysRecv σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysRecv JBootQ.σ1).1, ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysRecv σ1h).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :=
  witPair_recvSys_strong O hFpu hFW hCfg _ true true (Or.inl ⟨rfl, rfl, rfl⟩) hSuf

theorem witPair_nbRecv_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysNBRecv = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysNBRecv = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBRecv JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBRecv σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBRecv JBootQ.σ1).1, ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBRecv σ1h).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :=
  witPair_recvSys_strong O hFpu hFW hCfg _ false true (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hSuf

theorem witPair_wait_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysWait = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysWait = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysWait JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysWait σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysWait JBootQ.σ1).1, ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysWait σ1h).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :=
  witPair_recvSys_strong O hFpu hFW hCfg _ true false (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hSuf

theorem witPair_nbWait_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysNBWait = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysNBWait = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBWait JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBWait σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBWait JBootQ.σ1).1, ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBWait σ1h).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :=
  witPair_recvSys_strong O hFpu hFW hCfg _ false false (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hSuf

end

end Fl4Proofs.P4

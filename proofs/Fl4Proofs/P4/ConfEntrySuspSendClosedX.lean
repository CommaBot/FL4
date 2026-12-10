/-
P4 (DESIGN.md §9), x86_64 confidentiality **W26 Slot 5: the closed non-interference theorems for `SysSend` and `SysNBSend` with `TCBSuspend` on the root thread's own Thread cap** (`ConfEntrySuspSendClosedX`; prefix `sus_`).

**Scope.** At the flag-set pair `cwr_sf sus_c sus_m` / `cwr_shf sus_c sus_m` the performed invocation is the root thread suspending itself (`inactive`, `chooseNewThread`); the scheduling tail switches to the idle thread.
**The kernel writes no reply** (`SysSend`/`SysNBSend` have `calling = false`, and the thread is no longer `Restart` anyway): this is the W25 `witPair_suspend_call_closed_x` for the two send syscalls, not a path with a reply or a blocked-sender queue entry.
The proof is the W25 one: `ConfEntrySuspBodyX`/`ConfEntrySuspEventX` were generalised in place (Rule R: `sus_runG`, `sus_sysG`, `CwBodyFG`, `sus_*G`; every original declaration keeps its statement and is a one-line corollary).
The `'` versions also pin the budget branch (every spec outcome is `cwp_tail` run from the body's state).
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4` (the Rust runs) and the clock premise `hSuf`. No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntrySuspClosedX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- The shared statement of the two theorems, for any native syscall `n`/`c` of the send family. -/
def SusSendClosed (n : I64) (c : Syscall) : Prop :=
  (PasRefined aagWX (liftX (cwr_sf sus_c sus_m) xExt) ∧ PasRefined aagWX (liftX (cwr_shf sus_c sus_m) xExt) ∧
      ReadsEquivX aagWX (liftX (cwr_sf sus_c sus_m) xExt) (liftX (cwr_shf sus_c sus_m) xExt) ∧
      AffectsEquivX aagWX ExL.lo (liftX (cwr_sf sus_c sus_m) xExt) (liftX (cwr_shf sus_c sus_m) xExt) ∧
      cwr_whf sus_c64 sus_m64 ≠ cwr_wf sus_c64 sus_m64) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 (cwr_wf sus_c64 sus_m64) (cwr_sf sus_c sus_m).machineState n = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 (cwr_whf sus_c64 sus_m64) (cwr_shf sus_c sus_m).machineState n = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_sf sus_c sus_m)).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_shf sus_c sus_m)).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_sf sus_c sus_m)).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_shf sus_c sus_m)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt))

theorem sus_send_closedG (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (n : I64) (c : Syscall) (hc : c = .sysSend ∨ c = .sysNBSend) (hnat : NativeSys n c)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    SusSendClosed n c ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true c (cwr_sf sus_c sus_m)).1,
      ∃ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1, ∃ x1 ∈ (updateTimeStamp w.2).1,
        a ∈ (cwp_tail (cewu_post sus_xF x1.2)).1) := by
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  have hB : CwBodyFG c (fun σ => SusH σ sus_xF) (fun σ => cewu_post sus_xF σ) :=
    { res := fun σ h y hy => (sus_sysG c (Or.inr hc) h y).1 hy
      jR := (sus_body hnd).jR
      jts := (sus_body hnd).jts
      bR := (sus_body hnd).bR
      bB := (sus_body hnd).bB }
  have hkH : (cwr_sh sus_c sus_m).kheap rT.bv = some (.tcb (cwr_xr sus_c sus_m)) := scl_hkH _ _
  obtain ⟨r₁, σ₁', hr₁, hm₁, hj₁⟩ := cwr_run_of O hFpu hFW hCfg (cwr_reach_sf sus_c64 sus_m64)
    (by show JBootQ.σ1.curThread ≠ JBootQ.σ1.idleThread; exact σ1_nonIdle) (cwr_hcap_s sus_c sus_m)
    (x := cwr_xr sus_c sus_m) (cwr_hkr sus_c sus_m) rfl sus_lab_ne _ _ hnat (cwr_hfl_s sus_c64 sus_m64)
  obtain ⟨r₂, σ₂', hr₂, hm₂, hj₂⟩ := cwr_run_of O hFpu hFW hCfg (cwr_reach_hf sus_c64 sus_m64)
    (by show JBootQ.σ1.curThread ≠ JBootQ.σ1.idleThread; exact σ1_nonIdle) (cwr_hcap_h sus_c sus_m)
    (x := cwr_xr sus_c sus_m) hkH rfl sus_lab_ne _ _ hnat (cwr_hfl_h sus_c64 sus_m64)
  exact ⟨⟨cwr_inf sus_c sus_m |> fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, cwr_wfne sus_c64 sus_m64⟩,
    ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂⟩,
    sus_pair_allG hnd hB (cwr_Rf sus_c sus_m) (cwr_E sus_c sus_m) hSuf sus_J_fip⟩,
    sus_cwp_entryG hnd hB (cwr_E sus_c sus_m) hSuf sus_J_fip⟩

/-- **`SysSend` (blocking) with `TCBSuspend` on the root's own Thread cap at the flag-set pair: a closed 0-`[J]`, 0-`[S]` Rust-level two-run non-interference theorem** (module docstring: the performed invocation is the root thread suspending itself, the tail switches to the idle thread, **the kernel writes no reply**). -/
theorem witPair_suspend_send_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    SusSendClosed fl4_abi.syscall.SysSend .sysSend :=
  (sus_send_closedG O hFpu hFW hCfg _ _ (Or.inl rfl) (Or.inl ⟨false, true, false, Or.inl ⟨rfl, rfl, rfl, rfl⟩, rfl⟩) hSuf).1

/-- `witPair_suspend_send_closed_x` with the budget branch pinned. -/
theorem witPair_suspend_send_closed_x' (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    type_of% (witPair_suspend_send_closed_x O hFpu hFW hCfg hSuf) ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysSend (cwr_sf sus_c sus_m)).1,
      ∃ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1, ∃ x1 ∈ (updateTimeStamp w.2).1,
        a ∈ (cwp_tail (cewu_post sus_xF x1.2)).1) :=
  sus_send_closedG O hFpu hFW hCfg _ _ (Or.inl rfl) (Or.inl ⟨false, true, false, Or.inl ⟨rfl, rfl, rfl, rfl⟩, rfl⟩) hSuf

/-- **`SysNBSend` with `TCBSuspend` on the root's own Thread cap at the flag-set pair: a closed 0-`[J]`, 0-`[S]` Rust-level two-run non-interference theorem** (module docstring: the performed invocation is the root thread suspending itself, the tail switches to the idle thread, **the kernel writes no reply**). -/
theorem witPair_suspend_nbsend_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    SusSendClosed fl4_abi.syscall.SysNBSend .sysNBSend :=
  (sus_send_closedG O hFpu hFW hCfg _ _ (Or.inr rfl) (Or.inl ⟨false, false, false, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), rfl⟩) hSuf).1

/-- `witPair_suspend_nbsend_closed_x` with the budget branch pinned. -/
theorem witPair_suspend_nbsend_closed_x' (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    type_of% (witPair_suspend_nbsend_closed_x O hFpu hFW hCfg hSuf) ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSend (cwr_sf sus_c sus_m)).1,
      ∃ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1, ∃ x1 ∈ (updateTimeStamp w.2).1,
        a ∈ (cwp_tail (cewu_post sus_xF x1.2)).1) :=
  sus_send_closedG O hFpu hFW hCfg _ _ (Or.inr rfl) (Or.inl ⟨false, false, false, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), rfl⟩) hSuf

end

end Fl4Proofs.P4

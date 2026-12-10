/-
P4 (DESIGN.md §9), x86_64 confidentiality **W23 S2 (3/3): `SysCall` on the root's SC cap with `SchedContextConsumed`, the Rust-side closure** (`ConfEntryScCapCloseX`, over `ConfEntryScCapRunX`; prefix `cwr_`).

`witPair_scConsumed_call_of_pair`: the strong two-run form on the flag-set pair `cwr_sf scl_c scl_m` / `cwr_shf scl_c scl_m` (`cwr_wf` / `cwr_whf` on the Rust side):
the input conjunction (`PasRefined` of both, `ReadsEquivX`, `AffectsEquivX lo`, the two stores differ); `∃` two Rust runs that return `ok` and end at spec outcomes of `fl4KernelEntrySyscall` (`RJ`); and
**for all** pairs of spec outcomes `ReadsEquivX ∧ AffectsEquivX` — the last conjunct is the explicit hypothesis `hpair` (the spec-side all-pairs theorem), substituted at integration.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4` (the Rust runs); `hpair` is the spec-side theorem's conclusion. No [J]/[S]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryScCapRunX
import Fl4Proofs.P4.ConfEntryScCapLookX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- The `CAP` word of the SC-cap `Call` as a `U64`. -/
def scl_c64 : U64 := ⟨scl_c⟩
/-- The `MSG_INFO` word of the SC-cap `Call` as a `U64`. -/
def scl_m64 : U64 := ⟨scl_m⟩

theorem scl_c64_bv : scl_c64.bv = scl_c := rfl
theorem scl_m64_bv : scl_m64.bv = scl_m := rfl

theorem cwr_hcap_s (c m : Word) :
    ∀ p cref, capOpt ((cwr_sf c m).kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref := fun p cref => by
  show capOpt ((cwr_s0 c m).kheap p) cref = _
  rw [cwr_s0, rwSt_capOpt (cwr_hk2 c), cwr_s1, rwSt_capOpt cwr_hk1]

theorem cwr_hcap_h (c m : Word) :
    ∀ p cref, capOpt ((cwr_shf c m).kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref := fun p cref => by
  show capOpt ((cwr_sh c m).kheap p) cref = _
  rw [cwr_sh, rwSt_capOpt (cwr_hki c m), ← cwr_hcap_s c m p cref]
  rfl

theorem scl_lab_ne : (dataToMessageInfo ((cwr_xr scl_c scl_m).tcbArch.tcbContext.userRegs msg_info_register)).miLabel ≠
    (fl4_abi.label.TCBSetEPTRoot).bv := by
  rw [cwr_msg_reg, (scl_info).1]
  first | decide | (unfold fl4_abi.label.TCBSetEPTRoot; decide) | simp [fl4_abi.label.TCBSetEPTRoot]

/-- **`SysCall` (`SchedContextConsumed` on the root's SC cap) at the flag-set pair: the Rust side of a closed two-run non-interference theorem**; the spec-side all-pairs conclusion is `hpair` (module docstring). -/
theorem witPair_scConsumed_call_of_pair (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hpair : ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_sf scl_c scl_m)).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_shf scl_c scl_m)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :
    (PasRefined aagWX (liftX (cwr_sf scl_c scl_m) xExt) ∧ PasRefined aagWX (liftX (cwr_shf scl_c scl_m) xExt) ∧
      ReadsEquivX aagWX (liftX (cwr_sf scl_c scl_m) xExt) (liftX (cwr_shf scl_c scl_m) xExt) ∧
      AffectsEquivX aagWX ExL.lo (liftX (cwr_sf scl_c scl_m) xExt) (liftX (cwr_shf scl_c scl_m) xExt) ∧
      cwr_whf scl_c64 scl_m64 ≠ cwr_wf scl_c64 scl_m64) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 (cwr_wf scl_c64 scl_m64) (cwr_sf scl_c scl_m).machineState fl4_abi.syscall.SysCall = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 (cwr_whf scl_c64 scl_m64) (cwr_shf scl_c scl_m).machineState fl4_abi.syscall.SysCall = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_sf scl_c scl_m)).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_shf scl_c scl_m)).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_sf scl_c scl_m)).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_shf scl_c scl_m)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) := by
  have hnat : NativeSys fl4_abi.syscall.SysCall .sysCall :=
    Or.inl ⟨true, true, true, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩), rfl⟩
  obtain ⟨r₁, σ₁', hr₁, hm₁, hj₁⟩ := cwr_run_of O hFpu hFW hCfg (cwr_reach_sf scl_c64 scl_m64)
    (by show JBootQ.σ1.curThread ≠ JBootQ.σ1.idleThread; exact σ1_nonIdle) (cwr_hcap_s scl_c scl_m)
    (x := cwr_xr scl_c scl_m) (cwr_hkr scl_c scl_m) rfl scl_lab_ne _ _ hnat (cwr_hfl_s scl_c64 scl_m64)
  obtain ⟨r₂, σ₂', hr₂, hm₂, hj₂⟩ := cwr_run_of O hFpu hFW hCfg (cwr_reach_hf scl_c64 scl_m64)
    (by show JBootQ.σ1.curThread ≠ JBootQ.σ1.idleThread; exact σ1_nonIdle) (cwr_hcap_h scl_c scl_m)
    (x := cwr_xr scl_c scl_m) (scl_hkH scl_c scl_m) rfl scl_lab_ne _ _ hnat (cwr_hfl_h scl_c64 scl_m64)
  exact ⟨cwr_inf scl_c scl_m |> fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, cwr_wfne scl_c64 scl_m64⟩,
    ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂⟩, hpair⟩

end

end Fl4Proofs.P4

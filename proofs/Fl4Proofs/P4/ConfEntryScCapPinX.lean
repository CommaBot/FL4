/-
P4 (DESIGN.md §9), x86_64 confidentiality **W24: the budget branch of `SysCall` is pinned in the statement** (`ConfEntryScCapPinX`; prefix `cwp_`).

`cwx_run_mem` (`ConfEntryScCapEventX`) leaves `fl4HandleEvent` of `SysCall` as a disjunction: `checkBudgetRestart` true runs the body (`B`), false skips it. `witPair_scConsumed_call_closed_x` (W23) and the 16 earlier `Call`/`Send` closed
theorems never state which branch is taken: their proofs discard the false branch internally (`cewu_stepBR`: under `cewx4_Suf`, `checkBudgetRestart` returns `true`), so the statements are silent.
Here that fact is exposed. `cwp_refl`: `cewx2_R` is reflexive; `cwp_event_eq`: under `hSuf` and `cewu_E` **every** outcome of `fl4HandleEvent` (`SysCall`) is `(ok (), B x1.2)` for the clock-read state `x1`;
`cwp_entry`: every outcome of `fl4KernelEntrySyscall` is the scheduling tail `cwp_tail` run from `B x1.2`; `witPair_scConsumed_call_closed_x'` is the W23 theorem together with that statement, for the SC-cap body `scb_out σ cwr_xF rootScV 0`.
Named premises: [P] those of `witPair_scConsumed_call_closed_x` (`OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf`). No [J]/[W]/[S]. New module; the original theorem is unchanged.
-/
import Fl4Proofs.P4.ConfEntryScCapClosedX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

theorem cwp_refl (s : State Unit) : cewx2_R s s := by
  by_cases h : ∃ tc, s.kheap idT.bv = some (.tcb tc)
  · obtain ⟨tc, h⟩ := h
    have hk : cewx2_arch tc.tcbArch s.kheap = s.kheap := by
      unfold cewx2_arch
      rw [h]
      exact Function.update_eq_self_iff.2 (by rw [h])
    refine ⟨tc.tcbArch, s.machineState.machineStateRest, ?_⟩
    unfold cewx2_Ψ
    rw [hk]
  · refine ⟨rootTcbV.tcbArch, s.machineState.machineStateRest, ?_⟩
    have hk : cewx2_arch rootTcbV.tcbArch s.kheap = s.kheap := by
      unfold cewx2_arch
      split
      · rename_i tc h'; exact absurd ⟨tc, h'⟩ h
      · rfl
    unfold cewx2_Ψ
    rw [hk]

/-- The scheduling tail of `fl4CallKernel`. -/
def cwp_tail : SMonad Unit Unit := do fl4Awaken; schedule; activateThread

/-- **Under `hSuf` every outcome of the `SysCall` event is the body's outcome** `B x1.2` (the false branch of `cwx_run_mem` is impossible). -/
theorem cwp_event_eqG {c : Syscall} {J : State Unit → Prop} {B : State Unit → State Unit} (hnd : numDomains = 1) (hB : CwBodyG c J B) {s : State Unit}
    (hJ : J s) (hE : cewu_E s) (hSuf : ∀ x ∈ (updateTimeStamp s).1, cewx4_Suf x.2)
    {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, x = (Except.ok (), B x1.2) := by
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := cwx_run_memG hnd hB hJ hx
  refine ⟨x1, hx1, ?_⟩
  rcases hxx with ⟨-, e2, ex⟩ | ⟨hf, -⟩
  · rw [ex, e2]
  · exfalso
    obtain ⟨-, -, hr, -⟩ := cewu_stepBR hnd x1.2 x1.2 (cwp_refl _) ⟨cewu_E_ts hnd hE x1 hx1, hSuf x1 hx1⟩ x2 hx2 x2 hx2
    rw [hf] at hr
    exact absurd hr (by decide)

theorem cwp_event_eq {J : State Unit → Prop} {B : State Unit → State Unit} (hnd : numDomains = 1) (hB : CwBody J B) {s : State Unit}
    (hJ : J s) (hE : cewu_E s) (hSuf : ∀ x ∈ (updateTimeStamp s).1, cewx4_Suf x.2)
    {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, x = (Except.ok (), B x1.2) :=
  cwp_event_eqG hnd hB hJ hE hSuf hx

/-- **Every outcome of `SysCall`** (`FaultIP` write, clock read, the body `B`, the scheduling tail). -/
theorem cwp_entryG {c : Syscall} {J : State Unit → Prop} {B : State Unit → State Unit} (hnd : numDomains = 1) (hB : CwBodyG c J B) {s : State Unit}
    (hE : cewu_E s)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2)
    (hJ : ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, J w.2):
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true c s).1,
      ∃ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∃ x1 ∈ (updateTimeStamp w.2).1, a ∈ (cwp_tail (B x1.2)).1 := by
  intro a ha
  unfold fl4KernelEntrySyscall at ha
  obtain ⟨y1, hy1, w, hw, ha⟩ := ha
  obtain rfl := Set.mem_singleton_iff.1 hy1
  unfold fl4CallKernel at ha
  obtain ⟨y, hy, ha⟩ := ha
  obtain ⟨x1, hx1, rfl⟩ := cwp_event_eqG hnd hB (hJ w hw) (cewk_fip_pair (cwp_refl s) hE w hw w hw).2 (hSuf w hw) hy
  exact ⟨w, hw, x1, hx1, ha⟩

theorem cwp_entry {J : State Unit → Prop} {B : State Unit → State Unit} (hnd : numDomains = 1) (hB : CwBody J B) {s : State Unit}
    (hE : cewu_E s)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2)
    (hJ : ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, J w.2):
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall s).1,
      ∃ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∃ x1 ∈ (updateTimeStamp w.2).1, a ∈ (cwp_tail (B x1.2)).1 :=
  cwp_entryG hnd hB hE hSuf hJ

theorem witPair_scConsumed_call_closed_x' (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    type_of% (witPair_scConsumed_call_closed_x O hFpu hFW hCfg hSuf) ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_sf scl_c scl_m)).1,
      ∃ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1, ∃ x1 ∈ (updateTimeStamp w.2).1,
        a ∈ (cwp_tail (scb_out x1.2 cwr_xF rootScV 0)).1) := by
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  refine ⟨witPair_scConsumed_call_closed_x O hFpu hFW hCfg hSuf, ?_⟩
  exact cwp_entry hnd (cwr_body hnd) (cwr_E scl_c scl_m) hSuf (fun _ hw => cwr_J_fip cwr_H0 _ hw)

end

end Fl4Proofs.P4

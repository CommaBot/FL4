/-
P4 (DESIGN.md §9), x86_64 confidentiality **W14 S4: the Rust runs of the `SysYield` entry at the witness pair** (`ConfEntryYieldRunX`, over `ConfEntryFaultPreX`;
prefix `cey_`; twin of `unk_run_of` / `w1_two_runs_unk`).

At the two reachable Rust stores `w1 ≠ w1h` (spec `σ1 ≠ σ1h`, the current thread is the root `rT ≠ idle`), `handle_syscall` at `SysYield` (clause `hSys` of
`kernel_entry_reachU45nv`, `NativeSys` by `.sysYield`) returns `ok` and ends at a spec outcome of `fl4KernelEntrySyscall true .sysYield`, related by `RJ`.
* `cey_noInv`, `cey_noMid`: `SysYield` is no invoking and no mid syscall, so the per-entry dispatch premise `KDispHypsKVU44` holds vacuously (`cey_kdisp`).
* `cey_w1h_hfl`: the `TRAP_SYSCALLS` fact at `w1h` (the idle TCB's `FAULT_IP` word is not the root's flags word).
* `yield_run_of`, `w1_two_runs_yield`: the run at any `JReachU40` world, and the two distinct runs.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`. No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryFaultPreX
import Fl4Proofs.P3.JBootQ1Hfl

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000

theorem cey_noInv {call bl don : Bool} : ¬ InvSys fl4_abi.syscall.SysYield call bl don := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> revert h <;>
    first
    | (simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall]; done)
    | (simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall]; decide)
    | decide

theorem cey_noMid {c : Fl4Spec.Syscall} {rg : U64} {sr : Fl4Spec.Register} {cr : Bool} :
    ¬ MidSysR fl4_abi.syscall.SysYield c rg sr cr := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> revert h <;>
    first
    | (simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait]; done)
    | (simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait]; decide)
    | decide

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}

/-- **The per-entry dispatch premise at `SysYield`** (vacuous). -/
theorem cey_kdisp {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs D : Set U64} {s : S} {a : A}
    {σ : Fl4Spec.State Unit} {c : Fl4Spec.Syscall} :
    KDispHypsKVU44 (L := L) arI AR Z H Cs D s a σ fl4_abi.syscall.SysYield c :=
  ⟨fun _ _ _ _ _ hi => (cey_noInv hi).elim, fun _ _ _ _ _ hm => (cey_noMid hm).elim⟩

end

theorem cey_regA_idT : (Endp.regA idT layout.reg.FAULT_IP).val = 18446744071562072456 := by
  unfold Endp.regA layout.tcb.REGS layout.reg.FAULT_IP; rfl

theorem cey_regA_rT : (Endp.regA rT layout.reg.FAULT_IP).val = 18446744071562101128 := by
  unfold Endp.regA layout.tcb.REGS layout.reg.FAULT_IP; rfl

/-- **`hfl` at `w1h`** (`w1_hfl` with the idle TCB's `FAULT_IP` word written first). -/
theorem cey_w1h_hfl : ∀ ct v, sched.cur_thread wst w1h = ok ct →
    obj.Tcb.flags wst ct (wL.wr w1h (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄ := by
  intro ct v h
  obtain ⟨V, J⟩ := w1h_jAtZ σ1h.machineState
  obtain ⟨hc, -⟩ := J.curEq h
  have hct : ct = rT := P1.eq_of_bv (by
    rw [← hc]; exact σ1_cur)
  subst hct
  have h1 : widx (Endp.regA rT layout.reg.FAULT_IP) ≠ widx (tFlagsWA rT) := by
    intro e
    have := congrArg Fin.val e
    simp only [widx, cey_regA_rT, Fl4Proofs.P3.JBootQ.tfl_val] at this
    omega
  have h2 : widx (Endp.regA idT layout.reg.FAULT_IP) ≠ widx (tFlagsWA rT) := by
    intro e
    have := congrArg Fin.val e
    simp only [widx, cey_regA_idT, Fl4Proofs.P3.JBootQ.tfl_val] at this
    omega
  have hm : wL.mem (wL.wr w1h (Endp.regA rT layout.reg.FAULT_IP) v) (tFlagsWA rT) =
      wL.mem (wL.wr JBootQ.w1 (Endp.regA rT layout.reg.FAULT_IP) v) (tFlagsWA rT) := by
    show Function.update w1h.w (widx (Endp.regA rT layout.reg.FAULT_IP)) v (widx (tFlagsWA rT)) =
      Function.update JBootQ.w1.w (widx (Endp.regA rT layout.reg.FAULT_IP)) v (widx (tFlagsWA rT))
    rw [Function.update_of_ne h1.symm, Function.update_of_ne h1.symm]
    show Function.update JBootQ.w1.w (widx (Endp.regA idT layout.reg.FAULT_IP)) _ (widx (tFlagsWA rT)) = _
    rw [Function.update_of_ne h2.symm]
  have := w1_hfl rT v cur_w1
  rw [flags_eq (L := wL), WP.spec_ok] at this ⊢
  rwa [hm]

/-- **A Rust run of the `SysYield` entry** at any `JReachU40` world of the witness platform. -/
theorem yield_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread)
    (hfl : ∀ ct v, sched.cur_thread wst s = ok ct → obj.Tcb.flags wst ct (wL.wr s (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄) :
    ∃ r σ', syscall.handle_syscall wst JBoot.warI1 s σ.machineState fl4_abi.syscall.SysYield = ok r ∧
      ((), σ') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysYield σ).1 ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, σ', hm, hrj, -⟩ := outOf_spec (hSys fl4_abi.syscall.SysYield .sysYield hct (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hfl
    (fun _ _ _ _ _ _ _ _ _ _ => cey_kdisp))
  exact ⟨r, σ', hr, hm, hrj⟩

/-- **The two distinct runs of the `SysYield` entry.** -/
theorem w1_two_runs_yield (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4) :
    (∃ r σ', syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysYield = ok r ∧
      ((), σ') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysYield JBootQ.σ1).1 ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    (∃ r σ', syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysYield = ok r ∧
      ((), σ') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysYield σ1h).1 ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    w1h ≠ JBootQ.w1 ∧ σ1h ≠ JBootQ.σ1 :=
  ⟨yield_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle w1_hfl,
   yield_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle cey_w1h_hfl, w1h_ne, σ1h_ne⟩

end

end Fl4Proofs.P4

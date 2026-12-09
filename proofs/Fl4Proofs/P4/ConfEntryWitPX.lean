/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 W1: two distinct Rust stores at `JReachU36I`** (`ConfEntryWitPX`).

The root-thread witness `JBootQ.w1` / `σ1` (`P3/JBootQ1U40`: `virtKind = .none` platform `wst` / `warI1` / `wAR` / `ipiMR`, running root TCB `rT`, idle TCB
`idT`) has a second, **different** reachable state `w1h` / `σ1h`: the store with the idle TCB's `FAULT_IP` word written (`σ1h = faultIPSt σ1 idT.bv idleTcbV`,
the spec's `fl4SyscallFaultIP` outcome at the idle thread). The idle thread is the hidden object of the W2 policy (`lo = rT`, `hi = idle`).
* spec side: every field of `JReachU3`'s start rule at `σ1h` from `σ1`'s by the FaultIP-write frame lemmas (`sinvWR_fip` with `t := idle`,
  `capAt_updTcb`, `fip_gpmOut`, `faultIP_devRange`, `fip_view`); `σ1h ≠ σ1` (the idle TCB's `FAULT_IP` register differs);
* Rust side: `JAtZ.regWrJ` at `idT ∈ Z.T` (`fip_pre`'s proof at the idle thread).
Named premises: none beyond `JBootQ1U40`'s ([P] `OpaqueWK`). No [J]/[W].
-/
import Fl4Proofs.P3.JBootQ1U40
import Fl4Proofs.P3.JBootQ1Disp
import Fl4Proofs.P3.SpecInvG4f
import Fl4Proofs.P3.SpecInvDvP
import Fl4Proofs.P3.SpecInvIrqStS
import Fl4Proofs.P3.XTopJointKEntryEv4
import Fl4Proofs.P4.ConfEntryBaseX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- **The hidden world's spec state**: `JBootQ.σ1` after the FaultIP write of the idle thread. -/
def σ1h : State Unit := faultIPSt JBootQ.σ1 idT.bv idleTcbV

theorem σ1h_mem : ((), σ1h) ∈ (fl4SyscallFaultIP (Z := Unit) idT.bv JBootQ.σ1).1 := by
  rw [fl4SyscallFaultIP_eq σ1_idleTcb]; exact Set.mem_singleton _

theorem σ1h_kheap : σ1h.kheap = Function.update JBootQ.σ1.kheap idT.bv (some (.tcb (setReg idleTcbV .faultIP
    (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)))) := rfl

theorem σ1h_capAt : ∀ sl, SInvU.capAt σ1h sl = SInvU.capAt JBootQ.σ1 sl :=
  SInvR.G5.capAt_updTcb (x' := setReg idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)) σ1_idleTcb rfl σ1h_kheap

theorem σ1h_sinvX : SInvR.G4.SInvX σ1h := SInvR.G4f.sinvWR_fip (t := idT.bv) σ1_sinvX ((), σ1h) σ1h_mem

theorem σ1h_sinvIP : SInvR.G5.SInvIP σ1h where
  ioP := fun sl f l o h => σ1_sinvIP.ioP sl f l o (by rw [← σ1h_capAt]; exact h)
  ioN := fun sl sl' f l o f' l' o' h h' hv =>
    σ1_sinvIP.ioN sl sl' f l o f' l' o' (by rw [← σ1h_capAt]; exact h) (by rw [← σ1h_capAt]; exact h') hv
  utZ := fun sl p sz fi h => σ1_sinvIP.utZ sl p sz fi (by rw [← σ1h_capAt]; exact h)

theorem σ1h_gpmOut : SInvGp.GpmOutV σ1h := SInvGp.fip_gpmOut (σ := JBootQ.σ1) σ1h_mem σ1_gpmOut

theorem σ1h_idleVtS : SInvIV.IdleVtS σ1h := by
  unfold SInvIV.IdleVtS
  have e : SInvU.uV σ1h = SInvU.uV JBootQ.σ1 := SInvGp.fip_view σ1h_mem
  rw [e]; exact σ1_idleVtS

theorem σ1h_devRangeS : SInvDV.DevRangeS σ1h := SInvDV.faultIP_devRange idT.bv σ1_devRangeS ((), σ1h) σ1h_mem

theorem σ1h_irqCarry : SInvIB.IrqCarry σ1h :=
  SInvIB.irqCarry_of_noHandler (fun p cref irq h => σ1_noHandler p cref irq (by
    have e : SInvU.capAt σ1h (p, cref) = SInvU.capAt JBootQ.σ1 (p, cref) := σ1h_capAt _
    rw [SInvUZ.capAt_capOpt, SInvUZ.capAt_capOpt] at e; rw [← e]; exact h)) (fun irq hi => σ1_irqStS irq hi)

theorem σ1h_kheap_ne (o : ObjRef) (ko : KernelObject) (h : σ1h.kheap o = some ko) (hn : ∀ x, ko ≠ .tcb x) :
    JBootQ.σ1.kheap o = some ko := by
  rw [σ1h_kheap] at h
  by_cases e : o = idT.bv
  · rw [e, Function.update_self] at h; exact absurd (Option.some.inj h).symm (hn _)
  · rwa [Function.update_of_ne e] at h

theorem σ1h_utPgR : SInvUZ.UtPgR σ1h := fun p cref b n f hc o sz hk =>
  σ1_utPgR p cref b n f (by
    have e : SInvU.capAt σ1h (p, cref) = SInvU.capAt JBootQ.σ1 (p, cref) := σ1h_capAt _
    rw [SInvUZ.capAt_capOpt, SInvUZ.capAt_capOpt] at e; rw [← e]; exact hc) o sz
    (σ1h_kheap_ne o _ hk (fun x h => by cases h))

/-! ## The Rust store -/

/-- **The hidden world's Rust store**: `JBootQ.w1` with the idle TCB's `FAULT_IP` word written as the FaultIP step does. -/
def w1h : WSt := wL.wr JBootQ.w1 (Endp.regA idT layout.reg.FAULT_IP)
  (core.num.U64.wrapping_sub (wL.mem JBootQ.w1 (Endp.regA idT layout.reg.NEXT_IP)) 2#u64)

set_option maxHeartbeats 8000000 in
/-- **`JAtZ` at the hidden world** (`fip_pre`'s proof at the idle thread). -/
theorem w1h_jAtZ (a : MachineState) :
    ∃ V, JAtZ (L := wL) JBoot.warI1 wAR (Zw1.mv Zw1.G V) Hw1 Csw C1 (fun _ => []) Dw w1h a σ1h := by
  have J := jAtZ_w1I1 a
  have hctT : idT ∈ Zw1.T := Or.inl rfl
  have hI := J.xtop.irelK J.ks J.buf
  obtain ⟨x, hk, -⟩ := hI.1.tcb idT hctT
  have hxs := hI.1.toE.at_tcb hctT hk
  have hx : x = idleTcbV := by
    have h2 := σ1_idleTcb; rw [hk] at h2; exact Option.some.inj h2 |> (KernelObject.tcb.inj) 
  generalize hv : core.num.U64.wrapping_sub (wL.mem JBootQ.w1 (Endp.regA idT layout.reg.NEXT_IP)) 2#u64 = v
  have hvb : v.bv = x.tcbArch.tcbContext.userRegs .nextIP - 2 := by
    rw [← hv, core.num.U64.wrapping_sub_bv_eq, ← hxs.regs .nextIP, regIdx_nextIP]; rfl
  have hX2 := reg_wr_irel J.ip hI hctT hk Fl4Spec.Register.faultIP (by decide) v
  rw [regIdx_faultIP] at hX2
  obtain ⟨V0, J0⟩ := J.regWrJ hctT hk Fl4Spec.Register.faultIP v (by rw [regIdx_faultIP]; exact hX2)
  rw [regIdx_faultIP, hvb] at J0
  subst hx
  exact ⟨V0, by unfold w1h; rw [hv]; exact J0⟩

/-- **`JReachU36I` at the hidden world.** -/
theorem jReachU36I_w1h : JReachU36I (L := wL) JBoot.warI1 wAR ipiMR w1h σ1h.machineState σ1h := by
  have : VxE Zw1 := Zw1_vx
  obtain ⟨V, J⟩ := w1h_jAtZ σ1h.machineState
  exact ⟨⟨.start J inferInstance σ1h_sinvX σ1h_sinvIP ipiMR_σ1Q σ1h_utPgR, σ1h_gpmOut, σ1h_idleVtS,
    σ1h_devRangeS⟩, σ1h_irqCarry⟩

/-! ## The two worlds differ -/

/-- The idle TCB's `FaultIP` register after the write is not the one before (`0 - 2 ≠ 0`). -/
theorem idle_fip_ne : (setReg idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)).tcbArch.tcbContext.userRegs
    .faultIP ≠ idleTcbV.tcbArch.tcbContext.userRegs .faultIP := by
  simp [setReg, setRegUc, archTcbContextGet, archTcbContextSet, idleTcbV, initArchTcb, emptyContext] <;> decide

theorem σ1h_ne : σ1h ≠ JBootQ.σ1 := fun h => by
  have e := congrArg (fun σ : State Unit => σ.kheap idT.bv) h
  simp only [σ1h_kheap, Function.update_self] at e
  rw [σ1_idleTcb] at e
  exact idle_fip_ne (congrArg (fun o => match o with | some (.tcb x) => x.tcbArch.tcbContext.userRegs .faultIP | _ => 0) e)

/-- **The two Rust stores differ** (the idle TCB's `FAULT_IP` word). -/
theorem w1h_ne : w1h ≠ JBootQ.w1 := fun h => by
  obtain ⟨V, J0⟩ := w1h_jAtZ σ1h.machineState
  have J := jAtZ_w1I1 σ1h.machineState
  have hctT : idT ∈ Zw1.T := Or.inl rfl
  have hk0 : σ1h.kheap idT.bv = some (.tcb (setReg idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2))) := by
    rw [σ1h_kheap, Function.update_self]
  have hs0 := (J0.xtop.irelK J0.ks J0.buf).1.toE.at_tcb hctT hk0
  have hs := (J.xtop.irelK J.ks J.buf).1.toE.at_tcb hctT σ1_idleTcb
  have e0 := hs0.regs .faultIP
  have e1 := hs.regs .faultIP
  rw [h] at e0
  exact idle_fip_ne (e0.symm.trans e1)

/-! ## The two Rust runs of the user-exception entry -/

theorem σ1h_jReachU40 : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR w1h σ1h.machineState σ1h :=
  ⟨jReachU36I_w1h, JBoot.warI1_ioaRel.frame rfl⟩

/-- **A Rust run of the user-exception entry** at any `JReachU40` world of the witness platform (`kernel_entry_reachU45nv`,
`NoVirt`): it returns and ends at a spec outcome of `fl4CallKernel true (userLevelFault n c)` related by `RJ`. -/
theorem user_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread) (n c : U64) (hu : UserHw n c) :
    ∃ r σ', syscall.handle_user_exception wst JBoot.warI1 s σ.machineState n c = ok r ∧
      EvOut false (.userLevelFault n.bv c.bv) σ σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, σ', ho, hrj, -⟩ := outOf_spec (hUs n c hct hu)
  exact ⟨r, σ', hr, ho, hrj⟩

/-- **W1: two distinct Rust runs.** From the two distinct reachable Rust stores `w1 ≠ w1h` (spec `σ1 ≠ σ1h`, differing only in the hidden idle
thread's `FAULT_IP` register), the user-exception entry `(n, c) = (0, 0)` returns on both and each ends at an `fl4CallKernel` outcome. -/
theorem w1_two_runs (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4) :
    (∃ r σ', syscall.handle_user_exception wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState 0#u64 0#u64 = ok r ∧
      EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) JBootQ.σ1 σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    (∃ r σ', syscall.handle_user_exception wst JBoot.warI1 w1h σ1h.machineState 0#u64 0#u64 = ok r ∧
      EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) σ1h σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    w1h ≠ JBootQ.w1 ∧ σ1h ≠ JBootQ.σ1 :=
  ⟨user_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle 0#u64 0#u64 ⟨by decide, by decide⟩,
   user_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle 0#u64 0#u64 ⟨by decide, by decide⟩, w1h_ne, σ1h_ne⟩

end

end Fl4Proofs.P4

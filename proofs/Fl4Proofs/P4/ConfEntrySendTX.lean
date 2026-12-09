/-
P4 (DESIGN.md §9), x86_64 confidentiality **W16 S2 (1/2): the root-thread pair with the reprogram flag set** (`ConfEntrySendTX`, over `ConfEntryInvRecvX` and
`ConfEntryWitIrqX6`; prefix `cewt_`).

Wave 15 found that on `σ1` (`reprogramTimer = false`) `fl4Awaken` may or may not set the flag, so the two runs of the finish of a syscall that leaves the root thread
running are not related. Here the pair is `σ1` / `σ1h` with the flag **set** (`cewt_s0`, `cewt_t0`), as the spec's `reprogramTimer` is the `REPROGRAM` word of the node:
* Rust side: `w1t` / `w1ht` are `w1` / `w1h` with the current core's `REPROGRAM` word written 1, and `JAtZ.reprogramJ` (`ScFireJ`) gives `JAtZ` at them
  (`cewt_reach_s0`, `cewt_reach_t0`: `JReachU40`); the two stores differ (`cewt_ne`);
* spec side: `cewt_R` (the pair is `cewx2_R`-related), `cewt_E` (`cewu_E` and `cewi_NK` at `cewt_s0`), `PasRefined`, `ReadsEquivX`, `AffectsEquivX`;
* `cewt_hfl_s` / `cewt_hfl_t`: `hfl` (no `TRAP_SYSCALLS` bit) at the two stores.
Named premises: none. No [J]/[S]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryInvRecvX
import Fl4Proofs.P4.ConfEntryWitIrqX6

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- The root-thread witness with the reprogram flag set. -/
def cewt_s0 : State Unit := { JBootQ.σ1 with reprogramTimer := true }
/-- The hidden world with the reprogram flag set. -/
def cewt_t0 : State Unit := { σ1h with reprogramTimer := true }
/-- `w1` with the current core's `REPROGRAM` word written 1. -/
def w1t : WSt := wL.wr JBootQ.w1 (wL.nodeAt JBootQ.w1 (wL.cpu JBootQ.w1) layout.node.REPROGRAM) 1#u64
/-- `w1h` with the current core's `REPROGRAM` word written 1. -/
def w1ht : WSt := wL.wr w1h (wL.nodeAt w1h (wL.cpu w1h) layout.node.REPROGRAM) 1#u64

/-! ## The Rust side -/

theorem cewt_reach_s0 : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR w1t cewt_s0.machineState cewt_s0 := by
  have : VxE Zw1 := Zw1_vx
  have J : JAtZ (L := wL) JBoot.warI1 wAR Zw1 Hw1 Csw C1 (fun _ => []) Dw w1t cewt_s0.machineState cewt_s0 :=
    (jAtZ_w1I1 JBootQ.σ1.machineState).reprogramJ
  exact ⟨⟨⟨.start J inferInstance (by xfer σ1_sinvX) (by xfer σ1_sinvIP) ipiMR_σ1Q (by xfer σ1_utPgR),
    σ1_gpmOut, σ1_idleVtS, σ1_devRangeS⟩, σ1_irqCarry⟩, warI1_ioaRelQ1⟩

theorem cewt_reach_t0 : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR w1ht cewt_t0.machineState cewt_t0 := by
  obtain ⟨V, J0⟩ := w1h_jAtZ σ1h.machineState
  have : VxE Zw1 := Zw1_vx
  have J : JAtZ (L := wL) JBoot.warI1 wAR (Zw1.mv Zw1.G V) Hw1 Csw C1 (fun _ => []) Dw w1ht cewt_t0.machineState cewt_t0 :=
    J0.reprogramJ
  exact ⟨⟨⟨.start J inferInstance (by xfer σ1h_sinvX) (by xfer σ1h_sinvIP) ipiMR_σ1Q (by xfer σ1h_utPgR),
    σ1h_gpmOut, σ1h_idleVtS, σ1h_devRangeS⟩, σ1h_irqCarry⟩, warI1_ioaRelQ1.frame rfl⟩

theorem cewt_ne : w1ht ≠ w1t := fun h => by
  obtain ⟨V, J0⟩ := w1h_jAtZ σ1h.machineState
  have : VxE Zw1 := Zw1_vx
  have J1 : JAtZ (L := wL) JBoot.warI1 wAR (Zw1.mv Zw1.G V) Hw1 Csw C1 (fun _ => []) Dw w1ht cewt_t0.machineState cewt_t0 :=
    J0.reprogramJ
  have J : JAtZ (L := wL) JBoot.warI1 wAR Zw1 Hw1 Csw C1 (fun _ => []) Dw w1t cewt_t0.machineState cewt_s0 :=
    (jAtZ_w1I1 JBootQ.σ1.machineState).reprogramJ
  have hctT : idT ∈ Zw1.T := Or.inl rfl
  have hk0 : cewt_t0.kheap idT.bv = some (.tcb (setReg idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2))) := by
    show σ1h.kheap idT.bv = _
    rw [σ1h_kheap, Function.update_self]
  have hs0 := (J1.xtop.irelK J1.ks J1.buf).1.toE.at_tcb hctT hk0
  have hs := (J.xtop.irelK J.ks J.buf).1.toE.at_tcb hctT σ1_idleTcb
  have e0 := hs0.regs .faultIP
  have e1 := hs.regs .faultIP
  rw [h] at e0
  exact idle_fip_ne (e0.symm.trans e1)

/-! ## `hfl` -/

theorem cewt_rp_val : (wL.nodeAt JBootQ.w1 (wL.cpu JBootQ.w1) layout.node.REPROGRAM).val = 18446744071562147128 := by
  rw [cpu_w1, nodeAt1_v _ (by simp [layout.node.REPROGRAM])]
  simp [layout.node.REPROGRAM]

theorem cewt_cur_s : sched.cur_thread wst w1t = ok rT := by
  rw [cur_thread_eq (L := wL)]
  refine congrArg ok ?_
  show wL.mem w1t (wL.nodeAt w1t 0#u64 layout.node.CUR_THREAD) = rT
  have hn : wL.nodeAt w1t 0#u64 layout.node.CUR_THREAD = wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD := rfl
  have hc : layout.node.CUR_THREAD = 0#u64 := by unfold layout.node.CUR_THREAD; rfl
  rw [hn, w1t, cewz_wr_ne]
  · exact curT_w1
  · rw [cewt_rp_val, hc, nodeAt1_v _ (by decide)]; decide

theorem cewt_hfl_s : ∀ ct v, sched.cur_thread wst w1t = ok ct →
    obj.Tcb.flags wst ct (wL.wr w1t (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄ := by
  intro ct v h
  rw [cewt_cur_s] at h
  obtain rfl := ok_inj_ff h
  rw [flags_eq (L := wL), WP.spec_ok]
  have hm : wL.mem (wL.wr w1t (Endp.regA rT layout.reg.FAULT_IP) v) (tFlagsWA rT) = wL.mem w1t (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [cewz_fipR_val, tfl_val]; decide)
  have hm2 : wL.mem w1t (tFlagsWA rT) = wL.mem JBootQ.w1 (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [cewt_rp_val, tfl_val]; decide)
  rw [hm, hm2, mem1_al tfl_val (by decide), show img1 18446744071562104192 = 0#u64 by img1z]
  unfold fl4_abi.consts.tcb_flag.TRAP_SYSCALLS
  rfl

theorem cewt_cur_t : sched.cur_thread wst w1ht = ok rT := by
  rw [cur_thread_eq (L := wL)]
  refine congrArg ok ?_
  show wL.mem w1ht (wL.nodeAt w1ht 0#u64 layout.node.CUR_THREAD) = rT
  have hn : wL.nodeAt w1ht 0#u64 layout.node.CUR_THREAD = wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD := rfl
  have hc : layout.node.CUR_THREAD = 0#u64 := by unfold layout.node.CUR_THREAD; rfl
  have h1 : (wL.nodeAt w1h (wL.cpu w1h) layout.node.REPROGRAM).val = 18446744071562147128 := cewt_rp_val
  have h2 : (wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD).val = 18446744071562147072 := by
    rw [hc, nodeAt1_v _ (by decide)]; decide
  rw [hn, w1ht, cewz_wr_ne _ (by rw [h1, h2]; decide), w1h, cewz_wr_ne _ (by rw [cewz_fipI_val, h2]; decide)]
  exact curT_w1

theorem cewt_hfl_t : ∀ ct v, sched.cur_thread wst w1ht = ok ct →
    obj.Tcb.flags wst ct (wL.wr w1ht (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄ := by
  intro ct v h
  rw [cewt_cur_t] at h
  obtain rfl := ok_inj_ff h
  rw [flags_eq (L := wL), WP.spec_ok]
  have h1 : (wL.nodeAt w1h (wL.cpu w1h) layout.node.REPROGRAM).val = 18446744071562147128 := cewt_rp_val
  have hm : wL.mem (wL.wr w1ht (Endp.regA rT layout.reg.FAULT_IP) v) (tFlagsWA rT) = wL.mem w1ht (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [cewz_fipR_val, tfl_val]; decide)
  have hm2 : wL.mem w1ht (tFlagsWA rT) = wL.mem w1h (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [h1, tfl_val]; decide)
  have hm3 : wL.mem w1h (tFlagsWA rT) = wL.mem JBootQ.w1 (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [cewz_fipI_val, tfl_val]; decide)
  rw [hm, hm2, hm3, mem1_al tfl_val (by decide), show img1 18446744071562104192 = 0#u64 by img1z]
  unfold fl4_abi.consts.tcb_flag.TRAP_SYSCALLS
  rfl

/-! ## The spec side -/

theorem cewt_R : cewx2_R cewt_s0 cewt_t0 := by
  refine ⟨(setReg idleTcbV .faultIP (idleTcbV.tcbArch.tcbContext.userRegs .nextIP - 2)).tcbArch,
    JBootQ.σ1.machineState.machineStateRest, ?_⟩
  unfold cewx2_Ψ
  rw [cewx2_arch_tcb (show cewt_s0.kheap idT.bv = some (.tcb idleTcbV) from σ1_idleTcb)]
  rfl

theorem cewt_E : cewu_E cewt_s0 :=
  ⟨⟨rfl, rfl, rfl, fun q tc h => cewx1_cw.bd q tc h, rootTcbV, kh1_rT, rfl, rfl⟩, by decide, fun prio => σ1_rq JBootQ.σ1.curDomain prio,
    σ1_idle.trans idT_bv.symm, σ1_cur, ⟨idleTcbV, σ1_idleTcb, rfl, rfl, rfl, rfl⟩,
    ⟨rootScV, 0, by show JBootQ.σ1.kheap JBootQ.σ1.curSc = _; rw [σ1_curSc]; exact kh1_rS⟩,
    by show idleScPtr ≠ JBootQ.σ1.curSc; rw [σ1_curSc]; decide, ⟨rootTcbV, kh1_rT, rfl⟩⟩

theorem cewt_NK : cewi_NK cewt_s0 := cewi_nk_one

theorem cewt_flag : cewt_s0.reprogramTimer = true := rfl

theorem cewt_refined : PasRefined aagWX (liftX cewt_s0 xExt) :=
  cewx1_pasRefined
    { cap := cewx1_cw.cap, st := cewx1_cw.st, bd := cewx1_cw.bd, tsc := cewx1_cw.tsc, sc := cewx1_cw.sc, obj := cewx1_cw.obj,
      cdt := cewx1_cw.cdt, asid := cewx1_cw.asid, irq := cewx1_cw.irq }

theorem cewt_refinedH : PasRefined aagWX (liftX cewt_t0 xExt) :=
  cewx1_pasRefined
    { cap := cewx1_cwH.cap, st := cewx1_cwH.st, bd := cewx1_cwH.bd, tsc := cewx1_cwH.tsc, sc := cewx1_cwH.sc, obj := cewx1_cwH.obj,
      cdt := cewx1_cwH.cdt, asid := cewx1_cwH.asid, irq := cewx1_cwH.irq }

theorem cewt_reads : ReadsEquivX aagWX (liftX cewt_s0 xExt) (liftX cewt_t0 xExt) := cewxc_reads cewt_R xExt rfl

theorem cewt_affects : AffectsEquivX aagWX ExL.lo (liftX cewt_s0 xExt) (liftX cewt_t0 xExt) := cewxc_affects cewt_R xExt rfl

end

end Fl4Proofs.P4

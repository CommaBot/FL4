/-
P4 (DESIGN.md §9), x86_64 confidentiality **W23 S2 (2/3): the Rust runs of `SysCall` at the SC-cap flag-set pair** (`ConfEntryScCapRunX`, over `ConfEntryScCapFlagX` and `ConfEntryInvRecvX`; prefix `cwr_`).
* `cwr_hfl_s`, `cwr_hfl_h`: `hfl` (no `TRAP_SYSCALLS` bit) at `cwr_wf` / `cwr_whf`, for every `c m` (the stores differ from `w1` only in the root's `CAP` / `MSG_INFO` words, the idle `FAULT_IP` word and the `REPROGRAM` word);
* `cwr_run_of`: a Rust run of a native syscall at any `JReachU40` world whose caps are `σ1`'s and whose root TCB is **any** `x` with a message-info label that is not `TCBSetEPTRoot`.
  **This repeats the proof body of `cewt_run_of`** (`ConfEntrySendNX`): there `hrt` is fixed to `rootTcbV`. Here it is parametrised by the root TCB `x` and the one fact about `x` that the K6 case needs; `cewt_run_of`
  can later become an instance (merge deferred to rule R). The K6 exclusion goes by the label: `cwr_label` (the label read after the `FaultIP` write is that of `x`).
Named premises: none. No [J]/[P]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryScCapFlagX
import Fl4Proofs.P4.ConfEntryInvRecvX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-! ## `hfl` -/

theorem cwr_capA_ne : ∀ r : Fl4Spec.Register, (Endp.regA rT (regIdx r)).val / 8 ≠ (tFlagsWA rT).val / 8 := by
  intro r
  rw [tfl_val]
  cases r <;> (unfold Endp.regA layout.tcb.REGS rT; simp [regIdx, U64.size_def, U64.numBits]; try omega)

theorem cwr_capA_cur : ∀ r : Fl4Spec.Register, (Endp.regA rT (regIdx r)).val / 8 ≠ (wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD).val / 8 := by
  intro r
  have hc : layout.node.CUR_THREAD = 0#u64 := by unfold layout.node.CUR_THREAD; rfl
  rw [hc, nodeAt1_v _ (by decide)]
  cases r <;> (unfold Endp.regA layout.tcb.REGS rT; simp [regIdx, U64.size_def, U64.numBits]; try omega)

theorem cwr_w_mem (c m : U64) (a : U64) (h1 : (Endp.regA rT (regIdx cap_register)).val / 8 ≠ a.val / 8)
    (h2 : (Endp.regA rT (regIdx msg_info_register)).val / 8 ≠ a.val / 8) : wL.mem (cwr_w c m) a = wL.mem JBootQ.w1 a := by
  unfold cwr_w
  rw [cewz_wr_ne _ h2, cewz_wr_ne _ h1]

theorem cwr_wf_mem (c m : U64) (a : U64) (h1 : (Endp.regA rT (regIdx cap_register)).val / 8 ≠ a.val / 8)
    (h2 : (Endp.regA rT (regIdx msg_info_register)).val / 8 ≠ a.val / 8)
    (h3 : (wL.nodeAt (cwr_w c m) (wL.cpu (cwr_w c m)) layout.node.REPROGRAM).val / 8 ≠ a.val / 8) :
    wL.mem (cwr_wf c m) a = wL.mem JBootQ.w1 a := by
  unfold cwr_wf
  rw [cewz_wr_ne _ h3, cwr_w_mem c m a h1 h2]

theorem cwr_whf_mem (c m : U64) (a : U64) (h1 : (Endp.regA rT (regIdx cap_register)).val / 8 ≠ a.val / 8)
    (h2 : (Endp.regA rT (regIdx msg_info_register)).val / 8 ≠ a.val / 8)
    (h3 : (wL.nodeAt (cwr_wh c m) (wL.cpu (cwr_wh c m)) layout.node.REPROGRAM).val / 8 ≠ a.val / 8)
    (h4 : (Endp.regA idT layout.reg.FAULT_IP).val / 8 ≠ a.val / 8) :
    wL.mem (cwr_whf c m) a = wL.mem JBootQ.w1 a := by
  have e1 : wL.mem (cwr_wh c m) a = wL.mem JBootQ.w1 a := by
    unfold cwr_wh; rw [cewz_wr_ne _ h4, cwr_w_mem c m a h1 h2]
  unfold cwr_whf
  rw [cewz_wr_ne _ h3, e1]

theorem cwr_rp_val (c m : U64) :
    (wL.nodeAt (cwr_w c m) (wL.cpu (cwr_w c m)) layout.node.REPROGRAM).val = 18446744071562147128 := cewt_rp_val

theorem cwr_rph_val (c m : U64) :
    (wL.nodeAt (cwr_wh c m) (wL.cpu (cwr_wh c m)) layout.node.REPROGRAM).val = 18446744071562147128 := cewt_rp_val

theorem cwr_cur_s (c m : U64) : sched.cur_thread wst (cwr_wf c m) = ok rT := by
  rw [cur_thread_eq (L := wL)]
  refine congrArg ok ?_
  have hc : layout.node.CUR_THREAD = 0#u64 := by unfold layout.node.CUR_THREAD; rfl
  have h2 : (wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD).val = 18446744071562147072 := by
    rw [hc, nodeAt1_v _ (by decide)]; decide
  show wL.mem (cwr_wf c m) (wL.nodeAt (cwr_wf c m) 0#u64 layout.node.CUR_THREAD) = rT
  have hn : wL.nodeAt (cwr_wf c m) 0#u64 layout.node.CUR_THREAD = wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD := rfl
  rw [hn, cwr_wf_mem c m _ (cwr_capA_cur cap_register) (cwr_capA_cur msg_info_register)
    (by rw [cwr_rp_val, h2]; decide)]
  exact curT_w1

theorem cwr_cur_h (c m : U64) : sched.cur_thread wst (cwr_whf c m) = ok rT := by
  rw [cur_thread_eq (L := wL)]
  refine congrArg ok ?_
  have hc : layout.node.CUR_THREAD = 0#u64 := by unfold layout.node.CUR_THREAD; rfl
  have h2 : (wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD).val = 18446744071562147072 := by
    rw [hc, nodeAt1_v _ (by decide)]; decide
  show wL.mem (cwr_whf c m) (wL.nodeAt (cwr_whf c m) 0#u64 layout.node.CUR_THREAD) = rT
  have hn : wL.nodeAt (cwr_whf c m) 0#u64 layout.node.CUR_THREAD = wL.nodeAt JBootQ.w1 0#u64 layout.node.CUR_THREAD := rfl
  rw [hn, cwr_whf_mem c m _ (cwr_capA_cur cap_register) (cwr_capA_cur msg_info_register)
    (by rw [cwr_rph_val, h2]; decide) (by rw [cewz_fipI_val, h2]; decide)]
  exact curT_w1

theorem cwr_hfl_s (c m : U64) : ∀ ct v, sched.cur_thread wst (cwr_wf c m) = ok ct →
    obj.Tcb.flags wst ct (wL.wr (cwr_wf c m) (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄ := by
  intro ct v h
  rw [cwr_cur_s] at h
  obtain rfl := ok_inj_ff h
  rw [flags_eq (L := wL), WP.spec_ok]
  have hm : wL.mem (wL.wr (cwr_wf c m) (Endp.regA rT layout.reg.FAULT_IP) v) (tFlagsWA rT) = wL.mem (cwr_wf c m) (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [cewz_fipR_val, tfl_val]; decide)
  have hm2 := cwr_wf_mem c m (tFlagsWA rT) (cwr_capA_ne cap_register) (cwr_capA_ne msg_info_register)
    (by rw [cwr_rp_val, tfl_val]; decide)
  rw [hm, hm2, mem1_al tfl_val (by decide), show img1 18446744071562104192 = 0#u64 by img1z]
  unfold fl4_abi.consts.tcb_flag.TRAP_SYSCALLS
  rfl

theorem cwr_hfl_h (c m : U64) : ∀ ct v, sched.cur_thread wst (cwr_whf c m) = ok ct →
    obj.Tcb.flags wst ct (wL.wr (cwr_whf c m) (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄ := by
  intro ct v h
  rw [cwr_cur_h] at h
  obtain rfl := ok_inj_ff h
  rw [flags_eq (L := wL), WP.spec_ok]
  have hm : wL.mem (wL.wr (cwr_whf c m) (Endp.regA rT layout.reg.FAULT_IP) v) (tFlagsWA rT) = wL.mem (cwr_whf c m) (tFlagsWA rT) :=
    cewz_wr_ne _ (by rw [cewz_fipR_val, tfl_val]; decide)
  have hm2 := cwr_whf_mem c m (tFlagsWA rT) (cwr_capA_ne cap_register) (cwr_capA_ne msg_info_register)
    (by rw [cwr_rph_val, tfl_val]; decide) (by rw [cewz_fipI_val, tfl_val]; decide)
  rw [hm, hm2, mem1_al tfl_val (by decide), show img1 18446744071562104192 = 0#u64 by img1z]
  unfold fl4_abi.consts.tcb_flag.TRAP_SYSCALLS
  rfl

/-! ## The root's current thread and label after the `FaultIP` write -/

theorem cwr_cur (hnd : numDomains = 1) {σ σb : State Unit} {x : Tcb} (hb : BudgetAt σ σb true)
    (hrt : σ.kheap rT.bv = some (.tcb x)) (hcur : σ.curThread = rT.bv) : σb.curThread = rT.bv := by
  obtain ⟨σ0, h0, hbud⟩ := hb
  rw [hcur] at h0
  have e0 := cewk_fip_out hrt _ h0
  change σ0 = _ at e0
  subst e0
  rw [(specBudget_true_shape hnd hbud).2.1]
  exact hcur

/-- After the `FaultIP` write the root's message-info word is `x`'s: the label read at a dispatch state is `x`'s
(`cewi_label0` for a general root TCB `x`). -/
theorem cwr_label (hnd : numDomains = 1) {σ σb : State Unit} {x : Tcb} (hb : BudgetAt σ σb true)
    (hrt : σ.kheap rT.bv = some (.tcb x)) (hcur : σ.curThread = rT.bv) {mi : MessageInfo}
    (h : getMessageInfo (Z := Unit) rT.bv σb = ({(mi, σb)}, False)) :
    mi.miLabel = (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miLabel := by
  obtain ⟨σ0, h0, hbud⟩ := hb
  rw [hcur] at h0
  have e0 := cewk_fip_out hrt _ h0
  change σ0 = _ at e0
  subst e0
  have hk : σb.kheap rT.bv = some (.tcb { x with
      tcbArch := archTcbContextSet (cewk_fipUc (archTcbContextGet x.tcbArch)) x.tcbArch }) := by
    rw [(specBudget_true_shape hnd hbud).1]
    simp
  have hmi' : mi = dataToMessageInfo ((archTcbContextSet (cewk_fipUc (archTcbContextGet x.tcbArch))
      x.tcbArch).tcbContext.userRegs msg_info_register) := by
    have h' := (congrArg Prod.fst (h.symm.trans (getMessageInfo_eq hk)))
    exact congrArg Prod.fst (Set.singleton_eq_singleton_iff.1 h')
  have hne : msg_info_register ≠ faultRegister := by decide
  rw [hmi']
  simp [archTcbContextSet, archTcbContextGet, cewk_fipUc, Function.update_apply, hne]

/-! ## The Rust run -/

/-- **A Rust run of a native syscall** at any `JReachU40` world of the witness platform whose caps are `σ1`'s and whose root TCB is `x`, where the root's
message-info label is not `TCBSetEPTRoot` (`hlab`). It repeats the proof of `cewt_run_of` (`ConfEntrySendNX`), whose `hrt` is fixed to `rootTcbV`; `cewt_run_of` is the instance
`x := rootTcbV` once its label is shown (merge deferred to rule R). -/
theorem cwr_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread) (hcap : ∀ p cref, capOpt (σ.kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref)
    {x : Tcb} (hrt : σ.kheap rT.bv = some (.tcb x)) (hcur : σ.curThread = rT.bv)
    (hlab : (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miLabel ≠ (fl4_abi.label.TCBSetEPTRoot).bv)
    (n : I64) (c : Syscall) (hn : NativeSys n c)
    (hfl : ∀ ct v, sched.cur_thread wst s = ok ct → obj.Tcb.flags wst ct (wL.wr s (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄) :
    ∃ r σ', syscall.handle_syscall wst JBoot.warI1 s σ.machineState n = ok r ∧
      ((), σ') ∈ (fl4KernelEntrySyscall (Z := Unit) true c σ).1 ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, σ', hm, hrj, -⟩ := outOf_spec (hSys n c hct hn hfl
    (fun σb hb V' Ac' Lst' D' s' a' _ hJ' => by
      have hcapb : ∀ p cref, capOpt (σb.kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref := fun p cref =>
        (budgetAt_capOpt h3 hb p cref).trans (hcap p cref)
      refine KDispHypsKVU44.of_w (W := NK6) ⟨fun _ _ _ _ _ _ => cewi_jpath hcapb, fun _ _ _ _ _ _ => cewi_jpath hcapb⟩
        ⟨?_, ?_⟩
      all_goals
        intro ct _ _ _ hct' _ info mi buf buffer r2 er argsU a1 a2 a3 a4 a5 a6 a7 sl c' e exs a8 a9 a10 a11 a12 a13 a14 hW'
        exfalso
        obtain ⟨p, hp, hl⟩ : ∃ p, c' = .Thread p ∧ info.label = fl4_abi.label.TCBSetEPTRoot := by
          by_contra hne
          exact hW' (fun p hp hl => hne ⟨p, hp, hl⟩)
        obtain ⟨hcb, -⟩ := hJ'.curEq hct'
        have hlab' := (hJ'.frontJ hJ'.xferH.1 hJ'.xferH.2.1 hct' a1 a2 a3 a4 a5 a6).1
        have hctr : ct.bv = rT.bv := hcb.symm.trans (cwr_cur h3 hb hrt hcur)
        rw [hctr] at a2
        have e : (fl4_abi.label.TCBSetEPTRoot).bv = (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miLabel := by
          rw [← hl]; exact hlab'.trans (cwr_label h3 hb hrt hcur a2)
        exact hlab e.symm))
  exact ⟨r, σ', hr, hm, hrj⟩

end

end Fl4Proofs.P4

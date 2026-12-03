/-
P3 (line mmuAD witness): **`VEAnyX ∧ S3Pre` holds at the VM witness** `ww` / `σw` (P3/VmWit*), for the syscall
event invoking the SchedControl cap (`SysCall`, capability register: slot 3) and for the one invoking the Untyped cap
(`SysNBSendWait`, reply register: slot 2). The state has a `runningVM` TCB with its VCPU. `StartS3.core` is not vacuous
in either case (`w_look_sc`, `w_look_ut`: at every dispatch pair the invoked slot is looked up and decodes to the
cap), and dispatch pairs exist: `w_budget_ok` / `w_budgetAt` (the FL4 `budget_ok` and the spec budget check pass:
the witness clock is at `getCurrentTime`'s cap, P3/VmWitSpec, so no time is consumed and the root SC's head
`MAX_PERIOD ≥ MIN_BUDGET` suffices), `w_dispatch`, and `w_core_exercised` (both invocations: at a concrete dispatch
pair `LookAt`, `capAt` and `SelectedCoreScope` hold, the SchedControl cap's core being the executing core 0). The
machine relation is `ipiMR` (`modelMR` with the IPI lines masked), the one `outerS3`'s `MachPlat` holds at
(P3/VmWitOuter).

Named premises: [P] `virtKind = .vmx ∨ virtKind = .svm` (P3/VmWitPlatform); [P] `numDomains = 1` (opaque
configuration; as `VEAnyX.outerS3`'s and `OpaqueWK`'s).

No sorry. New module; no existing statement changed.
-/
import Fl4Proofs.P3.VmWitVcpu
import Fl4Proofs.P3.VmEntryS3Outer
import Fl4Proofs.P3.XTopJointKEntry33
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.JBootQ.VWit
open Fl4Proofs.P3.JBoot
open fl4_core Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.Sched Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
  Fl4Proofs.P2.Wit Classical

noncomputable section

set_option maxHeartbeats 1000000

theorem cur_ww : sched.cur_thread wst ww = ok rT := by
  obtain ⟨v, hv, hvv⟩ := spec_exists (cur_thread_spec' (L := wL) ww)
  rw [hv, hvv]
  exact congrArg ok curT_ww

theorem w_zvCt : ∀ ct, sched.cur_thread wst ww = ok ct → ZvCtRun σw ct := by
  intro ct h x hx
  rw [cur_ww] at h
  cases ok_inj h
  rw [σw_kheap, kh_rT] at hx
  cases hx; rfl

theorem w_nativeSys : NativeSys fl4_abi.syscall.SysCall .sysCall :=
  Or.inl ⟨true, true, true, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩), rfl⟩

theorem w_flags : ∀ ct v, sched.cur_thread wst ww = ok ct →
    obj.Tcb.flags wst ct (wL.wr ww (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄ := by
  intro ct v h
  rw [cur_ww] at h
  cases ok_inj h
  have eF : layout.tcb.FLAGS = ok 3456#u64 := by
    unfold layout.tcb.FLAGS layout.tcb.F; rfl
  have ea : (core.num.U64.wrapping_add rT 3456#u64).val = 18446744071562104192 := by
    rw [wa_val (by rw [rT_val]; decide), rT_val]; rfl
  have er : (Endp.regA rT layout.reg.FAULT_IP).val % 8 = 0 ∧ (Endp.regA rT layout.reg.FAULT_IP).val ≠ 18446744071562104192 := by
    unfold Endp.regA layout.tcb.REGS layout.reg.FAULT_IP
    decide
  have em : wL.mem ww (core.num.U64.wrapping_add rT 3456#u64) = 0#u64 :=
    (memw_al ea (by decide)).trans (by imgwz)
  unfold obj.Tcb.flags
  simp only [eF, lift, bind_ok]
  rw [wL.read_eq, WP.spec_ok, wL.mem_wr _ _ _ _ er.1 (by show _ % 8 = 0; rw [ea]),
    if_neg (fun e => er.2 (by rw [e, ea])), em]
  exact UScalar.eq_of_val_eq (by simp)

/-- **`StartS3.air` at the witness**: the architecture's IOAPICs are the spec state's. -/
theorem w_air (s2 : WSt) (a2 : MachineState) (σb : State Unit) (hnd : numDomains = 1) (hBA : BudgetAt σw σb true) :
    ArchIrqRel warV a2 σb := by
  have ha : σb.archState = σw.archState := by
    have hk : σw.kheap σw.curThread = some (.tcb rootTcbW) := kh_rT
    obtain ⟨⟨σu, hu, ebu⟩, -, -⟩ := BudgetAt.shape27 hnd hk hBA
    have hE := Sched.updateTimeStamp_eq' hnd
      (doMachineOp_single (getCurrentTime_eq (faultIPSt σw σw.curThread rootTcbW).machineState))
    rw [hE] at hu
    have e : σu = _ := congrArg Prod.snd (Set.mem_singleton_iff.1 hu)
    rw [ebu, e]; rfl
  have hn : σb.archState.x64NumIoapics = 1 := by rw [ha]; rfl
  have hi : σb.archState.x64IoapicNirqs = fun _ => ucast 8 ioapicIRQLines := by rw [ha]; rfl
  refine ⟨⟨1#u64, rfl, by rw [hn]; rfl⟩, fun n h i hlt => ?_,
    fun a n i p l po v np _ _ _ _ _ _ => ⟨a, rfl⟩, fun a n i p l po v h np _ _ _ _ _ _ _ => ⟨a, rfl⟩,
    fun a irq b => ?_⟩
  · cases ok_inj h
    have h1 : i.val < 1 := hlt
    refine ⟨24#u64, ?_, ?_, by decide⟩
    · show ok (if i.val < 1 then 24#u64 else 0#u64) = ok 24#u64
      rw [if_pos h1]
    · rw [hi]; show (24#u64 : U64).val = (ucast 8 ioapicIRQLines).toNat; decide
  · exact spec_exists (warI1_total.mask_irq a irq b) |>.imp fun _ h => h.1

/-! ## The dispatch pair's memory -/

theorem warV_total : P0.ArchTotal warV :=
  { warI1_total with
    virtualization := fun _ => (WP.spec_ok _).2 trivial
    vcpu_capability := fun _ _ => (WP.spec_ok _).2 trivial }


theorem w_arKeep : ARKeep (C := Fl4Spec.Cr3) warV wAR where
  now a _ _ := WP.spec_mono (warV_total.now a) (fun _ _ => trivial)
  set_deadline a d _ _ := WP.spec_mono (warV_total.set_deadline a d) (fun _ _ => trivial)
  send_reschedule a m _ _ := WP.spec_mono (warV_total.send_reschedule a m) (fun _ _ => trivial)
  remote_stall a cpu _ _ := WP.spec_mono (warV_total.remote_stall a cpu) (fun _ _ => trivial)
  fpu_flush a t _ _ := WP.spec_mono (warV_total.fpu_flush a t) (fun _ _ => trivial)
  fpu_release a t _ _ := WP.spec_mono (warV_total.fpu_release a t) (fun _ _ => trivial)
  fpu_sanitise a t _ _ := WP.spec_mono (warV_total.fpu_sanitise a t) (fun _ _ => trivial)
  fpu_reload a t _ _ := WP.spec_mono (warV_total.fpu_reload a t) (fun _ _ => trivial)
  vcpu_barrier a _ _ := WP.spec_mono (warV_total.vcpu_barrier a) (fun _ _ => trivial)
  vcpu_release a v _ _ := WP.spec_mono (warV_total.vcpu_release a v) (fun _ _ => trivial)

theorem fip_val : (Endp.regA rT layout.reg.FAULT_IP).val = 18446744071562101128 := by
  unfold Endp.regA layout.tcb.REGS layout.reg.FAULT_IP; decide

/-- At every dispatch pair, a word below the node block other than the root TCB's `FAULT_IP` register is the entry's,
and so is the current thread. -/
theorem w_front {s2 : WSt} {a2 : MachineState}
    (h : KFrontB (L := wL) warV ww σw.machineState s2 a2) :
    wL.cpu s2 = 0#u64 ∧ sched.cur_thread wst s2 = ok rT ∧
      ∀ b : U64, b.val % 8 = 0 → b.val < 18446744071562147072 → b.val ≠ 18446744071562101128 →
        wL.mem s2 b = wL.mem ww b := by
  obtain ⟨ct, v, hct, hb⟩ := h
  rw [cur_ww] at hct
  cases ok_inj hct
  have hN : P1.NodePlaced wst Tw (wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) v)
      (wL.cpu (wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) v)) := by
    rw [wL.cpu_wr]; exact nodePlaced_ww.wr
  have hf := budget_ok_frT (arI := warV) (AR := wAR) w_arKeep warV_total
    (wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) v) σw.machineState (c := Fl4Spec.Cr3.cr3 0 0) trivial hN
  rw [hb, WP.spec_ok] at hf
  obtain ⟨hk, hc, hm⟩ := hf rfl
  have hc0 : wL.cpu (wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) v) = 0#u64 := by rw [wL.cpu_wr]; rfl
  have hcpu : wL.cpu s2 = 0#u64 := hc.trans hc0
  have hbase : wL.nodeBase (wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) v) 0#u64 = 18446744071562147072 := by
    rw [show wL.nodeBase (wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) v) 0#u64 = wL.nodeBase ww 0#u64 by
      simp [LawfulStore.nodeBase]]
    exact nodeBase_ww
  have hN0 : P1.NodePlaced wst Tw (wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) v) 0#u64 := nodePlaced_ww.wr
  have nv : ∀ o : U64, o.val < 4288 →
      (wL.nodeAt (wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) v) 0#u64 o).val = 18446744071562147072 + o.val :=
    fun o ho => by rw [P1.nodeAt_val hN0 ho, hbase]
  have eT : layout.node.CUR_TIME.val < 4288 ∧ layout.node.CUR_TIME.val ≠ 0 := by
    unfold layout.node.CUR_TIME; decide
  have eC : layout.node.CONSUMED.val < 4288 ∧ layout.node.CONSUMED.val ≠ 0 := by
    unfold layout.node.CONSUMED; decide
  have key : ∀ b : U64, b.val % 8 = 0 → b.val ≠ 18446744071562101128 →
      b.val ≠ 18446744071562147072 + layout.node.CUR_TIME.val →
      b.val ≠ 18446744071562147072 + layout.node.CONSUMED.val → wL.mem s2 b = wL.mem ww b := by
    intro b h8 h1 h2 h3
    rw [hm b h8, wL.mem_wr _ _ _ _ (by show _ % 8 = 0; rw [fip_val]) h8,
      if_neg (fun e => h1 (by rw [← e, fip_val]))]
    rw [hc0]
    rintro (e | e)
    · exact h2 (by rw [e, nv _ eT.1])
    · exact h3 (by rw [e, nv _ eC.1])
  refine ⟨hcpu, ?_, fun b h8 hlt h1 => key b h8 h1 (by omega) (by omega)⟩
  obtain ⟨x, hx, hxv⟩ := spec_exists (cur_thread_spec' (L := wL) s2)
  rw [hx, hxv, hcpu]
  have e0 : layout.node.CUR_THREAD.val = 0 := by unfold layout.node.CUR_THREAD; rfl
  have en : wL.nodeAt s2 0#u64 layout.node.CUR_THREAD = wL.nodeAt ww 0#u64 layout.node.CUR_THREAD := by
    have ek : wL.ksb s2 = wL.ksb ww := hk.trans (wL.ksb_wr _ _ _)
    simp only [LawfulStore.nodeAt, ek]
  have ev : (wL.nodeAt ww 0#u64 layout.node.CUR_THREAD).val = 18446744071562147072 := by
    rw [nodeAt1_v _ (by rw [e0]; omega), e0]
  rw [en, key _ (by rw [ev]) (by rw [ev]; omega) (by rw [ev]; omega) (by rw [ev]; omega)]
  exact congrArg ok curT_ww

theorem w_slotsSame {s2 : WSt} {a2 : MachineState}
    (h : KFrontB (L := wL) warV ww σw.machineState s2 a2) : SlotsSame thWw (wL.mem ww) (wL.mem s2) := by
  obtain ⟨-, -, hm⟩ := w_front h
  intro y hy
  have k : ∀ (o : U64) (n : Nat), o.val = n → n < 32 → n % 8 = 0 → wL.mem s2 (wordOf y o) = wL.mem ww (wordOf y o) := by
    intro o n ho hn h8
    obtain ⟨hs, h32⟩ := slot_natw hy n hn
    have hb : y.val + n < 2 ^ 64 := by unfold SlotNatw SlotNat at hs; omega
    have e : (wordOf y o).val = y.val + n := by
      unfold wordOf; rw [wa_val (a := y) (b := o) (by rw [ho]; exact hb), ho]
    unfold SlotNatw SlotNat at hs
    exact hm _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  have h0 : wL.mem s2 y = wL.mem ww y := by
    obtain ⟨hs, h32⟩ := slot_natw hy 0 (by omega)
    unfold SlotNatw SlotNat at hs
    exact hm _ (by omega) (by omega) (by omega)
  exact ⟨h0, k 8#u64 8 rfl (by omega) rfl, k 16#u64 16 rfl (by omega) rfl, k 24#u64 24 rfl (by omega) rfl⟩

theorem w_reg {s2 : WSt} {a2 : MachineState} (h : KFrontB (L := wL) warV ww σw.machineState s2 a2) :
    wL.mem s2 (Endp.regA rT 0#u64) = cptrW ∧ wL.mem s2 (Endp.regA rT 5#u64) = rptrW := by
  obtain ⟨-, -, hm⟩ := w_front h
  have e0 : (Endp.regA rT 0#u64).val = 18446744071562100992 := by unfold Endp.regA layout.tcb.REGS; decide
  have e5 : (Endp.regA rT 5#u64).val = 18446744071562101032 := by unfold Endp.regA layout.tcb.REGS; decide
  exact ⟨(hm _ (by rw [e0]) (by rw [e0]; omega) (by rw [e0]; omega)).trans reg_rT0,
    (hm _ (by rw [e5]) (by rw [e5]; omega) (by rw [e5]; omega)).trans reg_rT5⟩

/-! ## The lookups -/

/-- The lookup of a cptr whose top three bits are `idx`, at a spec state with the root TCB's CSpace. -/
theorem w_lookup {σb : State Unit} {x : Tcb} (hk : σb.kheap rT.bv = some (.tcb x)) (hx : x.tcbCtable = cnW)
    (cref : List Bool) (hl : cref.length = 64) (idx : List Bool) (hi : cref.take 3 = idx) (cap : Cap)
    (hc : capOpt (σb.kheap rC.bv) idx = some cap) (hn : isCnodeCap cap = false) :
    (lookupCapAndSlot (Z := Unit) rT.bv cref).run σb = ({(.ok (cap, (rC.bv, idx)), σb)}, False) := by
  have hg : getCap (Z := Unit) (rC.bv, idx) σb = ({(cap, σb)}, False) := (getCap_pair_iff σb _ _ _).2 hc
  have hne : cref.drop 3 ≠ [] := fun h => by
    have := congrArg List.length h
    simp [hl] at this
  have hr : (lookupSlotForThread (Z := Unit) rT.bv cref).run σb =
      ({(.ok ((rC.bv, idx), cref.drop 3), σb)}, False) := by
    have e3 : (cref.drop ([] : List Bool).length).take 3 = idx := hi
    have h := rab_next (Z := Unit) rC.bv 3 [] cref σb cap (by decide) List.nil_prefix
      (by rw [hl]; decide) hne (by rw [e3]; exact hg)
    rw [lookupSlotForThread_eq hk, hx]
    refine h.trans ?_
    rw [if_neg (by rw [hn]; decide), e3]
    rfl
  unfold lookupCapAndSlot
  rw [run_bind_ok hr]
  exact (run_bind_ok (run_liftE hg) _).trans rfl

/-- The CSpace at a dispatch state. -/
theorem w_disp (hnd : numDomains = 1) {σb : State Unit} (hBA : BudgetAt σw σb true) :
    σb.curThread = rT.bv ∧ (∃ x, σb.kheap rT.bv = some (.tcb x) ∧ x.tcbCtable = cnW) ∧
      σb.kheap rC.bv = some (.cnode 3 wCs) := by
  have hk : σw.kheap σw.curThread = some (.tcb rootTcbW) := kh_rT
  obtain ⟨-, ek, ect, -⟩ := BudgetAt.shape27 hnd hk hBA
  have ec : σw.curThread = rT.bv := rfl
  have ek' : σb.kheap = Function.update σw.kheap rT.bv
      (some (.tcb (Notif.setReg rootTcbW .faultIP (rootTcbW.tcbArch.tcbContext.userRegs .nextIP - 2)))) := ek
  refine ⟨ect.trans ec, ⟨_, by rw [ek', Function.update_self], rfl⟩, ?_⟩
  rw [ek', Function.update_of_ne ne_TC.symm, σw_kheap, kh_rC]

theorem w_look_slot (hnd : numDomains = 1) {σb : State Unit} (hBA : BudgetAt σw σb true) (cptr : U64)
    (idx : List Bool) (hi : (toBl cptr.bv).take 3 = idx) (c : capability.Cap)
    (hc : capOpt (some (.cnode 3 wCs)) idx = some (absCap c)) (hn : isCnodeCap (absCap c) = false) :
    LookAt rT cptr σb (rC.bv, idx) c := by
  obtain ⟨-, ⟨x, hk, hx⟩, hC⟩ := w_disp hnd hBA
  exact w_lookup hk hx _ (by simp [toBl]) _ hi _ (by rw [hC]; exact hc) hn

/-- **The SchedControl invocation's premise of `SelectedCoreScope` holds** at every dispatch pair. -/
theorem w_look_sc (hnd : numDomains = 1) {s2 : WSt} {a2 : MachineState} {σb : State Unit}
    (h : KFrontB (L := wL) warV ww σw.machineState s2 a2) (hBA : BudgetAt σw σb true) :
    LookAt rT (invokedCptr wst s2 rT fl4_abi.syscall.SysCall) σb (rC.bv, [false, true, true]) sctlC ∧
      capAt (wL.mem s2) (cslotAddr (rC.bv, [false, true, true])) = ok sctlC := by
  have e : invokedCptr wst s2 rT fl4_abi.syscall.SysCall = cptrW := by
    have e0 : layout.reg.CAP = 0#u64 := by unfold layout.reg.CAP layout.reg.RDI; rfl
    unfold invokedCptr
    rw [if_neg (by unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysNBSendWait; decide),
      if_neg (by unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysNBSendRecv; decide), e0]
    exact (w_reg h).1
  refine ⟨?_, ?_⟩
  · rw [e]
    exact w_look_slot hnd hBA _ _ (by decide) _ (by simp [capOpt, wCs_wf, wCs, absCap]) (by simp [absCap, isCnodeCap])
  · rw [cs_rC3, (w_slotsSame h).capAt isSlot_rC3, capAt_capV, capV_rC3]

/-- **The Untyped invocation's premise of `SelectedCoreScope` holds** at every dispatch pair. -/
theorem w_look_ut (hnd : numDomains = 1) {s2 : WSt} {a2 : MachineState} {σb : State Unit}
    (h : KFrontB (L := wL) warV ww σw.machineState s2 a2) (hBA : BudgetAt σw σb true) :
    LookAt rT (invokedCptr wst s2 rT fl4_abi.syscall.SysNBSendWait) σb (rC.bv, [false, true, false]) utC ∧
      capAt (wL.mem s2) (cslotAddr (rC.bv, [false, true, false])) = ok utC := by
  have e : invokedCptr wst s2 rT fl4_abi.syscall.SysNBSendWait = rptrW := by
    have e0 : layout.reg.REPLY = 5#u64 := by unfold layout.reg.REPLY layout.reg.R12; rfl
    unfold invokedCptr
    rw [if_pos (Or.inr rfl), e0]
    exact (w_reg h).2
  refine ⟨?_, ?_⟩
  · rw [e]
    exact w_look_slot hnd hBA _ _ (by decide) _ (by simp [capOpt, wCs_wf, wCs]; rfl) (by simp [absCap, isCnodeCap])
  · rw [cs_rC2, (w_slotsSame h).capAt isSlot_rC2, capAt_capV, capV_rC2]

/-! ## A dispatch pair exists -/

/-- **The witness clock reads `tW`** whatever `timeOracle` gives (`getCurrentTime` saturates at its cap). -/
theorem gctVal_w : gctVal σw.machineState = tW := by
  have e : gctNat σw.machineState = tW.toNat := by
    unfold gctNat
    show min tW.toNat (tW.toNat + _) = tW.toNat
    exact Nat.min_eq_left (Nat.le_add_right _ _)
  unfold gctVal
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt tW.isLt

/-- The root SC's head (`MAX_PERIOD`) is sufficient for no consumed time (`RVs`: `MIN_BUDGET ≤ MAX_PERIOD`). -/
theorem suff_root : refillSufficient 0 (refillHd rootScV) = true := by
  have h : MIN_BUDGET ≤ (refillHd idleScV).rAmount := idleSc_rvs.2.1
  have h0 : ¬ (refillHd idleScV).rAmount < 0 := fun hl => by simp [BitVec.lt_def] at hl
  show decide (MIN_BUDGET ≤ (if (refillHd idleScV).rAmount < 0 then 0 else (refillHd idleScV).rAmount - 0)) = true
  have e : (refillHd idleScV).rAmount - 0 = (refillHd idleScV).rAmount := by simp
  rw [if_neg h0, e]
  exact decide_eq_true h

theorem w_consumed : σw.consumedTime + (gctVal σw.machineState - σw.curTime) = 0 := by
  rw [gctVal_w]
  show (0 : Word) + (tW - tW) = 0
  rw [BitVec.sub_self, BitVec.add_zero]

/-- **The spec side: the budget check passes after the `FaultIP` write** (one domain). -/
theorem w_budgetAt (hnd : numDomains = 1) : ∃ σb, BudgetAt σw σb true := by
  have hk : σw.kheap σw.curThread = some (.tcb rootTcbW) := kh_rT
  let xT : Tcb := Notif.setReg rootTcbW .faultIP (rootTcbW.tcbArch.tcbContext.userRegs .nextIP - 2)
  set σ0 := faultIPSt σw σw.curThread rootTcbW with hσ0
  have hU := Sched.updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq σ0.machineState))
  set σu : State Unit := { { { σ0 with machineState := gctState σ0.machineState } with
    curTime := gctVal σ0.machineState } with
    consumedTime := σ0.consumedTime + (gctVal σ0.machineState - σ0.curTime) } with hσu
  have hS : σu.kheap rS.bv = some (.schedContext rootScV 0) := by
    show Function.update σw.kheap σw.curThread (some (.tcb xT)) rS.bv = _
    rw [Function.update_of_ne (show rS.bv ≠ σw.curThread from ne_TS.symm)]; exact kh_rS
  have hb : getScRefillSufficient (Z := Unit) σu.curSc σu.consumedTime σu = ({(true, σu)}, False) := by
    have e1 : σu.curSc = rS.bv := rfl
    have e2 : σu.consumedTime = 0 := w_consumed
    rw [e1, e2, getScRefillSufficient_eq hS (by simp [rootScV, idleScV]) 0, suff_root]
  have hkt : σu.kheap σu.curThread = some (.tcb xT) := by
    show Function.update σw.kheap σw.curThread (some (.tcb xT)) σw.curThread = _
    exact Function.update_self _ _ _
  unfold BudgetAt
  refine ⟨σu, σ0, by rw [hσ0, fl4SyscallFaultIP_eq hk]; exact Set.mem_singleton _, ?_⟩
  show (true, σu) ∈ ((updateTimeStamp (Z := Unit) >>= fun _ => checkBudgetRestart) σ0).1
  rw [Fl4Proofs.P3.nd_bind_one hU, checkBudgetRestart_suff hnd hb hkt]
  exact Set.mem_singleton _

/-- The `FaultIP` write of the register's own value leaves `ww` as it is. -/
theorem w_wr_self : wL.wr ww (Endp.regA rT layout.reg.FAULT_IP) (wL.mem ww (Endp.regA rT layout.reg.FAULT_IP)) = ww := by
  show wwr ww _ (wmem ww _) = ww
  unfold wwr wmem
  rw [Function.update_eq_self]

theorem warV_mb (a : MachineState) : sporadic.min_budget warV a ⦃ mb => mb.bv = MIN_BUDGET ⦄ := by
  unfold sporadic.min_budget
  refine WP.spec_bind (Pₘ := fun v : U64 => v.bv = kernelWCETTicks) ((WP.spec_ok _).2 rfl) ?_
  intro i hi
  rw [WP.spec_ok]
  unfold MIN_BUDGET
  rw [← hi]
  simp [BitVec.mul_comm]

/-- **The FL4 side: `budget_ok` passes at `ww`** (one domain). -/
theorem w_budget_ok (hnd : numDomains = 1) :
    syscall.budget_ok wst warV ww σw.machineState ⦃ r => r.1 = true ⦄ := by
  have hnow : warV.now σw.machineState ⦃ r => ∃ ms, doMachineOp (Z := Unit) getCurrentTime σw =
      ({(r.1.bv, { σw with machineState := ms })}, False) ∧ σw.curTime ≤ r.1.bv ⦄ := by
    refine (WP.spec_ok ((⟨gctVal σw.machineState⟩ : U64), gctState σw.machineState)).2
      ⟨_, doMachineOp_single (getCurrentTime_eq _), ?_⟩
    show tW ≤ gctVal σw.machineState
    rw [gctVal_w]; exact BitVec.le_refl _
  unfold syscall.budget_ok
  refine WP.spec_bind (update_timestamp_refines ww σw.machineState σw ww_schedRel ww_ntfnStateRel σw_nsc hnd hnow) ?_
  rintro ⟨s1, a1⟩ ⟨σ', hU, hS1, -, -, -, -, -, hnw, -⟩
  rw [Sched.updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq σw.machineState))] at hU
  have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hU))).2
  subst e
  have esc : nodeW wst s1 0#u64 layout.node.CUR_SC = rS :=
    (hnw _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC])).trans curSc_ww
  unfold sched.check_budget_restart
  refine WP.spec_bind (check_budget_suffT warV_total s1 a1 _ hS1 (by rw [esc]; exact rS_mem) ?_ (warV_mb a1) ?_) ?_
  · intro _ x n hx
    rw [esc] at hx
    have hx' : khW rS.bv = some (.schedContext x n) := hx
    rw [kh_rS] at hx'; cases hx'
    simp [scActive, activeSc, rootScV, idleScV, MIN_REFILLS]
  · intro y n hy
    have hy' : khW rS.bv = some (.schedContext y n) := hy
    rw [kh_rS] at hy'; cases hy'
    show refillSufficient (σw.consumedTime + (gctVal σw.machineState - σw.curTime)) _ = true
    rw [w_consumed]; exact suff_root
  · rintro ⟨r, s2, a2⟩ hr
    simp only at hr
    subst hr
    step with sched.cur_thread.spec' as ⟨ct, _⟩
    rw [if_pos trivial]
    exact (WP.spec_ok _).2 rfl

/-- **A dispatch pair of the witness entry exists** (one domain): the `FaultIP` write and a passing `budget_ok` on
the FL4 side, a passing budget check on the spec side. -/
theorem w_dispatch (hnd : numDomains = 1) : ∃ (s2 : WSt) (a2 : MachineState) (σb : State Unit),
    KFrontB (L := wL) warV ww σw.machineState s2 a2 ∧ BudgetAt σw σb true := by
  obtain ⟨⟨b, s2, a2⟩, hb, hbt⟩ := spec_exists (w_budget_ok hnd)
  simp only at hbt
  subst hbt
  obtain ⟨σb, hσb⟩ := w_budgetAt hnd
  exact ⟨s2, a2, σb, ⟨rT, wL.mem ww (Endp.regA rT layout.reg.FAULT_IP), cur_ww, by rw [w_wr_self]; exact hb⟩, hσb⟩

/-! ## `S3Pre` -/

/-- `StartS3.core` from the invoked slot's lookup, whose decoded cap meets the core restriction. -/
theorem w_core {n : I64} {s2 : WSt} {a2 : MachineState} {σb : State Unit}
    (h : KFrontB (L := wL) warV ww σw.machineState s2 a2) {sl : CslotPtr} {c : capability.Cap}
    (hl : LookAt rT (invokedCptr wst s2 rT n) σb sl c ∧ capAt (wL.mem s2) (cslotAddr sl) = ok c)
    (hcore : c = sctlC ∨ c = utC) :
    ∀ ct, sched.cur_thread wst s2 = ok ct →
      SelectedCoreScope (wL.cpu s2) (wL.mem s2) σb ct (invokedCptr wst s2 ct n) := by
  intro ct hct sl' c' hl' hc'
  obtain ⟨hcpu, hcur, -⟩ := w_front h
  rw [hcur] at hct
  cases ok_inj hct
  have e := hl.1.symm.trans hl'
  have e2 := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst e)
  have esl : sl = sl' := by
    have := congrArg Prod.fst e2
    simp only [Except.ok.injEq, Prod.mk.injEq] at this
    exact this.2
  subst esl
  have ec : c' = c := ok_inj (hc'.symm.trans hl.2)
  subst ec
  rcases hcore with rfl | rfl
  · exact hcpu.symm
  · exact hcpu

/-- **`S3Pre` at the witness, given `StartS3.core`.** -/
theorem s3Pre_ww_of_core (hnd : numDomains = 1) (n : I64) (c : Fl4Spec.Syscall) (hn : NativeSys n c)
    (core : ∀ (s2 : WSt) (a2 : MachineState) (σb : State Unit),
      KFrontB (L := wL) warV ww σw.machineState s2 a2 → BudgetAt σw σb true → InvokesCap n →
      ∀ ct, sched.cur_thread wst s2 = ok ct →
        SelectedCoreScope (wL.cpu s2) (wL.mem s2) σb ct (invokedCptr wst s2 ct n)) :
    S3Pre (L := wL) wst warV wAR ipiMR (.sys n c) ww σw.machineState σw :=
  ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, w_zvCt, hn, w_flags,
    { X := w_sinvXV, ct := w_nonIdle, ports := w_ports, uz := w_utZ, df := w_devRange, dp := w_gpmOut,
      ut := w_utInv'', rv := w_rv, air := fun s2 a2 σb _ h => w_air s2 a2 σb hnd h, core := core,
      idleVt := w_idleVtS }⟩

/-- **Non-vacuity, the SchedControl invocation** ([P] the backend, one domain). -/
theorem witness_schedControl (hk : virtKind = .vmx ∨ virtKind = .svm) (hnd : numDomains = 1) :
    VEAnyX (L := wL) warV wAR ww σw.machineState σw ∧
      S3Pre (L := wL) wst warV wAR ipiMR (.sys fl4_abi.syscall.SysCall .sysCall) ww σw.machineState σw :=
  ⟨veAnyX_ww hk _, s3Pre_ww_of_core hnd _ _ w_nativeSys fun _ _ _ h hBA _ =>
    w_core h (w_look_sc hnd h hBA) (Or.inl rfl)⟩

/-- **Non-vacuity, the Untyped invocation** ([P] the backend, one domain). -/
theorem witness_untyped (hk : virtKind = .vmx ∨ virtKind = .svm) (hnd : numDomains = 1) :
    VEAnyX (L := wL) warV wAR ww σw.machineState σw ∧
      S3Pre (L := wL) wst warV wAR ipiMR (.sys fl4_abi.syscall.SysNBSendWait .sysNBSendWait) ww σw.machineState σw :=
  ⟨veAnyX_ww hk _, s3Pre_ww_of_core hnd _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) fun _ _ _ h hBA _ =>
    w_core h (w_look_ut hnd h hBA) (Or.inr rfl)⟩

/-- **`core` is exercised at the witness, for both invocations** (one domain): at a concrete dispatch pair the current
thread is the root thread on core 0, the SchedControl slot (`SysCall`) and the Untyped slot (`SysNBSendWait`) are
looked up and decode to their caps (`LookAt`, `capAt`), and `SelectedCoreScope` holds there, its premise met:
`sctlC`'s core is the executing core, and the Untyped invocation runs on core 0. -/
theorem w_core_exercised (hnd : numDomains = 1) : ∃ (s2 : WSt) (a2 : MachineState) (σb : State Unit),
    KFrontB (L := wL) warV ww σw.machineState s2 a2 ∧ BudgetAt σw σb true ∧
    sched.cur_thread wst s2 = ok rT ∧ wL.cpu s2 = 0#u64 ∧
    (InvokesCap fl4_abi.syscall.SysCall ∧
      LookAt rT (invokedCptr wst s2 rT fl4_abi.syscall.SysCall) σb (rC.bv, [false, true, true]) sctlC ∧
      capAt (wL.mem s2) (cslotAddr (rC.bv, [false, true, true])) = ok sctlC ∧
      SelectedCoreScope (wL.cpu s2) (wL.mem s2) σb rT (invokedCptr wst s2 rT fl4_abi.syscall.SysCall)) ∧
    (InvokesCap fl4_abi.syscall.SysNBSendWait ∧
      LookAt rT (invokedCptr wst s2 rT fl4_abi.syscall.SysNBSendWait) σb (rC.bv, [false, true, false]) utC ∧
      capAt (wL.mem s2) (cslotAddr (rC.bv, [false, true, false])) = ok utC ∧
      SelectedCoreScope (wL.cpu s2) (wL.mem s2) σb rT (invokedCptr wst s2 rT fl4_abi.syscall.SysNBSendWait)) := by
  obtain ⟨s2, a2, σb, h, hBA⟩ := w_dispatch hnd
  obtain ⟨hcpu, hcur, -⟩ := w_front h
  have lsc := w_look_sc hnd h hBA
  have lut := w_look_ut hnd h hBA
  exact ⟨s2, a2, σb, h, hBA, hcur, hcpu,
    ⟨Or.inr (Or.inr (Or.inl rfl)), lsc.1, lsc.2, w_core h lsc (Or.inl rfl) rT hcur⟩,
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), lut.1, lut.2, w_core h lut (Or.inr rfl) rT hcur⟩⟩

end

end Fl4Proofs.P3.JBootQ.VWit

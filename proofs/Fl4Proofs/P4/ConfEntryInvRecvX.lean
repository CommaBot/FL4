/-
P4 (DESIGN.md §9), x86_64 confidentiality **W15 S2, Tier A (2/2): `SysReplyRecv`, `SysNBSendRecv`, `SysNBSendWait` at the root-thread pair** (`ConfEntryInvRecvX`,
over `ConfEntryInvIdX`; prefix `cewi_`).

The three syscalls are `getCapReg rg; handleInvocation false false true true; handleRecv true cr`. `cewi_inv_id` makes the invocation the identity, so the
body is the receive of `ConfEntryRecvPreX` at the same state: `cewz_hH` (every outcome is `cewu_post`, the idle thread runs) and the existing finish.
* `cewi_run_mem`, `cewi_event_pair`: the event stage in two runs (`NK` is carried along the clock and budget by `specBudget_true_shape`).
* `cewi_jpath`: `jPathAtMU44w_σ1` at any dispatch state whose caps are `σ1`'s (`σ1h`'s too). `cewi_label0`: after the `FaultIP` write the root's message-info
  word is 0, so its label is not `TCBSetEPTRoot` (the K6 half of `KDispHypsKVU44` is vacuous). `cewi_run_of`: the Rust run of a mid syscall at any
  `JReachU40` world with those caps.
* **`witPair_{replyRecv,nbSendRecv,nbSendWait}_closed_x`**: the input facts `PasRefined aagWX`, `ReadsEquivX`, `AffectsEquivX` of the two worlds and
  `w1h ≠ w1`; `∃`: two different Rust stores run `handle_syscall` at the number, both return `ok`, each ends at a spec outcome of `fl4KernelEntrySyscall true`
  (`RJ`); and **for all** pairs of spec outcomes of the two worlds, `ReadsEquivX ∧ AffectsEquivX` for `aagWX`.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf` (as `witPair_recvSys_closed_x`). No [J]/[S]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryInvIdX
import Fl4Proofs.P4.AcRecvS3b
import Fl4Proofs.P3.JBootQ1Disp

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.JBootQ
open fl4_core Classical Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.Sched Fl4Proofs.P2.Wit
open Fl4Proofs.P3.JBoot Fl4Proofs.P3.SInvR.G5 Fl4Proofs.P3.Vs

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}

/-- **`jPathAtMU44w_σ1` at a dispatch state whose caps are `σ1`'s.** -/
theorem cewi_jpath {σb : Fl4Spec.State Unit}
    (hcapb : ∀ p cref, capOpt (σb.kheap p) cref = capOpt (σ1.kheap p) cref)
    {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {s : S} {ar : A} {ct : U64} {ic bl cd fp : Bool} {cptr : U64} :
    JPathAtMU44w (L := L) arI NK6 AR Z s ar σb ct ic bl cd fp cptr := by
  intro info mi buf buffer r2 er argsU _ _ _ _ _ _ _ sl c e exs _ _ hgc _ _ _ _ hW
  have hcap : capOpt (σ1.kheap sl.1) sl.2 = some (absCap c) := by
    rw [← hcapb]
    obtain ⟨o, i⟩ := sl
    exact (getCap_set_iff σb o i (absCap c)).1 (congrArg Prod.fst hgc)
  have h1 := capAt1 (sl := sl) (c := absCap c) (by rw [SInvUZ.capAt_capOpt]; exact hcap)
  cases c
  all_goals first
    | (intro h; exact absurd h (hW _ rfl))
    | trivial
    | (exfalso; rcases h1 with e1 | ⟨-, e1⟩ | ⟨-, e1⟩ | ⟨-, e1⟩ <;> simp [absCap] at e1; done)

end

end

end Fl4Proofs.P3.JBootQ

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- The three mid syscalls with their register and the `handleRecv` flag. -/
def cewi_Mid (c : Syscall) (rg : Register) (cr : Bool) : Prop :=
  (c = .sysReplyRecv ∧ rg = replyRegister ∧ cr = true) ∨ (c = .sysNBSendRecv ∧ rg = nbsendRecvDest ∧ cr = true) ∨
  (c = .sysNBSendWait ∧ rg = replyRegister ∧ cr = false)

theorem cewi_hs_eq {c : Syscall} {rg : Register} {cr : Bool} (h : cewi_Mid c rg cr) :
    fl4HandleSyscall (Z := Unit) true c =
      (withoutPreemption (getCapReg rg) >>= fun d => fl4HandleInvocationR true false false true true d >>= fun _ =>
        withoutPreemption (handleRecv true cr) : PMonad Unit Unit) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl

/-- **The body of a mid syscall at an `NK` state is the receive.** -/
theorem cewi_body_mem {c : Syscall} {rg : Register} {cr : Bool} (h : cewi_Mid c rg cr) {s : State Unit} (hN : cewi_NK s)
    {y : Except Unit Unit × State Unit} (hy : y ∈ ((fl4HandleSyscall (Z := Unit) true c : PMonad Unit Unit) s).1) :
    ∃ x3 ∈ ((handleRecv true cr : SMonad Unit Unit) s).1, y = (Except.ok (), x3.2) := by
  rw [cewi_hs_eq h] at hy
  rcases bindE_mem hy with ⟨d, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨d', s1', g1, e1⟩ := liftE_mem h1
  have es1 : s1 = s := (Prod.mk.inj e1).2.trans ((roGetCapReg rg).ro s _ g1)
  rw [es1] at h2
  rcases bindE_mem h2 with ⟨u, s2, h3, h4⟩ | ⟨e, s2, h3, h4⟩
  swap
  · have := cewi_inv_id (rep := true) hN d _ h3
    cases (Prod.mk.inj this).1
  have h3' := cewi_inv_id (rep := true) hN d _ h3
  have es2 : s2 = s := (Prod.mk.inj h3').2
  rw [es2] at h4
  obtain ⟨a, s', g, e⟩ := liftE_mem h4
  exact ⟨(a, s'), g, e⟩

/-- **The decomposition of the mid-syscall event** (the `cewz_run_mem` shape; `NK` is carried to the state the body starts at). -/
theorem cewi_run_mem (hnd : numDomains = 1) {c : Syscall} {rg : Register} {cr : Bool} (hm : cewi_Mid c rg cr) {s : State Unit}
    (hN : cewi_NK s) {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, ∃ x2 ∈ (checkBudgetRestart x1.2).1,
      (x2.1 = true ∧ cewi_NK x2.2 ∧ ∃ x3 ∈ ((handleRecv true cr : SMonad Unit Unit) x2.2).1, x = (Except.ok (), x3.2)) ∨
      (x2.1 = false ∧ x = (Except.ok (), x2.2)) := by
  unfold NonDetE.handleE at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  unfold fl4HandleEvent at hy1
  rcases bindE_mem hy1 with ⟨a1, s1, h1, h1'⟩ | ⟨e, s1, h1, e1⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h1
    cases (Prod.mk.inj e').1
  obtain ⟨u1, s1, hts, e1⟩ := liftE_mem h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  rcases bindE_mem h1' with ⟨restart, s2, h2, h2'⟩ | ⟨e, s2, h2, e2⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h2
    cases (Prod.mk.inj e').1
  obtain ⟨r1, s2, hcb, e2⟩ := liftE_mem h2
  obtain ⟨er, rfl⟩ := Prod.mk.inj e2
  have er' : restart = r1 := Except.ok.inj er
  subst er'
  refine ⟨(u1, s1), hts, (restart, s2), hcb, ?_⟩
  by_cases hr : restart = true
  · left
    have hsb : (true, s2) ∈ (specBudget s).1 := ⟨(u1, s1), hts, by rw [hr] at hcb; exact hcb⟩
    have hkh := (specBudget_true_shape hnd hsb).1
    have hN2 : cewi_NK s2 := fun p cref c' h => hN p cref c' (by rw [← hkh]; exact h)
    refine ⟨hr, hN2, ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_pos hr] at h2'
    obtain ⟨x3, hx3, e3⟩ := cewi_body_mem hm hN2 h2'
    refine ⟨x3, hx3, ?_⟩
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx
  · right
    have hr' : restart = false := by simpa using hr
    refine ⟨hr', ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_neg hr] at h2'
    have e3 : y1 = (Except.ok (), s2) := h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx

/-- **The event stage of a mid syscall in two runs.** -/
theorem cewi_event_pair (hnd : numDomains = 1) {c : Syscall} {rg : Register} {cr : Bool} (hm : cewi_Mid c rg cr)
    (s t : State Unit) (hR : cewx2_R s t) (hP : cewu_P s ∧ cewi_NK s) :
    ∀ x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
      (fun _ => withoutPreemption preemptionPath)) s).1,
    ∀ y ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
      (fun _ => withoutPreemption preemptionPath)) t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2 := by
  intro x hx y hy
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := cewi_run_mem hnd hm hP.2 hx
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ := cewi_run_mem hnd hm (cewi_nk_R hR hP.2) hy
  obtain ⟨-, hR1, hE1, hS1⟩ := cewu_stepA hnd s t hR hP.1 x1 hx1 y1 hy1
  obtain ⟨hxy, hR2, hr, hE2⟩ := cewu_stepBR hnd x1.2 y1.2 hR1 ⟨hE1, hS1⟩ x2 hx2 y2 hy2
  rcases hxx with ⟨-, hN2x, x3, hx3, ex⟩ | ⟨hf, -⟩
  swap
  · exact absurd hr (by rw [hf]; decide)
  rcases hyy with ⟨-, hN2y, y3, hy3, ey⟩ | ⟨hf, -⟩
  swap
  · exact absurd (hxy ▸ hr) (by rw [hf]; decide)
  subst ex
  subst ey
  exact cewz_hH true cr x2.2 y2.2 hR2 hE2 (cewi_noEp_of_nk hN2x) x3 hx3 y3 hy3

/-! ## The Rust runs -/

theorem cewi_mid_not_inv {n : I64} {c : Syscall} {call bl don : Bool} (h : MidSys n c) : ¬ InvSys n call bl don := by
  intro hi
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hi with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> revert h <;>
    first
      | decide
      | (simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait,
          fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall])

theorem cewi_cur (hnd : numDomains = 1) {σ σb : State Unit} (hb : BudgetAt σ σb true)
    (hrt : σ.kheap rT.bv = some (.tcb rootTcbV)) (hcur : σ.curThread = rT.bv) : σb.curThread = rT.bv := by
  obtain ⟨σ0, h0, hbud⟩ := hb
  rw [hcur] at h0
  have e0 := cewk_fip_out hrt _ h0
  change σ0 = _ at e0
  subst e0
  rw [(specBudget_true_shape hnd hbud).2.1]
  exact hcur

/-- **After the `FaultIP` write the root's message-info word is 0**: the label read at a dispatch state is 0. -/
theorem cewi_label0 (hnd : numDomains = 1) {σ σb : State Unit} (hb : BudgetAt σ σb true)
    (hrt : σ.kheap rT.bv = some (.tcb rootTcbV)) (hcur : σ.curThread = rT.bv) {mi : MessageInfo}
    (h : getMessageInfo (Z := Unit) rT.bv σb = ({(mi, σb)}, False)) : mi.miLabel = 0 := by
  obtain ⟨σ0, h0, hbud⟩ := hb
  rw [hcur] at h0
  have e0 := cewk_fip_out hrt _ h0
  change σ0 = _ at e0
  subst e0
  have hk : σb.kheap rT.bv = some (.tcb { rootTcbV with
      tcbArch := archTcbContextSet (cewk_fipUc (archTcbContextGet rootTcbV.tcbArch)) rootTcbV.tcbArch }) := by
    rw [(specBudget_true_shape hnd hbud).1]
    simp
  have hmi' : mi = dataToMessageInfo ((archTcbContextSet (cewk_fipUc (archTcbContextGet rootTcbV.tcbArch))
      rootTcbV.tcbArch).tcbContext.userRegs msg_info_register) := by
    have h' := (congrArg Prod.fst (h.symm.trans (getMessageInfo_eq hk)))
    exact congrArg Prod.fst (Set.singleton_eq_singleton_iff.1 h')
  have hne : msg_info_register ≠ faultRegister := by decide
  rw [hmi']
  simp [dataToMessageInfo, archTcbContextSet, archTcbContextGet, cewk_fipUc, rootTcbV, idleTcbV, initArchTcb, emptyContext,
    Function.update_apply, hne]

/-- **A Rust run of a mid syscall** at any `JReachU40` world of the witness platform whose caps are `σ1`'s and whose root TCB is `σ1`'s
(`kernel_entry_reachU45nv`, clause `hSys`; `KDispHypsKVU44` by `cewi_jpath` and `cewi_label0`). -/
theorem cewi_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread) (hcap : ∀ p cref, capOpt (σ.kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref)
    (hrt : σ.kheap rT.bv = some (.tcb rootTcbV)) (hcur : σ.curThread = rT.bv) (n : I64) (c : Syscall) (hn : MidSys n c)
    (hfl : ∀ ct v, sched.cur_thread wst s = ok ct → obj.Tcb.flags wst ct (wL.wr s (Endp.regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄) :
    ∃ r σ', syscall.handle_syscall wst JBoot.warI1 s σ.machineState n = ok r ∧
      ((), σ') ∈ (fl4KernelEntrySyscall (Z := Unit) true c σ).1 ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, σ', hm, hrj, -⟩ := outOf_spec (hSys n c hct (Or.inr (Or.inr (Or.inr hn))) hfl
    (fun σb hb V' Ac' Lst' D' s' a' _ hJ' => by
      have hcapb : ∀ p cref, capOpt (σb.kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref := fun p cref =>
        (budgetAt_capOpt h3 hb p cref).trans (hcap p cref)
      refine KDispHypsKVU44.of_w (W := NK6) ⟨fun _ _ _ _ _ _ => cewi_jpath hcapb, fun _ _ _ _ _ _ => cewi_jpath hcapb⟩
        ⟨fun ct call bl don _ hi => absurd hi (cewi_mid_not_inv hn), ?_⟩
      intro ct rg sr cr hct' hm info mi buf buffer r2 er argsU a1 a2 a3 a4 a5 a6 a7 sl c' e exs a8 a9 a10 a11 a12 a13 a14 hW'
      exfalso
      obtain ⟨p, hp, hl⟩ : ∃ p, c' = .Thread p ∧ info.label = fl4_abi.label.TCBSetEPTRoot := by
        by_contra hne
        exact hW' (fun p hp hl => hne ⟨p, hp, hl⟩)
      obtain ⟨hcb, -⟩ := hJ'.curEq hct'
      have hlab := (hJ'.frontJ hJ'.xferH.1 hJ'.xferH.2.1 hct' a1 a2 a3 a4 a5 a6).1
      have hctr : ct.bv = rT.bv := hcb.symm.trans (cewi_cur h3 hb hrt hcur)
      rw [hctr] at a2
      have h0 := cewi_label0 h3 hb hrt hcur a2
      have : (fl4_abi.label.TCBSetEPTRoot).bv = 0 := by rw [← hl]; exact hlab.trans h0
      revert this
      first | decide | (unfold fl4_abi.label.TCBSetEPTRoot; decide) | simp [fl4_abi.label.TCBSetEPTRoot]))
  exact ⟨r, σ', hr, hm, hrj⟩

/-! ## The closed pair -/

theorem cewi_hid_cap : ∀ p cref, capOpt (σ1h.kheap p) cref = capOpt (JBootQ.σ1.kheap p) cref := fun p cref => by
  rw [Fl4Proofs.P3.VmFin.capOpt_eq_capAt, Fl4Proofs.P3.VmFin.capOpt_eq_capAt, σ1h_capAt]

theorem cewi_hid_rt : σ1h.kheap rT.bv = some (.tcb rootTcbV) := by
  rw [σ1h_kheap, Function.update_of_ne (by decide)]
  exact kh1_rT

/-- **All pairs of spec outcomes** of a mid syscall from the two worlds are `ReadsEquivX ∧ AffectsEquivX`. -/
theorem cewi_pair_all (hnd : numDomains = 1) {c : Syscall} {rg : Register} {cr : Bool} (hm : cewi_Mid c rg cr)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ a ∈ ((fl4KernelEntrySyscall (Z := Unit) true c JBootQ.σ1)).1, ∀ b ∈ ((fl4KernelEntrySyscall (Z := Unit) true c σ1h)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) := by
  intro a ho₁ b ho₂
  unfold fl4KernelEntrySyscall at ho₁ ho₂
  obtain ⟨y1, hy1, w, hw, ho₁⟩ := ho₁
  obtain ⟨y2, hy2, w', hw', ho₂⟩ := ho₂
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewu_R cewu_E_σ1 w hw w' hw'
  have hNw : cewi_NK w.2 := cewi_nk_fip cewi_nk_one hw
  exact cewv_pair_conf2 (P := fun s => cewu_P s ∧ cewi_NK s) hnd (fun s t hR hP => cewi_event_pair hnd hm s t hR hP) hRw
    ⟨⟨hEw, hSuf w hw⟩, hNw⟩ xExt a ho₁ b ho₂

/-- **A closed three-label, 0-`[J]` Rust-level two-run non-interference theorem for a mid syscall** (module docstring). -/
theorem witPair_mid_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (n : I64) (c : Syscall) (rg : Register) (cr : Bool) (hn : MidSys n c) (hm : cewi_Mid c rg cr)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    (PasRefined aagWX σ1D ∧ PasRefined aagWX σ1hD ∧ ReadsEquivX aagWX σ1D σ1hD ∧ AffectsEquivX aagWX ExL.lo σ1D σ1hD ∧
      w1h ≠ JBootQ.w1) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState n = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState n = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true c JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true c σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ ((fl4KernelEntrySyscall (Z := Unit) true c JBootQ.σ1)).1, ∀ b ∈ ((fl4KernelEntrySyscall (Z := Unit) true c σ1h)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) := by
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨r₁, σ₁', hr₁, hm₁, hj₁⟩ := cewi_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle (fun _ _ => rfl)
    (by rw [σ1_kheap]; exact kh1_rT) σ1_cur n c hn w1_hfl
  obtain ⟨r₂, σ₂', hr₂, hm₂, hj₂⟩ := cewi_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle cewi_hid_cap cewi_hid_rt σ1_cur n c hn
    w1h_hfl
  exact ⟨⟨cewx1_refined, cewx1_refinedH, cewx_readsEq, cewx_affectsEq, w1h_ne⟩,
    ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂⟩, cewi_pair_all hnd hm hSuf⟩

theorem witPair_replyRecv_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    (PasRefined aagWX σ1D ∧ PasRefined aagWX σ1hD ∧ ReadsEquivX aagWX σ1D σ1hD ∧ AffectsEquivX aagWX ExL.lo σ1D σ1hD ∧
      w1h ≠ JBootQ.w1) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysReplyRecv = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysReplyRecv = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysReplyRecv JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysReplyRecv σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ ((fl4KernelEntrySyscall (Z := Unit) true .sysReplyRecv JBootQ.σ1)).1,
      ∀ b ∈ ((fl4KernelEntrySyscall (Z := Unit) true .sysReplyRecv σ1h)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :=
  witPair_mid_closed_x O hFpu hFW hCfg _ .sysReplyRecv replyRegister true (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) hSuf

theorem witPair_nbSendRecv_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    (PasRefined aagWX σ1D ∧ PasRefined aagWX σ1hD ∧ ReadsEquivX aagWX σ1D σ1hD ∧ AffectsEquivX aagWX ExL.lo σ1D σ1hD ∧
      w1h ≠ JBootQ.w1) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysNBSendRecv = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysNBSendRecv = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSendRecv JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSendRecv σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ ((fl4KernelEntrySyscall (Z := Unit) true .sysNBSendRecv JBootQ.σ1)).1,
      ∀ b ∈ ((fl4KernelEntrySyscall (Z := Unit) true .sysNBSendRecv σ1h)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :=
  witPair_mid_closed_x O hFpu hFW hCfg _ .sysNBSendRecv nbsendRecvDest true (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hSuf

theorem witPair_nbSendWait_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    (PasRefined aagWX σ1D ∧ PasRefined aagWX σ1hD ∧ ReadsEquivX aagWX σ1D σ1hD ∧ AffectsEquivX aagWX ExL.lo σ1D σ1hD ∧
      w1h ≠ JBootQ.w1) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState fl4_abi.syscall.SysNBSendWait = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState fl4_abi.syscall.SysNBSendWait = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSendWait JBootQ.σ1).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysNBSendWait σ1h).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ ((fl4KernelEntrySyscall (Z := Unit) true .sysNBSendWait JBootQ.σ1)).1,
      ∀ b ∈ ((fl4KernelEntrySyscall (Z := Unit) true .sysNBSendWait σ1h)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) :=
  witPair_mid_closed_x O hFpu hFW hCfg _ .sysNBSendWait replyRegister false (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hSuf

end

end Fl4Proofs.P4

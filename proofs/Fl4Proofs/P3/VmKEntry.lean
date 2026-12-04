/-
P3 (mmuAD gen 42b84): **FL4's x86 kernel entry at `VmEptState`**.

`VmEptState.kernel_entry` refines native syscall entry against
`fl4KernelEntrySyscallVF on rc true c`. The other arms cover VMEnter, ordinary
unknown and trapped syscalls, host interrupts, user and VM faults, and
both stalled and unstalled VCPU exit.

The proved `VmEptState` pieces are wired end to end: the `FAULT_IP` write (`JAtZB.regWrJ`, `VmEptState.ofNat`), the
invoking syscalls' `handle_invocation` (P3/VmInvAfter's `VmEptState.handleInvocationE`, i.e. P3/VmHandleTop's
`VmEptState.handleInvocation` with the front reads discharged) and `after_invocation` (`VmEptState.afterV`: the
preempted arm by P3/VmPreempt's `VmEptPre.preemptPathVFk`, its `¬ RunningVM` by P3/VmHiErr's `hiVF_err_nrvm`), the
ReplyRecv / NBSendRecv / NBSendWait skeleton (invocation, `after_invocation`, the receive only when not preempted),
and the exit `syscall.finish` (P3/VmFinish's `VmEptState.finishVF`: `scheduleVF`, `activateV`, `checkCur`).

* Spec: `specFrontVF on rc c σ` (the `FaultIP` write and the handled extended event, native `specFront`),
  `mem_kentryVF`, `mem_hevVF`, `mem_frontVF_stop` / `_ok` / `_err`; `InvArgs`, `DispPostVE`.
* **`VmEptState.dispatchV`**: `dispatch_syscall` at a dispatch state for every native number, against
  `fl4HandleSyscallVF on rc true c` (its preempted outcomes followed by `preemptionPathVF on rc`).
* `KFinVE` (the finish facts at one finish state) and **`KEntryArmsV`** (the per-entry arm premises), both [J].
* **`VmEptState.kernel_entry`**: `handle_syscall n` from a `VmEptState` entry state, for a native number `n` with
  the trap flag clear after the `FaultIP` write (exactly the native `kernel_entry_reachU8V`'s syscall conjunct:
  `NativeSys n c` and its `hflag`; the `TRAP_SYSCALLS` / out-of-range numbers are U8V's separate unknown-syscall
  event conjunct, see below), ends in an outcome of `fl4KernelEntrySyscallVF on rc true c σ` with `VEAny` after.

Named premises (all [J], in the ONE record `KEntryArmsV on rc n c s a σ`, each a per-entry statement at the states
the entry reaches, pinned as the native `KDispHypsKVU7` / `KFinEv8` pin theirs by `KFrontB` / `KFrontF` /
`BudgetAt` / the spec outcomes):
* `budget` — `budget_ok` after the `FAULT_IP` write (native XTopJointKEntry8B `JAtZ.budgetOkB`, XTopJointBudgetOk*
  `JAtZ.budgetOkJ` / `T` / `TR` / `F`; JAtZ only);
* `fast` — the `SysReplyRecv` fast path `fastpath.reply_recv` (native StPostRR* / P1 `FastAgree`, P3JSysSt's
  `FastAcc.of_rrpre`; JAtZ only): accepted, an outcome of the entry; declined, the state unchanged;
* `disp` — the decode and invocation of the looked-up cap for Send / NBSend / Call and the first phase of the mid
  syscalls, `VmEptState.handleInvocation`'s `hDisp` passed through (`VDispAt`; P3/VmDisp's `VDispPostVE`, proved by
  `VmEptState.decodeDisp` for the VM-side caps; the native caps' producers are the JAtZ decode leaves,
  XTopJointKEntry23P `decOK_JMU`, P3JInvCls `InvDecSt`);
* `orc` — ruling item 3: `VmOrc st on rc` at every preempted outcome of the invocation and its related FL4 state
  (P3/VmOracle; native has no oracle);
* `recv` — `handle_recv` for Recv / NBRecv / Wait / NBWait at the dispatch state (native XTopJointRecv*,
  IpcRecvTop(H), P3JRecvCls `handle_recvJStG`; JAtZ only);
* `recvMid` — `handle_recv` after a non-preempted first phase of ReplyRecv / NBSendRecv / NBSendWait (native
  XTopJointKEntry8 `JMidRecvHyp`, P3JMidCls `MidRecvSw`; JAtZ only);
* `yield` — `handle_yield` (native XTopJointYieldSys; JAtZ only);
* `fin` — `KFinVE` at every finish state (native G7eTail `KFinEv8` / `KFinAtR8`: `hd`, `arch` = `ArchSwF`, `archNd`,
  `idle` = `IdleVt`, `FpuOwnOK` (native: from `SInvB`), and `VmOrc` at the finish state).

Other hypotheses: the entry facts `Entered σ`, the current thread in no ready queue, its fault handler valid (as
`VmEptState.handleFaultV`), the native `NativeSys n c` and `hflag`; the platform records of the proved pieces
([P] `ARIface`, `ArchTotal`, `ZvVirtAgree`, `MachPlat`, `MRKeep`, `PPPlatA`, `IrqPlatA`, `TimeAgree`, `ArchRefines`,
the `sporadic` / `ticks_to_us` constants, `numDomains = 1`) and `SetDlDet` (the timer's deadline write determinate;
native U8V derives it from its [P] `SetDlDetR MR` and `MR` at the entry, `setDlDet_of`; `sniHyp_of` / `sendHyp_of`
then give `finishVF`'s `SniHyp` / `SendHyp`). The unknown-syscall / `TRAP_SYSCALLS` entry (FL4's
`unknown_syscall_fault` / `handle_unknown_syscall`, the spec's `unknownSyscall` event, which includes VMEnter) is,
as in U8V, handled by the separate event theorems below.

The fault, trap, ordinary unknown syscall and host IRQ entries use the native event
projections. `ValidMachineTime` [J] supplies the clock agreement through `MachPlat.nowAgree`
(or `nowAgree_gai` after a fresh IRQ read). `Sched.OffReady` [J] supplies the refill ordering for
the shared `ScChargeH` budget proof. Host IRQ uses `ValidIrqMasks` [J] and `IrqHw` [P].
The fault arms reuse `UserHw` [P] and `VmfHw` [P]. The ordinary unknown syscall
uses the native `UnkSys` and `NoDbgSys` scope, `StoreExt` [P], and `FastFaultOK` [J]
for the outer entry equivalence. The ordinary trap requires the native (v < 256)
vector bound. The saved VCPU vector uses the Stage-2 single-core exclusion of
vectors 126 and 127 [S] and the separate `VirtExitIrqF` operation.
All entries use the same `KFinVE` finish facts, including `ArchSwF`, `ArchNdF`,
`NdOK`, `FpuOwnOK`, and `IdleVt`.

No existing statement changed. New file.
-/
import Fl4Proofs.P3.VmInvAfter
import Fl4Proofs.P3.VmEnterSetup
import Fl4Proofs.P3.VmExitClock
import Fl4Proofs.P3.XTopJointKEntryEv6
import Fl4Spec.Ext.VirtExitIrqF
import Fl4Proofs.P3.VmFinish
import Fl4Proofs.P3.XTopJointKEntry8
import Fl4Proofs.P3.XTopJointKEntry29
import Fl4Proofs.P3.XTopJointKEntry26MD
import Fl4Proofs.P3.XTopJointKEntry27
import Fl4Proofs.P3.ScSniProof
import Fl4Proofs.P3.XTopJointKEntry13P
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section Spec
open Fl4Spec

/-- The `FaultIP` write then the handled extended event: what `fl4CallKernelVF` runs before the exit (native
`specFront`). -/
def specFrontVF (on rc : ObjRef → Bool) (c : Syscall) (σ : State Unit) : Set (Except Unit Unit × State Unit) × Prop :=
  (fl4SyscallFaultIP (Z := Unit) σ.curThread >>= fun _ =>
    ExceptT.run (NonDetE.handleE (fl4HandleEventVF on rc true (.syscallEvent c))
      (fun _ => withoutPreemption (preemptionPathVF on rc)))) σ

/-- An outcome of `specFrontVF` then of the exit is an outcome of the extended syscall entry (native `mem_kentry`). -/
theorem mem_kentryVF {on rc : ObjRef → Bool} {σ σ' : State Unit} {c : Syscall} {x : Except Unit Unit × State Unit}
    (hx : x ∈ (specFrontVF on rc c σ).1) (hT : ((), σ') ∈ (fl4KernelExitVF (Z := Unit) on rc x.2).1) :
    ((), σ') ∈ (fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 := by
  obtain ⟨u, hu, hh⟩ := mem_bind_elim hx
  unfold fl4KernelEntrySyscallVF fl4CallKernelVF
  exact mem_bind_nd (x := (σ.curThread, σ)) rfl (mem_bind_nd hu (mem_bind_nd hh hT))

/-- The handled extended syscall event from a budget outcome (native `mem_fl4HandleEvent`). -/
theorem mem_hevVF {on rc : ObjRef → Bool} {σ0 σb : State Unit} {b : Bool} {c : Syscall}
    (hb : (b, σb) ∈ (specBudget σ0).1) {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((NonDetE.whenE (b = true) (fl4HandleSyscallVF (Z := Unit) on rc true c)).run σb).1) :
    y ∈ ((fl4HandleEventVF (Z := Unit) on rc true (.syscallEvent c)).run σ0).1 := by
  obtain ⟨u, hu, hr⟩ := mem_bind_elim hb
  unfold fl4HandleEventVF
  exact mem_bindE_ok (mem_liftE hu) (mem_bindE_ok (mem_liftE hr) hy)

theorem mem_frontVF_stop {on rc : ObjRef → Bool} {c : Syscall} {σ σ0 σb : State Unit}
    (hF : ((), σ0) ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1) (hb : (false, σb) ∈ (specBudget σ0).1) :
    ((.ok (), σb) : Except Unit Unit × State Unit) ∈ (specFrontVF on rc c σ).1 :=
  mem_bind_nd hF (mem_handleE_ok (mem_hevVF hb mem_whenE_false))

theorem mem_frontVF_ok {on rc : ObjRef → Bool} {c : Syscall} {σ σ0 σb : State Unit}
    (hF : ((), σ0) ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1) (hb : (true, σb) ∈ (specBudget σ0).1)
    {y : Except Unit Unit × State Unit} (hy : y ∈ ((fl4HandleSyscallVF (Z := Unit) on rc true c).run σb).1)
    (hy1 : y.1 = .ok ()) : ((.ok (), y.2) : Except Unit Unit × State Unit) ∈ (specFrontVF on rc c σ).1 := by
  have hy' : ((.ok (), y.2) : Except Unit Unit × State Unit) ∈
      ((fl4HandleSyscallVF (Z := Unit) on rc true c).run σb).1 := by rw [← hy1]; exact hy
  exact mem_bind_nd hF (mem_handleE_ok (mem_hevVF hb (mem_whenE_true hy')))

theorem mem_frontVF_err {on rc : ObjRef → Bool} {c : Syscall} {σ σ0 σb : State Unit}
    (hF : ((), σ0) ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1) (hb : (true, σb) ∈ (specBudget σ0).1)
    {y : Except Unit Unit × State Unit} (hy : y ∈ ((fl4HandleSyscallVF (Z := Unit) on rc true c).run σb).1)
    (hy1 : y.1 = .error ()) {z : Unit × State Unit} (hz : z ∈ (preemptionPathVF (Z := Unit) on rc y.2).1) :
    ((.ok (), z.2) : Except Unit Unit × State Unit) ∈ (specFrontVF on rc c σ).1 := by
  have hy' : ((.error (), y.2) : Except Unit Unit × State Unit) ∈
      ((fl4HandleSyscallVF (Z := Unit) on rc true c).run σb).1 := by rw [← hy1]; exact hy
  exact mem_bind_nd hF (mem_handleE_err (mem_hevVF hb (mem_whenE_true hy')) (mem_liftE hz))

end Spec

section
open Fl4Proofs.P1 Sched Ipc Notif Classical
open Fl4Spec in
private theorem saved_mask_ack (σ : State Unit) (i : Irq) :
    doMachineOp (Z := Unit) (do maskInterrupt true i; ackInterrupt i) σ =
      ({((), maskMs σ i true)}, False) := by
  apply doMachineOp_single
  unfold maskInterrupt ackInterrupt
  rw [Notif.nd_bind_one (by rfl)]
  rfl

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
variable {Z : XSets} {H : Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D V X : Set U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- [S] The two cross-core IPI lines are outside the single-core-view
guest-exit boundary (`crates/fl4-core/src/arch/x86_64/layout.rs:111–122`,
`MachPlat.noIpi`, KENTRY-PLAN 1049–1057). Device vectors can have become
inactive by the time FL4 reads the IRQ state under the gate. -/
def SavedIrqScope (w : U64) (i : Fl4Spec.Irq) : Prop :=
  w.val = i.toNat ∧ i ≠ 126 ∧ i ≠ 127

set_option maxHeartbeats 4000000 in
/-- Handle a saved host IRQ against the extended VCPU-exit handler. -/
theorem VmEptState.handleSavedIrqV (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hVA : ZvVirtAgree arI) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {on rc : Fl4Spec.ObjRef → Bool}
    (hO : VmOrc st on rc s σ) (hMR : MR a σ.machineState)
    (w : U64) (i : Fl4Spec.Irq) (hs : SavedIrqScope w i) :
    interrupt.handle_interrupt st arI s a w ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleSavedIrqVF (Z := Unit) on rc i σ).1,
        VEAny (L := L) arI AR r.1 r.2 z.2 ∧ MR r.2 z.2.machineState ⦄ := by
  obtain ⟨hwi, h126, h127⟩ := hs
  have hwide := setWidth8_eq hwi
  have h256 : w.val < 256 := by rw [hwi]; exact i.isLt
  have hwne126 : w.val ≠ 126 := fun e => h126 (BitVec.eq_of_toNat_eq (hwi.symm.trans e))
  have hwne127 : w.val ≠ 127 := fun e => h127 (BitVec.eq_of_toNat_eq (hwi.symm.trans e))
  by_cases hin : i ≤ Fl4Spec.maxIRQ ∧ σ.interruptStates i = .irqInactive
  · obtain ⟨hle, hst⟩ := hin
    have hlow : ¬ w > 127#u64 := by
      have hn := BitVec.le_def.1 hle
      change i.toNat ≤ 125 at hn
      scalar_tac
    have h128 : w.val < 128 := by
      have hn := BitVec.le_def.1 hle
      change i.toNat ≤ 125 at hn
      omega
    have B := J.1.1
    have hR : IrqRel (L.mem s) (L.ksb s) σ := B.xtop.fin.1.1.2.2.2.1
    have heSt := hR.st w h128
    have hei : (BitVec.ofNat 8 w.val : Fl4Spec.Irq) = i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hwi, Nat.mod_eq_of_lt i.isLt]
    rw [hei, hst] at heSt
    have hz := (irqSt_inactive _).1 heSt.symm
    unfold interrupt.handle_interrupt
    rw [irq_max_eq, bind_ok, if_neg hlow, irq_state_eq', bind_ok, hz]
    have hn1 : (0#u64 : U64) ≠ 1#u64 := by decide
    have hn2 : (0#u64 : U64) ≠ 2#u64 := by decide
    have hn3 : (0#u64 : U64) ≠ 3#u64 := by decide
    simp only [irqSig_eq, irqTimer_eq, irqIpi_eq, irqInactive_eq, if_neg hn1, if_neg hn2, if_neg hn3,
      if_pos rfl, bind_ok, uncurry_apply_pair]
    obtain ⟨a1, he, hm⟩ := P1.spec_ex_fd (hM.mask a w true σ.machineState hMR h256)
    rw [hwide] at hm
    have ha1 := hARI.mask _ _ _ B.ar (Or.inr (Or.inl ⟨w, true, he⟩))
    rw [he]
    simp only [if_true, bind_ok, uncurry_apply_pair]
    refine WP.spec_bind (WP.spec_and (hIA.ackAR a1 w _ ha1) (hM.ack a1 w _ hm)) ?_
    intro a2 ha2
    obtain ⟨Lst2, B2, F2⟩ := B.msArJ (maskMs σ i true).machineState a2 rfl (fun _ => ha2.1)
    have hmem : ((), maskMs σ i true) ∈ (Fl4Spec.handleSavedIrqVF (Z := Unit) on rc i σ).1 := by
      unfold Fl4Spec.handleSavedIrqVF
      rw [if_pos ⟨hle, hst⟩, saved_mask_ack]
      exact Set.mem_singleton _
    exact (WP.spec_ok _).2 ⟨_, hmem, (J.ofNat (V' := Z.vs) B2 F2).any arI, ha2.2⟩
  · have h : i > Fl4Spec.maxIRQ ∨ σ.interruptStates i ≠ .irqInactive := by
      by_cases hi : i > Fl4Spec.maxIRQ
      · exact Or.inl hi
      · exact Or.inr fun hst => hin ⟨BitVec.not_lt.1 hi, hst⟩
    rw [Fl4Spec.handleSavedIrqVF_eq on rc i σ h]
    refine WP.spec_mono (J.handleIrqVFk hARI hAT hVA hARI.toARKeep hPA.minBudget
      (on := on) (rc := rc) hO hMR w i hwi hwne126 hwne127
      (fun a1 c ha => hIA.ackAR a1 w c ha)
      (fun a0 a1 σ0 hm he => ?_) (fun a1 ms hm => hM.ack a1 w ms hm)
      (msig_sendSignalVF hAT hM hMK on rc)) ?_
    · have hm1 := hM.mask a0 w true σ0.machineState hm h256
      rw [he, WP.spec_ok, hwide] at hm1
      exact hm1
    · rintro res (⟨hst, hfail⟩ | ⟨z, hz, ⟨⟨V1, Ac1, Lst1, D1, J1⟩, _⟩, hm⟩)
      · have hgt := h.resolve_right (fun hne => hne hst)
        rw [Fl4Spec.handleInterruptVF, if_pos hgt, saved_mask_ack] at hfail
        exact hfail.elim
      · exact ⟨z, hz, J1.any arI, hm⟩

end


section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop)

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

/-- The invocation flags of an invoking syscall number: Send / NBSend / Call (first phase off), or the first phase
of ReplyRecv / NBSendRecv / NBSendWait. -/
def InvArgs (n : I64) (c : Fl4Spec.Syscall) (call bl don fp : Bool) : Prop :=
  (InvSys n call bl don ∧ fp = false) ∨ (MidSys n c ∧ call = false ∧ bl = false ∧ don = true ∧ fp = true)

/-- **The dispatch's post**: an outcome of `fl4HandleSyscallVF on rc true c`, `VEAny` after when not preempted, else
after an outcome of `preemptionPathVF on rc`. -/
def DispPostVE (on rc : Fl4Spec.ObjRef → Bool) (c : Fl4Spec.Syscall) (σ : Fl4Spec.State Unit) (r : S × A) : Prop :=
  ∃ y ∈ ((Fl4Spec.fl4HandleSyscallVF (Z := Unit) on rc true c).run σ).1,
    (y.1 = .ok () ∧ VEAny (L := L) arI AR r.1 r.2 y.2) ∨
    (y.1 = .error () ∧ ∃ z ∈ (Fl4Spec.preemptionPathVF (Z := Unit) on rc y.2).1, VEAny (L := L) arI AR r.1 r.2 z.2)

/-- **[J] The finish facts at one finish state** (module docstring; native G7eTail `KFinAtR8` plus what
`VmEptState.scheduleVF` asks beyond it). -/
structure KFinVE (on rc : Fl4Spec.ObjRef → Bool) (Z : XSets) (H : P1.Heap) (Cs : Set U64) (s : S)
    (σ : Fl4Spec.State Unit) : Prop where
  /-- [J] The native scheduler domain readiness condition. -/
  hd : σ.domainTime ≠ 0 ∨ NdOK (L := L) s σ
  /-- [J] The oracles agree with FL4 at the finish state (P3/VmOracle `VmOrc`). -/
  orc : VmOrc st on rc s σ
  /-- [J] native `KFinAtR8.arch`. -/
  arch : ArchSwF st arI Z.N Z.T Z.C Z.c
  /-- [J] native `KFinAtR8.archNd`. -/
  archNd : ArchNdF st Z.N Z.T Z.C Z.c
  /-- [J] the FPU owner (native: `SInvB`'s `sinvB_front_fo`). -/
  fo : FpuOwnOK σ
  /-- [J] native `KFinAtR8.idle` (INV-PLAN §1.U3L D7). -/
  idle : IdleVt σ

/-- **[J] The per-entry arm premises of `VmEptState.kernel_entry`** (module docstring: one field per unported
native arm, each naming the native lemma family it ports). -/
structure KEntryArmsV (on rc : Fl4Spec.ObjRef → Bool) (n : I64) (c : Fl4Spec.Syscall) (s : S) (a : A)
    (σ : Fl4Spec.State Unit) : Prop where
  /-- [J] `budget_ok` after the `FAULT_IP` write (ports XTopJointKEntry8B `JAtZ.budgetOkB`, XTopJointBudgetOk*). -/
  budget : ∀ (ct v : U64) (σ0 : Fl4Spec.State Unit), sched.cur_thread st s = ok ct →
    ((), σ0) ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1 →
    VEAny (L := L) arI AR (L.wr s (regA ct layout.reg.FAULT_IP) v) a σ0 →
    syscall.budget_ok st arI (L.wr s (regA ct layout.reg.FAULT_IP) v) a ⦃ r =>
      ∃ σb, (r.1, σb) ∈ (specBudget σ0).1 ∧ VEAny (L := L) arI AR r.2.1 r.2.2 σb ⦄
  /-- [J] the `SysReplyRecv` fast path (ports StPostRR*, P1 `FastAgree`): accepted, an outcome of the entry;
  declined, the state unchanged. -/
  fast : n = fl4_abi.syscall.SysReplyRecv → ∀ (s2 : S) (a2 : A) (σb : Fl4Spec.State Unit),
    KFrontB (L := L) arI s a s2 a2 → BudgetAt σ σb true → VEAny (L := L) arI AR s2 a2 σb →
    fastpath.reply_recv st arI s2 a2 ⦃ r =>
      (r.1 = true → ∃ σ', ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
        VEAny (L := L) arI AR r.2.1 r.2.2 σ') ∧ (r.1 = false → r.2 = (s2, a2)) ⦄
  /-- [J] the decode and invocation of the looked-up cap (`VmEptState.handleInvocation`'s `hDisp`; ports the native
  decode leaves, XTopJointKEntry23P `decOK_JMU`, P3JInvCls `InvDecSt`, P3JMidInv `MidDecSt`). -/
  disp : ∀ (s2 : S) (a2 : A) (σb : Fl4Spec.State Unit), KFrontB (L := L) arI s a s2 a2 → BudgetAt σ σb true →
    ∀ (V X : Set U64) (XL : U64 → Nat) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64) (Lst : U64 → List U64)
      (D : Set U64), VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s2 a2 σb →
    ∀ (ct : U64), sched.cur_thread st s2 = ok ct → ZvCtRun σb ct → ∀ (call bl don fp : Bool) (cptr : U64), InvArgs n c call bl don fp →
      VDispNativeAt (L := L) arI AR MR on rc Z s2 a2 σb ct call bl don fp cptr
  /-- [J] ruling item 3: `VmOrc` at the invocation's preempted outcomes (P3/VmOracle). -/
  orc : ∀ (σb : Fl4Spec.State Unit), BudgetAt σ σb true → ∀ (call bl don fp : Bool) (cptr : Fl4Spec.CapRef),
    InvArgs n c call bl don fp →
    ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true call bl don fp cptr).run σb).1, y.1 = .error () →
      ∀ (s1 : S) (a1 : A), (∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s1 a1 y.2) →
        VmOrc st on rc s1 y.2
  /-- [J] `handle_recv` of Recv / NBRecv / Wait / NBWait (ports XTopJointRecv*, IpcRecvTop(H), P3JRecvCls). -/
  recv : ∀ (bl cr : Bool), RecvSys n bl cr → ∀ (s2 : S) (a2 : A) (σb : Fl4Spec.State Unit),
    KFrontB (L := L) arI s a s2 a2 → BudgetAt σ σb true → VEAny (L := L) arI AR s2 a2 σb →
    syscall.handle_recv st arI s2 a2 bl cr ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) bl cr σb).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄
  /-- [J] `handle_recv` after a non-preempted first phase of ReplyRecv / NBSendRecv / NBSendWait (ports
  XTopJointKEntry8 `JMidRecvHyp`, P3JMidCls `MidRecvSw`). -/
  recvMid : ∀ (rg : U64) (sr : Fl4Spec.Register) (cr : Bool), MidSysR n c rg sr cr →
    ∀ (σb : Fl4Spec.State Unit), BudgetAt σ σb true → ∀ (cptr : Fl4Spec.CapRef),
    ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true false false true true cptr).run σb).1,
      y.1 = .ok () → ∀ (s1 : S) (a1 : A), VEAny (L := L) arI AR s1 a1 y.2 →
        syscall.handle_recv st arI s1 a1 true cr ⦃ r =>
          ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) true cr y.2).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄
  /-- [J] `handle_yield` (ports XTopJointYieldSys). -/
  yield : n = fl4_abi.syscall.SysYield → ∀ (s2 : S) (a2 : A) (σb : Fl4Spec.State Unit),
    KFrontB (L := L) arI s a s2 a2 → BudgetAt σ σb true → VEAny (L := L) arI AR s2 a2 σb →
    syscall.handle_yield st arI s2 a2 ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleYield (Z := Unit) σb).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄
  /-- [J] the finish facts at every finish state (ports G7eTail `KFinEv8` / `KFinAtR8`). -/
  fin : ∀ x ∈ (specFrontVF on rc c σ).1, ∀ (s' : S) (a' : A), KFrontF (L := L) arI n s a s' a' →
    ∀ (V X : Set U64) (XL : U64 → Nat) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64) (Lst : U64 → List U64)
      (D : Set U64), VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a' x.2 →
      KFinVE (L := L) arI on rc Z H Cs s' x.2

variable {arI AR MR}

/-- Compose a verified entry prefix with the VM-aware kernel exit. `P`
relates the concrete and spec states reached by this prefix. -/
private theorem finishPrefixVF
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {σ : Fl4Spec.State Unit} {T : Type}
    {m : Result (S × A)} {pre : Fl4Spec.NonDet (Fl4Spec.State Unit) T}
    (P : S → A → Fl4Spec.State Unit → Prop)
    (hP : m ⦃ r => ∃ x ∈ (pre σ).1, P r.1 r.2 x.2 ∧
      VEAny (L := L) arI AR r.1 r.2 x.2 ⦄)
    (hFin : ∀ x ∈ (pre σ).1, ∀ s' a', P s' a' x.2 →
      ∀ (V X : Set U64) (XL : U64 → Nat) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
        (Lst : U64 → List U64) (D : Set U64),
        VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a' x.2 →
        KFinVE (L := L) arI on rc Z H Cs s' x.2) :
    (do
      let r ← m
      syscall.finish st arI r.1 r.2) ⦃ r => ∃ σ',
      ((), σ') ∈ ((pre >>= fun _ => Fl4Spec.fl4KernelExitVF on rc) σ).1 ∧
        VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  refine WP.spec_bind hP ?_
  rintro ⟨s', a'⟩ ⟨x, hx, hp, V, X, XL, Z, H, Cs, Ac, Lst, D, J⟩
  have F := hFin x hx s' a' hp V X XL Z H Cs Ac Lst D J
  exact WP.spec_mono (J.finishVF hAT hVA hARI.toARKeep hmb F.orc F.hd hnd
    (sniHyp_of hAT hDL) (sendHyp_of hAT) hT hRef F.arch F.archNd F.fo F.idle hmax htu)
    fun _ ⟨σ', hmem, _, _, _, _, J'⟩ => ⟨σ', mem_bind_nd hx hmem, J'.any arI⟩

/-- The absent-vector sentinel or the saved vector at the guest boundary. -/
def SavedIrqAt (w : U64) : Option Fl4Spec.Irq → Prop
  | none => w = syscall.NO_IRQ
  | some i => SavedIrqScope w i

private theorem VmEptState.savedIrqPrefix
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ) (hMR : MR a σ.machineState)
    {w : U64} {irq : Option Fl4Spec.Irq} (hw : SavedIrqAt w irq) :
    (if w != syscall.NO_IRQ then interrupt.handle_interrupt st arI s a w else ok (s, a)) ⦃ r =>
      ∃ z ∈ (Fl4Spec.NonDet.maybeM (Fl4Spec.handleSavedIrqVF (Z := Unit) on rc) irq σ).1,
        VEAny (L := L) arI AR r.1 r.2 z.2 ∧ MR r.2 z.2.machineState ⦄ := by
  cases irq with
  | none =>
    change w = syscall.NO_IRQ at hw
    subst w
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨((), σ), Set.mem_singleton _, J.any arI, hMR⟩
  | some i =>
    have hne : w ≠ syscall.NO_IRQ := by
      intro he
      have hlt := i.isLt
      have hwi : w.val = i.toNat := hw.1
      rw [he] at hwi
      unfold syscall.NO_IRQ at hwi
      change 18446744073709551615 = i.toNat at hwi
      omega
    have hb : (w != syscall.NO_IRQ) = true := by simpa using hne
    rw [hb, if_pos rfl]
    exact J.handleSavedIrqV hARI hAT hVA hM hMK hIA hPA hO hMR w i hw

/-- Concrete guest-exit entry up to the scheduler finish. -/
def vcpuExitFront (arI : machine.Arch A) (s : S) (a : A) (w : U64) (stalled : Bool) :
    Result (S × A) := do
  let (s', a') ← if stalled then ok (s, a) else do
    let (s1, a1) ← sched.update_timestamp st arI s a
    let ct ← sched.cur_thread st s1
    let (s2, a2) ← vcpu.check st arI s1 a1 ct
    let (_, s3, a3) ← sched.check_budget st arI s2 a2
    ok (s3, a3)
  if w != syscall.NO_IRQ then interrupt.handle_interrupt st arI s' a' w else ok (s', a')

private theorem handle_vcpu_exit_eq (s : S) (a : A) (w : U64) (stalled : Bool) :
    syscall.handle_vcpu_exit st arI s a w stalled =
      (do let r ← vcpuExitFront (st := st) arI s a w stalled; syscall.finish st arI r.1 r.2) := by
  unfold syscall.handle_vcpu_exit vcpuExitFront
  simp only [Std.bind_assoc]
  congr 1

/-- Finish facts at each state reached by the saved-vector guest-exit prefix. -/
abbrev VcpuExitFinishVE
    (on rc : Fl4Spec.ObjRef → Bool) (irq : Option Fl4Spec.Irq) (stalled : Bool)
    (w : U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop :=
  let pre := Fl4Spec.vcpuExitPrefixVF (Z := Unit) stalled >>= fun _ =>
    Fl4Spec.NonDet.maybeM (Fl4Spec.handleSavedIrqVF on rc) irq
  ∀ x ∈ (pre σ).1, ∀ s' a', vcpuExitFront (st := st) arI s a w stalled = ok (s', a') →
    ∀ (V X : Set U64) (XL : U64 → Nat) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
      (Lst : U64 → List U64) (D : Set U64),
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a' x.2 →
      KFinVE (L := L) arI on rc Z H Cs s' x.2

/-- A stalled guest entry still delivers its saved vector and runs the finish. -/
theorem VmEptState.vcpuExitStalled
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hMR : MR a σ.machineState) {w : U64} {irq : Option Fl4Spec.Irq} (hw : SavedIrqAt w irq)
    (hFin : VcpuExitFinishVE (L := L) (arI := arI) (AR := AR)
      (v3OnCore st s) (v3RemCur st s) irq true w s a σ) :
    syscall.handle_vcpu_exit st arI s a w true ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4VcpuExitSavedVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) irq true σ).1 ∧
        VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  have hO : VmOrc st (v3OnCore st s) (v3RemCur st s) s σ := fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  rw [handle_vcpu_exit_eq]
  let pre := Fl4Spec.vcpuExitPrefixVF (Z := Unit) true >>= fun _ =>
    Fl4Spec.NonDet.maybeM (Fl4Spec.handleSavedIrqVF (v3OnCore st s) (v3RemCur st s)) irq
  have h1 : vcpuExitFront (st := st) arI s a w true ⦃ r =>
      ∃ z ∈ (pre σ).1, VEAny (L := L) arI AR r.1 r.2 z.2 ∧ MR r.2 z.2.machineState ⦄ := by
    have hstalled : Fl4Spec.vcpuExitPrefixVF (Z := Unit) true σ = ({((), σ)}, False) := by
      simp [Fl4Spec.vcpuExitPrefixVF, Fl4Spec.NonDet.unless, Fl4Spec.NonDet.when] <;> rfl
    dsimp only [pre]
    rw [Notif.nd_bind_one hstalled]
    simpa [vcpuExitFront, bind_ok] using
      J.savedIrqPrefix hARI hAT hVA hM hMK hIA hPA hO hMR hw
  have h2 : vcpuExitFront (st := st) arI s a w true ⦃ r =>
      ∃ z ∈ (pre σ).1, vcpuExitFront (st := st) arI s a w true = ok r ∧
        VEAny (L := L) arI AR r.1 r.2 z.2 ⦄ :=
    WP.spec_mono (spec_and_eq h1 fun _ h => h) fun r ⟨⟨z, hz, hv, _⟩, he⟩ => ⟨z, hz, he, hv⟩
  have h := finishPrefixVF hARI hAT hVA hPA.minBudget hnd hT hRef hDL hmax htu
    (on := v3OnCore st s) (rc := v3RemCur st s)
    (fun sf af _ => vcpuExitFront (st := st) arI s a w true = ok (sf, af)) h2 hFin
  simpa only [pre, Fl4Spec.fl4VcpuExitSavedVF, Endp.nd_bind_assoc_fun] using h

/-- A concrete fault prefix follows the spec's budget guard. -/
private theorem entryGuardedVF
    {on rc : Fl4Spec.ObjRef → Bool} {rep : Bool} {ev : Fl4Spec.Event}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    {B : S → A → Result (S × A)} {G : Fl4Spec.SMonad Unit Unit}
    (hEv : (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc rep ev).run σ =
      (Fl4Spec.withoutPreemption (do
        Fl4Spec.updateTimeStamp
        let restart ← Fl4Spec.checkBudgetRestart
        Fl4Spec.NonDet.when restart G)).run σ)
    (hBud : syscall.budget_ok st arI s a ⦃ r =>
      ∃ σb, (r.1, σb) ∈ (specBudget σ).1 ∧ VEAny (L := L) arI AR r.2.1 r.2.2 σb ⦄)
    (hArm : ∀ s' a' σb, syscall.budget_ok st arI s a = ok (true, s', a') →
      (true, σb) ∈ (specBudget σ).1 → VEAny (L := L) arI AR s' a' σb →
      B s' a' ⦃ r => ∃ z ∈ (G σb).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄) :
    (do
      let (run, s', a') ← syscall.budget_ok st arI s a
      if run then B s' a' else ok (s', a')) ⦃ r =>
        ∃ y ∈ ((Fl4Spec.fl4HandleEventVF (Z := Unit) on rc rep ev).run σ).1,
          y.1 = .ok () ∧ KFrontF2 (st := st) arI B s a r.1 r.2 ∧
          VEAny (L := L) arI AR r.1 r.2 y.2 ⦄ := by
  obtain ⟨⟨run, s', a'⟩, hbEq, σb, hb, hV⟩ := spec_exists hBud
  rw [hbEq]
  simp only [bind_ok]
  have hMem : ∀ z ∈ (Fl4Spec.NonDet.when run G σb).1,
      ((.ok (), z.2) : Except Unit Unit × Fl4Spec.State Unit) ∈
        ((Fl4Spec.fl4HandleEventVF (Z := Unit) on rc rep ev).run σ).1 := by
    intro z hz
    have hz' : ((), z.2) ∈ (Fl4Spec.NonDet.when run G σb).1 := by
      obtain ⟨⟨⟩, _⟩ := z
      exact hz
    rw [hEv]
    obtain ⟨u, hu, hcb⟩ := mem_bind_elim hb
    exact mem_liftE (mem_bind_nd hu (mem_bind_nd hcb hz'))
  cases run
  · change ok (s', a') ⦃ r => _ ⦄
    rw [WP.spec_ok]
    refine ⟨(.ok (), σb), hMem ((), σb) ?_, rfl, ?_, hV⟩
    · exact Set.mem_singleton _
    · unfold KFrontF2
      simp only [hbEq, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · change B s' a' ⦃ r => _ ⦄
    refine WP.spec_mono (spec_and_eq (hArm s' a' σb hbEq hb hV) fun _ h => h) ?_
    rintro ⟨s2, a2⟩ ⟨⟨z, hz, hNext⟩, he⟩
    refine ⟨(.ok (), z.2), hMem z ?_, rfl, ?_, hNext⟩
    · exact hz
    · unfold KFrontF2
      simp only [hbEq, bind_ok, uncurry_apply_pair, ↓reduceIte, he]

/-- Finish a budget-guarded event using the finish facts at a reached state. -/
private theorem finishGuardedVF
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {rep : Bool} {ev : Fl4Spec.Event}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    {B : S → A → Result (S × A)} {G : Fl4Spec.SMonad Unit Unit}
    (hEv : (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc rep ev).run σ =
      (Fl4Spec.withoutPreemption (do
        Fl4Spec.updateTimeStamp
        let run ← Fl4Spec.checkBudgetRestart
        Fl4Spec.NonDet.when run G)).run σ)
    (hBud : syscall.budget_ok st arI s a ⦃ r => ∃ σb, (r.1, σb) ∈ (specBudget σ).1 ∧
      VEAny (L := L) arI AR r.2.1 r.2.2 σb ⦄)
    (hArm : ∀ s' a' σb, syscall.budget_ok st arI s a = ok (true, s', a') →
      (true, σb) ∈ (specBudget σ).1 → VEAny (L := L) arI AR s' a' σb →
      B s' a' ⦃ r => ∃ z ∈ (G σb).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄)
    (hFin : ∀ x ∈ ((Fl4Spec.NonDetE.handleE (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc rep ev)
      (fun _ => Fl4Spec.withoutPreemption (Fl4Spec.preemptionPathVF on rc))).run σ).1, ∀ s' a',
      KFrontF2 (st := st) arI B s a s' a' → ∀ (V X : Set U64) (XL : U64 → Nat)
      (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64) (Lst : U64 → List U64) (D : Set U64),
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a' x.2 →
        KFinVE (L := L) arI on rc Z H Cs s' x.2) :
    (do
      let (run, s', a') ← syscall.budget_ok st arI s a
      let (s2, a2) ← if run then B s' a' else ok (s', a')
      syscall.finish st arI s2 a2) ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF on rc rep ev σ).1 ∧
      VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  let pre := (Fl4Spec.NonDetE.handleE (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc rep ev)
    (fun _ => Fl4Spec.withoutPreemption (Fl4Spec.preemptionPathVF on rc))).run
  have hPre := WP.spec_mono (entryGuardedVF hEv hBud hArm) fun r ⟨⟨x, σx⟩, hx, he, hFr, hV⟩ => by
    dsimp only at he
    subst x
    exact (show ∃ y ∈ (pre σ).1, KFrontF2 (st := st) arI B s a r.1 r.2 ∧
      VEAny (L := L) arI AR r.1 r.2 y.2 from ⟨(.ok (), σx), mem_handleE_ok hx, hFr, hV⟩)
  have h := finishPrefixVF hARI hAT hVA hmb hnd hT hRef hDL hmax htu
    (on := on) (rc := rc) (fun sf af _ => KFrontF2 (st := st) arI B s a sf af) hPre hFin
  obtain ⟨⟨run, s', a'⟩, he, _⟩ := spec_exists hBud
  have hf : (fun r : S × A => syscall.finish st arI r.1 r.2) =
      uncurry (fun s2 a2 => syscall.finish st arI s2 a2) := by
    funext r
    cases r
    rfl
  rw [hf] at h
  simp only [he, bind_ok, uncurry_apply_pair, pre] at h
  simpa only [he, bind_ok, uncurry_apply_pair, Fl4Spec.fl4CallKernelVF] using h

private theorem VmEptState.budgetRestartFramesV
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (r : Bool) :
    (do
      let ct ← sched.cur_thread st s
      if r then ok (r, s, a)
      else
        let b ← sched.is_runnable st s ct
        if b then
          let s' ← sched.set_thread_state st s ct sched.TS_RESTART
          ok (r, s', a)
        else ok (r, s, a)) ⦃ res =>
      ∃ σ', (res.1, σ') ∈ ((do
        let cur ← Fl4Spec.NonDet.gets fun z : Fl4Spec.State Unit => z.curThread
        let ts ← Fl4Spec.getThreadState cur
        Fl4Spec.NonDet.when (¬r ∧ Fl4Spec.runnable ts) <| Fl4Spec.setThreadState cur .restart
        pure r) σ).1 ∧ ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D' res.2.1 res.2.2 σ' ∧
          NatFoot (L := L) Z s σ res.2.1 σ' ⦄ := by
  obtain ⟨ct, hct, -⟩ := spec_exists (sched.cur_thread.spec' (L := L) s)
  obtain ⟨hcur, x, hk⟩ := J.1.1.curEq hct
  have ht := J.1.1.thT ct (J.1.1.xtop.curTcb hcur).1
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rwa [hcur]
  rw [hct, bind_ok, nd_gets_bind, Notif.nd_bind_one (getThreadState_eq hk')]
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_and]
    obtain ⟨b, he, hr⟩ := spec_exists (P1.sched.is_runnable.spec (L := L) s ct)
    have hr' := runnable_iff (J.1.1.xtop.fin.1.1.2.2.1.at_tcb ht hk).st
    have heb : b = Fl4Spec.runnable x.tcbState := by
      rw [hr, Bool.eq_iff_iff, decide_eq_true_iff]
      exact hr'
    rw [he, bind_ok, heb]
    by_cases hr : Fl4Spec.runnable x.tcbState = true
    · rw [if_pos hr]
      obtain ⟨s1, σ1, hst, -, hs, Ac1, Lst1, D1, B1, F1⟩ := J.1.1.restartRunJ hct hk hr
      rw [hs, bind_ok, WP.spec_ok]
      refine ⟨σ1, ?_, Ac1, Lst1, D1, J.ofNat (V' := Z.vs) B1 F1, F1⟩
      unfold Fl4Spec.NonDet.when
      rw [if_pos (show ¬false = true ∧ Fl4Spec.runnable x.tcbState = true from ⟨by decide, hr⟩),
        Notif.nd_bind_one hst]
      exact Set.mem_singleton _
    · rw [if_neg hr, WP.spec_ok]
      refine ⟨σ, ?_, Ac, Lst, D, J, NatFoot.refl Z s σ⟩
      unfold Fl4Spec.NonDet.when
      rw [if_neg (show ¬ (¬false = true ∧ Fl4Spec.runnable x.tcbState = true) from fun h => hr h.2)]
      rw [Notif.nd_bind_one (rfl : Fl4Spec.NonDet.pure () σ = ({((), σ)}, False))]
      exact Set.mem_singleton _
  · simp only [↓reduceIte, WP.spec_ok]
    refine ⟨σ, ?_, Ac, Lst, D, J, NatFoot.refl Z s σ⟩
    unfold Fl4Spec.NonDet.when
    rw [if_neg (by simp)]
    rw [Notif.nd_bind_one (rfl : Fl4Spec.NonDet.pure () σ = ({((), σ)}, False))]
    exact Set.mem_singleton _

/-- The merged statement of `budgetRestartV`, from `budgetRestartFramesV`. -/
private theorem VmEptState.budgetRestartV
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (r : Bool) :
    (do
      let ct ← sched.cur_thread st s
      if r then ok (r, s, a)
      else
        let b ← sched.is_runnable st s ct
        if b then
          let s' ← sched.set_thread_state st s ct sched.TS_RESTART
          ok (r, s', a)
        else ok (r, s, a)) ⦃ res =>
      ∃ σ', (res.1, σ') ∈ ((do
        let cur ← Fl4Spec.NonDet.gets fun z : Fl4Spec.State Unit => z.curThread
        let ts ← Fl4Spec.getThreadState cur
        Fl4Spec.NonDet.when (¬r ∧ Fl4Spec.runnable ts) <| Fl4Spec.setThreadState cur .restart
        pure r) σ).1 ∧ VEAny (L := L) arI AR res.2.1 res.2.2 σ' ⦄ :=
  WP.spec_mono (J.budgetRestartFramesV r) fun _ ⟨σ', hm, _, _, _, J', _⟩ => ⟨σ', hm, J'.any arI⟩

/-- The VM budget guard with the native footprint at its matched outcome,
including the insufficient verdict and the possible restart write.
[J] `ValidMachineTime`, `Sched.OffReady`, `Entered`, and the current thread
outside the ready queues. -/
theorem VmEptState.budgetFramesV
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState)
    (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (hK : ARKeep arI AR) (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    syscall.budget_ok st arI s a ⦃ r =>
      ∃ σ', (r.1, σ') ∈ (specBudget σ).1 ∧
        ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D' r.2.1 r.2.2 σ' ∧
          NatFoot (L := L) Z s σ r.2.1 σ' ⦄ := by
  have hC : CurInv σ := J.1.1.cur.resolve_left (by rw [hni.2]; intro e; cases e)
  have hB : KBudgetB arI a σ := ⟨hM.nowAgree hMR hVM, hC, hOff, Or.inr hnq⟩
  obtain ⟨⟨su, au⟩, huEq, _⟩ := spec_exists (J.1.1.timestampJH hK hAT hnd hB.now)
  obtain ⟨⟨r, s1, a1⟩, hbEq, z, hz, he, V', Ac', Lst', D', J', F'⟩ :=
    spec_exists (J.1.1.utCheckNat hni hB hK hAT hnd hmrt hmb hmax htu)
  simp only [huEq, bind_ok, uncurry_apply_pair] at hbEq
  unfold syscall.budget_ok sched.check_budget_restart
  rw [huEq, bind_ok]
  change (do
    let (run, s', a') ← sched.check_budget st arI su au
    let ct ← sched.cur_thread st s'
    if run then ok (run, s', a')
    else do
      let runnable ← sched.is_runnable st s' ct
      if runnable then
        let sr ← sched.set_thread_state st s' ct sched.TS_RESTART
        ok (run, sr, a')
      else ok (run, s', a')) ⦃ _ ⦄
  rw [hbEq, bind_ok]
  refine WP.spec_mono ((J.ofNat (V' := V') J' F').budgetRestartFramesV r) ?_
  rintro res ⟨σ', hr, Ac2, Lst2, D2, J2, F2⟩
  obtain ⟨u, hu, hb⟩ := mem_bind_elim hz
  unfold specBudget Fl4Spec.checkBudgetRestart
  refine ⟨σ', mem_bind_nd hu (mem_bind_nd hb ?_), V', Ac2, Lst2, D2, J2, J.1.1.natTrans F' F2.cast⟩
  rw [he]
  exact hr

/-- The VM budget guard, using the native entry's spec invariants
`ValidMachineTime` [J] and `Sched.OffReady` [J]. -/
theorem VmEptState.budgetV
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState)
    (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (hK : ARKeep arI AR) (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    syscall.budget_ok st arI s a ⦃ r =>
      ∃ σ', (r.1, σ') ∈ (specBudget σ).1 ∧ VEAny (L := L) arI AR r.2.1 r.2.2 σ' ⦄ :=
  WP.spec_mono (J.budgetFramesV hni hnq hM hMR hVM hOff hK hAT hnd hmrt hmb hmax htu)
    fun _ ⟨σ', hm, _, _, _, _, J', _⟩ => ⟨σ', hm, J'.any arI⟩

section
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
  {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

private theorem VmEptState.handleFaultGen (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    {f : error.Fault} {f' : Fl4Spec.Fault} (hf : FaultCorrG f f') :
    faults.handle_fault st arI s a ct f ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleFault (Z := Unit) ct.bv f' σ).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono (J.1.1.faultHypJZG hAT hni hct hnq hvfh hf) fun _ ⟨z, hz, _, V', _, _, _, B', F⟩ =>
    ⟨z, hz, (J.ofNat (V' := V') B' F).any arI⟩

private theorem budgetTrueVE (hnd : Fl4Spec.numDomains = 1) {σ σb : Fl4Spec.State Unit}
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hb : (true, σb) ∈ (specBudget σ).1) :
    Entered σb ∧ (∀ d p, σb.curThread ∉ σb.readyQueues d p) ∧
      (∀ x, σb.kheap σb.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler) ∧
      σb.kheap σb.curThread = σ.kheap σ.curThread ∧ σb.curThread = σ.curThread ∧
      σb.machineState = gctState σ.machineState := by
  obtain ⟨ek, ect, eid, erq, esa, ems⟩ := specBudget_true_shape hnd hb
  refine ⟨⟨by rw [ect, eid]; exact hni.1, by rw [esa]; exact hni.2⟩, by rw [ect, erq]; exact hnq,
    by rw [ek, ect]; exact hvfh, by rw [ek, ect], ect, ems⟩

end

private theorem userFaultArmVF
    (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (n c : U64) (hU : UserHw n c)
    {s' : S} {a' : A} {σb : Fl4Spec.State Unit} (hb : (true, σb) ∈ (specBudget σ).1)
    (hV : VEAny (L := L) arI AR s' a' σb) :
    brU (st := st) arI n c s' a' ⦃ r => ∃ z ∈ (brUS n c σb).1,
      VEAny (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  obtain ⟨hni1, hnq1, hvfh1, -, -, -⟩ := budgetTrueVE hnd hni hnq hvfh hb
  obtain ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, J⟩ := hV
  obtain ⟨ct, hct, -⟩ := spec_exists (sched.cur_thread.spec' (L := L) s')
  have hcur := (J.1.1.curEq hct).1
  have hf : FaultCorrG (.UserException n c) (.userException n.bv c.bv) :=
    Or.inr (Or.inr (Or.inl ⟨n, c, rfl, rfl⟩))
  unfold brU
  rw [hct, bind_ok]
  refine WP.spec_mono (J.handleFaultGen hAT hni1 hct hnq1 hvfh1 hf) ?_
  rintro r ⟨z, hz, hV'⟩
  have en : n.bv &&& (Fl4Spec.mask 32 : BitVec 64) = n.bv := and_mask_lt n.bv (by decide) hU.1
  have ec : c.bv &&& (Fl4Spec.mask 28 : BitVec 64) = c.bv := and_mask_lt c.bv (by decide) hU.2
  refine ⟨z, mem_bind_nd (x := (σb.curThread, σb)) rfl ?_, hV'⟩
  rw [hcur, en, ec]
  exact hz

private theorem vmFaultArmVF
    (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (ad c : U64) (ft : Fl4Spec.VMFaultType) (hV : VmfHw ad c ft σ)
    {s' : S} {a' : A} {σb : Fl4Spec.State Unit} (hb : (true, σb) ∈ (specBudget σ).1)
    (hJ : VEAny (L := L) arI AR s' a' σb) :
    brV (st := st) arI ad c s' a' ⦃ r => ∃ z ∈ (brVS ft σb).1,
      VEAny (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  obtain ⟨hni1, hnq1, hvfh1, ek, _, ems⟩ := budgetTrueVE hnd hni hnq hvfh hb
  obtain ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, J⟩ := hJ
  obtain ⟨ct, hct, -⟩ := spec_exists (sched.cur_thread.spec' (L := L) s')
  obtain ⟨hcur, x0, hx0⟩ := J.1.1.curEq hct
  have hkb : σb.kheap σb.curThread = some (.tcb x0) := by rwa [hcur]
  have hk : σ.kheap σ.curThread = some (.tcb x0) := ek ▸ hkb
  unfold brV
  rw [hct, bind_ok, shr_eq c 4#i32 (by decide) (by decide), bind_ok]
  simp only [lift, bind_ok, vspace.vm_fault]
  generalize hins : (((⟨c.bv >>> (4#i32 : I32).toNat⟩ : U64) &&& 1#u64) != 0#u64) = ins
  have hii := (ins_iff c).trans hV.kind.symm
  rw [hins] at hii
  have hf : FaultCorrG (.VmFault ad c ins) (.archFault (.vmFault ad.bv [(if ins then 1#u64 else 0#u64).bv, c.bv])) :=
    Or.inr (Or.inr (Or.inr ⟨ad, c, ins, rfl, rfl⟩))
  refine WP.spec_mono (J.handleFaultGen hAT hni1 hct hnq1 hvfh1 hf) ?_
  rintro r ⟨z, hz, hV'⟩
  have hb0 : (if ins then 1#u64 else 0#u64).bv = ftBit ft := by
    cases ft <;> cases ins
    · rfl
    · exact absurd (hii.1 rfl) (by intro h; cases h)
    · exact absurd (hii.2 rfl) (by intro h; cases h)
    · rfl
  have he := handleVmFault_err hkb ft hb0
  have e5 : x0.tcbArch.tcbContext.userRegs .errorRegister &&& (Fl4Spec.mask 5 : BitVec 64) = c.bv := by
    rw [hV.err x0 hk]
    exact and_mask_lt c.bv (by decide) hV.lt
  rw [e5, ems, hV.addr] at he
  refine ⟨z, mem_bind_nd (x := (σb.curThread, σb)) rfl ?_, hV'⟩
  exact mem_catch_err he (by rw [hcur]; exact hz)

/-- Finish facts at outcomes of an event's concrete and spec prefixes, as
in the native event entry's `KFinEv`. -/
abbrev EventFinishVE
    (on rc : Fl4Spec.ObjRef → Bool) (ev : Fl4Spec.Event)
    (P : S → A → Prop) (σ : Fl4Spec.State Unit) : Prop :=
  ∀ x ∈ ((Fl4Spec.NonDetE.handleE (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc true ev)
      (fun _ => Fl4Spec.withoutPreemption (Fl4Spec.preemptionPathVF on rc))).run σ).1,
    ∀ s' a', P s' a' →
      ∀ (V X : Set U64) (XL : U64 → Nat) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64)
        (Lst : U64 → List U64) (D : Set U64),
        VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s' a' x.2 →
        KFinVE (L := L) arI on rc Z H Cs s' x.2

section
open Fl4Spec

private theorem mem_irqEventVF {on rc : ObjRef → Bool} {σ σ3 : State Unit} {rep : Bool}
    {z : Bool × State Unit} {y : Unit × State Unit} {i : Irq}
    (hz : z ∈ ((updateTimeStamp (Z := Unit) >>= fun _ => checkBudget) σ).1)
    (hi : doMachineOp (Z := Unit) (getActiveIRQ false) z.2 = ({(some i, σ3)}, False))
    (hy : y ∈ (handleInterruptVF (Z := Unit) on rc i σ3).1) :
    ((.ok (), y.2) : Except Unit Unit × State Unit) ∈ ((fl4HandleEventVF on rc rep .interrupt).run σ).1 := by
  obtain ⟨u, hu, hb⟩ := mem_bind_elim hz
  unfold fl4HandleEventVF maybeHandleInterruptVF
  obtain ⟨⟨⟩, σ'⟩ := y
  exact mem_liftE (mem_bind_nd hu (mem_bind_nd hb
    (mem_bind_nd (x := (some i, σ3)) (by rw [hi]; exact Set.mem_singleton _) hy)))

end

private theorem footN_entryClock {s s' : S} {T Cs Sg Scs : Set U64} {Zb : U64 → Nat} {Es : Set U64}
    (NP : ∀ c ∈ Cs, P1.NodePlaced st T s c) (hcpu : L.cpu s ∈ Cs)
    (hw : P1.WritesIn st s s' (fun b =>
      b = L.nodeAt s (L.cpu s) layout.node.CUR_TIME ∨
      b = L.nodeAt s (L.cpu s) layout.node.CONSUMED)) :
    P1.FootN st ∅ True T Cs Sg Scs Zb Es s s' := by
  refine P1.FootN.of' hw (fun b _ hb => ?_) (fun _ h => ((Set.mem_empty_iff_false _).1 h).elim)
  have hnode (o : U64) (hlt : o.val < 4288) (hDbg : o.val ≠ 88)
      (hid : ¬ P1.IdOff (L.cpu s = L.cpu s) True o.val) :
      P1.KW st T Cs Sg Scs Zb Es s (L.nodeAt s (L.cpu s) o) ∧
        ¬ P1.IdW st ∅ True T Cs Scs s (L.nodeAt s (L.cpu s) o) :=
    ⟨P1.kw_node hcpu hlt hDbg, P1.notIdW_node NP hcpu hlt hid⟩
  rcases hb with rfl | rfl
  · exact hnode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
      (P1.idOff_cur (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
        (fun _ => by simp [layout.node.CUR_TIME]))
  · exact hnode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
      (P1.idOff_cur (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
        (fun _ => by simp [layout.node.CONSUMED]))

private theorem JHole.budgetIpcFoot
    {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s0 s : S} {a0 a : A} {σ0 σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ)
    (hAT : P0.ArchTotal arI) (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p) :
    sched.check_budget st arI s a ⦃ r =>
      P1.IpcFootN st ∅ True (P1.Heap.tcbs H) Cs (OmegaB H Z σ0) (P1.Heap.frame H)
        (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) (BufU Z σ0) s r.2.1 ⦄ := by
  have hc := Hh.cur.resolve_left (by rw [hni.2]; intro e; cases e)
  obtain ⟨xt, hk, hsc, -⟩ := hc.tcb
  obtain ⟨y, n, hky⟩ := hc.sc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, -⟩ := Hh.sfacts
  have hR := hr.run hni xt hk
  have hca := hc.active (curSc_ne_idleSc_of Hh.inv Hh.act hc hni.1) y n hky
  have hsched := schedulable_of hk hsc hR hky hca hc.notRel
  have hcs (x : Fl4Spec.Tcb) (hx : σ.kheap σ.curThread = some (.tcb x)) :
      x.tcbSchedContext = some σ.curSc ∨ x.tcbSchedContext = none := by
    rw [hk] at hx
    cases hx
    exact Or.inl hsc
  have hsw : σ.schedulerAction ≠ .switchThread σ.curThread := by rw [hni.2]; intro e; cases e
  have hp := Hh.mcsIpcN hAT hcs hsw (fun _ => Or.inr ⟨hni.1, hnq⟩)
  obtain ⟨Qr, Rr, hcr, hsr⟩ := Hh.xtop.fin.1.1.1.lists
  obtain ⟨ct, hct, hctv⟩ := spec_exists (sched.cur_thread.spec' (L := L) s)
  rw [hcr.cur] at hctv
  have ht : ct ∈ Z.T := hctv.symm ▸ hcr.curT
  have hcv : ct.bv = σ.curThread := by rw [hctv]; exact hsr.curThread.symm
  obtain ⟨b, he, heb⟩ := spec_exists (Sched.sched.is_schedulable.spec' (L := L) s ct)
  rw [schedulable_eq Hh.xtop.fin.1.1.2.2.1 Hh.xtop.fin.1.1.1 ht, hcv, hsched] at heb
  subst b
  unfold syscall.mcs_preemption_point at hp
  rw [hct, bind_ok, he, bind_ok, if_pos rfl] at hp
  obtain ⟨⟨b, s', a'⟩, hB, hP⟩ := spec_exists (P0.sched.check_budget.p0 st arI s a L.total hAT)
  simp only [hB, bind_ok, uncurry_apply_pair, WP.spec_ok] at hp
  rw [hB, WP.spec_ok]
  exact hp

private theorem JHole.idleBudgetClockFrame
    {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s0 s : S} {a0 a : A} {σ0 σ : Fl4Spec.State Unit}
    (Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s0 a0 σ0 s a σ)
    (hAT : P0.ArchTotal arI) (hc : CurInv σ) (hi : σ.curThread = σ.idleThread) :
    sched.check_budget st arI s a ⦃ r =>
      P1.WritesIn st s r.2.1 (fun b =>
        b = L.nodeAt s (L.cpu s) layout.node.CUR_TIME ∨
        b = L.nodeAt s (L.cpu s) layout.node.CONSUMED) ⦄ := by
  have hS := Hh.xtop.fin.1.1.1
  have hR := Hh.xtop.fin.1.1.2.2.1
  obtain ⟨Q, R, hcr, hsr⟩ := hS.lists
  have hsc := Hh.curSc_idle hc hi
  have hsci : (nodeW st s Z.c layout.node.CUR_SC).bv = σ.idleSc := hsr.curSc.symm.trans hsc
  obtain ⟨Q', R', h0⟩ := Hh.blk.1
  unfold sched.check_budget
  refine WP.spec_bind (sched.cur_sc.spec' (L := L) s) ?_
  rintro sc -
  refine WP.spec_bind (sched.consumed.spec' (L := L) s) ?_
  rintro used -
  refine WP.spec_bind (P1.sporadic.sufficient.ok (st := st) hAT s a sc used) ?_
  intro b _
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [charge_budget_idle (ar := arI) s a σ hS hR hsci hi Hh.act.2 used true,
      bind_ok, uncurry_apply_pair, WP.spec_ok]
    rw [← hcr.cur]
    exact (P1.writesIn_wr (P1.nodeAt_aligned (h0.nodes _ h0.cur) (by simp [layout.node.CONSUMED])
      (by simp [layout.node.CONSUMED]))).mono fun _ e => Or.inr e
  · simp only [↓reduceIte, is_cur_domain_expired_eq, bind_ok, WP.spec_ok]
    exact P1.WritesIn.refl s _

/-- The timestamp and budget check preserve the VM signal oracles and
return the native footprint at the same matched state, including for an
idle-thread charge. -/
theorem VmEptState.entryBudgetFrames
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ)
    (hNow : NowAgree arI a σ) (hOff : OffReady σ)
    (hres : σ.schedulerAction = .resumeCurThread) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hAK : ARKeep arI AR) (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    (do let (s1, a1) ← sched.update_timestamp st arI s a; sched.check_budget st arI s1 a1) ⦃ r =>
      ∃ z ∈ ((Fl4Spec.updateTimeStamp (Z := Unit) >>= fun _ => Fl4Spec.checkBudget) σ).1,
        ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D' r.2.1 r.2.2 z.2 ∧
          NatFoot (L := L) Z s σ r.2.1 z.2 ∧ VmOrc st on rc r.2.1 z.2 ⦄ := by
  have B := J.1.1
  have hc : CurInv σ := B.cur.resolve_left (by rw [hres]; intro e; cases e)
  have hb : KBudgetB arI a σ := ⟨hNow, hc, hOff, Or.inr hnq⟩
  have hCharge :
      (do let (s1, a1) ← sched.update_timestamp st arI s a; sched.check_budget st arI s1 a1) ⦃ r =>
        ∃ z ∈ ((Fl4Spec.updateTimeStamp (Z := Unit) >>= fun _ => Fl4Spec.checkBudget) σ).1,
          ∃ V' Ac' Lst' D', JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst' D' r.2.1 r.2.2 z.2 ∧
            NatFoot (L := L) Z s σ r.2.1 z.2 ⦄ := by
    by_cases hi : σ.curThread = σ.idleThread
    · refine WP.spec_mono (B.utCheckIdleNat hres hi hb hAK hAT hnd hmrt hmb) ?_
      rintro r ⟨z, hz, _, Lst', B', F'⟩
      exact ⟨z, hz, Z.vs, Ac, Lst', D, B', F'⟩
    · exact WP.spec_mono (B.utCheckNat ⟨hi, hres⟩ hb hAK hAT hnd hmrt hmb hmax htu)
        fun _ ⟨z, hz, _, V', Ac', Lst', D', B', F'⟩ => ⟨z, hz, V', Ac', Lst', D', B', F'⟩
  obtain ⟨Q, R, h0⟩ := B.blk.1
  have ht0 := update_timestamp_fr arI hAK s a B.ar (h0.nodes _ h0.cur)
  have hConcrete :
      (do let (s1, a1) ← sched.update_timestamp st arI s a; sched.check_budget st arI s1 a1) ⦃ r =>
        P1.IpcFootN st ∅ True (P1.Heap.tcbs H) Cs (OmegaB H Z σ) (P1.Heap.frame H)
          (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) (BufU Z σ) s r.2.1 ⦄ := by
    refine WP.spec_bind (WP.spec_and (B.timestampJH hAK hAT hnd hNow) ht0) ?_
    rintro ⟨s1, a1⟩ ⟨⟨σ1, _, -, -, -, -, -, hum, _, hH⟩, hw, _⟩
    have Hh : JHole (L := L) arI AR Z H Cs Ac Lst D s a σ s1 a1 σ1 :=
      hH σ1.machineState a1 hum id
    obtain ⟨-, -, -, -, -, ect, eact, eid, -, -, -, -⟩ := Hh.sfacts
    have er := eact.trans hres
    have hnq' : ∀ d p, σ1.curThread ∉ σ1.readyQueues d p := by
      obtain ⟨_, _, _, _, e⟩ := Hh.spec
      rw [e]
      exact hnq
    have fp : P1.FootN st ∅ True (P1.Heap.tcbs H) Cs (P1.Heap.frame H)
        (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s1 :=
      footN_entryClock h0.nodes h0.cur hw
    by_cases hi : σ1.curThread = σ1.idleThread
    · have hc' := Hh.cur.resolve_left (by rw [er]; intro e; cases e)
      obtain ⟨Q', R', h1⟩ := Hh.blk.1
      refine WP.spec_mono (Hh.idleBudgetClockFrame hAT hc' hi) ?_
      intro r fw
      exact P1.FootN.ipc (fp.trans (footN_entryClock h1.nodes h1.cur fw))
    · exact WP.spec_mono (Hh.budgetIpcFoot hAT ⟨hi, er⟩ hnq') fun _ f =>
        P1.IpcFootN.trans (P1.FootN.ipc fp) f
  refine WP.spec_mono (WP.spec_and hCharge hConcrete) ?_
  rintro r ⟨⟨z, hz, V', Ac', Lst', D', B', F'⟩, f⟩
  refine ⟨z, hz, V', Ac', Lst', D', J.ofNat B' F', F', IpcFootN.vmOrc h0 hO f F'.fk.1.2.2.1 ?_⟩
  intro t y hy
  obtain ⟨u, hu, he⟩ := B'.obj.tcb t y hy
  exact ⟨u, B'.zH.1 u hu, he.symm⟩

/-- Carry the VM signal oracles through the timestamp and either budget
path, including a charge in the native idle case. -/
private theorem VmEptState.entryBudgetOracles
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {on rc : Fl4Spec.ObjRef → Bool} (hO : VmOrc st on rc s σ)
    (hNow : NowAgree arI a σ) (hOff : OffReady σ)
    (hres : σ.schedulerAction = .resumeCurThread) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hAK : ARKeep arI AR) (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    (do let (s1, a1) ← sched.update_timestamp st arI s a; sched.check_budget st arI s1 a1) ⦃ r =>
      ∃ z ∈ ((Fl4Spec.updateTimeStamp (Z := Unit) >>= fun _ => Fl4Spec.checkBudget) σ).1,
        VEAny (L := L) arI AR r.2.1 r.2.2 z.2 ∧ VmOrc st on rc r.2.1 z.2 ⦄ :=
  WP.spec_mono (J.entryBudgetFrames hO hNow hOff hres hnq hAK hAT hnd hmrt hmb hmax htu)
    fun _ ⟨z, hz, _, _, _, _, J', _, hO'⟩ => ⟨z, hz, J'.any arI, hO'⟩

/-- The unstalled guest exit checks the VCPU between the timestamp and the
budget charge, then delivers the saved IRQ before finishing. The timestamp
uses `ValidMachineTime` [J] and the charge uses `Sched.OffReady` [J], as in
the native entry. The saved vector has the same [S] IPI exclusion as the
stalled path. -/
theorem VmEptState.vcpuExitUnstalled [P1.PlainStore st]
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hMR : MR a σ.machineState) (hVTime : ValidMachineTime σ) (hOff : OffReady σ)
    {w : U64} {irq : Option Fl4Spec.Irq} (hw : SavedIrqAt w irq)
    (hFin : VcpuExitFinishVE (L := L) (arI := arI) (AR := AR)
      (v3OnCore st s) (v3RemCur st s) irq false w s a σ) :
    syscall.handle_vcpu_exit st arI s a w false ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4VcpuExitSavedVF (Z := Unit)
        (v3OnCore st s) (v3RemCur st s) irq false σ).1 ∧
      VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  let on := v3OnCore st s
  let rc := v3RemCur st s
  let saved := Fl4Spec.NonDet.maybeM (Fl4Spec.handleSavedIrqVF (Z := Unit) on rc) irq
  let pre := Fl4Spec.vcpuExitPrefixVF (Z := Unit) false >>= fun _ => saved
  have hpre : pre = (specCheckAfterTimestamp >>= fun _ =>
      (Fl4Spec.checkBudget >>= fun _ => pure ()) >>= fun _ => saved) := by
    dsimp only [pre]
    unfold Fl4Spec.vcpuExitPrefixVF Fl4Spec.NonDet.unless specCheckAfterTimestamp
    simp only [Bool.false_eq_true, ↓reduceIte, Endp.nd_bind_assoc_fun]
  let deliver (p : S × A) : Result (S × A) :=
    if w != syscall.NO_IRQ then interrupt.handle_interrupt st arI p.1 p.2 w else ok p
  let concrete : Result (S × A) := do
    let (s1, a1) ← checkAfterTimestamp st arI s a
    let (_, s2, a2) ← sched.check_budget st arI s1 a1
    deliver (s2, a2)
  have hFront : vcpuExitFront (st := st) arI s a w false = concrete := by
    obtain ⟨⟨s1, a1⟩, hTime, _⟩ := spec_exists (P0.sched.update_timestamp.p0 st arI s a L.total hAT)
    obtain ⟨ct, hCur, _⟩ := spec_exists (P0.sched.cur_thread.p0 st s1 L.total)
    obtain ⟨⟨s2, a2⟩, hCheck, _⟩ := spec_exists (P0.vcpu.check.p0 st arI s1 a1 ct L.total hAT)
    obtain ⟨⟨run, s3, a3⟩, hBudget, _⟩ := spec_exists (P0.sched.check_budget.p0 st arI s2 a2 L.total hAT)
    simp only [vcpuExitFront, Bool.false_eq_true, ↓reduceIte, concrete, checkAfterTimestamp, deliver,
      hTime, hCur, hCheck, hBudget, bind_ok, uncurry_apply_pair]
  have hPrefix : concrete ⦃ r => ∃ x ∈ (pre σ).1,
      VEAny (L := L) arI AR r.1 r.2 x.2 ⦄ := by
    unfold concrete
    refine WP.spec_bind (J.checkTimestampHole hARI.toARKeep hAT hVA hnd hM hni hnq hMR hVTime hOff) ?_
    rintro ⟨s1, a1⟩ ⟨sc, σc, Ac', Lst', σr, hs, Jc, Hh, hClock, hOrc, hMR1, hOff1, hEntered, hnq1⟩
    have Bc := Jc.1.1
    obtain ⟨Q, R, hq⟩ := Bc.blk.1
    have hCB := Hh.checkBudgetNat hEntered hOff1 (Or.inr hnq1) hAT hnd hmrt hPA.minBudget hmax htu
    have hCBF := Hh.budgetIpcFoot hAT hEntered hnq1
    have hCBM := MK.sched_check_budget (s := s1) L.total hAT hMK hMR1
    refine WP.spec_bind (WP.spec_and hCB (WP.spec_and hCBF hCBM)) ?_
    rintro ⟨b, s2, a2⟩ ⟨⟨z, hz, _, V', Ac2, Lst2, D2, B2, F2⟩, hBud, hMR2⟩
    have J2 := Jc.ofNat B2 F2
    have hFO := P1.IpcFootN.trans (P1.FootN.ipc (footN_entryClock hq.nodes hq.cur hClock)) hBud
    have hO2 := IpcFootN.vmOrc hq hOrc hFO F2.fk.1.2.2.1 (fun t y hy => by
      obtain ⟨u, hu, he⟩ := B2.obj.tcb t y hy
      exact ⟨u, B2.zH.1 u hu, he.symm⟩)
    have hMF := MachF.mfk_checkBudget σr _ hz
    simp only [MachF.msF, Prod.mk.injEq] at hMF
    obtain ⟨hm1, hm2, hm3, hm4, _⟩ := hMF
    have hMRz : MR a2 z.2.machineState := hM.frame _ _ _ hMR2 hm1 hm2 hm3 hm4
    change deliver (s2, a2) ⦃ r => _ ⦄
    refine WP.spec_mono (J2.savedIrqPrefix hARI hAT hVA hM hMK hIA hPA hO2 hMRz hw) ?_
    rintro r ⟨x, hx, hVE, _⟩
    refine ⟨x, ?_, hVE⟩
    rw [hpre, Notif.nd_bind_one hs, Endp.nd_bind_assoc_fun]
    refine mem_bind_nd hz ?_
    rw [Notif.nd_pure_bind']
    exact hx
  rw [handle_vcpu_exit_eq]
  have hFrontSpec : vcpuExitFront (st := st) arI s a w false ⦃ r => ∃ x ∈ (pre σ).1,
      VEAny (L := L) arI AR r.1 r.2 x.2 ⦄ := by
    rw [hFront]
    exact hPrefix
  have h2 : vcpuExitFront (st := st) arI s a w false ⦃ r =>
      ∃ z ∈ (pre σ).1, vcpuExitFront (st := st) arI s a w false = ok r ∧
        VEAny (L := L) arI AR r.1 r.2 z.2 ⦄ :=
    WP.spec_mono (spec_and_eq hFrontSpec fun _ h => h)
      fun _ ⟨⟨z, hz, hv⟩, he⟩ => ⟨z, hz, he, hv⟩
  have h := finishPrefixVF hARI hAT hVA hPA.minBudget hnd hT hRef hDL hmax htu (on := on) (rc := rc)
    (fun sf af _ => vcpuExitFront (st := st) arI s a w false = ok (sf, af)) h2 hFin
  simpa only [pre, Fl4Spec.fl4VcpuExitSavedVF, Endp.nd_bind_assoc_fun] using h

/-- Ordinary host entry uses the native fresh-read IRQ agreement `IrqHw` [P]
and mask invariant `ValidIrqMasks` [J]. -/
theorem VmEptState.interruptEntry
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hM : MachPlat arI MR) (hMK : MRKeep arI MR) (hIA : IrqPlatA arI AR) (hPA : PPPlatA arI AR)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR)
    (hDL : SetDlDet) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a a' : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hres : σ.schedulerAction = .resumeCurThread) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hTime : ValidMachineTime σ) (hOff : OffReady σ) (hMask : ValidIrqMasks σ)
    {w : U64} (hw : IrqHw AR MR a a' σ w)
    (hFin : EventFinishVE (L := L) (arI := arI) (AR := AR) (v3OnCore st s) (v3RemCur st s)
      .interrupt (KFrontI (st := st) arI s a' w) σ) :
    syscall.handle_interrupt_entry st arI s a' w ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) (v3OnCore st s) (v3RemCur st s) true .interrupt σ).1 ∧
      VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  obtain ⟨i, hli, hwi⟩ := hw.line
  let on := v3OnCore st s
  let rc := v3RemCur st s
  have hOrc : VmOrc st on rc s σ := fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  obtain ⟨Lst0, B0, F0⟩ := J.1.1.msArJ σ.machineState a' rfl (hw.ar _)
  have J0 := J.ofNat (V' := Z.vs) B0 F0
  let pre := (Fl4Spec.NonDetE.handleE (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc true .interrupt)
    (fun _ => Fl4Spec.withoutPreemption (Fl4Spec.preemptionPathVF on rc))).run
  let concrete : Result (S × A) :=
    Std.bind (Std.bind (sched.update_timestamp st arI s a') (uncurry fun s1 a1 =>
      sched.check_budget st arI s1 a1)) (uncurry fun _ => uncurry fun s2 a2 =>
      interrupt.handle_interrupt st arI s2 a2 w)
  have hPrefix : concrete ⦃ r => ∃ x ∈ (pre σ).1, VEAny (L := L) arI AR r.1 r.2 x.2 ⦄ := by
    refine WP.spec_bind (WP.spec_and
      (J0.entryBudgetOracles hOrc (nowAgree_gai hM hw.mr hTime) hOff hres hnq hARI.toARKeep hAT hnd
        hmrt hPA.minBudget hmax htu)
      (ut_cb_mr hM hMK hAT hw.mr s)) ?_
    rintro ⟨b, s2, a2⟩ ⟨⟨z, hz, hVE, hO⟩, hMR2⟩
    obtain ⟨⟨u, σu⟩, hu, hcb⟩ := mem_bind_elim hz
    rw [Sched.updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq σ.machineState))] at hu
    have eu := congrArg Prod.snd (Set.mem_singleton_iff.1 hu)
    dsimp only at eu
    have hms : σu.machineState = gctState σ.machineState := by rw [eu]
    have his : σu.interruptStates = σ.interruptStates := by rw [eu]
    have hk := MachF.mfk_checkBudget σu _ hcb
    have huMask : ValidIrqMasks σu := by
      intro j hj
      rw [hms]
      exact hMask j (his ▸ hj)
    have h2Mask := msF_vim huMask hk
    simp only [MachF.msF, Prod.mk.injEq] at hk
    obtain ⟨hm1, hm2, hm3, hm4, -⟩ := hk
    have hl2 : gaiLine false z.2.machineState = some i := by
      rw [gaiLine_congr (ms := σ.machineState) (by rw [hm1, hms]; rfl) (by rw [hm2, hms]; rfl)]
      exact hli
    let σ3 := { z.2 with machineState := gaiState z.2.machineState }
    have hRead : Fl4Spec.doMachineOp (Z := Unit) (Fl4Spec.getActiveIRQ false) z.2 = ({(some i, σ3)}, False) := by
      rw [doMachineOp_single (getActiveIRQ_eq false z.2.machineState), hl2]
    have hAct : σ3.interruptStates i ≠ .irqInactive := by
      intro hin
      have := h2Mask i hin
      rw [gaiLine_unmasked hl2] at this
      cases this
    have hMR3 : MR a2 σ3.machineState := hM.frame a2 _ _ hMR2
      (by show z.2.machineState.irqMasks = _; rw [hm1, hms]; rfl)
      (by show z.2.machineState.irqState + 1 = _; rw [hm2, hms]; rfl)
      (by show z.2.machineState.timeState = _; rw [hm3, hms]; rfl)
      (by show z.2.machineState.lastMachineTime = _; rw [hm4, hms]; rfl)
    obtain ⟨V1, X1, XL1, Z1, H1, Cs1, Ac1, Lst1, D1, J1⟩ := hVE
    obtain ⟨Lst3, B3, F3⟩ := J1.1.1.msArJ σ3.machineState a2 rfl id
    have J3 := J1.ofNat (V' := Z1.vs) B3 F3
    have hs : SavedIrqScope w i := ⟨hwi,
      fun e => hw.n126 (by simpa [e] using hwi),
      fun e => hw.n127 (by simpa [e] using hwi)⟩
    refine WP.spec_mono (J3.handleSavedIrqV hARI hAT hVA hM hMK hIA hPA hO hMR3 w i hs) ?_
    rintro r ⟨y, hy, hv, _⟩
    rw [Fl4Spec.handleSavedIrqVF_eq on rc i σ3 (Or.inr hAct)] at hy
    exact ⟨(.ok (), y.2), mem_handleE_ok (mem_irqEventVF (rep := true) hz hRead hy), hv⟩
  have hP : concrete ⦃ r => ∃ x ∈ (pre σ).1, KFrontI (st := st) arI s a' w r.1 r.2 ∧
      VEAny (L := L) arI AR r.1 r.2 x.2 ⦄ := WP.spec_mono (spec_and_eq hPrefix fun _ h => h) fun r ⟨⟨x, hx, hve⟩, he⟩ =>
    ⟨x, hx, (show KFrontI (st := st) arI s a' w r.1 r.2 from he), hve⟩
  have h := finishPrefixVF hARI hAT hVA hPA.minBudget hnd hT hRef hDL hmax htu
    (on := on) (rc := rc) (fun sf af _ => KFrontI (st := st) arI s a' w sf af) hP hFin
  rw [handle_interrupt_entry_eq]
  obtain ⟨⟨s1, a1⟩, h1, -⟩ := spec_exists (P0.sched.update_timestamp.p0 st arI s a' L.total hAT)
  obtain ⟨⟨b, s2, a2⟩, h2, -⟩ := spec_exists (P0.sched.check_budget.p0 st arI s1 a1 L.total hAT)
  obtain ⟨⟨s3, a3⟩, h3, -⟩ := spec_exists (P0.interrupt.handle_interrupt.p0 st arI s2 a2 w L.total hAT)
  have hce : concrete = ok (s3, a3) := by
    dsimp only [concrete]
    simp only [h1, h2, h3, bind_ok, uncurry_apply_pair]
  simp only [hce, bind_ok, uncurry_apply_pair, pre, on, rc] at h
  simpa only [h1, h2, h3, bind_ok, uncurry_apply_pair, Fl4Spec.fl4CallKernelVF] using h

section
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
  {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- `vcpu.bound` gives the concrete half of the VMEnter guard. -/
theorem VmBase.boundIff (J : VmBase (L := L) arI V AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : Z.th t = some .tcb) :
    vcpu.bound st s t ⦃ v => (v = 0#u64 ↔ Fl4Spec.tcbVcpuOf σ t.bv = none) ⦄ := by
  refine WP.spec_mono (v3_bound s t) fun v hv => ?_
  constructor
  · intro hz
    exact zv_tcbVcpuOf_none fun w ws hw hwt => by
      obtain ⟨u, hu, _, hm, _⟩ := J.specBound J.vo ht hw hwt
      exact J.extv.nz u hu (hm.symm.trans (hv.symm.trans hz))
  · intro hn
    by_contra hz
    have hne : L.mem s (tVcpuA t) ≠ 0#u64 := fun h => hz (hv.trans h)
    obtain ⟨hvV, hvt⟩ := (J.extv.bnd t ht).resolve_left hne
    rw [← hv] at hvV hvt
    obtain ⟨vs, hkv, hbv⟩ := J.vb v hvV
    have hvs : Fl4Spec.VcpuState.tcb vs = some t.bv := by
      rcases hbv with ⟨-, h0⟩ | ⟨t', -, h1, h2⟩
      · have e : t = 0#u64 := hvt.symm.trans h0
        subst e
        exact absurd ht (J.base.detPl J.vm).h0
      · have e : t' = t := h2.symm.trans hvt
        rw [h1, e]
    have hTV := zv_tcbVcpuOf_eq hkv hvs fun w ws hw hwt => by
      obtain ⟨u, hu, rfl, h1, -⟩ := J.specBound J.vo ht hw hwt
      rw [← h1, ← hv]
    rw [hTV] at hn
    cases hn

/-- The backend part of the guard uses the same pointwise agreement as
`VmEptState.decodeUtDisp`. -/
theorem virtualizationGuard (hAT : P0.ArchTotal arI) {a : A}
    (hag : ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code) :
    arI.virtualization a ⦃ r => (r = 0#u64 ↔ Fl4Spec.virtKind = .none) ⦄ := by
  obtain ⟨r, he, _⟩ := spec_exists (hAT.virtualization a)
  rw [he, WP.spec_ok]
  have hc := hag r he
  constructor
  · intro h
    have hz : Fl4Spec.virtKind.code = 0 := hc.symm.trans (by rw [h]; rfl)
    cases hKind : Fl4Spec.virtKind <;> simp [hKind, Fl4Spec.VirtKind.code] at hz ⊢
  · intro h
    exact UScalar.eq_of_val_eq (by rw [hc, h]; rfl)

/-- A bound, running host thread starts executing its VCPU. -/
theorem VmEptState.enterRunning
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {x : Fl4Spec.Tcb} (hk : σ.kheap t.bv = some (.tcb x)) (hr : x.tcbState = .running)
    (hBound : L.mem s (tVcpuA t) ≠ 0#u64) :
    sched.set_thread_state st s t sched.TS_RUNNING_VM ⦃ r =>
      ∃ σ' Lst', Fl4Spec.setThreadState (Z := Unit) t.bv .runningVM σ = ({((), σ')}, False) ∧
        VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D r a σ' ⦄ := by
  have B := J.1.1
  refine WP.spec_mono (B.setRunnableVmJD ht hk (Or.inl hr) (Or.inr rfl)
    (raw := sched.TS_RUNNING_VM) (by unfold sched.TS_RUNNING_VM Notif.tsCode; rfl)) ?_
  rintro r ⟨Lst', B', hSS, _, hW⟩
  let y : Fl4Spec.Tcb := { x with tcbState := .runningVM }
  let σ' := stsAct (updK σ t.bv (.tcb y)) t.bv
  have hy : σ'.kheap t.bv = some (.tcb y) := by simp [σ', stsAct_kheap, updK]
  have hp : ∀ p, p ≠ t.bv → σ'.kheap p = σ.kheap p := by
    intro p hp
    simp [σ', stsAct_kheap, updK, hp]
  have hv := VKeep.of_tfoot B.xtop.fin.1.1.1 B.thT hW
  have hvk : ∀ u ∈ V, σ'.kheap u.bv = σ.kheap u.bv := by
    intro u hu
    obtain ⟨vs, hvu⟩ := J.1.2.vm.spec u hu
    exact hp _ (fun e => by rw [e, hk] at hvu; cases hvu)
  have hK : VmKStep σ σ' := fun o => by
    by_cases h : o = t.bv
    · subst h
      exact Or.inr ⟨_, _, hk, hy, Or.inl ⟨x, y, rfl, rfl⟩⟩
    · exact Or.inl (hp _ h)
  have hNoV : ∀ o vs, σ'.kheap o = some (.archObj (.vcpu vs)) → σ.kheap o = some (.archObj (.vcpu vs)) := by
    intro o vs hvo
    by_cases e : o = t.bv
    · rw [e, hy] at hvo
      cases hvo
    · rwa [hp o e] at hvo
  have hRun : RunVmB (L := L) Z.th r := by
    refine J.1.2.rvm.enter (t := t) (by rw [hv t (B.thTcb ht)]; exact hBound) ?_
    intro u hu hne h8
    have hne' : u.bv ≠ t.bv := fun e => hne (VirtSanEq.u64_ext e)
    obtain ⟨x', hk', hst'⟩ := B'.specTcb hu
    rw [h8] at hst'
    have hr' : x'.tcbState = .runningVM := by
      cases hx : x'.tcbState <;> rw [hx] at hst' <;> simp_all [Notif.tsCode]
    have hst := (B.xtop.fin.1.1.2.2.1.at_tcb (B.thT u hu) (by rwa [hp u.bv hne'] at hk')).st
    exact ⟨UScalar.eq_of_val_eq (by rw [Sched.stA_tStA, hst, hr']; rfl), hv u hu⟩
  have hO : ∀ b, TFoot st Z.T Z.N Z.C Z.c s σ b → OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b :=
    fun b hb => tfoot_oobj B.xtop.fin.1.1.1 hb
  have Bv := J.toB.ofBSSCore (V' := Z.vs) B' hW hSS
    (fun u hu b hb => B.oobjV J.1.2.vm hu (hO b hb))
    (fun _ hb => B.tfoot_nh hb) hv hvk hK.sz hRun hNoV
  have Fv : VmBaseF (L := L) arI s σ V AR Z H Cs Ac Lst' D r a σ' :=
    ⟨Bv, hSS, hW.mono (fun b hb => Or.inl (hO b hb)), hK⟩
  exact ⟨σ', Lst', Notif.setThreadState_eq .runningVM hk,
    J.ofFBind Fv (fun u hu old new hOld hNew => by rw [hvk u hu, hOld] at hNew; cases hNew; rfl)⟩


section
open Fl4Spec

/-- VMEnter's active bound notification transfers the badge and clears the
notification. The running current thread already owns the current SC. -/
private theorem VmEptState.completeEnterSignal
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {t n : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hn : n ∈ Z.N)
    {x : Tcb} (hk : σ.kheap t.bv = some (.tcb x)) {y : Notification}
    (hkn : σ.kheap n.bv = some (.notification y)) {badge : Badge} (hact : y.ntfnObj = .activeNtfn badge) :
    notification.complete_signal st arI s a n t ⦃ r =>
      ∃ σ', completeSignal (Z := Unit) n.bv t.bv σ = ({((), σ')}, False) ∧
        (∃ Ac' Lst', VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ') ∧
        σ' = updK (updK σ t.bv (.tcb (setReg x badge_register badge))) n.bv
          (.notification (ntfnObjUpdate (fun _ => .idleNtfn) y)) ⦄ := by
  have B := J.1.1
  have hC : CurInv σ := B.curInv (by rw [hni.2]; intro e; cases e)
  obtain ⟨tc, hkc, hsc, -⟩ := hC.tcb
  rw [hcur, hk] at hkc
  cases hkc
  obtain ⟨cs, i, hks⟩ := hC.sc
  have hn_t : n.bv ≠ t.bv := fun e => by rw [e, hk] at hkn; cases hkn
  have hc_t : σ.curSc ≠ t.bv := fun e => by rw [e, hk] at hks; cases hks
  have hc_n : σ.curSc ≠ n.bv := fun e => by rw [e, hkn] at hks; cases hks
  have hx := (B.xtop.irelK B.ks B.buf).1.toN.at_ntfn hn hkn
  have hst : stOf (L.mem s) n = obj.NTFN_ACTIVE := stOf_active hx.obj hact
  let data := L.mem s (nBadgeA n)
  have eData : data.bv = badge := by
    have hr := hx.obj
    rw [hact] at hr
    exact hr.2.2
  let x1 := setReg x badge_register badge
  let σ1 := updK σ t.bv (.tcb x1)
  let s1 := L.wr s (regA t (regIdx badge_register)) data
  have hJF := J.toF.regWr ht hk badge_register data
  rw [eData] at hJF
  have J1 : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s1 a σ1 :=
    J.ofFBind hJF (fun u hu old new ho hn' => by
      have ne : u.bv ≠ t.bv := fun e => by rw [e, hk] at ho; cases ho
      simp [σ1, updK, ne, ho] at hn'
      simp [hn'])
  have hk1 : σ1.kheap n.bv = some (.notification y) := by simp [σ1, updK, hn_t, hkn]
  let σ2 := updK σ1 n.bv (.notification (ntfnObjUpdate (fun _ => .idleNtfn) y))
  obtain ⟨s2, e2, J2⟩ := spec_exists (J1.ntfnIdle hn hk1 hact)
  have eStore : s2 = recvActS st s t n := by
    have e := spec_eq_ok (P1.obj.Ntfn.set_state.val (L := L) s1 n obj.NTFN_IDLE)
    exact Result.ok_injective (e2.symm.trans e)
  have hk2 : σ2.kheap t.bv = some (.tcb x1) := by simp [σ2, σ1, updK, hn_t.symm]
  obtain ⟨Q, R, hc, hs⟩ := J2.1.1.xtop.fin.1.1.1.lists
  obtain ⟨tc2, hc2, -, -, hsc2, -⟩ := hs.tcb t ht
  rw [hk2] at hc2
  cases hc2
  have hsw : optRef (L.mem s2 (P1.scA t)) = some σ.curSc := hsc2.symm.trans hsc
  have h0 : L.mem s2 (P1.scA t) ≠ 0#u64 := by
    intro e
    rw [e, optRef_zero] at hsw
    cases hsw
  have hcW : L.mem s2 (P1.scA t) = nodeW st s2 (L.cpu s2) layout.node.CUR_SC := by
    apply P1.eq_of_bv
    rw [Notif.optRef_ne h0] at hsw
    rw [Option.some.inj hsw]
    exact hs.curSc.trans (congrArg (fun q => (nodeW st s2 q layout.node.CUR_SC).bv) hc.cur).symm
  have ht0 : t ≠ 0#u64 := by
    obtain ⟨_, _, hc1, -⟩ := B.xtop.fin.1.1.1.lists
    intro h
    exact (hc1.tcbs t ht).ne0 (by rw [h]; rfl)
  have hDone := complete_signal_cur_eq (arI := arI) (a := a) ht0 hst
    (by rwa [← eStore]) (by rwa [← eStore])
  rw [← eStore] at hDone
  refine WP.spec_mono hDone ?_
  rintro r rfl
  exact ⟨σ2, completeSignal_cur hk hkn hact hsc hks hc_t hc_n hn_t, ⟨_, _, J2⟩, rfl⟩

private def vcpuEnterTail (st : machine.Store S) (arI : machine.Arch A) (s : S) (a : A) (t : U64) :
    Result (S × A) := do
  let n ← obj.Tcb.bound_ntfn st t s
  if n != 0#u64 then
    let ns ← obj.Ntfn.state st n s
    if ns = obj.NTFN_ACTIVE then
      let (s1, a1) ← notification.complete_signal st arI s a n t
      let full ← vcpu.full_reply st s1 t
      if full then
        let badge ← obj.Tcb.reg st t s1 layout.reg.BADGE
        let s2 ← vcpu.report st arI s1 a1 t badge
        ok (s2, a1)
      else
        let s2 ← obj.Tcb.set_reg st t s1 layout.reg.MSG_INFO 0#u64
        ok (s2, a1)
    else do
      let s1 ← sched.set_thread_state st s t sched.TS_RUNNING_VM
      ok (s1, a)
  else do
    let s1 ← sched.set_thread_state st s t sched.TS_RUNNING_VM
    ok (s1, a)

private theorem tcbVcpuOf_vcpuAt {σ σ' : State Unit} {t : ObjRef}
    (h : ∀ v, vcpuAt σ v = vcpuAt σ' v) :
    tcbVcpuOf σ t = tcbVcpuOf σ' t := by
  simp only [tcbVcpuOf, h]

private theorem vcpuAt_nonArch {σ : State Unit} {o : ObjRef} {ko : KernelObject}
    (h : ∀ v, ko ≠ .archObj (.vcpu v)) (he : vcpuAt σ o = none) :
    ∀ v, vcpuAt (updK σ o ko) v = vcpuAt σ v := by
  intro v
  by_cases e : v = o
  · subst e
    rw [he]
    cases ko <;> try simp [vcpuAt, updK]
    rename_i av
    cases av <;> simp_all [vcpuAt, updK]
  · simp [vcpuAt, updK, e]

/-- The active notification branch of VMEnter, after both saved-exit
flags have been cleared. -/
private theorem VmEptState.enterSignalTailF (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {t n v : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hn : n ∈ Z.N)
    {x : Tcb} (hkt : σ.kheap t.bv = some (.tcb x)) (hrun : x.tcbState = .running)
    {y : Notification} (hkn : σ.kheap n.bv = some (.notification y))
    {badge : Badge} (hact : y.ntfnObj = .activeNtfn badge)
    {vs : VcpuState} (hkv : σ.kheap v.bv = some (.archObj (.vcpu vs)))
    (hvo : tcbVcpuOf σ t.bv = some v.bv) (hp : vs.exit.pending = false) :
    (do
      let (s1, a1) ← notification.complete_signal st arI s a n t
      let full ← vcpu.full_reply st s1 t
      if full then
        let b ← obj.Tcb.reg st t s1 layout.reg.BADGE
        let s2 ← vcpu.report st arI s1 a1 t b
        ok (s2, a1)
      else
        let s2 ← obj.Tcb.set_reg st t s1 layout.reg.MSG_INFO 0#u64
        ok (s2, a1)) ⦃ r => ∃ σ' Ac' Lst',
      ((do
        completeSignal n.bv t.bv
        let full ← vmFullReply t.bv
        if full then do
          let b ← asUser t.bv (getRegister badge_register)
          vmReportF t.bv b
        else asUser t.bv (setRegister msg_info_register 0)) σ) = ({((), σ')}, False) ∧
        VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
  refine WP.spec_bind (J.completeEnterSignal hni ht hcur hn hkt hkn hact) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, hSig, ⟨Ac1, Lst1, J1⟩, e1⟩
  rw [nd_bind_one hSig]
  have hnt : n.bv ≠ t.bv := fun h => by rw [h, hkt] at hkn; cases hkn
  let x1 := setReg x badge_register badge
  have hk1 : σ1.kheap t.bv = some (.tcb x1) := by rw [e1]; simp [updK, hnt.symm, x1]
  have hnv : n.bv ≠ v.bv := fun h => by rw [h, hkv] at hkn; cases hkn
  have htv : t.bv ≠ v.bv := fun h => by rw [h, hkv] at hkt; cases hkt
  have hkv1 : σ1.kheap v.bv = some (.archObj (.vcpu vs)) := by
    rw [e1]
    simp [updK, hnv.symm, htv.symm, hkv]
  have hA1 : ∀ u, vcpuAt σ1 u = vcpuAt σ u := by
    intro u
    rw [e1, vcpuAt_nonArch (fun _ h => by cases h) (by simp [vcpuAt, updK, hnt, hkn])]
    exact vcpuAt_nonArch (fun _ h => by cases h) (by simp [vcpuAt, hkt]) u
  have hvo1 := (tcbVcpuOf_vcpuAt (t := t.bv) hA1).trans hvo
  obtain ⟨full, hf, eF⟩ := spec_exists (J1.toB.fullReply ht hk1)
  dsimp only at hf
  change (do
    let full ← vcpu.full_reply st s1 t
    if full then
      let b ← obj.Tcb.reg st t s1 layout.reg.BADGE
      let s2 ← vcpu.report st arI s1 a1 t b
      ok (s2, a1)
    else
      let s2 ← obj.Tcb.set_reg st t s1 layout.reg.MSG_INFO 0#u64
      ok (s2, a1)) ⦃ r => _ ⦄
  rw [hf, bind_ok, nd_bind_one (VirtReportEq.vmFullReply_eq hk1)]
  by_cases hFull : full = true
  · have hfX : Fl4Proofs.P3.repFull x1 = true := eF.symm.trans hFull
    rw [if_pos hFull, if_pos hfX]
    refine WP.spec_bind (Endp.obj.Tcb.reg.spec s1 t layout.reg.BADGE) ?_
    rintro b rfl
    have heB := ((J1.1.1.xtop.irelK J1.1.1.ks J1.1.1.buf).1.toE.at_tcb ht hk1).regs badge_register
    rw [Endp.regIdx_badge] at heB
    have hRep := J1.toF.reportRunnableJ hVA (J1.1.1.thTcb ht) hk1
      (Or.inr ⟨hrun, hfX, v.bv, vs, hvo1, hkv1, hp⟩) (L.mem s1 (regA t layout.reg.BADGE))
    refine WP.spec_bind (WP.spec_and hRep (J1.toF.reportFoot hAT (J1.1.1.thTcb ht) _)) ?_
    rintro s2 ⟨⟨σ2, Lst2, hSpec, J2⟩, _, hFoot⟩
    refine (WP.spec_ok _).2 ⟨σ2, Ac1, Lst2, ?_, J1.ofF J2
      (fun v hv _ => hFoot _ (Or.inr (Or.inr ⟨v, hv, rfl⟩)))⟩
    rw [nd_bind_one (Endp.asUser_getRegister_eq hk1 badge_register), ← heB]
    exact hSpec
  · have hfX : Fl4Proofs.P3.repFull x1 ≠ true := fun h => hFull (eF.trans h)
    rw [if_neg hFull, if_neg hfX]
    refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s1 t layout.reg.MSG_INFO 0#u64) ?_
    rintro s2 rfl
    have J2 := J1.toF.regWr ht hk1 msg_info_register 0#u64
    rw [Endp.regIdx_msgInfo] at J2
    let σ2 := updK σ1 t.bv (.tcb (setReg x1 msg_info_register 0))
    have JV : VmEptState (L := L) arI V X XL AR Z H Cs Ac1 Lst1 D _ a1 σ2 :=
      J1.ofFBind J2 fun u hu old new ho hn' => by
        have ne : u.bv ≠ t.bv := fun e => by rw [e, hk1] at ho; cases ho
        simp [σ2, updK, ne, ho] at hn'
        simp [hn']
    exact (WP.spec_ok _).2 ⟨σ2, Ac1, Lst1, Notif.asUser_setRegister_eq _ _ hk1, JV⟩

/-- The merged statement of `enterSignalTail`, from `enterSignalTailF`. -/
private theorem VmEptState.enterSignalTail (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {t n v : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hn : n ∈ Z.N)
    {x : Tcb} (hkt : σ.kheap t.bv = some (.tcb x)) (hrun : x.tcbState = .running)
    {y : Notification} (hkn : σ.kheap n.bv = some (.notification y))
    {badge : Badge} (hact : y.ntfnObj = .activeNtfn badge)
    {vs : VcpuState} (hkv : σ.kheap v.bv = some (.archObj (.vcpu vs)))
    (hvo : tcbVcpuOf σ t.bv = some v.bv) (hp : vs.exit.pending = false) :
    (do
      let (s1, a1) ← notification.complete_signal st arI s a n t
      let full ← vcpu.full_reply st s1 t
      if full then
        let b ← obj.Tcb.reg st t s1 layout.reg.BADGE
        let s2 ← vcpu.report st arI s1 a1 t b
        ok (s2, a1)
      else
        let s2 ← obj.Tcb.set_reg st t s1 layout.reg.MSG_INFO 0#u64
        ok (s2, a1)) ⦃ r => ∃ σ',
      ((do
        completeSignal n.bv t.bv
        let full ← vmFullReply t.bv
        if full then do
          let b ← asUser t.bv (getRegister badge_register)
          vmReportF t.bv b
        else asUser t.bv (setRegister msg_info_register 0)) σ) = ({((), σ')}, False) ∧
        VEAny (L := L) arI AR r.1 r.2 σ' ⦄ :=
  WP.spec_mono (J.enterSignalTailF hAT hVA hni ht hcur hn hkt hrun hkn hact hkv hvo hp)
    fun _ ⟨σ', _, _, h, J'⟩ => ⟨σ', h, J'.any arI⟩

private theorem VmEptState.enterTailF (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {t v : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv)
    {x : Tcb} (hkt : σ.kheap t.bv = some (.tcb x)) (hrun : x.tcbState = .running)
    {vs : VcpuState} (hkv : σ.kheap v.bv = some (.archObj (.vcpu vs)))
    (hvo : tcbVcpuOf σ t.bv = some v.bv) (hp : vs.exit.pending = false)
    (hBound : L.mem s (tVcpuA t) ≠ 0#u64) :
    vcpuEnterTail st arI s a t ⦃ r => ∃ σ' Ac' Lst',
      enterSpecTail t.bv σ = ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  have hb := (hI.1.toE.at_tcb ht hkt).bound
  have hRun := J.enterRunning ht hkt hrun hBound
  have noAct : (do
      let s1 ← sched.set_thread_state st s t sched.TS_RUNNING_VM
      ok (s1, a)) ⦃ r => ∃ σ' Lst',
        setThreadState (Z := Unit) t.bv .runningVM σ = ({((), σ')}, False) ∧
          VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D r.1 r.2 σ' ⦄ := by
    refine WP.spec_bind hRun ?_
    rintro s1 ⟨σ', Lst1, he, J1⟩
    exact (WP.spec_ok _).2 ⟨σ', Lst1, he, J1⟩
  unfold vcpuEnterTail
  refine WP.spec_bind (P1.obj.Tcb.bound_ntfn.val s t) fun n en => ?_
  have en' : n = L.mem s (tBoundA t) := en
  by_cases hn0 : n = 0#u64
  · rw [if_neg (by simp [hn0])]
    have hN : x.tcbBoundNotification = none := by rw [hb, ← en', hn0] <;> rfl
    refine WP.spec_mono noAct ?_
    rintro r ⟨σ', Lst', hR, J'⟩
    refine ⟨σ', Ac, Lst', ?_, J'⟩
    unfold enterSpecTail
    rw [nd_bind_one (getTcbObjRef_eq _ hkt), hN]
    dsimp only
    rw [nd_pure_bind']
    exact hR
  rw [if_pos (by simp [hn0])]
  have hnH : n ∈ P1.Heap.ntfns H := by
    obtain ⟨-, -, hX, -, -⟩ := B.blk
    rw [en]
    exact hX.2.2.bnd t (B.zH.1 t ht) (by rw [← en]; exact hn0)
  have hnN := B.hset.2.1 n hnH
  obtain ⟨y, hkn, -⟩ := B.xtop.ipc.toN.ntfn n hnN
  have hn : x.tcbBoundNotification = some n.bv := by rw [hb, ← en', Notif.optRef_ne hn0]
  have hNt := hI.1.toN.at_ntfn hnN hkn
  have hTail : enterSpecTail t.bv σ =
      (match y.ntfnObj with
      | .activeNtfn _ => do
        completeSignal n.bv t.bv
        let full ← vmFullReply t.bv
        if full then do
          let b ← asUser t.bv (getRegister badge_register)
          vmReportF t.bv b
        else asUser t.bv (setRegister msg_info_register 0)
      | _ => setThreadState t.bv .runningVM) σ := by
    unfold enterSpecTail
    rw [nd_bind_one (getTcbObjRef_eq _ hkt), hn]
    dsimp only
    rw [nd_bind_one (getNotification_eq hkn)]
    cases y.ntfnObj <;> rw [nd_pure_bind']
  refine WP.spec_bind (P1.obj.Ntfn.state.spec s n) fun ns ens => ?_
  rw [epState_eq] at ens
  cases hact : y.ntfnObj with
  | activeNtfn badge =>
    rw [if_pos (ens.trans (stOf_active hNt.obj hact)), hTail, hact]
    exact J.enterSignalTailF hAT hVA hni ht hcur hnN hkt hrun hkn hact hkv hvo hp
  | idleNtfn =>
    rw [if_neg (by rw [ens, stOf_idle hNt.obj hact]; unfold obj.NTFN_IDLE obj.NTFN_ACTIVE; decide),
      hTail, hact]
    exact WP.spec_mono noAct fun _ ⟨σ', Lst', he, J'⟩ => ⟨σ', Ac, Lst', he, J'⟩
  | waitingNtfn q =>
    rw [if_neg (by rw [ens, stOf_waiting hNt.obj hact]; unfold obj.NTFN_WAITING obj.NTFN_ACTIVE; decide),
      hTail, hact]
    exact WP.spec_mono noAct fun _ ⟨σ', Lst', he, J'⟩ => ⟨σ', Ac, Lst', he, J'⟩

/-- The merged statement of `enterTailJ`, from `enterTailF`. -/
private theorem VmEptState.enterTailJ (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {t v : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv)
    {x : Tcb} (hkt : σ.kheap t.bv = some (.tcb x)) (hrun : x.tcbState = .running)
    {vs : VcpuState} (hkv : σ.kheap v.bv = some (.archObj (.vcpu vs)))
    (hvo : tcbVcpuOf σ t.bv = some v.bv) (hp : vs.exit.pending = false)
    (hBound : L.mem s (tVcpuA t) ≠ 0#u64) :
    vcpuEnterTail st arI s a t ⦃ r => ∃ σ',
      enterSpecTail t.bv σ = ({((), σ')}, False) ∧ VEAny (L := L) arI AR r.1 r.2 σ' ⦄ :=
  WP.spec_mono (J.enterTailF hAT hVA hni ht hcur hkt hrun hkv hvo hp hBound)
    fun _ ⟨σ', _, _, h, J'⟩ => ⟨σ', h, J'.any arI⟩

/-- An accepted VMEnter against the extended spec, including either
the pending notification or the transition to RunningVM, retaining the
matched state with the same scheduler TCB set. -/
theorem VmEptState.vcpuEnterStableJ
    (hK : ARKeep arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {t : U64} (hcur : σ.curThread = t.bv)
    {x : Tcb} (hkt : σ.kheap t.bv = some (.tcb x)) (hrun : x.tcbState = .running)
    (hSome : (tcbVcpuOf σ t.bv).isSome) :
    vcpu.enter st arI s a t ⦃ r => ∃ σ' Ac' Lst', vmEnterF t.bv σ = ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
  have B := J.1.1
  have ht : t ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  have htyped := B.thTcb ht
  cases hvo : tcbVcpuOf σ t.bv with
  | none => rw [hvo] at hSome; cases hSome
  | some ov =>
    obtain ⟨vs, hAt, hvs⟩ := Fl4Spec.tcbVcpuOf_some hvo
    have hk0 := zv_vcpuAt_kheap hAt
    obtain ⟨v, hv, rfl, hvMem, -⟩ := J.toB.specBound J.toB.vo htyped hk0 hvs
    have hv0 : v ≠ 0#u64 := J.toB.extv.nz v hv
    rw [Fl4Proofs.P2.vcpu.enter_eq]
    refine WP.spec_bind (hK.vcpu_barrier a _ B.ar) fun a1 ha1 => ?_
    refine WP.spec_bind (v3_bound s t) fun v' hv' => ?_
    have heV := hv'.trans hvMem
    rw [heV, if_neg hv0]
    refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s false t L.total) fun buf _ => ?_
    refine WP.spec_bind (enterArg (L := L) s t buf 0#u64 (by decide)) ?_
    intro ip hip
    refine WP.spec_bind (enterArg (L := L) s t buf 1#u64 (by decide)) ?_
    intro ctl hctl
    refine WP.spec_bind (enterArg (L := L) s t buf 2#u64 (by decide)) ?_
    intro intr hintr
    have hI := (B.xtop.irelK B.ks B.buf).1.toE.at_tcb ht hkt
    have hIP : ip.bv = x.tcbArch.tcbContext.userRegs (Endp.mrIdx 0) := by
      rw [hip]
      exact hI.regs _
    have hCTL : ctl.bv = x.tcbArch.tcbContext.userRegs (Endp.mrIdx 1) := by
      rw [hctl]
      exact hI.regs _
    have hINTR : intr.bv = x.tcbArch.tcbContext.userRegs (Endp.mrIdx 2) := by
      rw [hintr]
      exact hI.regs _
    let vf := vs.enterF virtKind (Fl4Proofs.P3.repFull x) ip.bv ctl.bv intr.bv
    let σ3 := updK σ v.bv (.archObj (.vcpu vf))
    have hF : vmEnterF t.bv σ = enterSpecTail t.bv σ3 := by
      rw [vmEnterF_staged hkt hvo hk0]
      simp only [σ3, vf, hIP, hCTL, hINTR]
    have hRes := (J.toF.archV ha1).stageEnter hv hk0 hVA (hCap a1) ht hkt ip ctl intr
    have hTail : (do
        let s1 ← (do
          let i ← arI.virtualization a1
          let s0 ← Fl4Proofs.P2.enterBlk st arI s a1 v ip ctl intr i t
          let s2 ← vcpu.set st s0 v vcpu.VALID 0#u64
          vcpu.set st s2 v vcpu.PENDING 0#u64)
        vcpuEnterTail st arI s1 a1 t) ⦃ r => ∃ σ' Ac' Lst', vmEnterF t.bv σ = ({((), σ')}, False) ∧
          VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ⦄ := by
      refine WP.spec_bind hRes ?_
      intro s3 J3
      have hKeep : ∀ u ∈ V, ∀ old new, σ.kheap u.bv = some (.archObj (.vcpu old)) →
          σ3.kheap u.bv = some (.archObj (.vcpu new)) → old.tcb = new.tcb := by
        intro u hu old new hOld hNew
        by_cases e : u.bv = v.bv
        · rw [e, hk0] at hOld
          simp [σ3, updK, e] at hNew
          cases hOld
          subst new
          unfold vf VcpuState.enterF VcpuState.enter
          split <;> rfl
        · simp [σ3, updK, e, hOld] at hNew
          simp [hNew]
      have JR := J.ofFBind J3 hKeep
      have hvt : t.bv ≠ v.bv := fun e => by rw [e, hk0] at hkt; cases hkt
      have hkt' : σ3.kheap t.bv = some (.tcb x) := by simp [σ3, updK, hvt, hkt]
      have hkv' : σ3.kheap v.bv = some (.archObj (.vcpu vf)) := by simp [σ3, updK]
      have hBnd : vf.tcb = some t.bv :=
        (hKeep v hv vs vf hk0 hkv').symm.trans hvs
      have hvo' : tcbVcpuOf σ3 t.bv = some v.bv := by
        refine zv_tcbVcpuOf_eq hkv' hBnd ?_
        intro w ws hw hwt
        obtain ⟨u, _, he, hm, _⟩ := JR.toB.specBound JR.toB.vo htyped hw hwt
        obtain ⟨u', _, he', hm', _⟩ := JR.toB.specBound JR.toB.vo htyped hkv' hBnd
        rw [he, he', ← hm, ← hm']
      have eBound : L.mem s3 (tVcpuA t) ≠ 0#u64 := by
        obtain ⟨u, hu, -, hm, -⟩ := JR.toB.specBound JR.toB.vo htyped hkv' hBnd
        rw [hm]
        exact JR.toB.extv.nz u hu
      have hPend : vf.exit.pending = false := by
        unfold vf VcpuState.enterF VcpuState.enter
        rfl
      rw [hF]
      exact JR.enterTailF hAT hVA hni ht hcur hkt' hrun hkv' hvo' hPend eBound
    simpa only [Fl4Proofs.P2.enterFin, vcpuEnterTail, Std.bind_assoc] using hTail

/-- VMEnter's deterministic spec outcome retains a matching state. -/
theorem VmEptState.vcpuEnterJ
    (hK : ARKeep arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {t : U64} (hcur : σ.curThread = t.bv)
    {x : Tcb} (hkt : σ.kheap t.bv = some (.tcb x)) (hrun : x.tcbState = .running)
    (hSome : (tcbVcpuOf σ t.bv).isSome) :
    vcpu.enter st arI s a t ⦃ r => ∃ σ', vmEnterF t.bv σ = ({((), σ')}, False) ∧
      VEAny (L := L) arI AR r.1 r.2 σ' ⦄ :=
  WP.spec_mono (J.vcpuEnterStableJ hK hAT hVA hCap hni hcur hkt hrun hSome)
    fun _ ⟨σ', _, _, he, J'⟩ => ⟨σ', he, J'.any arI⟩

theorem vmEnterEventGuard {on rc : ObjRef → Bool} {σ : State Unit} {n : Nat}
    (h : isVmEnterCall n σ = true) :
    (fl4HandleEventVF (Z := Unit) on rc true (.unknownSyscall n)).run σ =
      (withoutPreemption (do
        updateTimeStamp
        let run ← checkBudgetRestart
        NonDet.when run (NonDet.gets (fun z : State Unit => z.curThread) >>= vmEnterF))).run σ := by
  unfold fl4HandleEventVF
  rw [ExceptT.run_bind]
  have hread : (NonDetE.liftE (ε := Unit) (NonDet.gets (isVmEnterCall (Z := Unit) n))).run σ =
      ({(.ok true, σ)}, False) := by
    refine run_liftE ?_
    show ({(isVmEnterCall n σ, σ)}, False) = _
    rw [h]
  rw [nd_bind_single hread]
  dsimp only
  simp only [if_true]
  have hWhen (run : Bool) :
      (NonDet.gets (fun z : State Unit => z.curThread) >>= fun thread =>
        NonDet.when run (vmEnterF thread)) =
      NonDet.when run (NonDet.gets (fun z : State Unit => z.curThread) >>= vmEnterF) := by
    funext z
    rw [nd_gets_bind]
    cases run <;> simp only [NonDet.when, Bool.false_eq_true, ↓reduceIte, nd_gets_bind]
  simp only [hWhen]


end

end

/-- The refined event with the native hardware agreement `UserHw` [P].
The timestamp and budget boundary uses `ValidMachineTime` [J] and
`Sched.OffReady` [J], as in the native entry. -/
theorem VmEptState.userExceptionEntry
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (n c : U64) (hw : UserHw n c)
    (hFin : EventFinishVE (L := L) (arI := arI) (AR := AR) on rc (.userLevelFault n.bv c.bv)
      (KFrontF2 (st := st) arI (brU (st := st) arI n c) s a) σ) :
    syscall.handle_user_exception st arI s a n c ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) on rc true (.userLevelFault n.bv c.bv) σ).1 ∧
      VEAny (L := L) arI AR r.1 r.2 σ' ⦄ :=
  finishGuardedVF hARI hAT hVA hmb hnd hT hRef hDL hmax htu
    (B := brU (st := st) arI n c) (G := brUS n c) rfl
    (J.budgetV hni hnq hM hMR hVM hOff hARI.toARKeep hAT hnd hmrt hmb hmax htu)
    (fun _ _ _ _ hb hv => userFaultArmVF hAT hnd (s := s) (a := a) hni hnq hvfh n c hw hb hv) hFin

/-- The refined event with the native hardware agreement `VmfHw` [P].
The timestamp and budget boundary uses `ValidMachineTime` [J] and
`Sched.OffReady` [J], as in the native entry. -/
theorem VmEptState.vmFaultEntry
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (ad c : U64) (ft : Fl4Spec.VMFaultType) (hw : VmfHw ad c ft σ)
    (hFin : EventFinishVE (L := L) (arI := arI) (AR := AR) on rc (.vmFaultEvent ft)
      (KFrontF2 (st := st) arI (brV (st := st) arI ad c) s a) σ) :
    syscall.handle_vm_fault st arI s a ad c ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) on rc true (.vmFaultEvent ft) σ).1 ∧
      VEAny (L := L) arI AR r.1 r.2 σ' ⦄ :=
  finishGuardedVF hARI hAT hVA hmb hnd hT hRef hDL hmax htu
    (B := brV (st := st) arI ad c) (G := brVS ft) rfl
    (J.budgetV hni hnq hM hMR hVM hOff hARI.toARKeep hAT hnd hmrt hmb hmax htu)
    (fun _ _ _ _ hb hv => vmFaultArmVF hAT hnd (s := s) (a := a) hni hnq hvfh ad c ft hw hb hv) hFin

private theorem unknownFaultArmVF
    (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (num : U64) {s' : S} {a' : A} {σb : Fl4Spec.State Unit}
    (hb : (true, σb) ∈ (specBudget σ).1) (hV : VEAny (L := L) arI AR s' a' σb) :
    brK (st := st) (arI := arI) num s' a' ⦃ r => ∃ z ∈ (brKS num.val σb).1,
      VEAny (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  obtain ⟨hni', hnq', hvfh', -, -, -⟩ := budgetTrueVE hnd hni hnq hvfh hb
  obtain ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, J⟩ := hV
  obtain ⟨ct, hct, -⟩ := spec_exists (sched.cur_thread.spec' (L := L) s')
  have hcur := (J.1.1.curEq hct).1
  have hf : FaultCorrG (.UnknownSyscall num) (.unknownSyscallException num.bv) :=
    Or.inr (Or.inl ⟨num, rfl, rfl⟩)
  unfold brK
  rw [hct, bind_ok]
  refine WP.spec_mono (J.handleFaultGen hAT hni' hct hnq' hvfh' hf) ?_
  rintro r ⟨z, hz, hV'⟩
  have hnum : (BitVec.ofNat 64 num.val : BitVec 64) = num.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt num.bv.isLt
  refine ⟨z, mem_bind_nd (x := (σb.curThread, σb)) rfl ?_, hV'⟩
  rw [hnum, hcur]
  exact hz

set_option maxHeartbeats 4000000 in
/-- The native unknown-syscall fault after the FaultIP write. The
extended event must select its ordinary fault branch. -/
private theorem VmEptState.unknownFaultAfterFip
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (num : U64) (hNotEnter : Fl4Spec.isVmEnterCall num.val σ = false)
    (hFin : EventFinishVE (L := L) (arI := arI) (AR := AR) on rc (.unknownSyscall num.val)
      (KFrontF2 (st := st) arI (brK (st := st) (arI := arI) num) s a) σ) :
    syscall.unknown_syscall_fault st arI s a num false ⦃ r => ∃ σ',
      ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) on rc true (.unknownSyscall num.val) σ).1 ∧
      VEAny (L := L) arI AR r.2.1 r.2.2 σ' ⦄ := by
  have hguard (z : Fl4Spec.State Unit) (hz : Fl4Spec.isVmEnterCall num.val z = false) :
      (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc true (.unknownSyscall num.val)).run z =
        (Fl4Spec.handleEvent (Z := Unit) (.unknownSyscall num.val)).run z := by
    unfold Fl4Spec.fl4HandleEventVF
    rw [ExceptT.run_bind]
    have hread : (Fl4Spec.NonDetE.liftE (ε := Unit)
        (Fl4Spec.NonDet.gets (Fl4Spec.isVmEnterCall (Z := Unit) num.val))).run z =
          ({(.ok false, z)}, False) := by
      refine run_liftE ?_
      show ({(Fl4Spec.isVmEnterCall num.val z, z)}, False) = _
      rw [hz]
    rw [nd_bind_single hread]
    rfl
  -- The VM branch discriminator is read only at the event's entry.
  have hEv :
      (Fl4Spec.fl4HandleEventVF (Z := Unit) on rc true (.unknownSyscall num.val)).run σ =
        (Fl4Spec.withoutPreemption (do
          Fl4Spec.updateTimeStamp
          let run ← Fl4Spec.checkBudgetRestart
          Fl4Spec.NonDet.when run (brKS num.val))).run σ :=
    hguard σ hNotEnter
  have hBud := J.budgetV hni hnq hM hMR hVM hOff hARI.toARKeep hAT hnd hmrt hmb hmax htu
  refine usf_spec (st := st) (arI := arI) s a num (P := fun r => ∃ σ',
    ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) on rc true (.unknownSyscall num.val) σ).1 ∧
      VEAny (L := L) arI AR r.1 r.2 σ') ?_
  exact finishGuardedVF hARI hAT hVA hmb hnd hT hRef hDL hmax htu
    (B := brK (st := st) (arI := arI) num) (G := brKS num.val) hEv hBud
    (fun _ _ _ _ hb hv => unknownFaultArmVF hAT hnd (s := s) (a := a) hni hnq hvfh num hb hv) hFin

theorem VmEptState.faultIPEntry
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧ σ.curThread = ct.bv ∧
      ∃ V', VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac Lst D
        (L.wr s (regA ct layout.reg.FAULT_IP)
          (core.num.U64.wrapping_sub (L.mem s (regA ct layout.reg.NEXT_IP)) 2#u64))
        a (faultIPSt σ σ.curThread x) := by
  have B := J.1.1
  obtain ⟨hcur, -⟩ := B.curEq hct
  have ht : ct ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨x, hk, -⟩ := hI.1.tcb ct ht
  have hx := hI.1.toE.at_tcb ht hk
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rwa [hcur]
  generalize hv : core.num.U64.wrapping_sub (L.mem s (regA ct layout.reg.NEXT_IP)) 2#u64 = v
  have hvb : v.bv = x.tcbArch.tcbContext.userRegs .nextIP - 2 := by
    rw [← hv, core.num.U64.wrapping_sub_bv_eq, ← hx.regs .nextIP, regIdx_nextIP]
    rfl
  have hw := reg_wr_irel B.ip hI ht hk Fl4Spec.Register.faultIP (by decide) v
  rw [regIdx_faultIP] at hw
  obtain ⟨V', B', F⟩ := B.regWrJ ht hk Fl4Spec.Register.faultIP v (by rwa [regIdx_faultIP])
  rw [regIdx_faultIP] at B' F
  have J' := J.ofNat B' F
  rw [hvb, ← hcur] at J'
  exact ⟨x, hk', hcur, V', J'⟩

/-- Outcome of a selected extended event, after the entry's FaultIP write. -/
abbrev FaultIpOutVF (on rc : Fl4Spec.ObjRef → Bool) (ev : Fl4Spec.Event)
    (σ σ' : Fl4Spec.State Unit) : Prop :=
  ∃ x ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
    ((), σ') ∈ (Fl4Spec.fl4CallKernelVF (Z := Unit) on rc true ev x.2).1

private theorem validFaultHandler_faultIPSt {σ : Fl4Spec.State Unit} {x : Fl4Spec.Tcb}
    (hk : σ.kheap σ.curThread = some (.tcb x))
    (hv : ∀ y, σ.kheap σ.curThread = some (.tcb y) → Fl4Spec.validFaultHandler y.tcbFaultHandler) :
    ∀ y, (faultIPSt σ σ.curThread x).kheap σ.curThread = some (.tcb y) →
      Fl4Spec.validFaultHandler y.tcbFaultHandler := by
  intro y hy
  simp only [faultIPSt, Notif.updK, Function.update_self, Option.some.injEq,
    Fl4Spec.KernelObject.tcb.injEq] at hy
  subst y
  exact hv x hk

set_option maxHeartbeats 4000000 in
/-- The two x86 software-trap paths use the native vector width and
event selection, with the VM-aware finish. -/
theorem VmEptState.trapSyscallEntry
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (v : U64) (hv : v.val < 256)
    (hFin : ∀ ev, KEvSpec (.trap v) true ev →
      ∀ x ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
        EventFinishVE (L := L) (arI := arI) (AR := AR) on rc ev (KFrontTrap (st := st) arI s a) x.2) :
    syscall.handle_trap_syscall st arI s a v ⦃ r => ∃ ev σ',
      KEvSpec (.trap v) true ev ∧ FaultIpOutVF on rc ev σ σ' ∧ VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = ct at hct
  obtain ⟨x, hk, -, V', J0⟩ := J.faultIPEntry hct
  generalize hs : L.wr s (regA ct layout.reg.FAULT_IP)
    (core.num.U64.wrapping_sub (L.mem s (regA ct layout.reg.NEXT_IP)) 2#u64) = s0 at J0
  let σ0 := faultIPSt σ σ.curThread x
  have hF : ((), σ0) ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1 := by
    rw [fl4SyscallFaultIP_eq hk]
    exact Set.mem_singleton _
  have hf0 := validFaultHandler_faultIPSt hk hvfh
  have hoff := SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff
  unfold syscall.handle_trap_syscall
  rw [hct, bind_ok]
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s ct layout.reg.NEXT_IP) ?_
  rintro nx rfl
  simp only [lift, bind_ok]
  refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s ct layout.reg.FAULT_IP _) ?_
  rintro s1 rfl
  rw [hs]
  obtain ⟨fl, hfl, -⟩ := spec_exists (Fl4Proofs.P0.obj.Tcb.flags.p0 st ct s0 L.total)
  rw [hfl, bind_ok]
  by_cases htr : (fl &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos htr, shl_eq v 3#i32 (by decide) (by decide), bind_ok]
    try simp only [lift, bind_ok]
    generalize hcd : ((⟨v.bv <<< (3#i32 : I32).toNat⟩ : U64) ||| 2#u64) = code
    have hcode : code.val < 2 ^ 28 := by
      rw [← hcd, UScalar.val_or]
      exact Nat.or_lt_two_pow (shl3_lt v hv) (by decide)
    have hU : UserHw 13#u64 code := ⟨by decide, hcode⟩
    have hev : KEvSpec (.trap v) true (.userLevelFault (13#u64 : U64).bv code.bv) := KEvSpec.trapF _ _ _
    refine WP.spec_mono (J0.userExceptionEntry hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu (on := on) (rc := rc)
      hni hnq hf0 hM hMR hVM hoff _ _ hU ?_) ?_
    · intro z hz sf af hfr
      exact hFin _ hev _ hF z hz sf af ⟨ct, _, hct, Or.inl ⟨13#u64, code, by rw [hs]; exact hfr⟩⟩
    · rintro r ⟨σ', hmem, hV⟩
      exact ⟨_, σ', hev, ⟨((), σ0), hF, hmem⟩, hV⟩
  · rw [if_neg htr]
    refine WP.spec_bind (Endp.obj.Tcb.reg.spec s0 ct layout.reg.RAX) ?_
    rintro eax -
    rw [shl_eq v 24#i32 (by decide) (by decide), bind_ok]
    try simp only [lift, bind_ok]
    generalize hnm : ((⟨v.bv <<< (24#i32 : I32).toNat⟩ : U64) ||| (eax &&& 16777215#u64)) = num
    have hnum : num.val < 2 ^ 32 := by
      rw [← hnm, UScalar.val_or]
      refine Nat.or_lt_two_pow (shl24_lt v hv) ?_
      rw [UScalar.val_and]
      exact lt_of_le_of_lt Nat.and_le_right (by decide)
    have hne : num.val ≠ Fl4Spec.fl4SysVMEnterNum := by
      unfold Fl4Spec.fl4SysVMEnterNum
      omega
    have hnx : Fl4Spec.isVmEnterCall num.val σ0 = false := by
      unfold Fl4Spec.isVmEnterCall
      simp [hne]
    have hev : KEvSpec (.trap v) true (.unknownSyscall num.val) := KEvSpec.trapU _ _
    rw [handle_unknown_syscall_pos s0 a num hnum]
    refine WP.spec_bind (J0.unknownFaultAfterFip hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu (on := on) (rc := rc)
      hni hnq hf0 hM hMR hVM hoff num hnx ?_) ?_
    · intro z hz sf af hfr
      exact hFin _ hev _ hF z hz sf af ⟨ct, _, hct, Or.inr ⟨num, by rw [hs]; exact hfr⟩⟩
    · rintro ⟨b, sf, af⟩ ⟨σ', hmem, hV⟩
      exact (WP.spec_ok _).2 ⟨_, σ', hev, ⟨((), σ0), hF, hmem⟩, hV⟩

section
open Fl4Spec

set_option maxRecDepth 1024 in
set_option maxHeartbeats 4000000 in
/-- Accepted VMEnter on the extended unknown-syscall event. The native
trap flag is clear and the backend code agrees with the spec [P]. -/
theorem VmEptState.vmEnterEntry
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hnd : numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {on rc : ObjRef → Bool} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hRun : ∀ ct, sched.cur_thread st s = ok ct → ZvCtRun σ ct)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (hCode : ∀ i, arI.virtualization a = ok i → i.val = virtKind.code)
    (hFlag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (hEnter : ∀ x ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
      isVmEnterCall fl4SysVMEnterNum x.2 = true)
    (hFin : ∀ x ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1, ∀ t v, sched.cur_thread st s = ok t →
      EventFinishVE (L := L) (arI := arI) (AR := AR) on rc (.unknownSyscall fl4SysVMEnterNum)
        (KFrontF2 (st := st) arI (fun s' a' => vcpu.enter st arI s' a' t)
          (L.wr s (regA t layout.reg.FAULT_IP) v) a) x.2) :
    syscall.handle_syscall st arI s a fl4_abi.syscall.SysVMEnter ⦃ r => ∃ σ',
      FaultIpOutVF on rc (.unknownSyscall fl4SysVMEnterNum) σ σ' ∧ VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = t at hct
  obtain ⟨x, hk, hcur, V', J0⟩ := J.faultIPEntry hct
  let val := core.num.U64.wrapping_sub (L.mem s (regA t layout.reg.NEXT_IP)) 2#u64
  let s0 := L.wr s (regA t layout.reg.FAULT_IP) val
  let σ0 := faultIPSt σ σ.curThread x
  have hF : ((), σ0) ∈ (fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1 := by
    rw [fl4SyscallFaultIP_eq hk]
    exact Set.mem_singleton _
  have hSel : isVmEnterCall fl4SysVMEnterNum σ0 = true := hEnter ((), σ0) hF
  have hGuards := decide_eq_true_eq.mp hSel
  have hBack := hGuards.2.1
  have hBoundSpec : (tcbVcpuOf σ0 t.bv).isSome = true := by
    have he : σ0.curThread = t.bv := hcur
    rw [← he]
    exact hGuards.2.2
  have hct0 : sched.cur_thread st s0 = ok t := by
    have h := J0.1.1.xtop.fin.1.1.1.lists
    obtain ⟨ct', hct', _⟩ := spec_exists (sched.cur_thread.spec' (L := L) s0)
    have eq := (J0.1.1.curEq hct').1
    have et : ct' = t := VirtSanEq.u64_ext (eq.symm.trans hcur)
    simpa only [et] using hct'
  have ht0 := J0.1.1.thTcb (TopSR.cur_mem J0.1.1.xtop.fin.1 hcur.symm)
  obtain ⟨i, hi, eI⟩ := spec_exists (virtualizationGuard (arI := arI) hAT hCode)
  obtain ⟨v, hv, eV⟩ := spec_exists (J0.toB.boundIff ht0)
  have hi0 : i ≠ 0#u64 := fun e => hBack (eI.1 e)
  have hv0 : v ≠ 0#u64 := by
    intro e
    rw [eV.1 e] at hBoundSpec
    cases hBoundSpec
  have hOff0 := SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff
  have hBud := J0.budgetV hni hnq hM hMR hVM hOff0 hARI.toARKeep hAT hnd hmrt hmb hmax htu
  have hBody := finishGuardedVF hARI hAT hVA hmb hnd hT hRef hDL hmax htu
    (B := fun s' a' => vcpu.enter st arI s' a' t)
    (G := NonDet.gets (fun z : State Unit => z.curThread) >>= vmEnterF)
    (vmEnterEventGuard (on := on) (rc := rc) hSel) hBud
    (fun s' a' σb _ hb hVE => by
      obtain ⟨ek, ect, eid, erq, esa, ems⟩ := specBudget_true_shape hnd hb
      have hni' : Entered σb := ⟨by rw [ect, eid]; exact hni.1, esa.trans hni.2⟩
      have hct' : σb.curThread = t.bv := ect.trans hcur
      obtain ⟨Vb, Xb, XLb, Zb, Hb, Csb, Acb, Lb, Db, Jb⟩ := hVE
      have hktb : σb.kheap t.bv = some (.tcb (setReg x .faultIP
          (x.tcbArch.tcbContext.userRegs .nextIP - 2))) := by
        rw [ek, ← hcur]
        simp [σ0, faultIPSt, updK]
      have hr := hRun t hct x (hcur ▸ hk)
      have hvob : (tcbVcpuOf σb t.bv).isSome := by
        have e : tcbVcpuOf σb t.bv = tcbVcpuOf σ0 t.bv :=
          tcbVcpuOf_vcpuAt (fun _ => by simp [vcpuAt, ek])
        rw [e]
        exact hBoundSpec
      refine WP.spec_mono (Jb.vcpuEnterJ hARI.toARKeep hAT hVA hCap hni' hct' hktb hr hvob) ?_
      rintro r ⟨σ', he, hR⟩
      refine ⟨((), σ'), ?_, hR⟩
      rw [nd_gets_bind, hct', he]
      exact Set.mem_singleton _)
    (hFin ((), σ0) hF t val hct)
  unfold syscall.handle_syscall
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => ∃ σ',
    FaultIpOutVF on rc (.unknownSyscall fl4SysVMEnterNum) σ σ' ∧
    VEAny (L := L) arI AR r.2.1 r.2.2 σ') ?_ ?_
  · unfold syscall.syscall
    rw [hct, bind_ok]
    refine WP.spec_bind (Endp.obj.Tcb.reg.spec s t layout.reg.NEXT_IP) ?_
    rintro nx rfl
    simp only [lift, bind_ok]
    refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s t layout.reg.FAULT_IP val) ?_
    rintro sw rfl
    refine WP.spec_bind (hFlag t val hct) ?_
    intro f hf0
    have hmin : fl4_abi.syscall.SysVMEnter < fl4_abi.syscall.SYSCALL_MIN := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SYSCALL_MIN
      decide
    simp only [lift, bind_ok, hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, if_pos hmin]
    have hct0' : sched.cur_thread st (L.wr s (regA t layout.reg.FAULT_IP) val) = ok t := hct0
    have hv' : vcpu.bound st (L.wr s (regA t layout.reg.FAULT_IP) val) t = ok v := hv
    have hi' : (i != 0#u64) = true := bne_iff_ne.mpr hi0
    have hv0' : (v != 0#u64) = true := bne_iff_ne.mpr hv0
    have h1 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugPutChar := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugPutChar
      decide
    have h2 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugDumpScheduler := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugDumpScheduler
      decide
    have h3 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugHalt := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugHalt
      decide
    have h4 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugSnapshot := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugSnapshot
      decide
    have h5 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugCapIdentify := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugCapIdentify
      decide
    have h6 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugNameThread := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugNameThread
      decide
    have h7 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugGetThreadAffinity := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugGetThreadAffinity
      decide
    have h8 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysDebugSendIPI := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysDebugSendIPI
      decide
    have h9 : fl4_abi.syscall.SysVMEnter ≠ fl4_abi.syscall.SysSetTLSBase := by
      unfold fl4_abi.syscall.SysVMEnter fl4_abi.syscall.SysSetTLSBase
      decide
    unfold syscall.handle_unknown_syscall syscall.debug_syscall
    simp only [hct0', hi, hv', bind_ok, fl4_abi.config.PRINTING, fl4_abi.config.DEBUG_BUILD,
      fl4_abi.config.SET_TLS_BASE_SELF, fl4_abi.config.ENABLE_SMP_SUPPORT,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, hi', hv0', if_pos rfl, ↓reduceIte,
      Bool.false_eq_true, uncurry_apply_pair]
    have hLift : Std.bind _ (fun r : S × A => ok (false, r.1, r.2)) ⦃ r => ∃ σ',
        FaultIpOutVF on rc (.unknownSyscall fl4SysVMEnterNum) σ σ' ∧
        VEAny (L := L) arI AR r.2.1 r.2.2 σ' ⦄ :=
      WP.spec_bind hBody fun r ⟨σ', hmem, hVE⟩ =>
        (WP.spec_ok _).2 ⟨σ', ⟨((), σ0), hF, hmem⟩, hVE⟩
    obtain ⟨⟨run, sb, ab⟩, hBudget, _⟩ := spec_exists hBud
    change syscall.budget_ok st arI (L.wr s (regA t layout.reg.FAULT_IP) val) a =
      ok (run, sb, ab) at hBudget
    have hBudgetRaw := hBudget
    dsimp only [val] at hBudgetRaw
    simp only [hBudget, hBudgetRaw, bind_ok, uncurry_apply_pair] at hLift ⊢
    have hEnter : (if run = true then vcpu.enter st arI sb ab t else ok (sb, ab)) ⦃ _ => True ⦄ := by
      cases run
      · exact (WP.spec_ok _).2 trivial
      · exact P0.vcpu.enter.p0 st arI sb ab t L.total hAT
    obtain ⟨⟨s2, a2⟩, he, _⟩ := spec_exists hEnter
    obtain ⟨⟨s3, a3⟩, hf, _⟩ := spec_exists (P0.syscall.finish.p0 st arI s2 a2 L.total hAT)
    simpa only [he, hf, bind_ok, uncurry_apply_pair] using hLift
  · rintro ⟨_, sf, af⟩ ⟨σ', hm, hV⟩
    exact (WP.spec_ok _).2 ⟨σ', hm, hV⟩

end

set_option maxRecDepth 1024 in
set_option maxHeartbeats 4000000 in
/-- The native unknown-syscall routes, including the trap flag. The
selected extended spec event is the ordinary fault case. -/
theorem VmEptState.unknownSyscallEntry
    (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState) (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (n : I64) (hU : UnkSys (L := L) n s) (hD : NoDbgSys (L := L) arI n s a)
    (hSX : P1.StoreExt st) (hFF : P1.FastFaultOK (L := L) arI s a n)
    (hNotEnter : ∀ x ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
      Fl4Spec.isVmEnterCall (IScalar.hcast .U64 n).val x.2 = false)
    (hFin : ∀ ev, KEvSpec (.sysU n) true ev →
      ∀ x ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1,
        EventFinishVE (L := L) (arI := arI) (AR := AR) on rc ev (KFrontSysU (st := st) arI n s a) x.2) :
    syscall.handle_syscall st arI s a n ⦃ r => ∃ ev σ',
      KEvSpec (.sysU n) true ev ∧ FaultIpOutVF on rc ev σ σ' ∧ VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  rw [handle_syscall_unk_eq hAT hSX hFF hU]
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = ct at hct
  obtain ⟨x, hk, hcur, V', J0⟩ := J.faultIPEntry hct
  let val := core.num.U64.wrapping_sub (L.mem s (regA ct layout.reg.NEXT_IP)) 2#u64
  generalize hs : L.wr s (regA ct layout.reg.FAULT_IP) val = s0 at J0
  let σ0 := faultIPSt σ σ.curThread x
  have hF : ((), σ0) ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1 := by
    rw [fl4SyscallFaultIP_eq hk]
    exact Set.mem_singleton _
  have hf0 := validFaultHandler_faultIPSt hk hvfh
  have hoff := SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff
  let num := IScalar.hcast .U64 n
  have hev : KEvSpec (.sysU n) true (.unknownSyscall num.val) := KEvSpec.sysU _ _
  have hNot : Fl4Spec.isVmEnterCall num.val σ0 = false := hNotEnter ((), σ0) hF
  have hFin0 : EventFinishVE (L := L) (arI := arI) (AR := AR) on rc (.unknownSyscall num.val)
      (KFrontF2 (st := st) arI (brK (st := st) (arI := arI) num) s0 a) σ0 := by
    intro z hz sf af hfr
    exact hFin _ hev ((), σ0) hF z hz sf af ⟨ct, val, hct, by rw [hs]; exact hfr⟩
  have hUnknown := J0.unknownFaultAfterFip hARI hAT hVA hnd hT hRef hDL hmrt hmb hmax htu (on := on) (rc := rc)
    hni hnq hf0 hM hMR hVM hoff num hNot hFin0
  unfold syscall.handle_syscall_general
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => ∃ σ', FaultIpOutVF on rc (.unknownSyscall num.val) σ σ' ∧
    VEAny (L := L) arI AR r.2.1 r.2.2 σ') ?_ ?_
  · have hUSF : syscall.unknown_syscall_fault st arI s0 a num false ⦃ r => ∃ σ',
        FaultIpOutVF on rc (.unknownSyscall num.val) σ σ' ∧ VEAny (L := L) arI AR r.2.1 r.2.2 σ' ⦄ :=
      WP.spec_mono hUnknown fun _ ⟨σ', hmem, hVE⟩ => ⟨σ', ⟨((), σ0), hF, hmem⟩, hVE⟩
    unfold syscall.syscall
    rw [hct, bind_ok]
    refine WP.spec_bind (Endp.obj.Tcb.reg.spec s ct layout.reg.NEXT_IP) ?_
    rintro nx rfl
    simp only [lift, bind_ok]
    refine WP.spec_bind (Endp.obj.Tcb.set_reg.spec s ct layout.reg.FAULT_IP _) ?_
    rintro s1 rfl
    rw [hs]
    obtain ⟨fl, hfl, -⟩ := spec_exists (Fl4Proofs.P0.obj.Tcb.flags.p0 st ct s0 L.total)
    rw [hfl, bind_ok]
    try simp only [lift, bind_ok]
    by_cases htr : (fl &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
    · rw [if_pos htr]
      exact hUSF
    rw [if_neg htr]
    have hrange : n < fl4_abi.syscall.SYSCALL_MIN ∨ n > fl4_abi.syscall.SYSCALL_MAX := by
      rcases hU with hu | hu | hu
      · exact Or.inl hu
      · exact Or.inr hu
      · exfalso
        have h0 := hu ct val hct
        rw [hs, hfl, WP.spec_ok] at h0
        exact h0 (by by_contra hne; exact htr (bne_iff_ne.2 hne))
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, dv⟩ := hD
    have hv : n = fl4_abi.syscall.SysVMEnter → arI.virtualization a = ok 0#u64 ∨
        ∀ t, sched.cur_thread st s0 = ok t → vcpu.bound st s0 t = ok 0#u64 := fun hn => by
      rcases dv hn with e | e
      · exact Or.inl e
      · refine Or.inr fun t ht => ?_
        have e' : σ0.curThread = t.bv := (J0.1.1.curEq ht).1
        have ect : t = ct := VirtSanEq.u64_ext (e'.symm.trans hcur)
        subst t
        simpa only [hs] using e ct val hct
    have hNd := handle_unknown_syscall_nd arI hAT s0 a n false d1 d2 d3 d4 d5 d6 d7 d8 d9 hv
    rcases hrange with hlo | hhi
    · rw [if_pos hlo, hNd]
      exact hUSF
    · by_cases hlo : n < fl4_abi.syscall.SYSCALL_MIN
      · rw [if_pos hlo, hNd]
        exact hUSF
      · rw [if_neg hlo, if_pos hhi, hNd]
        exact hUSF
  · rintro ⟨b, sf, af⟩ ⟨σ', hmem, hVE⟩
    exact (WP.spec_ok _).2 ⟨_, σ', hev, hmem, hVE⟩

set_option maxHeartbeats 4000000 in
/-- **`dispatch_syscall` at `VmEptState`** (module docstring), from its arm hypotheses. -/
theorem VmEptState.dispatchV (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool}
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    {n : I64} {c : Fl4Spec.Syscall} (hn : NativeSys n c)
    (hD : ∀ (call bl don fp : Bool) (cptr : U64), InvArgs n c call bl don fp →
      VDispAt (L := L) arI AR MR on rc Z s a σ ct call bl don fp cptr)
    (hO : ∀ (call bl don fp : Bool) (cptr : Fl4Spec.CapRef), InvArgs n c call bl don fp →
      ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true call bl don fp cptr).run σ).1, y.1 = .error () →
        ∀ (s1 : S) (a1 : A), (∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s1 a1 y.2) →
          VmOrc st on rc s1 y.2)
    (hRecv : ∀ (bl cr : Bool), RecvSys n bl cr → syscall.handle_recv st arI s a bl cr ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) bl cr σ).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄)
    (hMid : ∀ (rg : U64) (sr : Fl4Spec.Register) (cr : Bool), MidSysR n c rg sr cr → ∀ (cptr : Fl4Spec.CapRef),
      ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true false false true true cptr).run σ).1,
        y.1 = .ok () → ∀ (s1 : S) (a1 : A), VEAny (L := L) arI AR s1 a1 y.2 →
          syscall.handle_recv st arI s1 a1 true cr ⦃ r =>
            ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) true cr y.2).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄)
    (hY : n = fl4_abi.syscall.SysYield → syscall.handle_yield st arI s a ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleYield (Z := Unit) σ).1, VEAny (L := L) arI AR r.1 r.2 z.2 ⦄) :
    syscall.dispatch_syscall st arI s a n ⦃ r => DispPostVE (L := L) arI AR on rc c σ r ⦄ := by
  have B := J.1.1
  obtain ⟨hcur, -⟩ := B.curEq hct
  obtain ⟨-, xs, hks⟩ := B.xtop.curTcb hcur
  have hctT : ct ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  have hxs := (B.xtop.irelK B.ks B.buf).1.toE.at_tcb hctT hks
  have hk' : σ.kheap σ.curThread = some (.tcb xs) := by rw [hcur]; exact hks
  have hreg : ∀ r : Fl4Spec.Register, (Fl4Spec.toBl (L.mem s (regA ct (regIdx r))).bv, σ) ∈
      (Fl4Spec.getCapReg (Z := Unit) r σ).1 := by
    intro r
    have h := mem_getCapReg hk' r
    rwa [show Fl4Spec.dataToCptr (xs.tcbArch.tcbContext.userRegs r) =
      Fl4Spec.toBl (L.mem s (regA ct (regIdx r))).bv by rw [hxs.regs]; rfl] at h
  have hI : ∀ (call bl don fp : Bool) (cptr : U64), InvArgs n c call bl don fp →
      syscall.handle_invocation st arI s a call bl don fp cptr ⦃ res =>
        HIPostVE (L := L) arI AR MR on rc σ call bl don fp cptr res ⦄ := fun call bl don fp cptr hia =>
    J.handleInvocationE hARI.toARKeep hAT hnd hM.toC hPA on rc hni hct hnq hvfh call bl don fp cptr
      (hD call bl don fp cptr hia)
  have hAf : ∀ (call bl don fp : Bool) (cptr : U64), InvArgs n c call bl don fp →
      ∀ res, HIPostVE (L := L) arI AR MR on rc σ call bl don fp cptr res →
      syscall.after_invocation st arI res.2.1 res.2.2 res.1 ⦃ r => InvAfterVE (L := L) arI AR on rc
        (Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true call bl don fp (Fl4Spec.toBl cptr.bv)) σ r ⦄ :=
    fun call bl don fp cptr hia res h => VmEptState.afterV hARI hAT hVA hnd hM hMK hPA hIA hmrt hmax htu h
      (hO call bl don fp _ hia)
  have hC := hreg Fl4Spec.cap_register
  rw [regIdx_cap] at hC
  have hRp := hreg Fl4Spec.replyRegister
  rw [regIdx_reply] at hRp
  have hDs := hreg Fl4Spec.nbsendRecvDest
  rw [regIdx_nbsendRecvDest] at hDs
  unfold syscall.dispatch_syscall
  rw [hct]; simp only [bind_ok]
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s ct layout.reg.CAP) ?_
  rintro c0 rfl
  refine WP.spec_bind (Endp.obj.Tcb.reg.spec s ct layout.reg.REPLY) ?_
  rintro c1 rfl
  rcases hn with ⟨call, bl, don, hi, rfl⟩ | ⟨bl, cr, hr, rfl⟩ | ⟨rfl, rfl⟩ | hm
  · -- Send / NBSend / Call
    have hia : InvArgs n (invSysOf call bl) call bl don false := Or.inl ⟨hi, rfl⟩
    have inv : (do
        let (r, s1, a1) ← syscall.handle_invocation st arI s a call bl don false (L.mem s (regA ct layout.reg.CAP))
        let (_, s2, a2) ← syscall.after_invocation st arI s1 a1 r
        ok (s2, a2)) ⦃ r => DispPostVE (L := L) arI AR on rc (invSysOf call bl) σ r ⦄ := by
      refine WP.spec_bind (hI call bl don false _ hia) ?_
      rintro ⟨r, s1, a1⟩ h1
      refine WP.spec_bind (hAf call bl don false _ hia _ h1) ?_
      rintro ⟨b, s2, a2⟩ ⟨y, hy, ⟨-, hy1, hV⟩ | ⟨-, hy1, z, hz, hV⟩⟩
      · refine (WP.spec_ok _).2 ⟨y, ?_, Or.inl ⟨hy1, hV⟩⟩
        rcases hi with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ <;>
          exact mem_bindE_ok (mem_liftE hC) hy
      · refine (WP.spec_ok _).2 ⟨y, ?_, Or.inr ⟨hy1, z, hz, hV⟩⟩
        rcases hi with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ <;>
          exact mem_bindE_ok (mem_liftE hC) hy
    rcases hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [if_pos rfl]; exact inv
    · rw [if_neg (show fl4_abi.syscall.SysNBSend ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysNBSend fl4_abi.syscall.SysSend; decide), if_pos rfl]; exact inv
    · rw [if_neg (show fl4_abi.syscall.SysCall ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysCall ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysCall fl4_abi.syscall.SysNBSend; decide), if_pos rfl]; exact inv
  · -- Recv / NBRecv / Wait / NBWait
    have rcv : syscall.handle_recv st arI s a bl cr ⦃ r => DispPostVE (L := L) arI AR on rc (recvSysOf bl cr) σ r ⦄ := by
      refine WP.spec_mono (hRecv bl cr hr) ?_
      rintro r ⟨z, hz, hV⟩
      refine ⟨(.ok (), z.2), ?_, Or.inl ⟨rfl, hV⟩⟩
      rcases hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact mem_liftE hz
    rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [if_neg (show fl4_abi.syscall.SysRecv ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysRecv fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysRecv ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysRecv fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysRecv ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysRecv fl4_abi.syscall.SysCall; decide), if_pos rfl]; exact rcv
    · rw [if_neg (show fl4_abi.syscall.SysNBRecv ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysNBRecv fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysNBRecv ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysNBRecv fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysNBRecv ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysNBRecv fl4_abi.syscall.SysCall; decide), if_neg (show fl4_abi.syscall.SysNBRecv ≠ fl4_abi.syscall.SysRecv by
        unfold fl4_abi.syscall.SysNBRecv fl4_abi.syscall.SysRecv; decide), if_pos rfl]; exact rcv
    · rw [if_neg (show fl4_abi.syscall.SysWait ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysWait fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysWait ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysWait fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysWait ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysWait fl4_abi.syscall.SysCall; decide), if_neg (show fl4_abi.syscall.SysWait ≠ fl4_abi.syscall.SysRecv by
        unfold fl4_abi.syscall.SysWait fl4_abi.syscall.SysRecv; decide), if_neg (show fl4_abi.syscall.SysWait ≠ fl4_abi.syscall.SysNBRecv by
        unfold fl4_abi.syscall.SysWait fl4_abi.syscall.SysNBRecv; decide), if_pos rfl]; exact rcv
    · rw [if_neg (show fl4_abi.syscall.SysNBWait ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysNBWait ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysNBWait ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SysCall; decide), if_neg (show fl4_abi.syscall.SysNBWait ≠ fl4_abi.syscall.SysRecv by
        unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SysRecv; decide), if_neg (show fl4_abi.syscall.SysNBWait ≠ fl4_abi.syscall.SysNBRecv by
        unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SysNBRecv; decide), if_neg (show fl4_abi.syscall.SysNBWait ≠ fl4_abi.syscall.SysWait by
        unfold fl4_abi.syscall.SysNBWait fl4_abi.syscall.SysWait; decide), if_pos rfl]; exact rcv
  · -- Yield
    rw [if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysCall; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysRecv by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysRecv; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysNBRecv by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysNBRecv; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysWait by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysWait; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysNBWait by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysNBWait; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysReplyRecv by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysReplyRecv; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysNBSendRecv by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysNBSendRecv; decide), if_neg (show fl4_abi.syscall.SysYield ≠ fl4_abi.syscall.SysNBSendWait by
        unfold fl4_abi.syscall.SysYield fl4_abi.syscall.SysNBSendWait; decide), if_pos rfl]
    refine WP.spec_mono (hY rfl) ?_
    rintro r ⟨z, hz, hV⟩
    exact ⟨(.ok (), z.2), mem_liftE hz, Or.inl ⟨rfl, hV⟩⟩
  · -- ReplyRecv / NBSendRecv / NBSendWait
    obtain ⟨rg, sr, cr, hmr⟩ := midSysR_of hm
    have hia : InvArgs n c false false true true := Or.inr ⟨hm, rfl, rfl, rfl, rfl⟩
    have mid : ∀ (cptr : U64), (Fl4Spec.toBl cptr.bv, σ) ∈ (Fl4Spec.getCapReg (Z := Unit) sr σ).1 →
        (do
          let (r, s1, a1) ← syscall.handle_invocation st arI s a false false true true cptr
          let (b, s2, a2) ← syscall.after_invocation st arI s1 a1 r
          if b then syscall.handle_recv st arI s2 a2 true cr else ok (s2, a2)) ⦃ r =>
          DispPostVE (L := L) arI AR on rc c σ r ⦄ := by
      intro cptr hrg
      refine WP.spec_bind (hI false false true true _ hia) ?_
      rintro ⟨r, s1, a1⟩ h1
      refine WP.spec_bind (hAf false false true true _ hia _ h1) ?_
      rintro ⟨b, s2, a2⟩ ⟨y, hy, ⟨hb, hy1, hV⟩ | ⟨hb, hy1, z, hz, hV⟩⟩ <;> dsimp only at hb <;> subst hb
      · try rw [if_pos rfl]
        refine WP.spec_mono (hMid rg sr cr hmr _ y hy hy1 s2 a2 hV) ?_
        rintro r ⟨z, hz, hVz⟩
        have hy' : ((.ok (), y.2) : Except Unit Unit × Fl4Spec.State Unit) ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit)
            on rc true false false true true (Fl4Spec.toBl cptr.bv)).run σ).1 := by rw [← hy1]; exact hy
        refine ⟨(.ok (), z.2), ?_, Or.inl ⟨rfl, hVz⟩⟩
        rcases hmr with ⟨-, rfl, -, rfl, rfl⟩ | ⟨-, rfl, -, rfl, rfl⟩ | ⟨-, rfl, -, rfl, rfl⟩ <;>
          exact mem_bindE_ok (mem_liftE hrg) (mem_bindE_ok hy' (mem_liftE hz))
      · try rw [if_neg (show ¬ (false = true) by decide)]
        have hy' : ((.error (), y.2) : Except Unit Unit × Fl4Spec.State Unit) ∈ ((Fl4Spec.fl4HandleInvocationVF
            (Z := Unit) on rc true false false true true (Fl4Spec.toBl cptr.bv)).run σ).1 := by rw [← hy1]; exact hy
        refine (WP.spec_ok _).2 ⟨(.error (), y.2), ?_, Or.inr ⟨rfl, z, hz, hV⟩⟩
        rcases hmr with ⟨-, rfl, -, rfl, rfl⟩ | ⟨-, rfl, -, rfl, rfl⟩ | ⟨-, rfl, -, rfl, rfl⟩ <;>
          exact mem_bindE_ok (mem_liftE hrg) (mem_bindE_err hy')
    rcases hmr with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_neg (show fl4_abi.syscall.SysReplyRecv ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysReplyRecv ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysReplyRecv ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysCall; decide), if_neg (show fl4_abi.syscall.SysReplyRecv ≠ fl4_abi.syscall.SysRecv by
        unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysRecv; decide), if_neg (show fl4_abi.syscall.SysReplyRecv ≠ fl4_abi.syscall.SysNBRecv by
        unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysNBRecv; decide), if_neg (show fl4_abi.syscall.SysReplyRecv ≠ fl4_abi.syscall.SysWait by
        unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysWait; decide), if_neg (show fl4_abi.syscall.SysReplyRecv ≠ fl4_abi.syscall.SysNBWait by
        unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysNBWait; decide), if_pos rfl]; exact mid _ hRp
    · rw [if_neg (show fl4_abi.syscall.SysNBSendRecv ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysNBSendRecv fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysNBSendRecv ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysNBSendRecv fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysNBSendRecv ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysNBSendRecv fl4_abi.syscall.SysCall; decide), if_neg (show fl4_abi.syscall.SysNBSendRecv ≠ fl4_abi.syscall.SysRecv by
        unfold fl4_abi.syscall.SysNBSendRecv fl4_abi.syscall.SysRecv; decide), if_neg (show fl4_abi.syscall.SysNBSendRecv ≠ fl4_abi.syscall.SysNBRecv by
        unfold fl4_abi.syscall.SysNBSendRecv fl4_abi.syscall.SysNBRecv; decide), if_neg (show fl4_abi.syscall.SysNBSendRecv ≠ fl4_abi.syscall.SysWait by
        unfold fl4_abi.syscall.SysNBSendRecv fl4_abi.syscall.SysWait; decide), if_neg (show fl4_abi.syscall.SysNBSendRecv ≠ fl4_abi.syscall.SysNBWait by
        unfold fl4_abi.syscall.SysNBSendRecv fl4_abi.syscall.SysNBWait; decide), if_neg (show fl4_abi.syscall.SysNBSendRecv ≠ fl4_abi.syscall.SysReplyRecv by
        unfold fl4_abi.syscall.SysNBSendRecv fl4_abi.syscall.SysReplyRecv; decide), if_pos rfl]
      refine WP.spec_bind (Endp.obj.Tcb.reg.spec s ct layout.reg.NBSEND_RECV_DEST) ?_
      rintro c2 rfl
      exact mid _ hDs
    · rw [if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysCall; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysRecv by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysRecv; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysNBRecv by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysNBRecv; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysWait by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysWait; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysNBWait by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysNBWait; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysReplyRecv by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysReplyRecv; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysNBSendRecv by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysNBSendRecv; decide), if_pos rfl]; exact mid _ hRp

set_option maxHeartbeats 4000000 in
/-- **FL4's syscall entry at `VmEptState`** (module docstring): every outcome of `handle_syscall n` is related, by
`VEAny`, to an outcome of `fl4KernelEntrySyscallVF on rc true c σ`. -/
theorem VmEptState.kernel_entry [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hPI : PortInValMR arI MR) (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    {on rc : Fl4Spec.ObjRef → Bool}
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hMR : MR a σ.machineState)
    (hRun : ∀ ct, sched.cur_thread st s = ok ct → ZvCtRun σ ct)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    {n : I64} {c : Fl4Spec.Syscall} (hn : NativeSys n c)
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (K : KEntryArmsV (L := L) arI AR MR on rc n c s a σ) :
    syscall.handle_syscall st arI s a n ⦃ r => ∃ σ' : Fl4Spec.State Unit,
      ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
        VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
  have hAK := hARI.toARKeep
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = ct at hct
  have B := J.1.1
  obtain ⟨hcur, -⟩ := B.curEq hct
  have hctT : ct ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨x, hk, -⟩ := hI.1.tcb ct hctT
  have hxs := hI.1.toE.at_tcb hctT hk
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rw [hcur]; exact hk
  have hF : ((), faultIPSt σ σ.curThread x) ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1 := by
    rw [fl4SyscallFaultIP_eq hk']; exact Set.mem_singleton _
  -- the exit from every finish state
  have fin : ∀ xo ∈ (specFrontVF on rc c σ).1, ∀ (s' : S) (a' : A), KFrontF (L := L) arI n s a s' a' →
      VEAny (L := L) arI AR s' a' xo.2 → syscall.finish st arI s' a' ⦃ r => ∃ σ' : Fl4Spec.State Unit,
        ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
          VEAny (L := L) arI AR r.1 r.2 σ' ⦄ := by
    rintro xo hxo s' a' hKF ⟨V', X', XL', Z', H', Cs', Ac', Lst', D', J'⟩
    have F := K.fin xo hxo s' a' hKF V' X' XL' Z' H' Cs' Ac' Lst' D' J'
    refine WP.spec_mono (J'.finishVF hAT hVA hAK hmb F.orc F.hd hnd (sniHyp_of hAT hDL) (sendHyp_of hAT)
      hT hRef F.arch F.archNd F.fo F.idle hmax htu) ?_
    rintro r ⟨σ', hmem, V2, Ac2, Lst2, D2, J2⟩
    exact ⟨σ', mem_kentryVF hxo hmem, J2.any arI⟩
  have hS : syscall.syscall st arI s a n true ⦃ r => ∃ σ' : Fl4Spec.State Unit,
      ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
        VEAny (L := L) arI AR r.2.1 r.2.2 σ' ⦄ := by
    unfold syscall.syscall
    rw [hct]; simp only [bind_ok]
    obtain ⟨nx, hnx, hnxv⟩ := spec_exists (Endp.obj.Tcb.reg.spec (L := L) s ct layout.reg.NEXT_IP)
    rw [hnx]; simp only [lift, bind_ok]
    obtain ⟨s1, hs1, rfl⟩ := spec_exists (Endp.obj.Tcb.set_reg.spec (L := L) s ct layout.reg.FAULT_IP
      (core.num.U64.wrapping_sub nx 2#u64))
    rw [hs1]; simp only [bind_ok]
    generalize hv : core.num.U64.wrapping_sub nx 2#u64 = v
    have hvb : v.bv = x.tcbArch.tcbContext.userRegs .nextIP - 2 := by
      rw [← hv, core.num.U64.wrapping_sub_bv_eq, hnxv, ← hxs.regs .nextIP, regIdx_nextIP]; rfl
    have hX2 := reg_wr_irel B.ip hI hctT hk Fl4Spec.Register.faultIP (by decide) v
    rw [regIdx_faultIP] at hX2
    obtain ⟨V0, B0, F0⟩ := B.regWrJ hctT hk Fl4Spec.Register.faultIP v (by rw [regIdx_faultIP]; exact hX2)
    rw [regIdx_faultIP] at B0 F0
    have J0 := J.ofNat B0 F0
    rw [hvb, ← hcur] at J0
    obtain ⟨f, hf, hf0⟩ := spec_exists (hflag ct v hct)
    rw [hf]; simp only [bind_ok, hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simp only [if_neg hn.range.1, if_neg hn.range.2]
    obtain ⟨⟨b, s2, a2⟩, hbe, ⟨σb, hb, hVb⟩, hMRb⟩ := spec_exists
      (WP.spec_and (K.budget ct v _ hct hF (J0.any arI)) (budget_ok_mr hM hMK hAT hMR _))
    rw [hbe]; simp only [bind_ok]
    cases b
    · -- the budget check stops the system call
      try simp only [Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (fin _ (mem_frontVF_stop hF hb) s2 a2
        ⟨ct, v, false, s2, a2, hct, hbe, Or.inl ⟨rfl, rfl, rfl⟩⟩ hVb) ?_
      rintro ⟨s3, a3⟩ h
      exact (WP.spec_ok _).2 h
    -- the system call runs
    have hBA : BudgetAt σ σb true := ⟨_, hF, hb⟩
    have hfr : KFrontB (L := L) arI s a s2 a2 := ⟨ct, v, hct, hbe⟩
    have hnib : Entered σb := BudgetAt.entered hnd hk' hni hBA
    obtain ⟨⟨σu, hu, hσu⟩, hkb, hcb, -, -, hrqb⟩ := BudgetAt.shape27 hnd hk' hBA
    have hms : σb.machineState = gctState σ.machineState := by
      rw [Sched.updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq (faultIPSt σ σ.curThread x).machineState))] at hu
      have he := congrArg Prod.snd (Set.mem_singleton_iff.1 hu)
      dsimp only at he
      rw [hσu, he]
      rfl
    have hPort := hPI.at (hms.symm ▸ hMRb)
    have hnqb : ∀ d p, σb.curThread ∉ σb.readyQueues d p := by rw [hcb, hrqb]; exact hnq
    have hvfhb : ∀ x', σb.kheap σb.curThread = some (.tcb x') →
        Fl4Spec.validFaultHandler x'.tcbFaultHandler := by
      intro x' hx'
      rw [hkb, hcb] at hx'
      simp only [faultIPSt, updK, Function.update_self, Option.some.injEq, Fl4Spec.KernelObject.tcb.injEq] at hx'
      subst hx'
      exact hvfh x hk'
    obtain ⟨Vb, Xb, XLb, Zb, Hb, Csb, Acb, Lstb, Db, Jb⟩ := hVb
    have hct2 := cur_thread_eq (L := L) s2
    generalize L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) = ct2 at hct2
    have hRunB : ZvCtRun σb ct2 := by
      obtain ⟨hcur2, -, -⟩ := Jb.1.1.curEq hct2
      intro xb hxb
      rw [← hcur2, hcb, hkb] at hxb
      simp only [faultIPSt, updK, Function.update_self, Option.some.injEq,
        Fl4Spec.KernelObject.tcb.injEq] at hxb
      subst xb
      exact hRun ct hct x hk
    have disp := Jb.dispatchV hARI hAT hVA hnd hM hMK hPA hIA hmrt hmax htu hnib hct2 hnqb hvfhb hn
      (fun call bl don fp cptr hia => Jb.dispatchAt arI AR MR hnib hRef hVA hAK hSy hCap hAT hARI.toMask
        hPort on rc hct2 hRunB call bl don fp cptr
        (K.disp s2 a2 σb hfr hBA Vb Xb XLb Zb Hb Csb Acb Lstb Db Jb ct2 hct2 hRunB call bl don fp cptr hia))
      (fun call bl don fp cptr hia => K.orc σb hBA call bl don fp cptr hia)
      (fun bl cr hr => K.recv bl cr hr s2 a2 σb hfr hBA (Jb.any arI))
      (fun rg sr cr hm => K.recvMid rg sr cr hm σb hBA)
      (fun hy => K.yield hy s2 a2 σb hfr hBA (Jb.any arI))
    have dispFin : (do
        let (s3, a3) ← syscall.dispatch_syscall st arI s2 a2 n
        let (s4, a4) ← syscall.finish st arI s3 a3
        ok (false, s4, a4)) ⦃ r => ∃ σ' : Fl4Spec.State Unit,
          ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
            VEAny (L := L) arI AR r.2.1 r.2.2 σ' ⦄ := by
      obtain ⟨⟨s3, a3⟩, hde, y, hy, hP⟩ := spec_exists disp
      rw [hde]; simp only [bind_ok]
      have hKF : KFrontF (L := L) arI n s a s3 a3 := ⟨ct, v, true, s2, a2, hct, hbe, Or.inr ⟨rfl, hde⟩⟩
      rcases hP with ⟨hy1, hV⟩ | ⟨hy1, z, hz, hV⟩
      · refine WP.spec_bind (fin _ (mem_frontVF_ok hF hb hy hy1) s3 a3 hKF hV) ?_
        rintro ⟨s4, a4⟩ h
        exact (WP.spec_ok _).2 h
      · refine WP.spec_bind (fin _ (mem_frontVF_err hF hb hy hy1 hz) s3 a3 hKF hV) ?_
        rintro ⟨s4, a4⟩ h
        exact (WP.spec_ok _).2 h
    change (if n = fl4_abi.syscall.SysReplyRecv then _ else _) ⦃ _ ⦄
    by_cases hrr : n = fl4_abi.syscall.SysReplyRecv
    · rw [if_pos hrr]
      obtain ⟨⟨b1, s3, a3⟩, hfe, hf1, hf2⟩ := spec_exists (K.fast hrr s2 a2 σb hfr hBA (Jb.any arI))
      rw [hfe]; simp only [bind_ok]
      cases b1
      · have e : (s3, a3) = (s2, a2) := hf2 rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact dispFin
      · exact (WP.spec_ok _).2 (hf1 rfl)
    · rw [if_neg hrr]
      exact dispFin
  unfold syscall.handle_syscall
  refine WP.spec_bind hS ?_
  rintro ⟨b0, s', a'⟩ h
  exact (WP.spec_ok _).2 h

end

end

end Fl4Proofs.P3

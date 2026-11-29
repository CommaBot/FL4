/-
P3 (line P2-NBW, generation 3): **the accepted NBWait entry beside the gate at stable ghosts** (`StPostNbw`; the
route of StPostIoTop's `kernel_entry_io_localSt17` for `syscall.handle_nbwait_local`).

`handle_nbwait_local … n nt` (fl4-sync's `local_nbwait`) is, where it returns `true`, the general entry (P1
`nbwait_local_same`): `FAULT_IP`, `budget_ok`, `dispatch_syscall`'s NBWait arm (`handle_recv false false`),
`finish`. The general NBWait dispatch at stable ghosts needs no fact about the cap in `CAP`: every leaf of
`handle_recv` is proved at `RelTopM ∧ JStab Z H Cs` without a premise. So:

* `P1.nbwait_local_num`: an accepted run has number `SysNBWait`; `nativeSys_nbwait`: its spec syscall is
  `.sysNBWait`.
* **`dispatch_recvSt`**: `dispatch_syscall` of a receiving number (`RecvSys n bl cr`) at a `JAtZ Z H Cs` state
  (`Entered`, the current thread in no ready queue, its fault handler valid): one `ok` outcome of
  `fl4HandleSyscall true (recvSysOf bl cr)` with `RelTopM`, `JStab Z H Cs` and `MR`. P3JRecvCls's
  `handle_recvJStG` at `Rel := RelTopM ∧ JStab Z H Cs` (its `dispatch_of_recv` for the if-chain) with the
  endpoint leaf by P3JRecvSt's `jRecvIpcHypL_ofSt` (stable `receive_ipc`, any blocking flag), the notification leaf
  by P3JSigSt's `jRecvSigSt_of` (the poll / active `receive_signal` refinements of NtfnRecv / IpcNtfnRecv /
  XTopJointRecvSig*, stable), the cap fault by StPostFault's `faultHypJZGSt`; `MR` by XTopJointKEntry37's
  `dispatch_recv_mr` and `MachT.mtk_handleRecvG`. No footprint, so no `CKI` (which P3JRecvCls's `handle_recvJSt`
  needs for `ProjW`, and which is false at a general reachable state: the root task holds untyped caps).
* **`kernel_entry_nbw_localSt17`**: from `JReachU17` and given `JAtZ Z H Cs` (with `VxE Z`), under U29's
  syscall-clause inputs that this route reads (`hct`, `hn : NativeSys n c`, `hflag`, `hFin` at `KFinAtR13`), an
  accepted `handle_nbwait_local … n nt` ends at a `fl4KernelEntrySyscall true c` outcome that is `JReachU17`
  **and** `JStab Z H Cs` (StPostDisp's `kernel_entry_disp_localSt17` with `hD := dispatch_recvSt`).

Premises: U29's platform facts (a subset; not `hIo` / `hPI`); no new premise. New module; no existing statement
changed.
-/
import Fl4Proofs.P3.StPostDisp
import Fl4Proofs.P3.P3JRecvSt
import Fl4Proofs.P1.FastNBWait
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P1
open fl4_core Fl4Proofs.P0.Consts

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A)

/-- (P2-NBW gen 3) **An accepted `handle_nbwait_local` has number `SysNBWait`.** -/
theorem nbwait_local_num {s s' : S} {a a' : A} {number : I64} {n : U64}
    (h : syscall.handle_nbwait_local st ar s a number n = ok (true, s', a')) :
    number = fl4_abi.syscall.SysNBWait := by
  unfold syscall.handle_nbwait_local at h
  try simp only [lift, bind_ok] at h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases cn : (number != fl4_abi.syscall.SysNBWait) = true
  · rw [if_pos cn] at h; simp at h
  · simp only [bne_iff_ne, ne_eq, not_not] at cn; exact cn

end

end Fl4Proofs.P1

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3.SInvR.G4

noncomputable section

set_option linter.unusedSimpArgs false in
/-- (P2-NBW gen 3) `NativeSys` at `SysNBWait` is the NBWait syscall. -/
theorem nativeSys_nbwait {c : Fl4Spec.Syscall} (hn : NativeSys fl4_abi.syscall.SysNBWait c) : c = .sysNBWait := by
  rcases hn with ⟨call, bl, don, hi, rfl⟩ | ⟨bl, cr, hr, rfl⟩ | ⟨h, -⟩ | hm
  · exfalso
    rcases hi with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | (revert h; decide) | (revert h; simp only [fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysYield, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait] <;> decide)
  · rcases hr with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    all_goals first | rfl | (exfalso; first | (revert h; decide) | (revert h; simp only [fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysYield, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait] <;> decide))
  · exfalso; first | (revert h; decide) | (revert h; simp only [fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysYield, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait] <;> decide)
  · exfalso
    rcases hm with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | (revert h; decide) | (revert h; simp only [fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysYield, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait] <;> decide)

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {MR : A → Fl4Spec.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- (P2-NBW gen 3) **`dispatch_syscall` of a receiving number at a `JAtZ` state, stable ghosts** (module
docstring). -/
theorem dispatch_recvSt (hA : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (hM : MachPlat arI MR) (hKD : MRKeepD arI MR) (s : S) (a : A) (σ : Fl4Spec.State Unit)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z] (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (hR : MR a σ.machineState) (n : I64) (bl cr : Bool) (hn : RecvSys n bl cr) :
    syscall.dispatch_syscall st arI s a n ⦃ r =>
      ∃ y ∈ ((Fl4Spec.fl4HandleSyscall (Z := Unit) true (recvSysOf bl cr)).run σ).1, y.1 = .ok () ∧
        RelTopM (L := L) r.1 y.2 ∧ JStab (L := L) arI AR Z H Cs r.1 r.2 y.2 ∧ MR r.2 y.2.machineState ⦄ := by
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = ct at hct
  obtain ⟨hcur, -⟩ := J.curEq hct
  have hctT : ct ∈ Z.T := TopSR.cur_mem J.xtop.fin.1 hcur.symm
  have hRecv := handle_recvJStG hA (fun s1 a1 σ1 => RelTopM (L := L) s1 σ1 ∧ JStab (L := L) arI AR Z H Cs s1 a1 σ1)
    s a σ J hct bl cr (jRecvIpcHypL_ofSt hA hmax htu J hctT hcur hni hnq bl)
    (jRecvSigSt_of hA J hctT hcur hni hnq bl)
    (fun cptr lf lf' h => J.faultHypJZGSt hA hni hct hnq hvfh (f := .Cap cptr true lf)
      (f' := .capFault (Fl4Spec.ofBl (Fl4Spec.toBl cptr.bv)) true lf')
      (Or.inl ⟨cptr, true, lf, lf', rfl, by rw [ofBl_toBl64], h⟩))
  refine WP.spec_mono (WP.spec_and (dispatch_of_recv s a hct n bl cr hn hRecv) (dispatch_recv_mr hKD hA hn hR)) ?_
  rintro r ⟨⟨z, hz, h1, h2⟩, hMr⟩
  rw [fl4HandleSyscall_recv]
  exact ⟨_, mem_liftE (ε := Unit) hz, rfl, h1, h2,
    msF_mr hM hMr (congrArg Prod.fst (MachT.mtk_handleRecvG bl cr _ z hz))⟩

end

end

end Fl4Proofs.P3

namespace Fl4Proofs.P3.SInvR.G5
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3 Fl4Proofs.P3.SInvR.G4

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {MR : A → Fl4Spec.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- (P2-NBW gen 3) **`StPostNbw`: the accepted NBWait entry beside the gate at given ghosts, stable** (module
docstring). -/
theorem kernel_entry_nbw_localSt17 [Fl4Proofs.P1.PlainStore st] {AR : A → Fl4Spec.Cr3 → Prop}
    (hARI : ARIface arI AR) (hA : P0.ArchTotal arI)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hKD : MRKeepD arI MR)
    (hPA : PPPlatA arI AR) (hT : TimeAgree arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hRef : ArchRefines arI AR) (hDR : SetDlDetR (A := A) MR)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (hJ : JReachU17 (L := L) arI AR MR s a σ)
    {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z]
    (n : I64) (c : Fl4Spec.Syscall) (nt : U64) (hct : σ.curThread ≠ σ.idleThread) (hn : NativeSys n c)
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (hFin : ∀ x ∈ (specFront c σ).1, ∀ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64)
      (Lst' : U64 → List U64) (D' : Set U64) (s' : S) (a' : A),
        KFrontF (L := L) arI n s a s' a' →
        JAtZR (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' x.2 →
        KFinAtR13 (L := L) arI AR Z' H' Cs' s' a' x.2) :
    syscall.handle_nbwait_local st arI s a n nt ⦃ r => r.1 = true →
      ∃ σ', ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscall (Z := Unit) true c σ).1 ∧
        JReachU17 (L := L) arI AR MR r.2.1 r.2.2 σ' ∧ JStab (L := L) arI AR Z H Cs r.2.1 r.2.2 σ' ⦄ := by
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := P1.spec_ex_fd
    (P0.syscall.handle_nbwait_local.p0 st arI s a n nt L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  obtain ⟨⟨Q, R, hSQ⟩, -, -, -, -⟩ := J.bxi
  have hs := P1.nbwait_local_same arI hA hSQ.tcbs (hSQ.nodes _ hSQ.cur) hSQ.curT e
  have hn2 := P1.nbwait_local_num arI e
  subst hn2
  have hc := nativeSys_nbwait hn
  subst hc
  have hrr : fl4_abi.syscall.SysNBWait ≠ fl4_abi.syscall.SysReplyRecv := P1.nbw_ne_arms.2.2.2.2.2.2
  have hRS : RecvSys fl4_abi.syscall.SysNBWait false false := Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  exact kernel_entry_disp_localSt17 hARI hA hnd hM hKD hPA hT hmax htu hRef hDR hJ J _ _ hct hn hflag hFin hrr
    (by
      intro _ _ s2 a2 _ _ _ Z' _ _ _ _ σb J' hnib hqb hvfh _ hMb _ _ _ _ _
      exact WP.spec_mono (dispatch_recvSt hA hmax hM hKD s2 a2 σb (htu a2) J' hnib hqb hvfh hMb _ false false hRS)
        fun r ⟨y, hy, h1, h2, h3, h4⟩ => ⟨y, hy, h1, h2, JStab.toR h3, h4⟩) hs

end

end

end Fl4Proofs.P3.SInvR.G5

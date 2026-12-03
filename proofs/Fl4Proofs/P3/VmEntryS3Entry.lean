import Fl4Proofs.P3.VmEntryS3Disp
import Fl4Proofs.P3.VmEntryS3Budget
import Fl4Proofs.P3.VmEntryS3Fast
import Fl4Proofs.P3.VmRecvFin
import Fl4Proofs.P3.VmKEntry

/-!
P3 (line mmuAD, Stage 3, 3.5): **`VmEptState.kernel_entryS3`**, the syscall entry from the start record instead of
`KEntryArmsV` (sibling of `VmEptState.kernel_entry`; same skeleton).

* budget: `VmEptState.entryBudget` with `budget_ok_mr`;
* dispatch: `StartS3.dispatchS3` (`dispatchVRS` over the reached decode; `DispPostVES`);
* the slow path (dispatch, finish) is proved first; the `SysReplyRecv` fast path then declines (state unchanged)
  or is accepted: `VEAnyX.replyRecvAcceptedPost` re-uses the slow-path post;
* finish: `VEAnyS.finish` with `FinishFactsS3` from `StartS3.finFacts`.

No new named premise; `[P]` `FpuImplDet`, `FpuWriteDet` (the existing finish platform facts),
`P1.StoreExt` (the existing fast-path equality premise), `MRKeepD`, `hag`, `hfan`, `hrcb` (the existing dispatch
premises of `dispatchVR`).
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3.SInvR.G4

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- The budget guard after the `FaultIP` write, with the explicit `Z.mv` of `budgetFramesV` kept (so `[VxE Z]`
survives to the dispatch state). -/
theorem VmEptState.entryBudgetF
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    {s sf : S} {a : A} {σ σf : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {Vf Xf : Set U64} {XLf : U64 → Nat} {Zf : XSets} {Hf : P1.Heap} {Csf Acf : Set U64}
    {Lstf : U64 → List U64} {Df : Set U64}
    (Jf : VmEptState (L := L) arI Vf Xf XLf AR Zf Hf Csf Acf Lstf Df sf a σf)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hM : MachPlat arI MR) (hMR : MR a σ.machineState)
    (hVM : ValidMachineTime σ) (hOff : OffReady σ)
    (hK : ARKeep arI AR) (hAT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hf : ((), σf) ∈ (Fl4Spec.fl4SyscallFaultIP (Z := Unit) σ.curThread σ).1) :
    syscall.budget_ok st arI sf a ⦃ r =>
      ∃ σb, (r.1, σb) ∈ (specBudget σf).1 ∧
        ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI Vf Xf XLf AR (Zf.mv Zf.G V') Hf Csf Ac' Lst' D' r.2.1 r.2.2 σb ⦄ := by
  have hct := cur_thread_eq (L := L) s
  let ct := L.curW s
  change sched.cur_thread st s = ok ct at hct
  have hcur := (J.1.1.curEq hct).1
  have ht := TopSR.cur_mem J.1.1.xtop.fin.1 hcur.symm
  obtain ⟨x, hk, _⟩ := (J.1.1.xtop.irelK J.1.1.ks J.1.1.buf).1.tcb ct ht
  have hk' : σ.kheap σ.curThread = some (.tcb x) := by rwa [hcur]
  rw [fl4SyscallFaultIP_eq hk'] at hf
  have e : σf = faultIPSt σ σ.curThread x := congrArg Prod.snd (Set.mem_singleton_iff.mp hf)
  subst σf
  exact WP.spec_mono (Jf.budgetFramesV hni hnq hM hMR hVM
    (SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff) hK hAT hnd hmrt hmb hmax htu)
    fun _ ⟨σb, hb, V', Ac', Lst', D', Jb, _⟩ => ⟨σb, hb, V', Ac', Lst', D', Jb⟩

variable (arI AR MR)

set_option maxHeartbeats 8000000 in
/-- **The exit from every finish state of the entry** (from `StartS3.finFacts`; module docstring). -/
theorem StartS3.finStep (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet)
    {on rc : Fl4Spec.ObjRef → Bool} {n : I64} {c : Fl4Spec.Syscall} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64}
    (St : StartS3 (L := L) (st := st) (arI := arI) n s a σ)
    (hon : on = v3OnCore st s) (hrc : rc = v3RemCur st s)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) :
    ∀ xo ∈ (specFrontVF on rc c σ).1, ∀ (s' : S) (a' : A),
      KFrontF (L := L) arI n s a s' a' → VEAnyS (L := L) arI AR s' a' xo.2 →
      syscall.finish st arI s' a' ⦃ r => ∃ σ' : Fl4Spec.State Unit,
        ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
          VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  intro xo hxo s' a' hKF hV
  have F := St.finFacts arI AR hnd hon hrc J xo hxo s' a' hKF hV
  have h1 : syscall.finish st arI s' a' ⦃ r => ∃ σ' : Fl4Spec.State Unit,
      ((), σ') ∈ (Fl4Spec.fl4KernelExitVF (Z := Unit) on rc xo.2).1 ∧
        VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ :=
    VEAnyS.finish hARI hAT hVA hnd hT hRef hDL hFpu hFW hmb hmax htu hV F
  refine WP.spec_mono h1 ?_
  rintro r ⟨σ', hmem, J2⟩
  exact ⟨σ', mem_kentryVF hxo hmem, J2⟩

set_option maxHeartbeats 8000000 in
/-- **FL4's syscall entry at `VmEptState` from the start record** (module docstring). -/
theorem VmEptState.kernel_entryS3 [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hVA : ZvVirtAgree arI) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hPI : PortInValMR arI MR) (hKDAR : MRKeepD arI AR) (hKD : MRKeepD arI MR)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hag : ∀ a, ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hrcb : Fl4Spec.resetChunkBits = 16)
    (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hStore : P1.StoreExt st)
    {on rc : Fl4Spec.ObjRef → Bool}
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (hon : on = v3OnCore st s) (hrc : rc = v3RemCur st s)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hMR : MR a σ.machineState)
    (hRun : ∀ ct, sched.cur_thread st s = ok ct → ZvCtRun σ ct)
    {n : I64} {c : Fl4Spec.Syscall} (hn : NativeSys n c)
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (St : StartS3 (L := L) (st := st) (arI := arI) n s a σ) :
    syscall.handle_syscall st arI s a n ⦃ r => ∃ σ' : Fl4Spec.State Unit,
      ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
        VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  have hAK := hARI.toARKeep
  have hni : Entered σ := St.X.entered St.ct
  have hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p := St.X.ctQ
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
  have fin := St.finStep arI AR hARI hAT hVA hnd hmb hmax htu hT hRef hDL hFpu hFW hon hrc J (c := c)
  have hS : syscall.syscall st arI s a n true ⦃ r => ∃ σ' : Fl4Spec.State Unit,
      ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
        VEAnyX (L := L) arI AR r.2.1 r.2.2 σ' ⦄ := by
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
    obtain ⟨⟨b, s2, a2⟩, hbe, ⟨σb, hb, V2, Ac2, Lst2, D2, Jb⟩, hMRb⟩ := spec_exists
      (WP.spec_and (J.entryBudgetF J0 hni hnq hM hMR St.X.sb.1.1.vmt St.X.offReady hAK hAT hnd hmrt hmb hmax htu hF)
        (budget_ok_mr hM hMK hAT hMR _))
    rw [hbe]; simp only [bind_ok]
    cases b
    · -- the budget check stops the system call
      try simp only [Bool.false_eq_true, ↓reduceIte]
      refine WP.spec_bind (fin _ (mem_frontVF_stop hF hb) s2 a2
        ⟨ct, v, false, s2, a2, hct, hbe, Or.inl ⟨rfl, rfl, rfl⟩⟩ (Or.inl (Jb.anyX arI))) ?_
      rintro ⟨s3, a3⟩ h
      exact (WP.spec_ok _).2 h
    -- the system call runs
    have hBA : BudgetAt σ σb true := ⟨_, hF, hb⟩
    have hfr : KFrontB (L := L) arI s a s2 a2 := ⟨ct, v, hct, hbe⟩
    obtain ⟨⟨σu, hu, hσu⟩, hkb, hcb, -, -, hrqb⟩ := BudgetAt.shape27 hnd hk' hBA
    have hms : σb.machineState = gctState σ.machineState := by
      rw [Sched.updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq (faultIPSt σ σ.curThread x).machineState))] at hu
      have he := congrArg Prod.snd (Set.mem_singleton_iff.1 hu)
      dsimp only at he
      rw [hσu, he]
      rfl
    have hPort := hPI.at (hms.symm ▸ hMRb)
    have hMRb' : MR a2 σb.machineState := hms.symm ▸ hMRb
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
    have disp := St.dispatchS3 arI AR MR hARI hAT hVA hSy hCap hKDAR hKD hRef hnd hM hMK hPA hIA hT hmrt hmb hmax htu
      hag hfan hrcb hon hrc J Jb hfr hBA hMRb' hPort hct2 hRunB hn
    have slowE : ∃ (s3 : S) (a3 : A), syscall.dispatch_syscall st arI s2 a2 n = ok (s3, a3) ∧
        syscall.finish st arI s3 a3 ⦃ r => ∃ σ' : Fl4Spec.State Unit,
          ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
            VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
      obtain ⟨⟨s3, a3⟩, hde, y, hy, hP⟩ := spec_exists disp
      refine ⟨s3, a3, hde, ?_⟩
      have hKF : KFrontF (L := L) arI n s a s3 a3 := ⟨ct, v, true, s2, a2, hct, hbe, Or.inr ⟨rfl, hde⟩⟩
      rcases hP with ⟨hy1, hV⟩ | ⟨hy1, z, hz, hV⟩
      · exact fin _ (mem_frontVF_ok hF hb hy hy1) s3 a3 hKF hV
      · exact fin _ (mem_frontVF_err hF hb hy hy1 hz) s3 a3 hKF hV
    have dispFin : (do
        let (s3, a3) ← syscall.dispatch_syscall st arI s2 a2 n
        let (s4, a4) ← syscall.finish st arI s3 a3
        ok (false, s4, a4)) ⦃ r => ∃ σ' : Fl4Spec.State Unit,
          ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
            VEAnyX (L := L) arI AR r.2.1 r.2.2 σ' ⦄ := by
      obtain ⟨s3, a3, hde, hf⟩ := slowE
      rw [hde]; simp only [bind_ok]
      refine WP.spec_bind hf ?_
      rintro ⟨s4, a4⟩ h
      exact (WP.spec_ok _).2 h
    change (if n = fl4_abi.syscall.SysReplyRecv then _ else _) ⦃ _ ⦄
    by_cases hrr : n = fl4_abi.syscall.SysReplyRecv
    · rw [if_pos hrr]
      obtain ⟨⟨b1, s3, a3⟩, hfe, -⟩ := P1.spec_ex_fd (P0.fastpath.reply_recv.p0 st arI s2 a2 L.total hAT)
      have hdec := replyRecvDecline (L := L) hAT s2 a2
      rw [hfe, WP.spec_ok] at hdec
      rw [hfe]; simp only [bind_ok]
      cases b1
      · have e : (s3, a3) = (s2, a2) := hdec rfl
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact dispFin
      · refine (WP.spec_ok _).2 ?_
        obtain ⟨s5, a5, hde, hf⟩ := slowE
        refine VEAnyX.replyRecvAcceptedPost (Q := fun r : S × A => ∃ σ' : Fl4Spec.State Unit,
          ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscallVF (Z := Unit) on rc true c σ).1 ∧
            VEAnyX (L := L) arI AR r.1 r.2 σ') (Jb.anyX arI) hStore hAT hnd hk' St.rv hBA hfe ?_
        subst hrr
        rw [hde]; simp only [bind_ok]
        exact hf
    · rw [if_neg hrr]
      exact dispFin
  unfold syscall.handle_syscall
  refine WP.spec_bind hS ?_
  rintro ⟨b0, s', a'⟩ h
  exact (WP.spec_ok _).2 h

end

end Fl4Proofs.P3

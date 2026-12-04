import Fl4Proofs.P3.VmKEntryX
import Fl4Proofs.P3.VmEntryS3Selected
import Fl4Proofs.P3.VmEntryS3Dispatch
import Fl4Proofs.P3.VmEntryS3Coverage

/-!
P3 (line mmuAD, Stage 3, 3.3): `VmEptState.dispatchVG`, `dispatch_syscall` at a dispatch state with the
invocation cell an explicit hypothesis (generated from `dispatchV` by `handoff/tools/gen_dispvg.py`).
`dispatchV`'s old statement is unchanged.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

/-- Send / NBSend / Call invoke the cap register. -/
theorem invokedCptr_cap {n : I64} {call bl don : Bool} (h : InvSys n call bl don) (s : S) (ct : U64) :
    InvokesCap n ∧ L.mem s (regA ct layout.reg.CAP) = invokedCptr st s ct n := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    refine ⟨by simp [InvokesCap], ?_⟩ <;>
    · unfold invokedCptr
      rw [if_neg (by simp only [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait] <;> decide),
        if_neg (by simp only [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait] <;> decide)]

/-- ReplyRecv / NBSendWait invoke the reply register. -/
theorem invokedCptr_reply {n : I64} (h : n = fl4_abi.syscall.SysReplyRecv ∨ n = fl4_abi.syscall.SysNBSendWait)
    (s : S) (ct : U64) : InvokesCap n ∧ L.mem s (regA ct layout.reg.REPLY) = invokedCptr st s ct n := by
  refine ⟨?_, by unfold invokedCptr; rw [if_pos h]⟩
  rcases h with rfl | rfl <;> simp [InvokesCap]

/-- NBSendRecv invokes its destination register. -/
theorem invokedCptr_dest (s : S) (ct : U64) : InvokesCap fl4_abi.syscall.SysNBSendRecv ∧
    L.mem s (regA ct layout.reg.NBSEND_RECV_DEST) = invokedCptr st s ct fl4_abi.syscall.SysNBSendRecv := by
  refine ⟨by simp [InvokesCap], ?_⟩
  unfold invokedCptr
  rw [if_neg (by simp only [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait] <;> decide), if_pos rfl]

set_option maxHeartbeats 4000000 in
/-- **`dispatch_syscall` at `VmEptState` with the invocation cell supplied** (`dispatchV`'s sibling). -/
theorem VmEptState.dispatchVG (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool}
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    {n : I64} {c : Fl4Spec.Syscall} (hn : NativeSys n c)
    (hI : ∀ (call bl don fp : Bool) (cptr : U64), InvArgs n c call bl don fp → InvokesCap n →
      cptr = invokedCptr st s ct n →
      syscall.handle_invocation st arI s a call bl don fp cptr ⦃ res =>
        HIPostVEX (L := L) arI AR MR on rc σ call bl don fp cptr res ⦄)
    (hO : ∀ (call bl don fp : Bool) (cptr : Fl4Spec.CapRef), InvArgs n c call bl don fp →
      ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true call bl don fp cptr).run σ).1, y.1 = .error () →
        ∀ (s1 : S) (a1 : A), (∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s1 a1 y.2) →
          VmOrc st on rc s1 y.2)
    (hRecv : ∀ (bl cr : Bool), RecvSys n bl cr → syscall.handle_recv st arI s a bl cr ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) bl cr σ).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄)
    (hMid : ∀ (rg : U64) (sr : Fl4Spec.Register) (cr : Bool), MidSysR n c rg sr cr → ∀ (cptr : Fl4Spec.CapRef),
      ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true false false true true cptr).run σ).1,
        y.1 = .ok () → ∀ (s1 : S) (a1 : A), VEAnyX (L := L) arI AR s1 a1 y.2 →
          syscall.handle_recv st arI s1 a1 true cr ⦃ r =>
            ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) true cr y.2).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄)
    (hY : n = fl4_abi.syscall.SysYield → syscall.handle_yield st arI s a ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleYield (Z := Unit) σ).1, VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄) :
    syscall.dispatch_syscall st arI s a n ⦃ r => DispPostVEX (L := L) arI AR on rc c σ r ⦄ := by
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
  have hAf : ∀ (call bl don fp : Bool) (cptr : U64), InvArgs n c call bl don fp →
      ∀ res, HIPostVEX (L := L) arI AR MR on rc σ call bl don fp cptr res →
      syscall.after_invocation st arI res.2.1 res.2.2 res.1 ⦃ r => InvAfterVEX (L := L) arI AR on rc
        (Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true call bl don fp (Fl4Spec.toBl cptr.bv)) σ r ⦄ :=
    fun call bl don fp cptr hia res h => VmEptState.afterVX hARI hAT hVA hnd hM hMK hPA hIA hmrt hmax htu h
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
        ok (s2, a2)) ⦃ r => DispPostVEX (L := L) arI AR on rc (invSysOf call bl) σ r ⦄ := by
      refine WP.spec_bind (hI call bl don false _ hia (invokedCptr_cap (st := st) hi s ct).1 (invokedCptr_cap (st := st) hi s ct).2) ?_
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
    have rcv : syscall.handle_recv st arI s a bl cr ⦃ r => DispPostVEX (L := L) arI AR on rc (recvSysOf bl cr) σ r ⦄ := by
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
        InvokesCap n → cptr = invokedCptr st s ct n →
        (do
          let (r, s1, a1) ← syscall.handle_invocation st arI s a false false true true cptr
          let (b, s2, a2) ← syscall.after_invocation st arI s1 a1 r
          if b then syscall.handle_recv st arI s2 a2 true cr else ok (s2, a2)) ⦃ r =>
          DispPostVEX (L := L) arI AR on rc c σ r ⦄ := by
      intro cptr hrg hic hcp
      refine WP.spec_bind (hI false false true true _ hia hic hcp) ?_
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
        unfold fl4_abi.syscall.SysReplyRecv fl4_abi.syscall.SysNBWait; decide), if_pos rfl]; exact mid _ hRp (invokedCptr_reply (st := st) (Or.inl rfl) s ct).1 (invokedCptr_reply (st := st) (Or.inl rfl) s ct).2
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
      exact mid _ hDs (invokedCptr_dest (st := st) s ct).1 (invokedCptr_dest (st := st) s ct).2
    · rw [if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysSend by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysSend; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysNBSend by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysNBSend; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysCall by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysCall; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysRecv by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysRecv; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysNBRecv by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysNBRecv; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysWait by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysWait; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysNBWait by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysNBWait; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysReplyRecv by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysReplyRecv; decide), if_neg (show fl4_abi.syscall.SysNBSendWait ≠ fl4_abi.syscall.SysNBSendRecv by
        unfold fl4_abi.syscall.SysNBSendWait fl4_abi.syscall.SysNBSendRecv; decide), if_pos rfl]; exact mid _ hRp (invokedCptr_reply (st := st) (Or.inr rfl) s ct).1 (invokedCptr_reply (st := st) (Or.inr rfl) s ct).2

end

end Fl4Proofs.P3

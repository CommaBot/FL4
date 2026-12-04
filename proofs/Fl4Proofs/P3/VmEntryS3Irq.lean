import Fl4Proofs.P3.VmEntryS3IoControl
import Fl4Proofs.P3.VmCnodeRD
import Fl4Proofs.P3.VmDelIrq
import Fl4Proofs.P3.JEntryIrq

/-!
Selected IRQ-handler cap (Ack, SetNotification, ClearNotification). The node's
`delete_one` runs at the VM deletion record, the new notification cap is
inserted as an issued cap with no VSpace or VM view. [J] Global references.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched Fl4Proofs.P1

noncomputable section
section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st] {arI : machine.Arch A}
  {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
  {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
  {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

/-- [J] The extra cap's slot is no IRQ node slot. -/
theorem JAtZB.irqExtraNe (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hsg : SpecGlob σ)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hN : ExtraNamed Z.th (L.mem s) extra) {irq : U64}
    (hirq : irq.val < 128) : Ipc.exAt extra 0 ≠ nodeA (L.ksb s) irq := by
  intro e
  have hP : Placed Z.th := J.xtop.rel.1
  have hAn : AbsSlot Z.th ((nodeA (L.ksb s) irq).bv, []) :=
    ⟨_, rfl, Or.inl (by simpa using J.intL.node irq hirq)⟩
  have hne : Ipc.exAt extra 0 ≠ 0#u64 := by
    have h := hAn.isSlot.ne_zero hP
    rw [cslotAddr_nil] at h
    rw [e]; exact h
  obtain ⟨ps, idx, hx, hps, y, r, gs, g, hy, hyc⟩ := hN 0 (by omega) hne
  have hAp : AbsSlot Z.th (ps.bv, idx) := ⟨ps, rfl, Or.inl hps⟩
  have hsl := cslotAddr_inj hP hAp hAn (by rw [← hx, e, cslotAddr_nil])
  have hpsb : ps.bv = (nodeA (L.ksb s) irq).bv := congrArg Prod.fst hsl
  obtain rfl : ps = nodeA (L.ksb s) irq := P1.eq_of_bv hpsb
  obtain ⟨sl0, hA0, rfl⟩ := hy.abs
  obtain ⟨c0, ac0, hc0, hca0, hg0⟩ := J.xtop.rel.2.1.1.abs_cap hA0
  rw [capAt_capV, hyc] at hc0; cases eq_of_ok_eq hc0
  rw [hca0.abs] at hg0
  have ha0 := (getCap_set_iff σ sl0.1 sl0.2 _).1 (congrArg Prod.fst hg0)
  apply hsg.ref sl0.1 sl0.2 _ ha0 (by simp [IsPageCap, absCap]) (BitVec.ofNat 8 irq.val)
  rw [J.xtop.fin.1.1.2.2.2.1.node irq hirq]
  simp [absCap, Fl4Spec.objRefs]

/-- The IRQ node's `delete_one` from the restarted caller, with the VM
state kept. -/
theorem VmEptState.irqNodeDelS3 [P1.PlainStore st] [VxE Z] {s2 : S} {σ1 : Fl4Spec.State Unit} {kb irq : U64}
    {Lst2 : U64 → List U64}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst2 D s2 a σ1)
    (hW : WVE (L := L) arI AR Z H Cs kb s2 a σ1 Z.G) (hirq : irq.val < 128) (hkb : L.ksb s2 = kb)
    (hok : capV (L.mem s2) (nodeA kb irq) = .Null ∨ ∃ p b w r, capV (L.mem s2) (nodeA kb irq) = .Notification p b w r) :
    cdt.delete_one st arI s2 a (nodeA kb irq) ⦃ r =>
      ∃ σ' G' V' X' XL' Vv Ac' Lst' D', ((), σ') ∈ (Fl4Spec.capDeleteOne (Z := Unit) ((nodeA kb irq).bv, []) σ1).1 ∧
        DState (L := L) Z.th r.1 σ' G' ∧ capV (L.mem r.1) (nodeA kb irq) = .Null ∧
        (∀ y, IsSlot Z.th y → y ≠ nodeA kb irq → capV (L.mem r.1) y = capV (L.mem s2) y) ∧
        MdbStep (L.mem s2) Z.G (L.mem r.1) G' ∧ SpecGlob σ' ∧ L.ksb r.1 = kb ∧
        VmEptState (L := L) arI V' X' XL' AR (Z.mv G' Vv) H Cs Ac' Lst' D' r.1 r.2 σ' ⦄ := by
  have B := J.1.1
  have hA : AbsSlot Z.th ((nodeA kb irq).bv, []) :=
    ⟨_, rfl, Or.inl (by simpa using hkb ▸ B.intL.node irq hirq)⟩
  obtain ⟨V2, X2, XL2, Vv, Ac3, Lst3, D3, J2, hk2⟩ := hW
  rcases hok with hn | ⟨p, b, w, r, hk⟩
  · have hc : capAt (L.mem s2) (nodeA kb irq) = ok .Null := by rw [capAt_capV, hn]
    have e1 : cdt.delete_one st arI s2 a (nodeA kb irq) = ok (s2, a) := by
      unfold cdt.delete_one
      rw [slot_cap_eq, hc]
      simp only [bind_ok, cap_is_null_eq, isNullB, ↓reduceIte]
    obtain ⟨c, ac, hc', hca, hg⟩ := B.xtop.rel.2.1.1.abs_cap hA
    rw [cslotAddr_nil, hc] at hc'; cases eq_of_ok_eq hc'
    rw [hca.abs] at hg
    have e2 : Fl4Spec.capDeleteOne (Z := Unit) ((nodeA kb irq).bv, []) σ1 = ({((), σ1)}, False) := by
      unfold Fl4Spec.capDeleteOne
      rw [nd_bind_one hg]
      simp [absCap, Fl4Spec.NonDet.unless, Fl4Spec.NonDet.pure]
    rw [e1, WP.spec_ok]
    have hDS : DState (L := L) Z.th s2 σ1 Z.G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
    refine ⟨σ1, Z.G, V2, X2, XL2, Vv, Ac3, Lst3, D3, by rw [e2]; rfl, hDS, hn, fun _ _ _ => rfl,
      MdbStep.refl B.xtop.rel.2.1.2.2.1, J2.sg, hkb, ?_⟩
    exact J2.st
  · have h := J2.deleteOneV arI hk2 hA (p := p) (b := b) (w := w) (r := r) (by rw [cslotAddr_nil]; exact hk)
    rw [cslotAddr_nil] at h
    refine WP.spec_mono h ?_
    rintro res ⟨σ', G', hm, hDS', hn', hsl, hmS, V', X', XL', Vv', Ac', Lst', D', J', hk'⟩
    exact ⟨σ', G', V', X', XL', Vv', Ac', Lst', D', hm, hDS', hn', hsl, hmS, J'.sg, hk', J'.st⟩


set_option maxHeartbeats 4000000 in
/-- The caller's restart on the selected IRQ-handler route. -/
theorem VmEptState.irqRestartS3 [P1.PlainStore st] [VxE Z]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hM : MachPlatC arI MR) (hsg : SpecGlob σ) (hmv : MRV MR a σ)
    (hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
      Fl4Spec.scActive y = true → Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (hnq : ∀ d prio, σ.curThread ∉ σ.readyQueues d prio)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) :
    ∃ s2 σ1 Lst1, sched.set_thread_state st s ct sched.TS_RESTART = ok s2 ∧
      Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst1 D s2 a σ1 ∧
      SlotsSame Z.th (L.mem s) (L.mem s2) ∧ L.ksb s2 = L.ksb s ∧
      WVE (L := L) arI AR Z H Cs (L.ksb s) s2 a σ1 Z.G ∧
      σ1.interruptIrqNode = σ.interruptIrqNode := by
  have B := J.1.1
  have hct' : ct = L.curW s := (eq_of_ok_eq ((cur_thread_eq (L := L) s).symm.trans hct)).symm
  obtain ⟨s2, σ2, Lst1, x, hcur, hk, hs2, hst, J1, he, hSS, hks, -⟩ := J.restartK hni
  rw [← hct'] at hs2
  obtain ⟨K, -, -, hDE⟩ := B.bound.delE B.del B.xtop.rel.2.2.1.kt B.finM
  have hE := J.restartEVE arI hM hni hsg (B.ppr0_start arI hni hRd0 hnq) hmv hDE hct s2 σ2 hs2 hSS hst
  have hnode : σ2.interruptIrqNode = σ.interruptIrqNode := by
    have h := hst
    rw [hcur] at h
    exact (setThreadState_keeps hk h).1
  exact ⟨s2, σ2, Lst1, hs2, hst, J1, hSS, hks, hE.2.1, hnode⟩

set_option maxHeartbeats 8000000 in
/-- **The selected IRQ-handler cap.** [J] `SpecGlob` at dispatch; the extra
caps are named by a CNode cap. -/
theorem VmEptState.selectedIrqHandlerS3 [P1.PlainStore st] [VxE Z]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI) (hAM : ARMask arI AR) (hM : MachPlatC arI MR)
    (hsg : SpecGlob σ) (hmv : MRV MR a σ)
    (hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) →
      Fl4Spec.scActive y = true → Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (hnq : ∀ d prio, σ.curThread ∉ σ.readyQueues d prio)
    {ct cptr len buf lbl irq : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.IrqHandler irq) ex args exs)
    (hN : ExtraNamed Z.th (L.mem s) ex)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.IrqHandler irq) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.IrqHandler irq) exs buffer) s res ⦄ := by
  have B := J.1.1
  have hX := B.xtop
  have hP : Placed Z.th := hX.rel.1
  obtain ⟨hR, hV, hMl, hC, hI⟩ := hX.rel.2.1
  have hct := q.current
  obtain ⟨hcur, -⟩ := B.curEq hct
  have hirq : irq.val < 128 := (slot_cap_wf hX q.absSlot (capV_of_capAt q.capAt)).1
  obtain ⟨slbl, hsl, hd⟩ := irqH_canon lbl
  have hspec : specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.IrqHandler irq) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeIRQHandler
          (Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val) exs)) := by
    rw [← hd]
    rfl
  rw [syscall.decode_invocation, hct, bind_ok, hspec]
  have hok : IrqSlotOK (L.mem s) (nodeA (L.ksb s) irq) :=
    irqSlotOK_of_spec B.intL hR hX.fin.1.1.2.2.2.1 hsg.irqNode hirq
  have hIR := hX.fin.1.1.2.2.2.1
  have hA : AbsSlot Z.th ((nodeA (L.ksb s) irq).bv, []) :=
    ⟨_, rfl, Or.inl (by simpa using B.intL.node irq hirq)⟩
  have hns : IsSlot Z.th (nodeA (L.ksb s) irq) := by have := hA.isSlot; rwa [cslotAddr_nil] at this
  have htcb : Z.th ct = some .tcb := (hX.curTcb hcur).1
  have hmask : ∀ (a : A) (irq : U64) (b : Bool), ∃ a', arI.mask_irq a irq b = ok a' := fun a i m => by
    obtain ⟨a', h, -⟩ := spec_exists (hAT.mask_irq a i m); exact ⟨a', h⟩
  by_cases h34 : lbl.val = 34
  · have e : lbl = fl4_abi.label.IRQAckIRQ := UScalar.eq_of_val_eq (by rw [h34]; simp [fl4_abi.label.IRQAckIRQ])
    subst e
    have hg : Fl4Spec.genInvocationType slbl = .irqAckIRQ := by rw [hsl]; simp [irqHLabelOf, h34]
    obtain ⟨s2, σ1, Lst1, hs2, hst, J1, hSS, hks, -, hnode⟩ :=
      J.irqRestartS3 hni hM hsg hmv hRd0 hnq hct
    obtain ⟨a', ha'⟩ := hmask a irq false
    unfold interrupt.decode_irq_handler
    rw [hct]; simp only [bind_ok, ↓reduceIte, hs2, ha', WP.spec_ok]
    let ms' : Fl4Spec.MachineState := { σ1.machineState with
      irqMasks := Function.update σ1.machineState.irqMasks (BitVec.ofNat 8 irq.val) false }
    let τ : Fl4Spec.State Unit := { σ1 with machineState := ms' }
    have X1 := J1.1.1.xtop
    have hAR' : AR a' σ1.archState.x64CurrentCr3 :=
      hAM a _ a' X1.fin.1.1.2.2.2.2.2.2 (Or.inr (Or.inl ⟨irq, false, ha'⟩))
    have J2 := J1.archV hAR'
    have X2 := J2.1.1.xtop
    have hO : KsStep σ1 τ := by constructor <;> rfl
    have hIR' : IrqRel (L.mem s2) (L.ksb s2) τ :=
      ⟨fun i hi => X2.fin.1.1.2.2.2.1.st i hi, X2.fin.1.1.2.2.2.1.node⟩
    have hX' : XTopAt (L := L) AR Z s2 a' τ :=
      XTopAt.ksStep X2 J2.1.1.ks (P1.WritesIn.refl _ _) hO hIR' X2.fin.1.1.2.2.2.2.1 X2.rel.2.2.2.1 hAR'
    obtain ⟨_, _, B'⟩ := J2.1.1.ofPostX (SlotsSame.refl _ _) (P1.WritesIn.refl _ _) hO hX'
    have hw : P1.WritesIn st s2 s2 (fun _ => False) := P1.WritesIn.refl _ _
    have J3 := J2.ofB B' hw (fun _ h => h.elim) (fun _ h => h.elim)
      (J2.1.1.vkeep_of hw fun _ h => h.elim) rfl rfl
    refine Or.inr ⟨_, DecOut.of_eq (run_liftME_ok (run_liftME_ok
      (show (Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val) exs).run σ =
        ({(.ok (.aCKIrq (BitVec.ofNat 8 irq.val)), σ)}, False) by unfold Fl4Spec.decodeIrqHandlerInvocation; rw [hg]; rfl))), σ1, hst, (.ok [], τ), ?_,
      Or.inl ⟨rfl, rfl, J3.anyX arI⟩⟩
    refine mem_bindE_ok (mem_liftE (x := ((), τ)) ?_) (Set.mem_singleton _)
    show _ ∈ (Fl4Spec.doMachineOp _ σ1).1
    unfold Fl4Spec.doMachineOp Fl4Spec.maskInterrupt
    refine mem_bind_nd (x := (σ1.machineState, σ1)) rfl ?_
    refine mem_bind_nd (x := (((), ms'), σ1)) ⟨rfl, rfl⟩ ?_
    refine mem_bind_nd (x := ((), τ)) (Set.mem_singleton _) ?_
    rfl
  by_cases h36 : lbl.val = 36
  · have e : lbl = fl4_abi.label.IRQClearIRQHandler :=
      UScalar.eq_of_val_eq (by rw [h36]; simp [fl4_abi.label.IRQClearIRQHandler])
    subst e
    have hg : Fl4Spec.genInvocationType slbl = .irqClearIRQHandler := by rw [hsl]; simp [irqHLabelOf, h36]
    obtain ⟨s2, σ1, Lst1, hs2, hst, J1, hSS, hks, hW, hnode⟩ :=
      J.irqRestartS3 hni hM hsg hmv hRd0 hnq hct
    unfold interrupt.decode_irq_handler
    have n1 : ¬ fl4_abi.label.IRQClearIRQHandler = fl4_abi.label.IRQAckIRQ := by rw [u64_eq_iff]; simp
    have n2 : ¬ fl4_abi.label.IRQClearIRQHandler = fl4_abi.label.IRQSetIRQHandler := by rw [u64_eq_iff]; simp
    rw [hct]; simp only [bind_ok, n1, n2, ↓reduceIte, hs2, irq_slot_eq, hks]
    have hok2 : capV (L.mem s2) (nodeA (L.ksb s) irq) = .Null ∨
        ∃ p b w r, capV (L.mem s2) (nodeA (L.ksb s) irq) = .Notification p b w r := by
      rw [hSS.capV hns]; exact hok
    refine WP.spec_bind (J1.irqNodeDelS3 hW hirq hks hok2) ?_
    rintro ⟨s3, a3⟩ ⟨σ', G', V', X', XL', Vv, Ac', Lst', D', hdel, -, -, -, -, -, -, J3⟩
    rw [uncurry_apply_pair, WP.spec_ok]
    refine Or.inr ⟨_, DecOut.of_eq (run_liftME_ok (run_liftME_ok
      (show (Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val) exs).run σ =
        ({(.ok (.clearIRQHandler (BitVec.ofNat 8 irq.val)), σ)}, False) by unfold Fl4Spec.decodeIrqHandlerInvocation; rw [hg]; rfl))), σ1, hst, (.ok [], σ'), ?_,
      Or.inl ⟨rfl, rfl, J3.anyX arI⟩⟩
    refine mem_bindE_ok (mem_liftE (x := ((), σ')) ?_) (Set.mem_singleton _)
    show _ ∈ ((Fl4Spec.getIrqSlot _ >>= fun sl => Fl4Spec.capDeleteOne sl) σ1).1
    refine mem_bind_nd (x := ((σ1.interruptIrqNode (BitVec.ofNat 8 irq.val), []), σ1)) rfl ?_
    rw [hnode, hIR.node irq hirq]
    exact hdel
  by_cases h35 : lbl.val = 35
  swap
  · have hg : Fl4Spec.genInvocationType slbl = .invalidInvocation := by rw [hsl]; simp [irqHLabelOf, h34, h35, h36]
    refine WP.spec_mono (irq_other_refines arI Z.th s a σ (G := Z.G) lbl h34 h35 h36 slbl (by rw [hg]; decide)
      ct hct irq ex exs) ?_
    rintro ⟨r0, s', a'⟩ hQ
    cases r0 with
    | Err e =>
      obtain ⟨rfl, ⟨e', h1, h2⟩, rfl⟩ := hQ
      exact Or.inl ⟨e, rfl, rfl, ⟨e', run_liftME_err (run_liftME_err h1), h2⟩, J.anyX arI⟩
    | Ok u =>
      obtain ⟨inv, hrun, -⟩ := hQ
      have hbad : (Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val) exs).run σ =
          ({(.error .illegalOperation, σ)}, False) := by
        unfold Fl4Spec.decodeIrqHandlerInvocation
        rw [hg]; rfl
      rw [hbad] at hrun
      have := (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (congrArg Prod.fst hrun))).1
      cases this
  have e : lbl = fl4_abi.label.IRQSetIRQHandler :=
    UScalar.eq_of_val_eq (by rw [h35]; simp [fl4_abi.label.IRQSetIRQHandler])
  subst e
  have hg : Fl4Spec.genInvocationType slbl = .irqSetIRQHandler := by rw [hsl]; simp [irqHLabelOf, h35]
  have hdec : Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val) exs =
      (if exs ≠ [] then
        (let (cap, slot) := Fl4Spec.the exs.head?
         if Fl4Spec.isNtfnCap cap ∧ Fl4Spec.AllowSend ∈ Fl4Spec.capRights cap
         then Fl4Spec.NonDetE.returnOk (.setIRQHandler (BitVec.ofNat 8 irq.val) cap slot)
         else Fl4Spec.NonDetE.throwError (.invalidCapability 0))
       else Fl4Spec.NonDetE.throwError .truncatedMessage) := by
    unfold Fl4Spec.decodeIrqHandlerInvocation; rw [hg]; rfl
  have hex : ExtraSRel Z.th (L.mem s) (exAt ex 0) exs := ExtraOK.relS hP q.extra
  have hxn : exAt ex 0 ≠ nodeA (L.ksb s) irq := B.irqExtraNe hsg hN hirq
  have hx0 := exAt_idx0 ex
  generalize exAt ex 0 = x0 at hex hxn hx0
  have herr : ∀ (e : error.Exc) (e' : Fl4Spec.SyscallError), ErrRel e e' →
      (Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val) exs).run σ =
        ({(.error e', σ)}, False) →
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeIRQHandler
            (Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val) exs))) s (.Err e, s, a) :=
    fun e e' h h1 => Or.inl ⟨e, rfl, rfl, ⟨e', run_liftME_err (run_liftME_err h1), h⟩, J.anyX arI⟩
  unfold interrupt.decode_irq_handler
  have n1 : ¬ fl4_abi.label.IRQSetIRQHandler = fl4_abi.label.IRQAckIRQ := by rw [u64_eq_iff]; simp
  rw [hct]; simp only [bind_ok, n1, ↓reduceIte, hx0, is_null_eq]
  rcases hex with ⟨rfl, rfl⟩ | ⟨hx0n, ps, rs, idxs, rest, hps, hls, hxe, rfl⟩
  · simp only [decide_true, ↓reduceIte, error.truncated, bind_ok, WP.spec_ok]
    refine herr _ .truncatedMessage (Or.inl trivial) ?_
    rw [hdec]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rfl
  simp only [hx0n, decide_false, Bool.false_eq_true, ↓reduceIte, slot_cap_eq, capAt_capV, bind_ok]
  have hdec2 : Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val)
      ((absCap (capV (L.mem s) x0), (ps.bv, idxs)) :: rest) =
      if Fl4Spec.isNtfnCap (absCap (capV (L.mem s) x0)) ∧
          Fl4Spec.AllowSend ∈ Fl4Spec.capRights (absCap (capV (L.mem s) x0))
      then Fl4Spec.NonDetE.returnOk (.setIRQHandler (BitVec.ofNat 8 irq.val) (absCap (capV (L.mem s) x0)) (ps.bv, idxs))
      else Fl4Spec.NonDetE.throwError (.invalidCapability 0) := by
    rw [hdec, if_pos (List.cons_ne_nil _ _)]; rfl
  generalize hcx : capV (L.mem s) x0 = c at hdec2 ⊢
  by_cases hgood : ∃ p b r, c = .Notification p b true r
  swap
  · have hbad : ¬ (Fl4Spec.isNtfnCap (absCap c) = true ∧ Fl4Spec.AllowSend ∈ Fl4Spec.capRights (absCap c)) := by
      rintro ⟨h1, h2⟩
      apply hgood
      cases c <;> simp [absCap, Fl4Spec.isNtfnCap] at h1
      rename_i p b w r
      refine ⟨p, b, r, ?_⟩
      have : w = true := h2
      rw [this]
    rw [if_neg hbad] at hdec2
    have hfin : ∀ e : core.result.Result Unit error.Exc, e = .Err (.Sys (.InvalidCapability 0#u64)) →
        VDispPostVEX (L := L) arI AR MR on rc σ blk call don
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
            (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeIRQHandler
              (Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val)
                ((absCap c, (ps.bv, idxs)) :: rest)))) s (e, s, a) := by
      rintro e rfl
      exact Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, run_liftME_err (run_liftME_err (by rw [hdec2]; rfl)),
        Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
    cases c <;> simp only [error.invalid_cap, bind_ok, WP.spec_ok] <;>
      first
      | exact hfin _ rfl
      | (rename_i p b w r
         cases w
         · simp only [Bool.false_eq_true, ↓reduceIte, error.invalid_cap, bind_ok, WP.spec_ok]
           exact hfin _ rfl
         · exact absurd ⟨p, b, r, rfl⟩ hgood)
  obtain ⟨p, b, r, rfl⟩ := hgood
  have h12 : Fl4Spec.isNtfnCap (absCap (.Notification p b true r)) = true ∧
      Fl4Spec.AllowSend ∈ Fl4Spec.capRights (absCap (.Notification p b true r)) :=
    ⟨rfl, show (true = true) from rfl⟩
  rw [if_pos h12] at hdec2
  simp only [↓reduceIte]
  obtain ⟨s2, σ1, Lst1, hs2, hst, J1, hS, hks, hW, hnode⟩ :=
    J.irqRestartS3 hni hM hsg hmv hRd0 hnq hct
  simp only [hs2, bind_ok, irq_slot_eq, hks]
  have hAs : AbsSlot Z.th (ps.bv, idxs) := ⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩
  have hok2 : capV (L.mem s2) (nodeA (L.ksb s) irq) = .Null ∨
      ∃ p b w r, capV (L.mem s2) (nodeA (L.ksb s) irq) = .Notification p b w r := by
    rw [hS.capV hns]; exact hok
  refine WP.spec_bind (J1.irqNodeDelS3 hW hirq hks hok2) ?_
  rintro ⟨s3, a3⟩ ⟨σ2, G2, V', X', XL', Vv, Ac', Lst', D', hdel, hDS3, hnull, hoth, hmS3, hsg3, hks3, J3⟩
  simp only [uncurry_apply_pair]
  obtain ⟨⟨hR3, hV3, hM3, hC3, hI3⟩, hD3, hFI3⟩ := hDS3
  have hxs : IsSlot Z.th x0 := by rw [hxe]; exact hAs.isSlot
  have hsrc3 : capAt (L.mem s3) (cslotAddr (ps.bv, idxs)) = ok (.Notification p b true r) := by
    rw [capAt_capV, ← hxe, hoth x0 hxs hxn, hS.capV hxs, hcx]
  have hdst3 : capAt (L.mem s3) (cslotAddr ((nodeA (L.ksb s) irq).bv, [])) = .ok .Null := by
    rw [capAt_capV, cslotAddr_nil, hnull]
  have he : EncWf (capability.Cap.Notification p b true r) := by
    have := capAt_capV (L.mem s) x0
    rw [hcx, capAt_words] at this; exact decode_encWf this
  have hins := insert_full_fin Z.th s3 σ2 G2 hR3 hV3 hP hM3 hC3 hI3 hFI3 hps (B.intL.node irq hirq) hls (rd := 0)
    (idxd := []) rfl hsrc3 (by simp) hdst3 (.Notification p b true r) _ ⟨trivial, rfl⟩ (hV3.abs hAs hsrc3) he
    (by simp) rfl (Or.inl rfl) (by simp [isUt]) (by simp [isZb]) rfl (fun _ _ _ _ _ _ => trivial)
  rw [cslotAddr_nil, ← hxe] at hins
  have hsrcx : capAt (L.mem s3) x0 = ok (.Notification p b true r) := by rw [hxe]; exact hsrc3
  have hsrcm : x0 ∈ G2.chains.flatten := (hM3.members _).2 ⟨hxs, _, hsrcx, by simp⟩
  have hdestm : nodeA (L.ksb s) irq ∉ G2.chains.flatten := by
    intro h; obtain ⟨-, c0, h0, hn⟩ := (hM3.members _).1 h
    rw [capAt_capV, hnull] at h0
    exact hn (eq_of_ok_eq h0).symm
  have hnx : nextOf (L.mem s3) x0 = 0#u64 ∨ IsSlot Z.th (nextOf (L.mem s3) x0) := by
    rcases hM3.next_mem hsrcm with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ((hM3.members _).1 h).1
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and hins (insert_caps_nofull hP s3 G2 hM3 hsrcm hns hdestm
    hsrcx (.Notification p b true r) he rfl)) (Vs.insert_frame2 hP s3 (.Notification p b true r) x0 _ hxs hns _
    hsrcx hnx)) (insert_delinv hP s3 G2 hM3 hD3 hsrcm hns hdestm hsrcx (.Notification p b true r) he rfl
    (by simp) rfl)) ?_
  rintro s4 ⟨⟨⟨⟨σ', G', hci, hR', hV', hM', hC', hI', hFI', hSti⟩, hcap4⟩, hF4⟩, hD4⟩
  rw [WP.spec_ok]
  have hmst : MdbStep (L.mem s3) G2 (L.mem s4) G' := hSti (fun h => absurd h (by simp [isUt]))
  have B3 := J3.1.1
  have hCap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr ((nodeA (L.ksb s) irq).bv, []) →
      capV (L.mem s4) y = capV (L.mem s3) y := fun y hy hne => by
    rw [hcap4 y hy, if_neg (by rwa [cslotAddr_nil] at hne)]
  have hd4 : capV (L.mem s4) (cslotAddr ((nodeA (L.ksb s) irq).bv, [])) = .Notification p b true r := by
    rw [cslotAddr_nil, hcap4 _ hns, if_pos rfl]
  have hVT := Vs.VsSlotsT.of_some (· = cslotAddr ((nodeA (L.ksb s) irq).bv, [])) hCap
    (fun y _ e => by rw [e, hd4]; intros; trivial) (fun y _ e => by rw [e, hd4]; intros; trivial)
    (fun y _ e => by rw [e, hd4]; intros; trivial) (fun y _ e => by rw [e, hd4]; intros; trivial)
  have hVK := Vs.VsKeep.of_nokey (W := (· = cslotAddr ((nodeA (L.ksb s) irq).bv, []))) hCap
    (fun _ _ e => by rw [e, capV_of_capAt hdst3]; rfl) fun _ _ e => by rw [e, hd4]; rfl
  have hw : P1.WritesIn st s3 s4 (InSlot Z.th) := by
    refine ⟨hF4.1, hF4.2.1, fun x hx hn => hF4.2.2 x hx fun ⟨y, k, hy, hk, e⟩ => hn ⟨y, hy, ?_⟩⟩
    have hf := hy.fit hP
    have := hk.lt
    have hv := wordOf_val (a := y) (k := k) (by omega)
    rw [e, hv]
    omega
  have hZ3 := B3.zNoBlk hsg3
  have hMO : MdbOKV (L.ksb s3) (L.mem s4) G' := hmst.okv B3.xtop.rel.2.2.2.2.1
  have hDL : DestLive Z.th (L.mem s3) (L.ksb s3) (nodeA (L.ksb s) irq) :=
    Or.inr fun k hk => by
      rw [B.intL.node irq hirq] at hk; cases hk
      rw [hks3, nodeA_val B.intL.fit hirq]; simp only [objSize]; omega
  obtain ⟨_, _, J4⟩ := VmEptState.insertIssuedS3 arI (Z := Z.mv G2 Vv) J3 hZ3 hps (B.intL.node irq hirq)
    (rd := 0) (idxd := []) rfl hci hCap hd4 hdst3 (by rintro _ _ _ _ h; cases h) (by intro h; cases h)
    (by rintro _ _ _ h; cases h) hw ⟨hR', hV', hM', hC', hI'⟩ hFI' hMO
    (typedKept_set hcap4 (Or.inr ⟨x0, hxs, by rw [capV_of_capAt hsrcx]⟩)) hDL (fun _ => hD4) hmst hVT hVK rfl
  refine Or.inr ⟨_, DecOut.of_eq (run_liftME_ok (run_liftME_ok
    (show (Fl4Spec.decodeIrqHandlerInvocation (Z := Unit) slbl (BitVec.ofNat 8 irq.val)
        ((absCap (.Notification p b true r), (ps.bv, idxs)) :: rest)).run σ =
      ({(.ok (.setIRQHandler (BitVec.ofNat 8 irq.val) (absCap (.Notification p b true r)) (ps.bv, idxs)), σ)}, False)
      by rw [hdec2]; rfl))), σ1, hst, (.ok [], σ'), ?_, Or.inl ⟨rfl, rfl, J4.anyX arI⟩⟩
  refine mem_bindE_ok (mem_liftE (x := ((), σ')) ?_) (Set.mem_singleton _)
  show _ ∈ ((Fl4Spec.getIrqSlot _ >>= fun irqSlot => Fl4Spec.capDeleteOne irqSlot >>= fun _ =>
    Fl4Spec.capInsert _ _ irqSlot) σ1).1
  refine mem_bind_nd (x := ((σ1.interruptIrqNode (BitVec.ofNat 8 irq.val), []), σ1)) rfl ?_
  rw [hnode, hIR.node irq hirq]
  refine mem_bind_nd (x := ((), σ2)) hdel ?_
  rw [hci]; rfl

end
end
end Fl4Proofs.P3

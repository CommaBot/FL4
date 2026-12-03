import Fl4Proofs.P3.VmEntryS3IoControl
import Fl4Proofs.P3.IrqCtlTrace
import Fl4Proofs.P3.XTopJointKEntry36E

/-!
Selected IRQ control cap (every label). The decoder trace (`IrqIssueAt`, P3/IrqCtlTrace) records the
restart, the arch step, the spec-only kernel-state step, the IRQ state word with its mask and the issued
handler cap's insert; each is framed at the VM/EPT state in turn (`VmEptState.irqIssueTraceS3`).
[J] `SpecGlob` and l4v `valid_irq_handlers` (`SInvV.ValidIrqHandlers`, giving `HandlersActive`) at
dispatch. [P] `ArchIrqRel` (the IOAPIC count, pins and programming, as the native entry's `archIrq`).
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

set_option maxHeartbeats 4000000 in
/-- A spec-only kernel-state step with an arch IRQ step keeps the VM/EPT state. -/
theorem VmEptState.ksSpecS3 (hAM : ARMask arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {a1 : A} {σb : Fl4Spec.State Unit}
    (ha : ArchIrqStep arI a a1) (hO : KsStep σ σb) (hdl : σb.domainList = σ.domainList)
    (hds : σb.domainStartIndex = σ.domainStartIndex)
    (hIrb : ∀ m kb, IrqRel m kb σ → IrqRel m kb σb) (hIob : ∀ m kb, IoRel m kb σ → IoRel m kb σb) :
    ∃ Ac' Lst', VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s a1 σb := by
  have X0 := J.1.1.xtop
  have hAR' : AR a1 σ.archState.x64CurrentCr3 := hAM a _ a1 X0.fin.1.1.2.2.2.2.2.2 ha
  have J1 := J.archV hAR'
  have X1 := J1.1.1.xtop
  have hX' : XTopAt (L := L) AR Z s a1 σb :=
    XTopAt.ksStep X1 J1.1.1.ks (P1.WritesIn.refl _ _) hO (hIrb _ _ X1.fin.1.1.2.2.2.1)
      (hIob _ _ X1.fin.1.1.2.2.2.2.1) (X1.rel.2.2.2.1.frame (fun _ _ => rfl) hdl hds)
      (by rw [hO.cr3]; exact hAR')
  obtain ⟨Ac', Lst', B'⟩ := J1.1.1.ofPostX (SlotsSame.refl _ _) (P1.WritesIn.refl _ _) hO hX'
  have hw : P1.WritesIn st s s (fun _ => False) := P1.WritesIn.refl _ _
  exact ⟨Ac', Lst', J1.ofB B' hw (fun _ h => h.elim) (fun _ h => h.elim)
    (J1.1.1.vkeep_of hw fun _ h => h.elim) hO.kh hO.asidT⟩

set_option maxHeartbeats 4000000 in
/-- The IRQ's state word written and its line masked keep the VM/EPT state. -/
theorem VmEptState.irqWrS3 (hAM : ARMask arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {irq : U64} (hirq : irq.val < 128)
    {b : Bool} {a' : A} (hm : arI.mask_irq a irq b = ok a') :
    ∃ Ac' Lst', VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D
      (L.wr s (irqStA (L.ksb s) irq) interrupt.IRQ_SIGNAL) a' (setIrqSt .irqSignal (BitVec.ofNat 8 irq.val) σ) := by
  have B := J.1.1
  have hX := B.xtop
  have hL := B.intL
  have hv := irqStA_val hL.fit hirq
  have ha8 : (L.ksb s).val % 8 = 0 := by have := hL.align; omega
  have hw1 : P1.WritesIn st s (L.wr s (irqStA (L.ksb s) irq) interrupt.IRQ_SIGNAL)
      (fun b => b = irqStA (L.ksb s) irq) :=
    P1.writesIn_wr (by unfold P1.Aligned; rw [hv]; omega)
  have hw : P1.WritesIn st s (L.wr s (irqStA (L.ksb s) irq) interrupt.IRQ_SIGNAL) (KsW (L.ksb s)) := by
    refine hw1.mono fun b e => ?_
    subst e
    have hK : (⟨BitVec.ofNat 64 (224 + 8 * irq.val)⟩ : U64).val = 224 + 8 * irq.val := by
      show (BitVec.ofNat 64 _).toNat = _; simp; omega
    exact ⟨⟨BitVec.ofNat 64 (224 + 8 * irq.val)⟩, by rw [hK]; omega, by rw [hK]; omega, by rw [hK]; omega,
      by rw [hK, hv]; omega, by rw [hK]; omega⟩
  have hsig : irqSt interrupt.IRQ_SIGNAL = .irqSignal := by simp [irqSt, interrupt.IRQ_SIGNAL]
  have hO : KsStep σ (setIrqSt .irqSignal (BitVec.ofNat 8 irq.val) σ) := by constructor <;> rfl
  have hX' : XTopAt (L := L) AR Z (L.wr s (irqStA (L.ksb s) irq) interrupt.IRQ_SIGNAL) a'
      (setIrqSt .irqSignal (BitVec.ofNat 8 irq.val) σ) :=
    XTopAt.ksStep hX B.ks hw hO
      (IrqRel.wr hL hX.fin.1.1.2.2.2.1 hirq _ _ (by rw [hsig]; rfl) rfl)
      (IoRel.irqWr hL hX.fin.1.1.2.2.2.2.1 hirq _ _ rfl)
      (hX.rel.2.2.2.1.frame (fun o ho => (DK4.irqSt hL.fit ha8 hirq interrupt.IRQ_SIGNAL).2 o ho) rfl rfl)
      (hAM _ _ _ hX.fin.1.1.2.2.2.2.2.2 (Or.inr (Or.inl ⟨irq, b, hm⟩)))
  obtain ⟨Ac', Lst', B'⟩ := B.ofPostX (IntLayout.slotsSame (L := L) hX.rel.1 hL s hirq _) hw hO hX'
  have hh : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  exact ⟨Ac', Lst', J.ofB B' hw1
    (fun b hb => by subst hb; exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩))
    (fun b hb e => by subst hb; rw [e] at hv; omega) (B.vkeep_of hw fun _ hb => B.ksW_nv hb) hO.kh rfl⟩

set_option maxHeartbeats 6000000 in
/-- A successful IRQ control invocation's trace keeps the VM/EPT state. -/
theorem VmEptState.irqIssueTraceS3 (hAM : ARMask arI AR)
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {ct0 : U64} (hct : sched.cur_thread st s = ok ct0) {s' : S} {a' : A}
    {σ' : Fl4Spec.State Unit} {G' : MdbGhost}
    (h : IrqIssueAt (L := L) arI Z.th Z.G s a σ s' a' σ' G')
    (hCR : CRel Z.th (L.mem s') σ' G') (hFI : FinInv Z.th (L.mem s') σ' G')
    (hMO : MdbOKV (L.ksb s) (L.mem s') G') (hsg : SpecGlob σ) :
    VEAnyX (L := L) arI AR s' a' σ' := by
  obtain ⟨ct, s1, σ1, a1, σb, hcur, hR, hst, hA, hO, hdl, hds, hIrb, hIob,
    irq, ps, pd, rs, rd, idxs, idxd, b, hirq, hm, hps, hpd, hld, hci, hcap, hnull, hF, hDL, hDl, hMS⟩ := h
  have B := J.1.1
  obtain ⟨hcur0, -⟩ := B.curEq hct
  obtain rfl : ct = ct0 := P1.eq_of_bv (hcur.symm.trans hcur0)
  obtain ⟨_, x, hk, hr⟩ := B.curRunnable hni hct
  obtain ⟨sR, σR, hstR, _, hRR, _, _, _, BR, F⟩ := B.restartRunJ hct hk hr
  have eS := ok_inj (hRR.symm.trans hR)
  have eT := (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (congrArg Prod.fst (hstR.symm.trans hst)))).2
  subst sR
  cases eT
  have J1 := J.ofNat (V' := Z.vs) BR F
  have hfZ1 := F.ss
  obtain ⟨_, _, J2⟩ := J1.ksSpecS3 hAM hA hO hdl hds hIrb hIob
  obtain ⟨_, _, J3⟩ := J2.irqWrS3 hAM hirq hm
  have B3 := J3.1.1
  set s2 := L.wr s1 (irqStA (L.ksb s1) irq) interrupt.IRQ_SIGNAL with hs2
  have hSS2 : SlotsSame Z.th (L.mem s1) (L.mem s2) := IntLayout.slotsSame (L := L) BR.xtop.rel.1 BR.intL s1 hirq _
  have hk2 : L.ksb s2 = L.ksb s1 := by simp [s2]
  have hZ2 := (B.zNoBlk hsg).of_same (hfZ1.trans hSS2) (hk2.trans F.fw.1)
  have hS : IsSlot Z.th (cslotAddr (pd.bv, idxd)) :=
    (show AbsSlot Z.th (pd.bv, idxd) from ⟨pd, rfl, Or.inl (by rw [hld]; exact hpd)⟩).isSlot
  have hCap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pd.bv, idxd) →
      capV (L.mem s') y = capV (L.mem s2) y := fun y hy hne => by rw [hcap y hy, if_neg hne]
  have hd : capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .IrqHandler irq := by
    rw [hcap _ hS, if_pos rfl]
  have hw : P1.WritesIn st s2 s' (InSlot Z.th) := by
    refine ⟨hF.1, hF.2.1, fun b hb hn => hF.2.2 b hb fun ⟨x, k, hx, hk, e⟩ => hn ⟨x, hx, ?_⟩⟩
    have hf := hx.fit B3.xtop.rel.1
    have := hk.lt
    have hv := wordOf_val (a := x) (k := k) (by omega)
    rw [e, hv]
    omega
  have hTK := typedKept_set hcap (Or.inl rfl)
  have hVT := Vs.VsSlotsT.of_some (· = cslotAddr (pd.bv, idxd)) hCap
    (fun y _ e => by rw [e, hd]; intros; trivial) (fun y _ e => by rw [e, hd]; intros; trivial)
    (fun y _ e => by rw [e, hd]; intros; trivial) (fun y _ e => by rw [e, hd]; intros; trivial)
  have hVK := Vs.VsKeep.of_nokey (W := (· = cslotAddr (pd.bv, idxd))) hCap
    (fun _ _ e => by rw [e, capV_of_capAt hnull]; rfl) fun _ _ e => by rw [e, hd]; rfl
  have hMO2 : MdbOKV (L.ksb s2) (L.mem s') G' := by
    rw [hk2, F.fw.1]
    exact hMO
  obtain ⟨_, _, J'⟩ := VmEptState.insertIssuedS3 arI J3 hZ2 hps hpd hld hci hCap hd hnull
    (by rintro _ _ _ _ h; cases h) (by intro h; cases h) (by rintro _ _ _ h; cases h)
    hw hCR hFI hMO2 hTK hDL hDl hMS hVT hVK rfl
  exact J'.anyX arI

set_option maxHeartbeats 8000000 in
/-- **The selected IRQ control cap, every label.** [J] `SpecGlob` and `valid_irq_handlers` at dispatch;
[P] `ArchIrqRel`. -/
theorem VmEptState.selectedIrqControlS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAM : ARMask arI AR) (hsg : SpecGlob σ) (hVIH : SInvV.ValidIrqHandlers σ)
    (hAR : ArchIrqRel arI a σ)
    {ct cptr len buf lbl : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl .IrqControl ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) .IrqControl blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .IrqControl exs buffer) s res ⦄ := by
  let words : List U64 := args.map fun w => ⟨w⟩
  have hw : words.map UScalar.bv = args := by
    simp [words, List.map_map, Function.comp_def]
  have hdec : specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .IrqControl exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeIRQControl
          (Fl4Spec.decodeFl4IrqControl (decide (lbl.val = 72)) lbl.bv args sl (exs.map Prod.fst))) := by
    rw [irqControl_remap lbl]; rfl
  rw [syscall.decode_invocation, q.current, bind_ok, hdec]
  have B := J.1.1
  have X0 := B.xtop
  have hP := X0.rel.1
  have hCR := X0.rel.2.1
  have hFI := X0.rel.2.2.1
  have hFR := X0.rel.2.2.2.2.1
  have hIR := X0.fin.1.1.2.2.2.1
  obtain ⟨hcur, _, _⟩ := B.curEq q.current
  have htcb := (X0.curTcb hcur).1
  have hHA : HandlersActive (L.mem s) (L.ksb s) Z.G :=
    handlersActive_of_vih X0.rel.2.1.1 X0.rel.2.1.2.2.1 hIR hVIH
  have hact2 : ∀ i : U64, i.val < 128 → L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ≠ irqStA (L.ksb s) i := by
    intro i hi e
    have ev := congrArg UScalar.val e
    rw [Sched.nodeAt_val' B.kern.nodeFit (by rw [P1.act_val]; decide), P1.act_val,
      irqStA_val B.kern.ksbFit hi] at ev
    omega
  obtain ⟨nA, hnum, hnA⟩ := hAR.num
  obtain ⟨ps, hps, hpt⟩ := q.slot
  obtain ⟨x, idxs⟩ := sl
  dsimp only at hps hpt
  subst x
  have hi := irq_control_decode_refinesT arI Z.th hP s a σ Z.G hCR B.intL hIR hHA hFI hFR lbl lbl.bv
    (irqControl_label lbl) len buf ct q.current words q.length q.words hcur htcb B.kern.act hact2 ex _
    (exAt_idx0 ex) (exs.map Prod.fst) (ExtraOK.rel1 hP q.extra) hpt rfl q.capAt nA hnum hnA hAR.mask hAR
  rw [hw] at hi
  refine WP.spec_mono hi ?_
  rintro ⟨res, s1, a1⟩ hQ
  cases res with
  | Err e =>
    obtain ⟨rfl, ⟨e', hd, hE⟩, rfl⟩ := hQ
    exact Or.inl ⟨e, rfl, rfl, ⟨e', run_liftME_err (run_liftME_err hd), hE⟩, J.anyX arI⟩
  | Ok u =>
    cases u
    obtain ⟨i, hd, σ1, hs, σ', G', hp, hr, _, hf, _, hm, _, _, htr⟩ := hQ
    exact Or.inr ⟨.base (.invokeIRQControl i), DecOut.of_eq (run_liftME_ok (run_liftME_ok hd)), σ1, hs,
      (.ok [], σ'), mem_bindE_ok hp (Set.mem_singleton _),
      Or.inl ⟨rfl, rfl, J.irqIssueTraceS3 hAM hni q.current htr hr hf hm hsg⟩⟩

end
end
end Fl4Proofs.P3

import Fl4Proofs.P3.VmEntryS3Decode
import Fl4Proofs.P3.IoControl
import Fl4Proofs.P3.IntInv
import Fl4Proofs.P3.EptDelIo

/-!
Selected I/O-port control. The decoder trace records the actual bitmap
update and insertion. [J] Global references and the spec I/O-port bitmap
agreement at invocation. The reached fresh slot is used for VM/EPT framing.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched Fl4Proofs.P1

noncomputable section
section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s s' : S} {a : A} {σ σ' : Fl4Spec.State Unit}
  {G' : MdbGhost} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- Issuing a cap into an empty CNode slot preserves VM/EPT when the issued
cap has neither the native VSpace nor the VM/EPT slot view. -/
theorem VmEptState.insertIssuedS3
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hZ : ZNoBlk Z.th (L.mem s) (L.ksb s))
    {ps pd : U64} {rs rd : Nat} {idxs idxd : List Bool} {c : capability.Cap}
    (hps : Z.th ps = some (.cnode rs)) (hpd : Z.th pd = some (.cnode rd)) (hld : idxd.length = rd)
    (hci : Fl4Spec.capInsert (Z := Unit) (absCap c) (ps.bv, idxs) (pd.bv, idxd) σ = ({((), σ')}, False))
    (hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pd.bv, idxd) → capV (L.mem s') y = capV (L.mem s) y)
    (hcd : capV (L.mem s') (cslotAddr (pd.bv, idxd)) = c)
    (hnull : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null)
    (hnu : ∀ p sb fi d, c ≠ .Untyped p sb fi d)
    (hnn : c ≠ .Null) (hnz : ∀ p zt n, c ≠ .Zombie p zt n)
    (hw : P1.WritesIn st s s' (InSlot Z.th)) (hCR : CRel Z.th (L.mem s') σ' G')
    (hFI : FinInv Z.th (L.mem s') σ' G') (hMO : MdbOKV (L.ksb s) (L.mem s') G')
    (hTK : TypedKept Z.th (L.mem s) (L.mem s')) (hDL : DestLive Z.th (L.mem s) (L.ksb s) pd)
    (hDl : DelInv Z.th (L.mem s) → DelInv Z.th (L.mem s')) (hM : MdbStep (L.mem s) Z.G (L.mem s') G')
    (hVT : Vs.VsSlotsT Z.th (L.mem s) (L.mem s')) (hVK : Vs.VsKeep Z.th Z.th (L.mem s) (L.mem s'))
    (hV : vkeyF c = none) :
    ∃ Ac' Lst', VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D s' a σ' := by
  let dst : Fl4Spec.CslotPtr := (pd.bv, idxd)
  have B := J.1.1
  have hX := B.xtop
  have hDs : AbsSlot Z.th dst := ⟨pd, rfl, Or.inl (by rw [hld]; exact hpd)⟩
  have hmem : ((), σ') ∈ (Fl4Spec.capInsert (Z := Unit) (absCap c) (ps.bv, idxs) dst σ).1 := by
    rw [hci]
    rfl
  have hcn := capInsert_nkn (absCap c) (ps.bv, idxs) dst σ ((), σ') hmem
  have hkc : KeepC σ σ' := keepC_of hcn (capInsert_nko (absCap c) _ _ σ _ hmem) (by
    rintro p (rfl | hp)
    · obtain ⟨cs, h, -⟩ := hX.rel.2.1.1.cnode ps rs hps
      exact ⟨rs, cs, h⟩
    · rw [Set.mem_singleton_iff.1 hp]
      obtain ⟨cs, h, -⟩ := hX.rel.2.1.1.cnode pd rd hpd
      exact ⟨rd, cs, h⟩)
  have hslot : ∀ n < tcbSlots, ∀ t, Z.th t = some .tcb → slotOf t n ≠ cslotAddr dst := by
    intro n hn t ht he
    have hI : IsSlotAt Z.th t n := Or.inr ⟨ht, hn⟩
    obtain ⟨p, i, hp, hp1, hp2⟩ := hDs.at
    obtain rfl : p = pd := P1.eq_of_bv hp1.symm
    have hne := IsSlotAt.apart hX.rel.1 hI hp (fun e => by
      obtain ⟨e, _⟩ := e
      subst t
      rw [hpd] at ht
      cases ht)
    rw [he, hp2] at hne
    omega
  have hkeep : ∀ n < tcbSlots, ∀ t, Z.th t = some .tcb →
      capAt (L.mem s') (slotOf t n) = capAt (L.mem s) (slotOf t n) := by
    intro n hn t ht
    rw [capAt_capV, capAt_capV, hcap _ ⟨t, n, Or.inr ⟨ht, hn⟩, rfl⟩ (hslot n hn t ht)]
  have hWd : P1.WritesIn st s s' (Sched.SlotWd Z.th) :=
    ⟨hw.1, hw.2.1, fun b hb hn => hw.2.2 b hb fun h => hn (Sched.slotSpan_wd hX.rel.1 hb h)⟩
  have hnotUt : ∀ p sb fi d, capV (L.mem s') (cslotAddr dst) ≠ .Untyped p sb fi d := by
    rw [hcd]
    exact hnu
  have hX1 := XTopAt.slotStep hX hWd hcn hkc hCR hFI hMO (hkeep 1 (by decide))
  obtain ⟨hC, Ac', Lst', R⟩ := B.insCs arI (absCap c) ps pd rs rd idxs idxd hps hpd hci hld hcap
    hnull hnotUt hw hFI hMO hTK (hkeep 3 (by decide)) hDL hDl hX1
  have hX1' : XTopAt (L := L) AR (Z.mv G' Z.vs) s' a σ' := hX1
  have hn0 := capV_of_capAt hnull
  have hZf : ∀ y, IsSlot Z.th y → ∀ p zt n, capV (L.mem s') y = .Zombie p zt n →
      ∃ y0, IsSlot Z.th y0 ∧ capV (L.mem s) y0 = .Zombie p zt n := by
    intro y hy p zt n h
    by_cases e : y = cslotAddr dst
    · subst y
      rw [hcd] at h
      exact (hnz p zt n h).elim
    · exact ⟨y, hy, (hcap y hy e).symm.trans h⟩
  obtain ⟨hL1, _⟩ := LiveDN.wstepXB B B.live hZ hX1' (fun p hp => R.jcov.dead p (B.zD p hp)) hcn.idle hw
    [(pd.bv, idxd)]
    (fun sl hsl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      subst hsl; exact ⟨pd, rd, rfl, hpd, hld, hDL⟩)
    (fun y hy hne => hcap y hy (hne (pd.bv, idxd) (List.mem_singleton_self _)))
    (fun sl h => by
      by_cases e : sl = (pd.bv, idxd)
      · exact Or.inr (by simp [e])
      · exact Or.inl (by rw [← capInsert_orig (absCap c) _ _ σ ((), σ') hmem sl e]; exact h))
    (fun sl hsl h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      subst hsl; exact (hnn (hcd.symm.trans h)).elim)
    hZf
    (fun y0 hy0 hn => by
      have e : y0 ≠ cslotAddr (pd.bv, idxd) := fun e => hn (by rw [e]; exact hn0)
      exact ⟨y0, hy0, by rw [hcap y0 hy0 e]; exact hn, by rw [hcap y0 hy0 e]⟩)
  have B' := B.cs_frame (hvn := B.vsShr (G' := G') hX1 hw.1 hVK
    (Vs.ArchShr.of_objCn hcn.2 (ostep_of_cnk hcn hkc).2.2)) hw.1 hX1 (KBack.of_keepC hkc) (IpcFrKeep.of_keepC hkc) (B.carry.of_keepC hkc)
    (devFrom_kept B.mdbL hX1.rel.2.1.2.2.1 B.ut (utKept_ins hcap hnotUt)) hC R hVT
    hL1 (fun p hp => B.zD p (ZTcb.of_zombies hZf hp))
  have hvtx : CnVtx Z.th (L.mem s) (L.mem s') := by
    refine ⟨id, fun _ h => h, fun _ _ _ _ h => h, fun y hy => ⟨y, hy, rfl⟩, ?_⟩
    intro y hy
    by_cases e : y = cslotAddr dst
    · subst y
      left
      change vkeyF (capV (L.mem s') (cslotAddr (pd.bv, idxd))) = vkeyF (capV (L.mem s) (cslotAddr (pd.bv, idxd)))
      rw [hcd, hV, capV_of_capAt hnull]
      rfl
    · exact Or.inl (by simp only [id_eq, hcap y hy e])
  have hept : EptSlotStep Z.th Z.th (L.mem s) (L.mem s') := by
    intro t ht
    exact Or.inr (Or.inr ⟨ht, hcap _ (isSlot_eptSlot ht) (by
      exact (cnode_slot_ne_tcb hX.rel.1 hpd hld ht 5 (by decide)).symm)⟩)
  exact ⟨Ac', Lst', J.ofCn B' hWd hvtx hM hept hcn⟩

end

section

open Fl4Proofs.P1 Fl4Proofs.P3.Vs

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st] {arI : machine.Arch A}
  {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
  {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
  {s s' : S} {a a' : A} {σ σ' : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
private theorem VmEptState.ioMaskS3
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {low high : U64} (hh : high.val < 65536) (hlh : low.val ≤ high.val)
    (hM : MaskPost (L := L) (L.ksb s) low high true s s') :
    ∃ Ac' Lst', VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s' a
      (ioMaskSt (BitVec.ofNat 16 low.val) (BitVec.ofNat 16 high.val) true σ) := by
  let τ := ioMaskSt (BitVec.ofNat 16 low.val) (BitVec.ofNat 16 high.val) true σ
  have B := J.1.1
  have hX := B.xtop
  have hf := B.kern.ksbFit
  have hSS := MaskPost.slotsSame hX.rel.1 B.ioLay hM
  have hO : KsStep σ τ := by constructor <;> rfl
  have hw : P1.WritesIn st s s' (IoBW (L.ksb s)) :=
    ⟨hM.1, hM.2.1, fun b hb hn => hM.2.2.1 b hb fun w hw e => hn ⟨w, hw, e⟩⟩
  have hwK := hw.mono fun _ hb => ioBW_ksW hf hb
  have hD := hX.rel.2.2.2.1
  have hIR := hX.fin.1.1.2.2.2.1
  have hIo := hX.fin.1.1.2.2.2.2.1
  have hAR := hX.fin.1.1.2.2.2.2.2.2
  have hD4 := DK4.of_mask hf B.kern.ksbAl hM
  have hIR' : IrqRel (L.mem s') (L.ksb s) τ := by
    refine ⟨fun i hi => ?_, hIR.node⟩
    have hv := irqStA_val hf hi
    rw [hM.2.2.1 _ (by unfold P1.Aligned; rw [hv]; have hAl := B.kern.ksbAl; omega) fun w hw e => by
      have := ioA_val hf hw
      rw [← e, hv] at this
      omega]
    exact hIR.st i hi
  have hX' : XTopAt (L := L) AR Z s' a τ :=
    XTopAt.ksStep hX B.ks hwK hO hIR' (IoRel.mask hIo hh hlh hM)
      (hD.frame (fun o ho => hD4.2 o ho) rfl rfl) hAR
  obtain ⟨Ac', Lst', B'⟩ := B.ofPostX hSS hwK hO hX'
  exact ⟨Ac', Lst', J.ofB B' hw (fun b hb => ioBW_oobj hf hb) (fun b hb => ioBW_nh hf hb)
    (B.vkeep_of hw fun _ hb => B.ksW_nv (ioBW_ksW hf hb)) rfl rfl⟩

set_option maxHeartbeats 5000000 in
private theorem VmEptState.ioIssueTraceS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {G' : MdbGhost}
    (h : IoIssueAt (L := L) Z.th Z.G s a σ s' a' σ' G')
    (hCR : CRel Z.th (L.mem s') σ' G') (hFI : FinInv Z.th (L.mem s') σ' G')
    (hMO : MdbOKV (L.ksb s) (L.mem s') G') (hsg : SpecGlob σ) :
    VEAnyX (L := L) arI AR s' a' σ' := by
  obtain ⟨rfl, ct, s1, σ1, low, high, s2, ps, pd, rs, rd, idxs, idxd, hct, hR, hst,
    hfl, hhl, hMask, hps, hpd, hld, hci, hcap, hnull, hF, hDL, hDl, hMS⟩ := h
  have B := J.1.1
  obtain ⟨_, x, hk, hr⟩ := B.curRunnable hni hct
  obtain ⟨sR, σR, hstR, _, hRR, _, _, _, BR, F⟩ := B.restartRunJ hct hk hr
  have eS := ok_inj (hRR.symm.trans hR)
  have eT := (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (congrArg Prod.fst (hstR.symm.trans hst)))).2
  subst sR
  cases eT
  have J1 := J.ofNat (V' := Z.vs) BR F
  have hfZ1 := F.ss
  obtain ⟨_, _, J2⟩ := J1.ioMaskS3 hhl hfl hMask
  have B2 := J2.1.1
  have hSS := MaskPost.slotsSame BR.xtop.rel.1 BR.ioLay hMask
  have hZ2 := (B.zNoBlk hsg).of_same (hfZ1.trans hSS) (hMask.1.trans F.fw.1)
  have hS : IsSlot Z.th (cslotAddr (pd.bv, idxd)) :=
    (show AbsSlot Z.th (pd.bv, idxd) from ⟨pd, rfl, Or.inl (by rw [hld]; exact hpd)⟩).isSlot
  have hCap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pd.bv, idxd) →
      capV (L.mem s') y = capV (L.mem s2) y := fun y hy hne => by rw [hcap y hy, if_neg hne]
  have hd : capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .IoPort low high 0#u64 := by
    rw [hcap _ hS, if_pos rfl]
  have hw : P1.WritesIn st s2 s' (InSlot Z.th) := by
    refine ⟨hF.1, hF.2.1, fun b hb hn => hF.2.2 b hb fun ⟨x, k, hx, hk, e⟩ => hn ⟨x, hx, ?_⟩⟩
    have hf := hx.fit B2.xtop.rel.1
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
  have hMA : MdbStep (L.mem s2) Z.G (L.mem s') G' := hMS
  have hMO2 : MdbOKV (L.ksb s2) (L.mem s') G' := by
    rw [hMask.1, F.fw.1]
    exact hMO
  obtain ⟨_, _, J'⟩ := VmEptState.insertIssuedS3 arI J2 hZ2 hps hpd hld hci hCap hd hnull
    (by rintro _ _ _ _ h; cases h) (by intro h; cases h) (by rintro _ _ _ h; cases h)
    hw hCR hFI hMO2 hTK hDL hDl hMA hVT hVK rfl
  exact J'.anyX arI

set_option maxHeartbeats 6000000 in
/-- The actual I/O-port-control lookup and the new cap's single destination.
[J] SpecGlob and the spec's per-cap I/O-port bitmap agreement hold at dispatch. -/
theorem VmEptState.selectedIoPortControlS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hsg : SpecGlob σ) (hPorts : SpecIoPorts σ)
    {ct cptr len buf lbl : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl .IoPortControl ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) .IoPortControl blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .IoPortControl exs buffer) s res ⦄ := by
  let words : List U64 := args.map fun w => ⟨w⟩
  have hw : words.map UScalar.bv = args := by
    simp [words, List.map_map, Function.comp_def]
  let d := Fl4Spec.decodeIoportControlInvocation (Z := Unit) lbl.bv args sl .ioPortControlCap (exs.map Prod.fst)
  have hdec : specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .IoPortControl exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec d)) := rfl
  rw [syscall.decode_invocation, q.current, bind_ok, hdec]
  have B := J.1.1
  have X0 := B.xtop
  have hIo := X0.fin.1.1.2.2.2.2.1
  have hPA := ioPortsAlloc_of_spec X0.rel.2.1.1 X0.rel.2.1.2.2.1 hIo hPorts
  obtain ⟨hcur, _, _⟩ := B.curEq q.current
  have ht := (X0.curTcb hcur).1
  have hact : ∀ w : U64, w.val < 1024 → L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ≠ ioA (L.ksb s) w := by
    intro w hw' e
    have ev := congrArg UScalar.val e
    rw [Sched.nodeAt_val' B.kern.nodeFit (by rw [P1.act_val]; decide), P1.act_val,
      ioA_val B.kern.ksbFit hw'] at ev
    omega
  have h : ioport.decode_control st arI s a lbl len (cslotAddr sl) buf ex ⦃ res =>
      IoCPostTrace (L := L) arI Z.th Z.G (L.ksb s) σ d s a res ⦄ := by
    by_cases h63 : lbl.val = 63
    · have he : lbl = fl4_abi.label.X86IOPortControlIssue := UScalar.eq_of_val_eq (h63.trans lbl_ioctl_val.symm)
      obtain ⟨ps, hps, hpt⟩ := q.slot
      obtain ⟨x, idxs⟩ := sl
      dsimp only at hps hpt
      subst x
      have hi := ioport_control_refines_trace arI Z.th X0.rel.1 s a σ Z.G X0.rel.2.1 B.ioLay hIo hPA
        X0.rel.2.2.1 X0.rel.2.2.2.2.1 lbl.bv ((ioControl_label lbl).1 h63)
        len buf ct q.current words q.length q.words hcur ht B.kern.act hact ex _ (exAt_idx0 ex)
        (exs.map Prod.fst) (ExtraOK.rel1 X0.rel.1 q.extra) hpt rfl q.capAt .ioPortControlCap
      rw [← he, hw] at hi
      exact hi
    · exact ioport_control_other_trace arI Z.th Z.G s a σ lbl h63 lbl.bv
        (fun h => h63 ((ioControl_label lbl).2 h)) len (cslotAddr sl) buf ex args sl
        .ioPortControlCap (exs.map Prod.fst)
  refine WP.spec_mono h ?_
  rintro ⟨res, s1, a1⟩ hP
  cases res with
  | Err e =>
    obtain ⟨rfl, ⟨e', hd, hE⟩, rfl⟩ := hP
    exact Or.inl ⟨e, rfl, rfl, ⟨e', run_liftME_err (run_liftME_err (run_liftME_err hd)), hE⟩, J.anyX arI⟩
  | Ok u =>
    cases u
    obtain ⟨i, hd, σ1, hs, σ', G', hp, hr, _, hf, _, hm, _, _, htr⟩ := hP
    exact Or.inr ⟨.base (.invokeArchObject (.spec i)), DecOut.of_eq
      (run_liftME_ok (run_liftME_ok (run_liftME_ok hd))), σ1, hs,
      (.ok [], σ'), hp, Or.inl ⟨rfl, rfl, J.ioIssueTraceS3 hni htr hr hf hm hsg⟩⟩

end

end
end Fl4Proofs.P3

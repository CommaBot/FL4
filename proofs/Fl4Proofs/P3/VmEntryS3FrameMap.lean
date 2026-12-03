/-
Native Frame PageMap and PageUnmap at a VM entry. The selected slot comes from the invocation lookup;
the native walk's actual write footprint and the guest objects' preservation give the VM relation
after the caller's restart (`VmEptState.nativeSlotLift`). The decode/perform proof is split per
label, per frame size and per outcome so each declaration elaborates within the default-scale budget.
[P] Native VSpace architecture refinement. No existing statement changed.
-/
import Fl4Proofs.P3.VmEntryS3FrameBatch
import Fl4Proofs.P3.FrontEndLabel
import Fl4Proofs.P3.XTopJointVsMap

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched Fl4Proofs.P1

noncomputable section
section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 4000000 in
/-- Lift the exact native frame delta after the caller's restart. -/
private theorem VmEptState.nativeFramePost [Fl4Proofs.P1.PlainStore st]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt d m ep asid va))
    (hn : NativeCap (.Frame p sz rt d m ep asid va))
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (hX' : XTopAt (L := L) AR Z s' a' σ')
    (hW0 : P1.WritesIn st s s' (VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s))
    (hSF : SlotFoot Z.th (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)))
    (hLike : VsLike (capV (L.mem s') (cslotAddr (pc.bv, idx))) (.Frame p sz rt d m ep asid va))
    (hK : KFoot σ σ') (hMap : ∃ iv, MapSpec σ iv σ')
    (hLeaf : MapLeafF (L.mem s) (L.mem s') (cslotAddr (pc.bv, idx)) (.Frame p sz rt d m ep asid va) σ σ' ∨
      UnmapLeafF (L.mem s') (cslotAddr (pc.bv, idx)) (.Frame p sz rt d m ep asid va) σ σ') :
    ∃ Lst', VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D s' a' σ' := by
  have B := J.1.1
  set x := cslotAddr (pc.bv, idx) with hxdef
  obtain ⟨s1, σ1, Lst1, hs1, hst1, J1⟩ := VmEptState.restart (arI := arI) J hni
  have B1 := J1.1.1
  have Cv1 := J1.1.2
  have C1 := J1.2
  have hct := P1.cur_thread_ok (L := L) s
  obtain ⟨hcur, xct, hkt, -⟩ := B.curRunnable hni hct
  have htcb : Z.th (L.curW s) = some .tcb := (B.xtop.curTcb hcur).1
  have e1 : σ1 = stsAct (updK σ (L.curW s).bv (.tcb { xct with tcbState := .restart })) (L.curW s).bv := by
    have hst := hst1
    rw [hcur, Notif.setThreadState_eq .restart hkt] at hst
    have := congrArg (fun q => ((), σ1) ∈ q.1) hst
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at this
    exact of_eq_true this
  have hk1 : ∀ o, o ≠ (L.curW s).bv → σ1.kheap o = σ.kheap o := by
    intro o ho
    rw [e1, stsAct_kheap]
    simp [updK, ho]
  have hct1 : σ1.kheap (L.curW s).bv = some (.tcb { xct with tcbState := .restart }) := by
    rw [e1, stsAct_kheap]
    simp [updK]
  have har1 : σ1.archState = σ.archState := by rw [e1]; unfold stsAct; split <;> rfl
  have F : VsSFr σ1 σ' := vsSFr_of_post hst1 (Or.inl (hMap.imp fun _ h => Or.inl h))
  have harch : ∀ o ao, VmGuestArch ao →
      (σ1.kheap o = some (.archObj ao) ↔ σ'.kheap o = some (.archObj ao)) := by
    intro o ao ho
    by_cases e : o = (L.curW s).bv
    · rw [e, hct1]
      constructor
      · intro h; cases h
      · intro h
        have hk := (hLeaf.elim (fun h => fbNativeMapObject B.xtop hK h hX' _ _ ho)
          (fun h => fbNativeUnmapObject hK h.2.2 _ _ ho)).mpr h
        rw [hkt] at hk
        cases hk
    · rw [hk1 _ e]
      exact hLeaf.elim (fun h => fbNativeMapObject B.xtop hK h hX' _ _ ho)
        (fun h => fbNativeUnmapObject hK h.2.2 _ _ ho)
  have hat : σ'.archState.x64AsidTable = σ1.archState.x64AsidTable := by
    rw [har1]
    exact hLeaf.elim (fun h => h.2.2.1) (fun h => h.2.2.1)
  -- 2. FL4's writes after the restart (`JAtZ.vsPostJ`'s pins)
  have hP := B.xtop.rel.1
  have hact := B.kern.act
  have hF2 : Frame2 (L := L) s s1 (P1.stA (L.curW s)) (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    have h := set_thread_state_frame (L := L) s (L.curW s) sched.TS_RESTART (stA_al hP htcb) hact.1
    rw [hs1, WP.spec_ok] at h; exact h
  have hSS1 : SlotsSame Z.th (L.mem s) (L.mem s1) := by
    have h := set_thread_state_slots (L := L) Z.th hP s (L.curW s) sched.TS_RESTART htcb hact
    rw [hs1, WP.spec_ok] at h; exact h
  have hkc1 : L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s := by
    have h := set_thread_state_cases (L := L) s (L.curW s) sched.TS_RESTART
    rw [hs1, WP.spec_ok] at h
    rcases h with rfl | rfl <;> simp
  have hks' : L.ksb s' = L.ksb s := hW0.1
  have pinS : ∀ t, Z.th t = some .tcb → L.mem s' (P1.stA t) = L.mem s1 (P1.stA t) := by
    intro t ht
    have htT := B.thT t ht
    obtain ⟨y1, hy1, hR1⟩ := B1.xtop.ipc.tcb t htT
    obtain ⟨y, hky, hRy⟩ := hX'.ipc.tcb t htT
    obtain ⟨y', hy', hc⟩ := F.tcbF hy1
    rw [hky] at hy'; cases hy'
    have h1 : (L.mem s' (tStA t)).val = (L.mem s1 (tStA t)).val := by rw [hRy.st, hR1.st, hc.st]
    rw [stA_tStA]; exact UScalar.eq_of_val_eq h1
  have pinA : L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) =
      L.mem s1 (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    have a1 := B1.xtop.fin.1.1.1.act
    have a2 := hX'.fin.1.1.1.act
    rw [F.act] at a2
    have e := Sched.ActRel.det a2 a1
    obtain ⟨Q, R, hc, -⟩ := B.xtop.fin.1.1.1.lists
    unfold nodeW at e
    rw [P1.nodeAt_of_ksb hks', P1.nodeAt_of_ksb hkc1.1, ← hc.cur] at e
    exact e
  have hSlot : ∀ y, IsSlot Z.th y → L.mem s' (wordOf y 16#u64) = L.mem s1 (wordOf y 16#u64) ∧
      L.mem s' (wordOf y 24#u64) = L.mem s1 (wordOf y 24#u64) ∧
      (y ≠ x → L.mem s' y = L.mem s1 y ∧ L.mem s' (wordOf y 8#u64) = L.mem s1 (wordOf y 8#u64)) := by
    intro y hy
    obtain ⟨a0, a8, a16, a24⟩ := hSS1 y hy
    obtain ⟨b16, b24, bx⟩ := hSF y hy
    exact ⟨by rw [b16, a16], by rw [b24, a24], fun hne => ⟨by rw [(bx hne).1, a0], by rw [(bx hne).2, a8]⟩⟩
  have hW : P1.WritesIn st s1 s' (VsXW Z (L.ksb s1) x) := by
    refine ⟨hks'.trans hkc1.1.symm, hW0.2.1.trans hkc1.2.symm, fun b hb hn => ?_⟩
    have hslw : ∀ y, IsSlot Z.th y → ∀ k : U64, Off k → b = wordOf y k → L.mem s' b = L.mem s1 b := by
      intro y hy k hk e
      subst e
      obtain ⟨h16, h24, hne⟩ := hSlot y hy
      rcases hk with rfl | rfl | rfl | rfl
      · by_cases ex : y = x
        · exact (hn (Or.inr (Or.inl (by rw [wordOf_zero, ex])))).elim
        · rw [wordOf_zero]; exact (hne ex).1
      · by_cases ex : y = x
        · exact (hn (Or.inr (Or.inr (by rw [ex])))).elim
        · exact (hne ex).2
      · exact h16
      · exact h24
    by_cases hb0 : VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s b
    · rcases hb0 with ⟨y, hy, e | e⟩ | ⟨y, k, hy, hk, e⟩ | hpt | hvw | ⟨t, ht, e⟩ | e
      · exact hslw y hy 0#u64 (Or.inl rfl) (by rw [wordOf_zero]; exact e)
      · exact hslw y hy 8#u64 (Or.inr (Or.inl rfl)) e
      · exact hslw y hy k hk e
      · exact (hn (Or.inl (Or.inl hpt))).elim
      · exact (hn (Or.inl (Or.inr (by rw [hkc1.1]; exact hvw)))).elim
      · subst e; exact pinS t ht
      · subst e; exact pinA
    · have e0 : L.mem s' b = L.mem s b := hW0.2.2 b hb hb0
      have e1 : L.mem s1 b = L.mem s b := hF2 b hb (fun e => hb0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨L.curW s, htcb, UScalar.eq_of_val_eq e⟩)))))) (fun e => hb0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (UScalar.eq_of_val_eq e)))))))
      rw [e0, e1]
  have hcv0 : capV (L.mem s) x = .Frame p sz rt d m ep asid va := capV_of_capAt hc
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hxs : IsSlot Z.th x := hA.isSlot
  have hc1 : capAt (L.mem s1) x = ok (.Frame p sz rt d m ep asid va) := by
    rw [capAt_capV, hSS1.capV hxs, hcv0]
  have hvn : Z.vx = ∅ → VsNamed Z.th (L.mem s') (L.ksb s') := fun hvx => by
    have hR' : VsRel Z.P (L.mem s') (L.ksb s) σ' := by rw [← hks']; exact hX'.fin.2.1
    rw [hks']
    exact hLeaf.elim
      (fun h => (B.carry.vsNamed hvx).ofMapLeafF B.vsc B.xtop.fin.2.1 B.xtop.fin.2.2.1
        B.xtop.fin.2.2.2.1 hR' hX'.fin.2.2.1 hcv0 hSF h)
      (fun h => (B.carry.vsNamed hvx).ofUnmapLeafF B.vsc B.xtop.fin.2.1 B.xtop.fin.2.2.1
        B.xtop.fin.2.2.2.1 hR' hX'.fin.2.2.1 hcv0 hSF h)
  have hpostF : IsFrameC (capV (L.mem s') x) := hLeaf.elim (fun h => h.2.1) (fun h => h.2.1)
  obtain ⟨J', -⟩ := J1.nativeSlotLift hpc hidx hc1 hn hX' F hW (fun y hy => hSlot y hy) hLike hpostF hvn harch hat
  exact ⟨Lst1, J'⟩

/-- On an unmapped frame the native Map or Unmap does not read the EPT
selection bit. The source slot still holds the actual, selected cap. -/
theorem nativeFrameUnmappedDecodeEq
    (lbl len slot buf p rt asid va : U64) (sz : capability.FrameSize) (d call : Bool)
    (ex : Array obj.Slot 3#usize)
    (hl : lbl = fl4_abi.label.X86PageMap ∨ lbl = fl4_abi.label.X86PageUnmap) :
    vspace.decode_frame st arI s a lbl len slot (.Frame p sz rt d false true asid va) call buf ex =
    vspace.decode_frame st arI s a lbl len slot (.Frame p sz rt d false false asid va) call buf ex := by
  rcases hl with rfl | rfl
  · have hne : fl4_abi.label.X86PageMap ≠ fl4_abi.label.X86PageMapEPT := by
      unfold fl4_abi.label.X86PageMap fl4_abi.label.X86PageMapEPT; decide
    simp only [vspace.decode_frame, vspace.as_frame, bind_ok, hne, ↓reduceIte,
      Bool.false_eq_true, Bool.false_and] <;> rfl
  · have hne : fl4_abi.label.X86PageUnmap ≠ fl4_abi.label.X86PageMapEPT := by
      unfold fl4_abi.label.X86PageUnmap fl4_abi.label.X86PageMapEPT; decide
    have hnm : fl4_abi.label.X86PageUnmap ≠ fl4_abi.label.X86PageMap := by
      unfold fl4_abi.label.X86PageUnmap fl4_abi.label.X86PageMap; decide
    simp only [vspace.decode_frame, vspace.as_frame, bind_ok, hne, hnm, ↓reduceIte,
      Bool.false_eq_true, Bool.false_and] <;> rfl

/-- Presentation of the concrete cap stored in the invoked slot.
The native decoder's `frameCapOf` projects away the EPT selection bit. -/
private def observedFrame (f : vspace.FrameCap) : capability.Cap :=
  .Frame f.ptr f.size f.rights f.is_device f.mapped f.is_ept f.asid f.vaddr

private theorem observedFrame_like (f : vspace.FrameCap) (hn : NativeCap (observedFrame f)) :
    VsLike (frameCapOf f) (observedFrame f) := by
  obtain ⟨p, sz, rt, d, m, ep, asid, va⟩ := f
  cases m <;> cases ep <;> first
    | exact False.elim (hn ⟨rfl, rfl⟩)
    | exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ h => h⟩

private theorem nativeFrameLike_trans {c c' c'' : capability.Cap}
    (h1 : VsLike c c') (h2 : VsLike c' c'') : VsLike c c'' :=
  ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.1.trans h2.1.2.1, h1.1.2.2.1.trans h2.1.2.2.1,
    h1.1.2.2.2.trans h2.1.2.2.2⟩, fun P L4 L3 L2 L1 h => h1.2 P L4 L3 L2 L1 (h2.2 P L4 L3 L2 L1 h)⟩

/- Reuse the native unmap for a plain frame. The remaining case has an
   unmapped frame whose stored EPT bit is set, so only the cap write runs. -/
set_option maxHeartbeats 8000000 in
private theorem observed_frame_unmap_rel [Fl4Proofs.P1.PlainStore st] {A : Type} {ar : machine.Arch A} {th : TypedHeap} {P L4 L3 L2 L1 : Set U64}
    {SR : S → A → Fl4Spec.State Unit → Prop} (hH : VsFrameUnmapHyps st A ar th P L4 L3 L2 L1 SR)
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (hPl : Placed th) (hVP : VsPlaced P (L.ksb s))
    (hD : VsSlotsDisj th P (L.ksb s)) (hPP : PtPlaced L4 L3 L2 L1)
    (hPS : ∀ b, PtWAll L4 L3 L2 L1 b → ¬ SlotW th b) (hPV : ∀ b, PtWAll L4 L3 L2 L1 b → ¬ VsWrite P (L.ksb s) b)
    (hPI : PoolsIn P L4 (L.mem s)) (hPO : ∀ b, PtWAll L4 L3 L2 L1 b → OutsideObjects th b)
    (hSt : StateRel th (L.mem s) σ) (hSV : SlotsValid th (L.mem s)) (hR : VsRel P (L.mem s) (L.ksb s) σ)
    (hPt : PtRel L4 L3 L2 L1 (L.mem s) σ) (hS : SR s a σ)
    (ct : U64) (hct : sched.cur_thread st s = ok ct) (hcur : ct.bv = σ.curThread)
    {xct : Fl4Spec.Tcb} (hkt : σ.kheap σ.curThread = some (.tcb xct))
    (hrun : Fl4Spec.runnable xct.tcbState = true)
    (htcb : th ct = some .tcb) (hact : OutsideObjects th (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    (f : vspace.FrameCap) (hn : NativeCap (observedFrame f)) (hfw : CapWf (observedFrame f)) (hfe : EncWf (observedFrame f))
    (hfm : f.mapped = true → f.asid ≠ 0#u64) (hfu : f.mapped = true → Vs.UserV f.vaddr)
    {pc : U64} {r : Nat} (hpc : th pc = some (.cnode r)) {idx : List Bool} (hidx : idx.length = r)
    (hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (observedFrame f))
    {slbl : Fl4Spec.Data} (hl : Fl4Spec.invocationType slbl = .archInvocationLabel .x64PageUnmap)
    (length buf : U64) (call : Bool) (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data)
    (xs : Fl4Spec.CapRef) (vcs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) :
    vspace.decode_frame st ar s a fl4_abi.label.X86PageUnmap length (cslotAddr (pc.bv, idx)) (observedFrame f) call buf ex
      ⦃ res => res.1 = .Ok () ∧ ∃ iv σ',
        ExceptT.run (Fl4Spec.archDecodeInvocation (Z := Unit) slbl args xs (pc.bv, idx) (frameACapG f) vcs) σ =
          ({(.ok iv, σ)}, False) ∧
        MapSpec σ iv σ' ∧ UR st th P L4 L3 L2 L1 SR res.2.1 res.2.2 σ' ∧
        SlotFoot th (L.mem s) (L.mem res.2.1) (cslotAddr (pc.bv, idx)) ∧
        VsLike (capV (L.mem res.2.1) (cslotAddr (pc.bv, idx))) (observedFrame f) ∧ KFoot σ σ' ∧
        UnmapLeafF (L.mem res.2.1) (cslotAddr (pc.bv, idx)) (observedFrame f) σ σ' ⦄ := by
  obtain ⟨ptr, sz, rt, dev, mp, ep, fa, fv⟩ := f
  cases ep
  · exact frame_unmap_rel hH s a σ hPl hVP hD hPP hPS hPV hPI hPO hSt hSV hR hPt hS
      ct hct hcur hkt hrun htcb hact ⟨ptr, sz, rt, dev, mp, false, fa, fv⟩
      hfw hfe hfm hfu hpc hidx hcx hl length buf call ex args xs vcs
  · have em : mp = false := by
      cases mp
      · rfl
      · exact (hn ⟨rfl, rfl⟩).elim
    subst mp
    rw [show Fl4Spec.archDecodeInvocation (Z := Unit) slbl args xs (pc.bv, idx)
        (frameACapG ⟨ptr, sz, rt, dev, false, true, fa, fv⟩) vcs =
      Fl4Spec.decodePageInvocation slbl args (pc.bv, idx) (frameACapG ⟨ptr, sz, rt, dev, false, true, fa, fv⟩) vcs from rfl]
    unfold frameACapG
    dsimp only
    simp only [observedFrame]
    rw [decodeUnmap_eq hl, nativeFrameUnmappedDecodeEq fl4_abi.label.X86PageUnmap length
      (cslotAddr (pc.bv, idx)) buf ptr rt fa fv sz dev call ex (Or.inr rfl)]
    unfold vspace.decode_frame
    have hne : ¬ fl4_abi.label.X86PageUnmap = fl4_abi.label.X86PageMap := by
      unfold fl4_abi.label.X86PageUnmap fl4_abi.label.X86PageMap; decide
    have hneEpt : ¬ fl4_abi.label.X86PageUnmap = fl4_abi.label.X86PageMapEPT := by
      unfold fl4_abi.label.X86PageUnmap fl4_abi.label.X86PageMapEPT; decide
    simp only [observedFrame, vspace.as_frame, bind_ok, hne, hneEpt, ↓reduceIte]
    have hfcv : CapValid th (observedFrame ⟨ptr, sz, rt, dev, false, true, fa, fv⟩) :=
      hSV.cnode pc r hpc (blVal 0 idx) (hidx ▸ blVal_lt idx) _ (by rw [show slotAddr pc.bv (BitVec.ofNat 64 (blVal 0 idx)) = cslotAddr (pc.bv, idx) from (slotAddr_ofBl pc idx).symm]; exact hcx)
    obtain ⟨cs, hkc, hwf, hsl⟩ := hSt.cnode pc r hpc
    have hcs : cs idx = some (.archObjectCap (.pageCap dev ptr.bv (vmRightsOf rt) (if false then .vmVSpaceMap else .vmNoMap)
        (frameSizeOf sz) (if false then some (fa.bv, fv.bv) else none))) := by
      obtain ⟨c, ac, hc, hac, hca⟩ := hsl idx hidx
      have : c = .Frame ptr sz rt dev false true fa fv := by
        have h2 : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok c := hc
        rw [hcx] at h2; exact (by simpa [observedFrame] using h2 : capability.Cap.Frame ptr sz rt dev false true fa fv = c).symm
      subst this
      rw [hac, ← hca.2]
      rfl
    rw [hct]
    apply ok_bind_spec
    have hkt' : σ.kheap ct.bv = some (.tcb xct) := by rw [hcur]; exact hkt
    refine WP.spec_bind (WP.spec_and (hH.restart s a σ ct xct hSt hSV hR hPt hS hcur hkt' htcb hact hrun hPI)
      (set_thread_state_slots th hPl s ct sched.TS_RESTART htcb hact)) ?_
    rintro s1 ⟨⟨hSt1, hSV1, hR1, hPt1, hS1, hk1, hPI1⟩, hSS1⟩
    set σ1 := stsAct (updK σ ct.bv (.tcb { xct with tcbState := .restart })) ct.bv with hσ1
    have hpct : pc.bv ≠ ct.bv := kheap_ne hkc hkt' (fun _ h1 h2 => by subst h1; cases h2)
    have hkc1 : σ1.kheap pc.bv = some (.cnode r cs) := by
      rw [hσ1, stsAct_kheap]; simp [updK, hpct, hkc]
    have hxs : IsSlotAt th pc (blVal 0 idx) := Or.inl ⟨r, hpc, hidx ▸ blVal_lt idx⟩
    have hx0 : cslotAddr (pc.bv, idx) = slotOf pc (blVal 0 idx) := slotAddr_ofBl pc idx
    set nc : Fl4Spec.Cap := .archObjectCap (.pageCap dev ptr.bv (vmRightsOf rt) .vmNoMap (frameSizeOf sz) none) with hnc
    have hca : CapRel (.Frame ptr sz rt dev false false 0#u64 0#u64) nc := ⟨hfw, rfl⟩
    have hew : EncWf (.Frame ptr sz rt dev false false 0#u64 0#u64) := ⟨hfe.1, hfe.2.1, by decide, by decide⟩
    have hxsl : IsSlot th (cslotAddr (pc.bv, idx)) :=
      (show AbsSlot th (pc.bv, idx) from ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩).isSlot
    -- the final `set_cap`, from a state `s4`/`σ4` with the CNode unchanged
    have fin_cap : ∀ (s4 : S) (a4 : A) (σ4 : Fl4Spec.State Unit), UR st th P L4 L3 L2 L1 SR s4 a4 σ4 →
        σ4.kheap pc.bv = some (.cnode r cs) → L.ksb s4 = L.ksb s →
        obj.Slot.set_cap st (cslotAddr (pc.bv, idx)) s4 (.Frame ptr sz rt dev false false 0#u64 0#u64) ⦃ s5 =>
          UR st th P L4 L3 L2 L1 SR s5 a4 (setCnodeSlot σ4 pc.bv r cs idx nc) ∧
          SlotFoot th (L.mem s4) (L.mem s5) (cslotAddr (pc.bv, idx)) ∧
          capV (L.mem s5) (cslotAddr (pc.bv, idx)) = .Frame ptr sz rt dev false false 0#u64 0#u64 ⦄ := by
      rintro s4 a4 σ4 ⟨hS4, hSt4, hSV4, hR4, hPt4⟩ hkc4 hks4
      refine WP.spec_mono (WP.spec_and (set_cap_refines th s4 σ4 hSt4 hSV4 hPl hpc hidx _ _ hca (by exact hfcv) hew)
        (WP.spec_and (set_cap_spec (L := L) _ s4 _) (set_cap_foot hPl hxsl s4 _ hew))) ?_
      rintro s5 ⟨⟨σ5, hsc, hSt5, hSV5, -, -, -, hfr5⟩, hs5, hF5, hcv5⟩
      have hσ5 : σ5 = setCnodeSlot σ4 pc.bv r cs idx nc := by
        rw [setCap_cnode nc hkc4 hwf hidx] at hsc
        have := congrArg Prod.fst hsc
        simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at this
        exact this.symm
      subst hσ5
      have hks5 : L.ksb s5 = L.ksb s4 := by rw [hs5]; simp
      have hfrV : ∀ b, VsWrite P (L.ksb s) b → L.mem s5 b = L.mem s4 b := by
        intro b hb
        obtain ⟨h1, h2⟩ := ne_slot_words hPl hxs (hD b hb)
        exact hfr5 b (hb.aligned hVP) (by rw [hx0]; exact h1) (by rw [hx0]; exact h2)
      have hpools : ∀ q ∈ P, (setCnodeSlot σ4 pc.bv r cs idx nc).kheap q.bv = σ4.kheap q.bv := by
        intro q hq
        obtain ⟨g, hg, -⟩ := hR4.pool q hq
        have : q.bv ≠ pc.bv := kheap_ne hg hkc4 (fun _ h1 h2 => by subst h1; cases h2)
        simp [setCnodeSlot, this]
      have hWs : WritesIn st s4 s5 (SlotW th) := by
        refine ⟨by rw [hs5]; simp, by rw [hs5]; simp, fun b hb hn => ?_⟩
        obtain ⟨h1, h2⟩ := ne_slot_words hPl hxs hn
        exact hfr5 b hb (by rw [hx0]; exact h1) (by rw [hx0]; exact h2)
      refine ⟨⟨hH.capStable _ _ a4 _ _ hS4 hWs ⟨pc.bv, r, cs, idx, nc, hkc4, rfl⟩, hSt5, hSV5, ?_, ?_⟩, hF5, hcv5⟩
      · rw [hks5]; rw [hks4] at hR4 ⊢
        exact hR4.frame hfrV rfl hpools
      · refine hPt4.frame (fun b hb => ?_) (fun q hq => ?_)
        · obtain ⟨h1, h2⟩ := ne_slot_words hPl hxs (hPS b hb)
          exact hfr5 b (hb.aligned hPP) (by rw [hx0]; exact h1) (by rw [hx0]; exact h2)
        · obtain ⟨ao, hao⟩ := hPt4.arch hq
          have : q.bv ≠ pc.bv := kheap_ne hao hkc4 (fun _ h1 h2 => by subst h1; cases h2)
          simp [setCnodeSlot, this]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hcs ⊢
    refine WP.spec_bind (fin_cap s1 a σ1 ⟨hS1, hSt1, hSV1, hR1, hPt1⟩ hkc1 hk1) ?_
    rintro s5 ⟨hU5, hF5, hcv5⟩
    rw [setCnodeSlot_self hkc1 hcs] at hU5
    have hLike : VsLike (capV (L.mem s5) (cslotAddr (pc.bv, idx)))
        (.Frame ptr sz rt dev false true fa fv) := by
      rw [hcv5]
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      intro P' L4' L3' L2' L1' h
      simp only [VCapOK] at h ⊢
      refine ⟨?_, h.2.1, ?_⟩
      · intro e
        cases e
      · intro e
        cases e
    refine (WP.spec_ok _).2 ⟨rfl, _, σ1, rfl, ?_, hU5, (SlotFoot.of_same hSS1 _).trans hF5, hLike, KFoot.sts hkt' _,
      ⟨True.intro, by rw [hcv5]; exact True.intro, ArchShr.of_keep (sts_keep hkt' _).1 (sts_keep hkt' _).2⟩⟩
    unfold MapSpec
    dsimp only
    rw [← hcur, nd_bind_one (Notif.setThreadState_eq .restart hkt'), performUnmap_none]
    exact ⟨rfl, id⟩


set_option maxHeartbeats 4000000 in
/-- The VM decode of a native Frame cap at PageMap / PageUnmap is the ported arch decode. -/
private theorem nativeFrameSpecDec {lbl : U64}
    (hl : lbl = fl4_abi.label.X86PageMap ∨ lbl = fl4_abi.label.X86PageUnmap)
    (fp : Bool) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    {p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    (hn : NativeCap (.Frame p sz rt d m ep asid va))
    (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) :
    specDecV fp lbl.bv args ci sl (.Frame p sz rt d m ep asid va) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec
            (Fl4Spec.archDecodeInvocation (Z := Unit) lbl.bv args ci sl
              (frameACapG ⟨p, sz, rt, d, m, ep, asid, va⟩) exs))) := by
  have hne : lbl ≠ fl4_abi.label.X86PageMapEPT := by
    rcases hl with rfl | rfl
    · unfold fl4_abi.label.X86PageMap fl4_abi.label.X86PageMapEPT; decide
    · unfold fl4_abi.label.X86PageUnmap fl4_abi.label.X86PageMapEPT; decide
  have hlbl := frame_label lbl hne
  have hds : Fl4Spec.dataToNat lbl.bv ≠ Fl4Spec.fl4DeriveSubframeLabel := by
    intro he
    have hd := hlbl.ds he
    rcases hl with hm | hu
    · exact (show fl4_abi.label.X86PageMap ≠ fl4_abi.label.X86PageDeriveSubframe by
        unfold fl4_abi.label.X86PageMap fl4_abi.label.X86PageDeriveSubframe; decide) (hm.symm.trans hd)
    · exact (show fl4_abi.label.X86PageUnmap ≠ fl4_abi.label.X86PageDeriveSubframe by
        unfold fl4_abi.label.X86PageUnmap fl4_abi.label.X86PageDeriveSubframe; decide) (hu.symm.trans hd)
  have hta : Fl4Spec.dataToNat lbl.bv ≠ Fl4Spec.fl4TestAndClearLabel := by
    intro he
    have hd := hlbl.tac he
    rcases hl with hm | hu
    · exact (show fl4_abi.label.X86PageMap ≠ fl4_abi.label.X86PageTestAndClearAccessed by
        unfold fl4_abi.label.X86PageMap fl4_abi.label.X86PageTestAndClearAccessed; decide) (hm.symm.trans hd)
    · exact (show fl4_abi.label.X86PageUnmap ≠ fl4_abi.label.X86PageTestAndClearAccessed by
        unfold fl4_abi.label.X86PageUnmap fl4_abi.label.X86PageTestAndClearAccessed; decide) (hu.symm.trans hd)
  have hept : Fl4Spec.dataToNat lbl.bv ≠ Fl4Spec.fl4PageMapEptLabel := by
    rcases hl with rfl | rfl
    · rw [dataToNat_bv]; unfold fl4_abi.label.X86PageMap Fl4Spec.fl4PageMapEptLabel; decide
    · rw [dataToNat_bv]; unfold fl4_abi.label.X86PageUnmap Fl4Spec.fl4PageMapEptLabel; decide
  cases m <;> cases ep <;> first
    | exact False.elim (hn ⟨rfl, rfl⟩)
    | simp only [specDecV, absCap, Fl4Spec.fl4DecodeInvocationV,
        Fl4Spec.fl4DecodeInvocation, Fl4Spec.fl4ArchDecodeInvocation, hds, hta, hept,
        frameACapG, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and]

/-- The footprint relation the native frame walks run under at a VM entry. -/
private abbrev NFSR (st : machine.Store S) [L : P1.LawfulStore st] (AR : A → Fl4Spec.Cr3 → Prop)
    (Z : XSets) (s : S) : S → A → Fl4Spec.State Unit → Prop :=
  FootSR st (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR)
    s (VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s)

set_option maxHeartbeats 4000000 in
/-- A successful native frame Map / Unmap walk: the VM relation after the caller's restart. -/
private theorem VmEptState.nativeFrameSelOk [PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt d m ep asid va))
    (hn : NativeCap (.Frame p sz rt d m ep asid va))
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {dv : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} {dA : Fl4Spec.SEMonad Unit Fl4Spec.ArchInvocation}
    (hDec : dv = Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec dA)))
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don : Bool)
    (res : core.result.Result Unit error.Exc × S × A) (iv : Fl4Spec.ArchInvocation) (σ' : Fl4Spec.State Unit)
    (hok : res.1 = .Ok ()) (hm : dA.run σ = ({(.ok iv, σ)}, False)) (hmap : MapSpec σ iv σ')
    (hSR' : NFSR st AR Z s res.2.1 res.2.2 σ')
    (hSt' : StateRel Z.th (L.mem res.2.1) σ') (hSV' : SlotsValid Z.th (L.mem res.2.1))
    (hR' : VsRel Z.P (L.mem res.2.1) (L.ksb res.2.1) σ') (hPt' : PtRel Z.L4 Z.L3 Z.L2 Z.L1 (L.mem res.2.1) σ')
    (hSF : SlotFoot Z.th (L.mem s) (L.mem res.2.1) (cslotAddr (pc.bv, idx)))
    (hLike : VsLike (capV (L.mem res.2.1) (cslotAddr (pc.bv, idx))) (.Frame p sz rt d m ep asid va))
    (hK : KFoot σ σ')
    (hLeaf : MapLeafF (L.mem s) (L.mem res.2.1) (cslotAddr (pc.bv, idx)) (.Frame p sz rt d m ep asid va) σ σ' ∨
      UnmapLeafF (L.mem res.2.1) (cslotAddr (pc.bv, idx)) (.Frame p sz rt d m ep asid va) σ σ') :
    VDispPostVEX (L := L) arI AR MR on rc σ blk call don dv s res := by
  have B := J.1.1
  obtain ⟨hS, -, -, hPI, hCur⟩ := B.xtop.fin
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := B.xtop.rel
  obtain ⟨hcur, xct, hkt, -⟩ := B.curRunnable hni hct
  have hk : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt
  have hst : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ =
      ({((), stsAct (updK σ ct.bv (.tcb {xct with tcbState := .restart})) ct.bv)}, False) := by
    rw [hcur]
    exact Notif.setThreadState_eq .restart hkt
  have hW : P1.WritesIn st s res.2.1 (VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s) :=
    hSR'.2.mono fun _ h => h.toW
  obtain ⟨hCR', hFI', hMO'⟩ := crelM_after hCR hFI hMO hc hSt' hSV' hSF hLike hK rfl
  have hFin := vs_x_afterT hS hPI hCur hSR' hR' hPt' hCR' hFI' hMO' hK
  have F : VsSFr (stsAct (updK σ ct.bv (.tcb {xct with tcbState := .restart})) ct.bv) σ' :=
    vsSFr_of_post hst (Or.inl ⟨iv, Or.inl hmap⟩)
  obtain ⟨hkb, hdw⟩ := dom_of_foot hS (Or.inr hW)
  have hD' : DomRel (L.mem res.2.1) (L.ksb res.2.1) σ' := by
    have hdom := setThreadState_dom hk hst
    rw [hkb]
    exact hDR.frame hdw (F.dl.trans hdom.1) (F.dsi.trans hdom.2)
  have hXR := FinXT.toXR Z.G B.xtop.esa hIA.dom hFin hD'
  have hX' : XTopAt (L := L) AR Z res.2.1 res.2.2 σ' := by
    obtain ⟨hFin', ⟨G', hPl', -, -, hD', -, hIA', hSA'⟩, hE'⟩ := hXR
    obtain ⟨⟨⟨hSch, hEp, hNt, -⟩, -⟩, -⟩ := id hFin'
    exact ⟨hFin', ⟨hPl', hCR', hFI', hD', by rw [hkb]; exact hMO', hIA', hSA'⟩,
      IpcRel.of hNt hEp (sched_sc hSch), hE'⟩
  obtain ⟨_, J'⟩ := J.nativeFramePost hni hpc hidx hc hn hX' hW hSF hLike hK ⟨iv, hmap⟩ hLeaf
  have hns : ¬ Fl4Spec.PerformSubst (.invokeArchObject (.spec iv)) := fun h => h
  refine Or.inr ⟨.base (.invokeArchObject (.spec iv)), ?_, _, hst, (.ok [], σ'), ?_,
    Or.inl ⟨hok, rfl, J'.anyX arI⟩⟩
  · rw [hDec]
    exact DecOut.of_eq (run_liftME_ok (run_liftME_ok (run_liftME_ok hm)))
  · rw [VirtF13.fl4PerformInvocationVF_base on rc blk call don _ hns]
    exact perf_page_mem blk call don hst hmap

/-- A failed native frame Map / Unmap decode: the state is unchanged. -/
private theorem VmEptState.nativeFrameSelErr
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {dv : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} {dA : Fl4Spec.SEMonad Unit Fl4Spec.ArchInvocation}
    (hDec : dv = Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec dA)))
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don : Bool)
    (res : core.result.Result Unit error.Exc × S × A) (e : error.Exc) (e' : Fl4Spec.SyscallError)
    (he : res.1 = .Err e) (hs : res.2.1 = s) (ha : res.2.2 = a) (hee : ErrRel e e')
    (hm : dA.run σ = ({(.error e', σ)}, False)) :
    VDispPostVEX (L := L) arI AR MR on rc σ blk call don dv s res := by
  refine Or.inl ⟨e, he, hs, ⟨e', ?_, hee⟩, ?_⟩
  · rw [hDec]
    exact run_liftME_err (run_liftME_err (run_liftME_err hm))
  · rw [hs, ha]
    exact J.anyX arI

set_option maxHeartbeats 4000000 in
/-- A native frame Map walk's outcome (any size), in the VM relation. -/
private theorem VmEptState.nativeFrameMapPost [PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt d m ep asid va))
    (hn : NativeCap (.Frame p sz rt d m ep asid va))
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {dv : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} {slbl : Fl4Spec.Data} {sargs : List Fl4Spec.Data}
    {ci : Fl4Spec.CapRef} {ac : Fl4Spec.ArchCap} {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (hDec : dv = Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec
          (Fl4Spec.archDecodeInvocation (Z := Unit) slbl sargs ci (pc.bv, idx) ac exs))))
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don : Bool)
    (res : core.result.Result Unit error.Exc × S × A)
    (hres : (∃ e e', res.1 = .Err e ∧ MapErrRel e e' ∧
        ExceptT.run (Fl4Spec.archDecodeInvocation (Z := Unit) slbl sargs ci (pc.bv, idx) ac exs) σ =
          ({(.error e', σ)}, False) ∧ res.2.1 = s ∧ res.2.2 = a) ∨
      (res.1 = .Ok () ∧ ∃ iv σ', ExceptT.run (Fl4Spec.archDecodeInvocation (Z := Unit) slbl sargs ci
          (pc.bv, idx) ac exs) σ = ({(.ok iv, σ)}, False) ∧
        MapSpec σ iv σ' ∧ StateRel Z.th (L.mem res.2.1) σ' ∧ SlotsValid Z.th (L.mem res.2.1) ∧
        VsRel Z.P (L.mem res.2.1) (L.ksb res.2.1) σ' ∧ PtRel Z.L4 Z.L3 Z.L2 Z.L1 (L.mem res.2.1) σ' ∧
        NFSR st AR Z s res.2.1 res.2.2 σ' ∧
        SlotFoot Z.th (L.mem s) (L.mem res.2.1) (cslotAddr (pc.bv, idx)) ∧
        VsLike (capV (L.mem res.2.1) (cslotAddr (pc.bv, idx))) (.Frame p sz rt d m false asid va) ∧
        KFoot σ σ' ∧
        MapLeafF (L.mem s) (L.mem res.2.1) (cslotAddr (pc.bv, idx)) (.Frame p sz rt d m false asid va) σ σ')) :
    VDispPostVEX (L := L) arI AR MR on rc σ blk call don dv s res := by
  rcases hres with ⟨e, e', he, hr, hdec, hs, ha⟩ |
    ⟨hok, iv, σ', hdec, hmap, hSt', hSV', hR', hPt', hSR', hSF, hLk, hK, hMF⟩
  · exact J.nativeFrameSelErr hDec on rc blk call don res e e' he hs ha (ErrRel.of_map hr) hdec
  · have hf : VsLike (.Frame p sz rt d m false asid va) (.Frame p sz rt d m ep asid va) := by
      cases m <;> cases ep <;> first
        | exact False.elim (hn ⟨rfl, rfl⟩)
        | exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ h => h⟩
    exact J.nativeFrameSelOk hni hpc hidx hc hn hct hDec on rc blk call don res iv σ' hok hdec hmap
      hSR' hSt' hSV' hR' hPt' hSF (nativeFrameLike_trans hLk hf) hK (Or.inl ⟨trivial, hMF.2⟩)

set_option maxHeartbeats 8000000 in
/-- Native PageMap at the looked-up Frame slot, with the actual message words and extra-cap lookup.
[J] The current thread is entered and the selected cap is a native Frame.
[P] Native VSpace architecture refinement. -/
theorem VmEptState.selectedNativeFrameMap [PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt d m ep asid va))
    (hn : NativeCap (.Frame p sz rt d m ep asid va))
    {lbl : U64} (hMapLabel : lbl = fl4_abi.label.X86PageMap)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (len buf : U64) (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (ex : Array obj.Slot 3#usize) (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hE : ExtraOK Z.th (L.mem s) ex exs)
    (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef)
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Frame p sz rt d m ep asid va)
      blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx)
          (.Frame p sz rt d m ep asid va) exs buffer) s res ⦄ := by
  have B := J.1.1
  have hne : lbl ≠ fl4_abi.label.X86PageMapEPT := by
    rw [hMapLabel]; unfold fl4_abi.label.X86PageMap fl4_abi.label.X86PageMapEPT; decide
  have hlMap := (frame_label lbl hne).map hMapLabel
  have hDec := nativeFrameSpecDec (Or.inl hMapLabel) fp (args.map UScalar.bv) ci (pc.bv, idx) hn exs buffer
  obtain ⟨hS, hR, hPt, hPI, -⟩ := B.xtop.fin
  obtain ⟨hPl, hCR, -, -, -, -, -⟩ := B.xtop.rel
  obtain ⟨hcur, xct, hkt, hrun⟩ := B.curRunnable hni hct
  have htcb := (B.xtop.curTcb hcur).1
  have hk : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hd := (B.vsc (cslotAddr (pc.bv, idx)) hA.isSlot).okTab
    (show Vs.TabIn Z.L3 Z.L2 Z.L1 (capV (L.mem s) (cslotAddr (pc.bv, idx))) from by
      rw [capV_of_capAt hc]; trivial)
  rw [capV_of_capAt hc] at hd
  have hplace : (m = true → asid ≠ 0#u64) ∧ PaM p (frameMaskOf sz) ∧ (m = true → UserV va) := hd
  obtain ⟨c0, ac, hcap0, hrel, -⟩ := hCR.1.abs_cap hA
  rw [hc] at hcap0
  cases eq_of_ok_eq hcap0
  have hfw : CapWf (.Frame p sz rt d m false asid va) := hrel.1
  have hfe : EncWf (.Frame p sz rt d m false asid va) := by
    have h := hc
    rw [capAt_words] at h
    have h2 : EncWf (.Frame p sz rt d m ep asid va) := decode_encWf h
    exact h2
  have hfcv : CapValid Z.th (.Frame p sz rt d m false asid va) := by
    have h := hCR.2.1.abs hA hc
    cases m <;> cases ep <;> first | exact False.elim (hn ⟨rfl, rfl⟩) | exact h
  have hSR : NFSR st AR Z s s a σ := ⟨hS, P1.WritesIn.refl _ _⟩
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok]
  nth_rw 1 [hMapLabel]
  have hcanon : vspace.decode_frame st arI s a fl4_abi.label.X86PageMap len (cslotAddr (pc.bv, idx))
      (.Frame p sz rt d m ep asid va) call buf ex =
      vspace.decode_page_map st arI s a len (cslotAddr (pc.bv, idx)) ⟨p, sz, rt, d, m, false, asid, va⟩ buf ex := by
    have hne' : fl4_abi.label.X86PageMap ≠ fl4_abi.label.X86PageMapEPT := by
      unfold fl4_abi.label.X86PageMap fl4_abi.label.X86PageMapEPT; decide
    have h2 : vspace.decode_frame st arI s a fl4_abi.label.X86PageMap len (cslotAddr (pc.bv, idx))
        (.Frame p sz rt d m false asid va) call buf ex =
        vspace.decode_page_map st arI s a len (cslotAddr (pc.bv, idx)) ⟨p, sz, rt, d, m, false, asid, va⟩ buf ex := by
      simp only [vspace.decode_frame, vspace.as_frame, bind_ok, hne', ↓reduceIte, Bool.false_eq_true, ite_self]
    rw [← h2]
    cases m <;> cases ep
    · rfl
    · exact nativeFrameUnmappedDecodeEq fl4_abi.label.X86PageMap len (cslotAddr (pc.bv, idx))
        buf p rt asid va sz d call ex (Or.inl rfl)
    · rfl
    · exact (hn ⟨rfl, rfl⟩).elim
  rw [hcanon]
  rcases ExtraOK.relS hPl hE with ⟨hz, he⟩ | ⟨hnz, pp, rr, ii, rest, hpp, hii, hex, he⟩
  · subst he
    have hex : vspace.extra ex 0#usize = ok none := by
      rw [vsExtra_at ex 0#usize (by decide) _ (exAt_idx0 ex), hz, if_pos rfl]
    unfold vspace.decode_page_map
    rw [hct, hex]
    simp only [bind_ok, error.truncated, WP.spec_ok]
    refine J.nativeFrameSelErr hDec on rc blk call don _ _ .truncatedMessage rfl rfl rfl (Or.inl trivial) ?_
    rw [show Fl4Spec.archDecodeInvocation (Z := Unit) lbl.bv (args.map UScalar.bv) ci (pc.bv, idx)
        (frameACapG ⟨p, sz, rt, d, m, ep, asid, va⟩) [] =
      Fl4Spec.decodePageInvocation lbl.bv (args.map UScalar.bv) (pc.bv, idx)
        (frameACapG ⟨p, sz, rt, d, m, ep, asid, va⟩) [] from rfl]
    unfold frameACapG
    exact decodeMap_trunc hlMap _ _ _ _ _ _ _ _ _ (by simp) σ
  · have hEx : vspace.extra ex 0#usize = ok (some (exAt ex 0)) := by
      rw [vsExtra_at ex 0#usize (by decide) _ (exAt_idx0 ex), if_neg hnz]
    have hxsl : AbsSlot Z.th (pp.bv, ii) := ⟨pp, rfl, Or.inl (by simpa [hii] using hpp)⟩
    obtain ⟨vc, vc', hcv, hRel, _⟩ := hCR.1.abs_cap hxsl
    rw [← hex] at hcv
    rw [capV_of_capAt hcv] at he
    subst he
    have hvc : ∀ pp asid', vc = .Pml4 pp true asid' → asid' ≠ 0#u64 ∧ asid'.val < 2 ^ 20 := by
      intro pp asid' eq
      have hx' : IsSlot Z.th (exAt ex 0) := by rw [hex]; exact hxsl.isSlot
      have hx := B.vsc (exAt ex 0) hx'
      rw [capV_of_capAt hcv, eq] at hx
      exact hx.2.2 rfl
    have hPV1 : ∀ b, PtW Z.L1 b → ¬ VsWrite Z.P (L.ksb s) b := fun b ⟨q, hq, i, hi, e⟩ =>
      hS.2.pv b ⟨q, Or.inr (Or.inr (Or.inr hq)), i, hi, e⟩
    have hVR : CapRel vc (absCap vc) := ⟨hRel.1, rfl⟩
    have hCore := B.kern.act
    have hcapN : frameACapG ⟨p, sz, rt, d, m, ep, asid, va⟩ = frameACapG ⟨p, sz, rt, d, m, false, asid, va⟩ := rfl
    rw [hcapN] at hDec
    cases sz
    · have hcapS : frameACapG ⟨p, .Small, rt, d, m, false, asid, va⟩ =
          frameACap ⟨p, .Small, rt, d, m, false, asid, va⟩ := rfl
      rw [hcapS] at hDec
      have hW := frame_map_rel ((vsFrameHyps_top hRef).foot (s0 := s)
        (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
        s a σ hPl hS.2.vs hS.2.sd hS.2.pt hS.2.ps hPV1 hS.2.po hCR.1 hCR.2.1 hR hPt hSR
        ct hct hcur.symm hk hrun htcb hCore ⟨p, .Small, rt, d, m, false, asid, va⟩ rfl hfw hfe hfcv
        hplace.1 hplace.2.2 hplace.2.1 hpc hidx hlMap len buf args hlen hargs ci ex hEx hcv hVR
        (pp.bv, ii) rest hvc hPI
      exact WP.spec_mono hW fun res hres =>
        J.nativeFrameMapPost hni hpc hidx hc hn hct hDec on rc blk call don res hres
    · have hW := frame_map_large_rel ((vsFrameHypsL_top hRef).foot (s0 := s)
        (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
        s a σ hPl hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po hCR.1 hCR.2.1 hR hPt hSR
        ct hct hcur.symm hk hrun htcb hCore ⟨p, .Large, rt, d, m, false, asid, va⟩ rfl hfw hfe hfcv
        hplace.1 hplace.2.2 hplace.2.1 hpc hidx hlMap len buf args hlen hargs ci ex hEx hcv hVR
        (pp.bv, ii) rest hvc hPI
      exact WP.spec_mono hW fun res hres =>
        J.nativeFrameMapPost hni hpc hidx hc hn hct hDec on rc blk call don res hres
    · have hW := frame_map_huge_rel ((vsFrameHypsL_top hRef).foot (s0 := s)
        (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
        s a σ hPl hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hS.2.po hCR.1 hCR.2.1 hR hPt hSR
        ct hct hcur.symm hk hrun htcb hCore ⟨p, .Huge, rt, d, m, false, asid, va⟩ rfl hfw hfe hfcv
        hplace.1 hplace.2.2 hplace.2.1 hpc hidx hlMap len buf args hlen hargs ci ex hEx hcv hVR
        (pp.bv, ii) rest hvc hPI
      exact WP.spec_mono hW fun res hres =>
        J.nativeFrameMapPost hni hpc hidx hc hn hct hDec on rc blk call don res hres

set_option maxHeartbeats 8000000 in
/-- Native PageUnmap at the looked-up Frame slot.
[J] The current thread is entered and the selected cap is a native Frame.
[P] Native VSpace architecture refinement. -/
theorem VmEptState.selectedNativeFrameUnmap [PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt d m ep asid va))
    (hn : NativeCap (.Frame p sz rt d m ep asid va))
    {lbl : U64} (hUnmapLabel : lbl = fl4_abi.label.X86PageUnmap)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (len buf : U64) (args : List U64)
    (ex : Array obj.Slot 3#usize) (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef)
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Frame p sz rt d m ep asid va)
      blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx)
          (.Frame p sz rt d m ep asid va) exs buffer) s res ⦄ := by
  have B := J.1.1
  have hne : lbl ≠ fl4_abi.label.X86PageMapEPT := by
    rw [hUnmapLabel]; unfold fl4_abi.label.X86PageUnmap fl4_abi.label.X86PageMapEPT; decide
  have hlU := (frame_label lbl hne).unmap hUnmapLabel
  have hDec := nativeFrameSpecDec (Or.inr hUnmapLabel) fp (args.map UScalar.bv) ci (pc.bv, idx) hn exs buffer
  obtain ⟨hS, hR, hPt, hPI, -⟩ := B.xtop.fin
  obtain ⟨hPl, hCR, -, -, -, -, -⟩ := B.xtop.rel
  obtain ⟨hcur, xct, hkt, hrun⟩ := B.curRunnable hni hct
  have htcb := (B.xtop.curTcb hcur).1
  have hk : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt
  have hA : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
  have hd := (B.vsc (cslotAddr (pc.bv, idx)) hA.isSlot).okTab
    (show Vs.TabIn Z.L3 Z.L2 Z.L1 (capV (L.mem s) (cslotAddr (pc.bv, idx))) from by
      rw [capV_of_capAt hc]; trivial)
  rw [capV_of_capAt hc] at hd
  have hplace : (m = true → asid ≠ 0#u64) ∧ PaM p (frameMaskOf sz) ∧ (m = true → UserV va) := hd
  obtain ⟨c0, ac, hcap0, hrel, -⟩ := hCR.1.abs_cap hA
  rw [hc] at hcap0
  cases eq_of_ok_eq hcap0
  have hfe : EncWf (.Frame p sz rt d m ep asid va) := by
    have h := hc
    rw [capAt_words] at h
    exact decode_encWf h
  have hSR : NFSR st AR Z s s a σ := ⟨hS, P1.WritesIn.refl _ _⟩
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok]
  nth_rw 1 [hUnmapLabel]
  have hW := observed_frame_unmap_rel ((vsFrameUnmapHyps_top hRef).foot (s0 := s)
    (W := VsFootW0 st Z.th Z.L4 Z.L3 Z.L2 Z.L1 s) (fun _ h => h) hS.2.pl)
    s a σ hPl hS.2.vs hS.2.sd hS.2.pt hS.2.ps hS.2.pv hPI hS.2.po hCR.1 hCR.2.1 hR hPt hSR
    ct hct hcur.symm hk hrun htcb B.kern.act ⟨p, sz, rt, d, m, ep, asid, va⟩ hn hrel.1 hfe
    hplace.1 hplace.2.2 hpc hidx hc hlU len buf call ex (args.map UScalar.bv) ci exs
  refine WP.spec_mono hW ?_
  rintro res ⟨hok, iv, σ', hdec, hmap, ⟨hSR', hSt', hSV', hR', hPt'⟩, hSF, hLike, hK, hUF⟩
  exact J.nativeFrameSelOk hni hpc hidx hc hn hct hDec on rc blk call don res iv σ' hok hdec hmap
    hSR' hSt' hSV' hR' hPt' hSF hLike hK (.inr hUF)

/-- PageMap and PageUnmap at the looked-up Frame slot (`selectedNativeFrameMap`,
`selectedNativeFrameUnmap`). The label split stays at the caller so EPT-map, reply-in-decode and
derivation remain on their respective paths.
[J] The current thread is entered and the selected cap is a native Frame.
[P] Native VSpace architecture refinement. -/
theorem VmEptState.selectedNativeFrame [PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {pc : U64} {r : Nat} {idx : List Bool} (hpc : Z.th pc = some (.cnode r)) (hidx : idx.length = r)
    {p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt d m ep asid va))
    (hn : NativeCap (.Frame p sz rt d m ep asid va))
    {lbl : U64} (hl : lbl = fl4_abi.label.X86PageMap ∨ lbl = fl4_abi.label.X86PageUnmap)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (len buf : U64) (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (ex : Array obj.Slot 3#usize) (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hE : ExtraOK Z.th (L.mem s) ex exs)
    (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef)
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Frame p sz rt d m ep asid va)
      blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx)
          (.Frame p sz rt d m ep asid va) exs buffer) s res ⦄ := by
  rcases hl with hM | hU
  · exact J.selectedNativeFrameMap hni hRef hpc hidx hc hn hM hct len buf args hlen hargs ex exs hE ci buffer
      on rc blk call don fp
  · exact J.selectedNativeFrameUnmap hni hRef hpc hidx hc hn hU hct len buf args ex exs ci buffer
      on rc blk call don fp


/-- The ordinary or first-phase native frame lookup selects PageMap or
PageUnmap. The selected capability and arguments are those from `LookAt`
and the matched message and extra-cap reads. -/
theorem VmEptState.selectedNativeFrameS3 [PlainStore st]
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hRef : ArchRefines arI AR)
    {lbl : U64} (hl : lbl = fl4_abi.label.X86PageMap ∨ lbl = fl4_abi.label.X86PageUnmap)
    {ct cptr len buf p rt asid va : U64} {sz : capability.FrameSize} {d m ep : Bool}
    {sl : Fl4Spec.CslotPtr} {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Frame p sz rt d m ep asid va) ex args exs)
    (hn : NativeCap (.Frame p sz rt d m ep asid va))
    {MR : A → Fl4Spec.MachineState → Prop}
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Frame p sz rt d m ep asid va)
      blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Frame p sz rt d m ep asid va) exs buffer) s res ⦄ := by
  obtain ⟨pc, hp, hpc⟩ := q.slot
  rcases sl with ⟨sp, idx⟩
  dsimp only at hp hpc
  subst sp
  have hs := J.selectedNativeFrame hni hRef hpc rfl q.capAt hn hl q.current len buf
    (args.map fun x => (⟨x⟩ : U64)) q.length q.words ex exs q.extra (Fl4Spec.toBl cptr.bv) buffer
    (MR := MR) on rc blk call don fp
  rw [show (args.map fun x => (⟨x⟩ : U64)).map UScalar.bv = args from zv_map_mk args] at hs
  exact hs

end
end
end Fl4Proofs.P3

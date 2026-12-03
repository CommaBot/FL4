import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmEptMakePool
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.VmEntryS3Untyped
import Fl4Proofs.P3.VmEntryS3Decode

/-!
Selected native ASIDControl at the reached source, destination and ASID
high slot, every label: MakePool from the restart's state detyped at the
pool's frame (clean or dirty region alike, P3/MpDirtyJ's `perform_mp_detype`),
then the pool's insertion (`JAtZB.mpStepJ`, `VmEptState.frameMakePool`).
The region's kept references from `JAtZB.regionUnrefAt` (as the Untyped
reset); no new premise. `selectedAsidControlS3`: at the selected decode's reads.
-/
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st] {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64}
variable {Lst : U64 → List U64} {XL : U64 → Nat} {s : S} {ar : A} {σ : Fl4Spec.State Unit}

/-- The outcome of two nested `liftME`s is one of the inner decode's. -/
theorem decOut_liftME2_inv {α β γ : Type} {f : β → γ} {g : α → β} {m : Fl4Spec.SEMonad Unit α}
    {σ : Fl4Spec.State Unit} {inv : γ}
    (h : DecOut (Fl4Spec.NonDetE.liftME f (Fl4Spec.NonDetE.liftME g m)) σ inv) : ∃ i, inv = f (g i) := by
  have h1 := h.1
  unfold Fl4Spec.NonDetE.liftME at h1
  rw [ExceptT.run_bind] at h1
  obtain ⟨⟨r, σ'⟩, hr, hm⟩ := h1
  cases r with
  | error e => exact absurd (Set.mem_singleton_iff.1 hm) (by simp)
  | ok j =>
    have e1 := Set.mem_singleton_iff.1 hm
    simp only [Prod.mk.injEq, Except.ok.injEq] at e1
    rw [ExceptT.run_bind] at hr
    obtain ⟨⟨r2, σ2⟩, -, hm2⟩ := hr
    cases r2 with
    | error e => exact absurd (Set.mem_singleton_iff.1 hm2) (by simp)
    | ok i =>
      have e2 := Set.mem_singleton_iff.1 hm2
      simp only [Prod.mk.injEq, Except.ok.injEq] at e2
      exact ⟨i, by rw [e1.1, e2.1]⟩

set_option maxHeartbeats 16000000 in
/-- Match all selected ASIDControl decoder outcomes, including the restart,
childless Untyped drop and insertion on successful MakePool.
[J] Matched syscall arguments and ExtraOK on the reached invocation.
[S] `VxE` supplies the carried native VSpace naming facts. -/
theorem VmEptState.selectedAsidControl
    (Jv : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ)
    [VxE Z] (hni : Entered σ) {lbl length buf ct : U64}
    (hct : sched.cur_thread st s = ok ct)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (hE : ExtraOK Z.th (L.mem s) extra excaps)
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (buffer : Option Fl4Spec.ObjRef) {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s ar lbl length (cslotAddr sl) .AsidControl blk call don fp buf extra ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv (args.map UScalar.bv) ci sl .AsidControl excaps buffer) s res ⦄ := by
  let slbl := lbl.bv
  let slot := cslotAddr sl
  have hlM : lbl = fl4_abi.label.X86ASIDControlMakePool ↔
      Fl4Spec.invocationType slbl = .archInvocationLabel .x64ASIDControlMakePool := makePool_label lbl
  have J := Jv.1.1
  have hX := J.xtop
  have hext : JMpExtra (L := L) Z s extra excaps := ExtraOK.mpExtra hX.rel.1 hE
  obtain ⟨hcur, xct, hkt0, hrun⟩ := J.curRunnable hni hct
  have htcb := (hX.curTcb hcur).1
  obtain ⟨hPl, hCR, hFI, hDR, hMO, hIA, -⟩ := hX.rel
  have hRU := J.regionUnrefAt hni
  have hVN := J.carry.vsNamed (VxE.eq (Z := Z))
  have hkt : σ.kheap σ.curThread = some (.tcb xct) := by rw [hcur]; exact hkt0
  have hc2 : sched.cur_thread st s = ok (L.curW s) := cur_thread_eq s
  have hctE : ct = L.curW s := by rw [hct] at hc2; exact eq_of_ok_eq hc2
  -- the footprint (VsThX's `domFrame_asid_control`)
  let W : U64 → Prop := fun b => VsFootW st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 s b ∨
    ¬ ((L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + 13568)
  have hext' : (∃ o0 o1, vspace.extra extra 0#usize = ok o0 ∧ vspace.extra extra 1#usize = ok o1 ∧
        (o0 = none ∨ o1 = none) ∧ excaps.length ≤ 1) ∨
      ∃ (pp : U64) (rs : Nat) (idx : List Bool) (y : obj.Slot) (uc : capability.Cap) (uc' : Fl4Spec.Cap)
        (rc : capability.Cap) (rc' : Fl4Spec.Cap) (ysl : Fl4Spec.CslotPtr)
        (rest : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)),
        Z.th pp = some (.cnode rs) ∧ idx.length = rs ∧
        vspace.extra extra 0#usize = ok (some (cslotAddr (pp.bv, idx))) ∧ vspace.extra extra 1#usize = ok (some y) ∧
        capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok uc ∧ CapRel uc uc' ∧
        capAt (L.mem s) y = ok rc ∧ CapRel rc rc' ∧ CapValid Z.th rc ∧
        excaps = (uc', (pp.bv, idx)) :: (rc', ysl) :: rest ∧
        ∀ (p sb fi : U64), sb = fl4_abi.consts.bits.ASID_POOL →
      capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi false) →
      (¬ ∃ sl, σ.cdt sl = some (pp.bv, idx)) →
      ∀ (pd : U64) (rd : Nat) (idxd : List Bool), Z.th pd = some (.cnode rd) → idxd.length = rd →
      capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null → CnRef Z.th (L.mem s) rc pd →
      ∀ (i base : U64), i.val < 2048 → base.val = i.val * 512 →
      σ.archState.x64AsidTable (Fl4Spec.ucast 11 i.bv) = none →
      (do
        let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
        let i1 ← lift (sb &&& 63#u64)
        let i2 ← 1#u64 <<< i1
        let s2 ← obj.Slot.set_cap st (cslotAddr (pp.bv, idx)) s1 (capability.Cap.Untyped p sb i2 false)
        let s3 ← st.clear_free s2 p 4096#u64
        let s4 ← cdt.insert st s3 (capability.Cap.AsidPool p base) (cslotAddr (pp.bv, idx)) (cslotAddr (pd.bv, idxd))
        let s5 ← vspace.set_asid_table st s4 i p
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s5, ar)) ⦃ res =>
        res.1 = .Ok () ∧ res.2.2 = ar ∧ ∃ σ' th' G',
          ((), σ') ∈ ((Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart >>= fun _ =>
            Fl4Spec.performAsidControlInvocation (.makePool p.bv (pd.bv, idxd) (pp.bv, idx) base.bv)) σ).1 ∧
          ¬ ((Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart >>= fun _ =>
            Fl4Spec.performAsidControlInvocation (.makePool p.bv (pd.bv, idxd) (pp.bv, idx) base.bv)) σ).2 ∧
          Placed th' ∧ CRel th' (L.mem res.2.1) σ' G' ∧ FinInv th' (L.mem res.2.1) σ' G' ∧
          MdbOKV (L.ksb s) (L.mem res.2.1) G' ∧ P1.WritesIn st s res.2.1 W ∧
          (DomRel (L.mem res.2.1) (L.ksb res.2.1) σ' → VEAnyX (L := L) arI AR res.2.1 res.2.2 σ') ⦄ := by
    rcases hext.2 with h | ⟨pp, rs, idx, y, uc, uc', rc, rc', ysl, rest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    · exact Or.inl h
    refine Or.inr ⟨pp, rs, idx, y, uc, uc', rc, rc', ysl, rest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
    intro p sb fi hsb hcap hnch pd rd idxd hpd hld hnull hCn i base hi hbase hfree
    subst hsb
    have hpp := h1
    have hidx := h2
    have hsbv : (fl4_abi.consts.bits.ASID_POOL).val = 12 := by unfold fl4_abi.consts.bits.ASID_POOL; rfl
    have h2sb : 2 ^ (fl4_abi.consts.bits.ASID_POOL).val = 4096 := by rw [hsbv]; norm_num
    have hRg12 : ∀ o, RgOf p fl4_abi.consts.bits.ASID_POOL o ↔ o ∈ regionSet p.bv 12 := fun o => by
      show o ∈ regionSet p.bv (fl4_abi.consts.bits.ASID_POOL).val ↔ _; rw [hsbv]
    -- the source cap: in the MDB, childless, its region's facts
    have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
    have hxG : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten :=
      (hCR.2.2.1.members _).2 ⟨hAs.isSlot, _, hcap, fun h => by cases h⟩
    have hnd := nodesc_of_cdt hPl hCR.2.2.2.1 hAs hnch
    have hcv := capV_of_capAt hcap
    have U := J.utc _ p _ fi false hAs hcap rfl
    have hfit := U.pfit
    rw [h2sb] at hfit
    have hns := U.ns hnch
    rw [h2sb] at hns
    have hN := U.nostr
    have hppOff : ¬ (p.val ≤ pp.val ∧ pp.val < p.val + 2 ^ (fl4_abi.consts.bits.ASID_POOL).val) :=
      cnode_off_of_slot hPl hN hpp hidx (by rw [h2sb]; exact hns _ hxG)
    have hDL0 : DestLive Z.th (L.mem s) (L.ksb s) pd :=
      DestLive.of_cnRef (kb := L.ksb s) hCn ⟨y, hext.1 y h4, capV_of_capAt h7⟩
    have hpdOff := J.destOff hpd hDL0 hxG hcv hnd
    -- the restart
    obtain ⟨s1, σ1, Lst1, hs1c, hst1, J1v⟩ := Jv.restart hni
    have J1 := J1v.1.1
    have hs1 : sched.set_thread_state st s ct sched.TS_RESTART = ok s1 := hctE ▸ hs1c
    have he1 : σ1 = stsAct (updK σ ct.bv (.tcb { xct with tcbState := .restart })) ct.bv := by
      have e := hst1
      rw [hcur, Notif.setThreadState_eq .restart hkt0] at e
      have hm := congrArg (fun q => ((), σ1) ∈ q.1) e
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq, true_and] at hm
      exact of_eq_true hm
    obtain ⟨s1', σ1', -, hs1', -, hSS1, -, -, hk1, hcpu1⟩ :=
      restart_dstate Z.th hPl s σ Z.G ⟨hCR, J.del, hFI⟩ ct hct hcur htcb J.kern.act
    rw [hs1] at hs1'; cases eq_of_ok_eq hs1'
    have hσ1cdt : σ1.cdt = σ.cdt := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
    have hres1 : σ1.schedulerAction ≠ .chooseNewThread := by
      rw [he1, J.restart_keeps_resume hni hkt0 hcur]
      simp
    have hcap1 : capAt (L.mem s1) (cslotAddr (pp.bv, idx)) =
        ok (.Untyped p fl4_abi.consts.bits.ASID_POOL fi false) := (hSS1.capAt hAs.isSlot).trans hcap
    have hnch1 : ¬ ∃ y, σ1.cdt y = some (pp.bv, idx) := by rw [hσ1cdt]; exact hnch
    -- the kept references at the restart's state (`RegionUnrefJ` [J])
    obtain ⟨hKR, hDT⟩ := hRU s1 hs1c p.val (p.val + 2 ^ (fl4_abi.consts.bits.ASID_POOL).val)
      (fun q k hq hr => (region_deadP J.jcov J.ut hCR.2.2.2.2 hxG hcv (Or.inr ⟨hnd, le_rfl⟩) le_rfl q k hq hr).1)
    -- the drop at the restart's state
    set σd : Fl4Spec.State Unit := Fl4Spec.detype (regionSet p.bv 12) σ1 with hσd
    have hSD : SDrop (RgOf p fl4_abi.consts.bits.ASID_POOL) σ1 σd :=
      ⟨fun o ho => by have h := (hRg12 o).1 ho; rw [hσd]; simp only [Fl4Spec.detype]; exact if_pos h,
        fun o ho => by
          have h : o ∉ regionSet p.bv 12 := fun h => ho ((hRg12 o).2 h)
          rw [hσd]; simp only [Fl4Spec.detype]; exact if_neg h,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have Jdv := J1v.drop hres1 hAs hcap1 hnch1 hKR hDT J1.carry.archFit hSD rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ => rfl) J1.vsc.needR.1 J1.vsc.needR.2.1 J1.vsc.needR.2.2.1 J1.vsc.needR.2.2.2.1
      J1.vsc.needR.2.2.2.2 (J.vsReachMissRestart hVN hni hct hxG hcv hnd s1 hs1) Vs.needR_roots
    have Jd := Jdv.1.1
    set Zd := ((Z.keep (KOff (RgOf p fl4_abi.consts.bits.ASID_POOL)) (KBOf p fl4_abi.consts.bits.ASID_POOL)).dropV
      p.val (p.val + 2 ^ (fl4_abi.consts.bits.ASID_POOL).val) (L.mem s1)) with hZd
    set Hd := H.drop (P1.RegionD H p.val (p.val + 2 ^ (fl4_abi.consts.bits.ASID_POOL).val)) with hHd
    obtain ⟨hPld, hCRd, hFId, hDRd, hMOd, hIAd, -⟩ := Jd.xtop.rel
    have hppd : Zd.th pp = some (.cnode rs) := by
      show restrictTh Z.th _ _ pp = _; rw [restrictTh_out hppOff]; exact hpp
    have hpdd : Zd.th pd = some (.cnode rd) := by
      show restrictTh Z.th _ _ pd = _; rw [restrictTh_out hpdOff]; exact hpd
    have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl (by simpa [hld] using hpd)⟩
    have hnull1 : capAt (L.mem s1) (cslotAddr (pd.bv, idxd)) = ok .Null := (hSS1.capAt hAd.isSlot).trans hnull
    have hnchd : ¬ ∃ y, σd.cdt y = some (pp.bv, idx) := hnch1
    obtain ⟨k1, -, -⟩ := J.jcov.ks _ hxG p _ fi hcv
    rw [h2sb] at k1
    have hN4 := hN
    rw [h2sb] at hN4
    -- the region is empty at the drop's state
    have hE : MpEmptyAt Zd Hd p := by
      refine ⟨fun q k hq => ?_, fun q k hq => ?_, fun wp hw => ?_⟩
      · obtain ⟨hq0, hqo⟩ := restrictTh_some hq
        rw [h2sb] at hqo
        have hm1 := le_max_left (objSize k) 1
        have hm2 := le_max_right (objSize k) 1
        have hm3 := max_choice (objSize k) 1
        rcases hN4 q k hq0 with h | h | h <;> rcases hm3 with e | e <;> rw [e] <;> omega
      · obtain ⟨hr, hq0⟩ := P1.Heap.drop_eq_some.1 hq
        unfold P1.RegionD P1.MeetsR at hr
        rw [hq0] at hr
        simp only [Option.elim, not_not] at hr
        rw [h2sb] at hr
        omega
      · obtain ⟨-, hb, hw1⟩ := hw
        rw [h2sb] at hw1
        refine ⟨hw1, fun i hi => ?_⟩
        have h0 : ¬ ((wp.2 + (7 - BitVec.ofInt 64 i)) ∈ regionSet p.bv 12) := fun h => hb i hi ((hRg12 _).2 h)
        rw [regionSet_iff' p _ 12 (by decide) hfit] at h0
        omega
    have hxGd : cslotAddr (pp.bv, idx) ∈ Zd.G.chains.flatten := hxG
    have hcvd := capV_of_capAt hcap1
    obtain ⟨hRg, hRO⟩ := Jd.mpRegionCAt hppd hidx hcap1 hnchd hE
    -- FL4's restart, then the perform from the drop's state
    rw [hs1]; simp only [bind_ok]
    refine WP.spec_mono (mp_perform_relB (L := L) vsMpHyps_top s1 ar σd Zd.G hPld hCRd.1 hCRd.2.1 hCRd.2.2.1
      hCRd.2.2.2.1 hCRd.2.2.2.2 Jd.ut Jd.xtop.fin.2.1 Jd.xtop.fin.2.2.1 Jd.xtop.fin.1 Jd.xtop.fin.1.2.vs
      Jd.xtop.fin.1.2.pt hppd hidx rfl hcap1 hnchd hpdd hld hnull1 hi hbase
      (by show σ1.archState.x64AsidTable _ = none; rw [he1]; unfold Notif.stsAct; split_ifs <;> exact hfree) hRg hRO Jd.xtop.fin.1.2.vo
      Jd.xtop.fin.1.2.po Jd.xtop.fin.1.2.pv hFId hMOd.1.1 (rc := rc)) ?_
    rintro res ⟨hok, har, σ', th', G', hm, hnf, hP', hSt', hSV', hM', hC', hI', hU', hR', hPt', hSRq, hF', -, -, hMS, -,
      hcur', hth', hk', hsc, hRg', hxu, hPI', hMid⟩
    obtain ⟨hi', hh, hks1, hcpu1', hW, hzero, -, hMs, hkp, hkh, hcdt, horig, hsrc, hdst, hdstb, hbhi, hat0, hat, hcap', hDI, -, -⟩ := hMid
    have hTh := hE.1
    have hrt := restrictTh_clean hTh
    rw [hrt] at hth'
    subst hth'
    -- the spec: the restart, then the perform from the restart's state
    have hpe := perform_mp_detype p.bv (pd.bv, idxd) (pp.bv, idx) base.bv σ1
    have hmem : ((), σ') ∈ ((Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart >>= fun _ =>
        Fl4Spec.performAsidControlInvocation (.makePool p.bv (pd.bv, idxd) (pp.bv, idx) base.bv)) σ).1 := by
      rw [nd_bind_one hst1, ← hpe]; exact hm
    have hnf1 : ¬ ((Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart >>= fun _ =>
        Fl4Spec.performAsidControlInvocation (.makePool p.bv (pd.bv, idxd) (pp.bv, idx) base.bv)) σ).2 := by
      rw [nd_bind_one hst1, ← hpe]; exact hnf
    have hMO' : MdbOKV (L.ksb s1) (L.mem res.2.1) G' := hMS.okv hMOd
    -- the footprint
    have hWr0 : P1.WritesIn st s s1 W := by
      have h := sts_foot (W := W) hPl (fun b h => Or.inl h.toW) (P1.WritesIn.refl s W) htcb J.kern.act
        (v := sched.TS_RESTART)
      rw [hs1, WP.spec_ok] at h; exact h
    have hWr1 : P1.WritesIn st s1 res.2.1 W := ⟨hks1, hcpu1', fun b hb hn => hW b hb (fun hw => hn (by
      rcases hw with ⟨x', k, hx', hk, rfl⟩ | hr | rfl
      · exact Or.inl (Or.inr (Or.inl ⟨x', k, hx'.of_restrict, hk, rfl⟩))
      · right; rintro ⟨g1, g2⟩; rcases k1 with e | e <;> omega
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hi', hh, by rw [hk1]⟩)))))))⟩
    refine ⟨hok, har, σ', Zd.th, G', hmem, hnf1, hP', ⟨hSt', hSV', hM', hC', hI'⟩, hF', by rw [← hk1]; exact hMO',
      hWr0.trans1 hWr1, fun hDR' => ?_⟩
    -- `XTopAt` after (as `decode_invocation_asid_controlJC`)
    have hTSR := Jd.mpPlacedCAt hE hxGd hcvd Zd.th res.2.1 res.2.2 σ' hrt.symm hk' hsc hRg'
    have hXd := Jd.xtop
    have hFx : FinX st Zd.th (insert p Zd.P) Zd.L4 Zd.L3 Zd.L2 Zd.L1
        (TopSR st Zd.th (insert p Zd.P) Zd.L4 Zd.L3 Zd.L2 Zd.L1 Zd.N Zd.T Zd.C Zd.E Zd.R Zd.B Zd.c AR)
        res.2.1 res.2.2 σ' := by
      refine ⟨hTSR.1 hSRq, hR', hPt', hPI' Zd.L4 hXd.fin.2.2.2.1, ?_⟩
      obtain ⟨t, h1, h2, -⟩ := hXd.fin.2.2.2.2
      obtain ⟨⟨P', L4', L3', L2', L1', hVC⟩, -⟩ := hMO'.2.2
      have h2' := hTSR.2 t h2
      refine ⟨t, h1.trans hcur'.symm, h2', fun q asid h => ?_⟩
      have hv := hVC.at hM' ⟨t, 1, Or.inr ⟨h2', by decide⟩, rfl⟩ h (by simp)
      simp only [VCapOK] at hv
      exact (hv.2.2 trivial).1
    obtain ⟨⟨⟨hSch, hEp, hNt, -⟩, -⟩, -⟩ := id hFx
    have hX' : XTopAt (L := L) AR (Zd.mp G' p) res.2.1 res.2.2 σ' :=
      ⟨hFx, ⟨hFx.1.2.pl, ⟨hSt', hSV', hM', hC', hI'⟩, hF', hDR', by rw [hk']; exact hMO',
        IpcApart.of_topD hFx.1.2 (by rw [hk']; exact hIAd.dom), ScApart.of_top hFx.1.2⟩,
        IpcRel.of hNt hEp (sched_sc hSch), hXd.esa.mono hk' (fun q y n hq => hsc ⟨q⟩ y n hq)⟩
    -- The shared state and guest overlays after insertion in the dropped region.
    have Ad := Jd.mpAddOKAt hxGd hE hcvd hRg.pal hRg.pfit hRg.p0
    have hspecd : ∀ o ko, σd.kheap o = some ko → o.toNat < p.val ∨ p.val + 4096 ≤ o.toNat := by
      intro o ko ho
      have h0 : o ∉ regionSet p.bv 12 := fun hin => by
        have e : σd.kheap o = none := hSD.kin o ((hRg12 o).2 hin)
        rw [e] at ho; cases ho
      rw [regionSet_iff' p o 12 (by decide) hfit] at h0
      omega
    have hDLd : DestCap Zd.th (L.mem s1) pd := by
      obtain ⟨y', r, gs, g, hy', hc⟩ := DestCap.of_cnRef hCn ⟨y, hext.1 y h4, capV_of_capAt h7⟩
      have hy'G : y' ∈ Z.G.chains.flatten := (hCR.2.2.1.members y').2 ⟨hy', _, capAt_capV _ _, by rw [hc]; simp⟩
      exact ⟨y', r, gs, g, isSlot_restrict_off hPl hN hy' (by rw [h2sb]; exact hns y' hy'G),
        by rw [hSS1.capV hy']; exact hc⟩
    have hw := (show P1.WritesIn st s1 res.2.1 (MpW Zd.th p (L.ksb s1) hi') from ⟨hks1, hcpu1', hW⟩)
    obtain ⟨B', hFr⟩ := Jd.mpStepJ hh hTh hE.2.1 Ad hspecd hppd hidx hcap1 hnchd hpdd hld hnull1 hDLd hX'
      hw hzero hMs hkp hkh hcdt horig hsrc hdst hdstb hbhi hat0 hat hRg.p0 hcap' (hDI Jd.del) hU'
    have hFresh : σd.kheap p.bv = none := by
      apply hSD.kin p.bv ((hRg12 _).2 ((regionSet_iff' p p.bv 12 (by decide) hfit).2 ?_))
      change p.val ≤ p.val ∧ p.val < p.val + 2 ^ 12
      omega
    exact (Jdv.frameMakePool hh hE.2.1 Ad hFresh hppd hidx hpdd hld hcap1 hnull1 B'
      hw hFr hkh hkp hat hsrc hdst hcap' hMS).anyX arI
  have hD := decode_invocation_asid_controlXP arI Z.th hPl s ar σ Z.G hCR hFI J.ut hMO vsMpHyps_top hX.fin.1
    hX.fin.2.1 hX.fin.2.2.1 hX.fin.1.2.vs hX.fin.1.2.pt hX.fin.1.2.vo hX.fin.1.2.po hX.fin.1.2.pv lbl slbl hlM length
    buf ct hct hcur htcb J.kern.act (J.curRun.run hni) args hlen hargs extra excaps (Q := fun s' => P1.WritesIn st s s' W)
    (X := fun s' a' σ' => DomRel (L.mem s') (L.ksb s') σ' → VEAnyX (L := L) arI AR s' a' σ') hext'
    (fun _ => Jv.anyX arI) slot blk call don fp ci sl buffer
  -- the domain schedule (VsThX's `domFrame_asid_control`)
  have hS := hX.fin.1
  have hF : DomFrame (L := L) arI s ar σ lbl length slot .AsidControl blk call don fp buf extra slbl
      (args.map UScalar.bv) ci sl excaps buffer := by
    refine ⟨WP.spec_mono hD fun res hr => ?_, dk_spec_arch ⟨_, rfl⟩ hkt⟩
    rcases hr.2 with e | hw
    · rw [e]; exact ⟨rfl, fun _ _ => rfl⟩
    · refine ⟨hw.1, fun o ho => hw.2.2 _ ?_ ?_⟩
      · have := hS.2.vs.ksb_fit
        exact ksW_al (by omega) hS.2.vs.ksb_al (domOffs_lt' ho).1 (domOffs_lt' ho).2
      · rintro (h | h)
        · exact dom_not_foot hS ho h
        · apply h
          have := hS.2.vs.ksb_fit
          have hb : (ksW (L.ksb s) o).val = (L.ksb s).val + o.val := ksW_val (by have := (domOffs_lt' ho).1; omega)
          have := (domOffs_lt' ho).1
          rw [hb]; omega
  have hNative := DecOKMX.toXD arI (DecOKMQX.toX arI hD (fun _ _ _ h => h)) hF
    (okAll_specDec_asidControl fp slbl (args.map UScalar.bv) ci sl excaps buffer) hDR (fun _ _ _ hx hd => hx hd)
  refine WP.spec_mono hNative fun res post => ?_
  have hEq : specDecV fp slbl (args.map UScalar.bv) ci sl .AsidControl excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (specDec fp slbl (args.map UScalar.bv) ci sl .AsidControl excaps buffer) := rfl
  change VDispPostVEX (L := L) arI AR MR on rc σ blk call don
    (specDecV fp slbl (args.map UScalar.bv) ci sl .AsidControl excaps buffer) s res
  rw [hEq]
  rcases post with ⟨e, he, hs, ⟨e', hm, hRel⟩, hY⟩ | ⟨iv, hi, σ1, hst, y, hy, ⟨_, _, hr, -⟩, hY⟩
  · exact Or.inl ⟨e, he, hs, ⟨e', run_liftME_err hm, hRel⟩, hY⟩
  · have hArch : specDec fp slbl (args.map UScalar.bv) ci sl .AsidControl excaps buffer =
        Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.spec
            (Fl4Spec.archDecodeInvocation (Z := Unit) slbl (args.map UScalar.bv) ci sl .asidControlCap excaps)) := rfl
    have hi' := hi
    rw [hArch] at hi'
    obtain ⟨iv', rfl⟩ := decOut_liftME2_inv hi'
    refine Or.inr ⟨.base (.invokeArchObject (.spec iv')), hi.liftME, σ1, hst, y, hy, Or.inl ?_⟩
    rcases hr with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact ⟨h1, h2, hY⟩
    · exact (NoPre.perform_noErr blk call don (.invokeArchObject (.spec iv')) (fun h => h) σ1 y hy () h2).elim

/-- **The selected ASID control cap, every label** (`selectedAsidControl` at the selected decode's reads). -/
theorem VmEptState.selectedAsidControlS3 {MR : A → Fl4Spec.MachineState → Prop}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) [VxE Z] (hni : Entered σ)
    {ct cptr len buf lbl : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl .AsidControl ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s ar lbl len (cslotAddr sl) .AsidControl blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl .AsidControl exs buffer) s res ⦄ := by
  have h := J.selectedAsidControl (MR := MR) (lbl := lbl) hni q.current (args.map fun w => ⟨w⟩) q.length q.words ex exs q.extra
    blk call don fp (Fl4Spec.toBl cptr.bv) sl buffer on rc
  rw [zv_map_mk args] at h
  exact h

end

end Fl4Proofs.P3

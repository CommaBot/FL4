/-
P3 (line mmuAD, Stage 3 Wave 2, IPC-transfer bridge): **the send's transfer base step at `JAtZB`**.

`JAtZB.insDJXB` and `JAtZB.xferStepGJXB` are `JAtZ.insDJX` (P3/XTopJointGrant) and `JAtZ.xferStepGJX`
(P3/XTopJointXferG) at the `ext`-free part of the joint relation (a `VmEptState`'s `JAtZB`): the same statements
and proofs, with `JAtZ` read as `JAtZB` and the `JExt` step dropped (generated from them by textual edits).

No named premise. New file.
-/
import Fl4Proofs.P3.XTopJointXferG
import Fl4Proofs.P3.XTopJointSendDon
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P1 Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 16000000 in
/-- **`cdt::insert` of a derived cap between two CNode slots at `J`**
(module docstring, at `JAtZB`: `JAtZ.insDJX` without `ext`): the spec's `cap_insert`, `KeepCV`, FL4's slots after
(`insert_trace`), and `JAtZ` after at a new MDB ghost. -/
theorem JAtZB.insDJXB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {ps pd : U64} {rs rd : Nat} (hps : Z.th ps = some (.cnode rs)) (hpd : Z.th pd = some (.cnode rd))
    {idxs idxd : List Bool} (hls : idxs.length = rs) (hld : idxd.length = rd)
    {srcC : capability.Cap} (hsrcC : capAt (L.mem s) (cslotAddr (ps.bv, idxs)) = ok srcC)
    (hsnn : srcC ≠ .Null)
    (hdst : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null)
    (cc : capability.Cap) (ac : Fl4Spec.Cap) (hca : CapRel cc ac) (hcv : CapValid Z.th cc) (he : EncWf cc)
    (hcnn : cc ≠ .Null) (hsh : shape cc = shape srcC) (hbd : badgeF cc = badgeF srcC ∨ badgeF srcC = 0#u64)
    (hut : isUt srcC = true → ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (ps.bv, idxs))) (hzb : isZb srcC = false)
    (hkey : okey cc = okey srcC)
    (hv : ∀ P L4 L3 L2 L1 : Set U64, Vs.VCapOK P L4 L3 L2 L1 srcC → Vs.VCapOK P L4 L3 L2 L1 cc)
    (htu : Vs.TabUn cc → Vs.TabUn srcC) (hkr : Vs.Keyed2 cc srcC → cc = srcC) (hnt : ¬ Vs.TabUn cc)
    (huc : isUt srcC = true → cc = srcC) (hnat : Vs.NativeCap srcC → Vs.NativeCap cc)
    (hDs : DestCap Z.th (L.mem s) ps) (hDd : DestCap Z.th (L.mem s) pd) :
    cdt.insert st s cc (cslotAddr (ps.bv, idxs)) (cslotAddr (pd.bv, idxd)) ⦃ s' => ∃ σ',
      Fl4Spec.capInsert (Z := Unit) ac (ps.bv, idxs) (pd.bv, idxd) σ = ({((), σ')}, False) ∧
      KeepCV σ σ' ∧ Ipc.CnK σ σ' ∧ L.ksb s' = L.ksb s ∧
      (∀ y, IsSlot Z.th y → y ≠ cslotAddr (ps.bv, idxs) → y ≠ cslotAddr (pd.bv, idxd) →
        capV (L.mem s') y = capV (L.mem s) y) ∧
      capV (L.mem s') (cslotAddr (pd.bv, idxd)) = cc ∧
      capV (L.mem s') (cslotAddr (ps.bv, idxs)) = (fullF srcC cc).getD srcC ∧
      ∃ G' : MdbGhost, JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac Lst D s' a σ' ∧
        MdbStep (L.mem s) Z.G (L.mem s') G' ∧ P1.WritesIn st s s' (Sched.SlotWd Z.th) ∧
        (∀ n, n < tcbSlots → ∀ t, Z.th t = some .tcb →
          capAt (L.mem s') (slotOf t n) = capAt (L.mem s) (slotOf t n)) ⦄ := by
  have hX := J.xtop
  obtain ⟨hPl, ⟨hSt, hV, hM, hC, hI⟩, hFI, -, hMO, -, -⟩ := hX.rel
  have hAs : AbsSlot Z.th (ps.bv, idxs) := ⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩
  have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl (by simpa [hld] using hpd)⟩
  have hsm : cslotAddr (ps.bv, idxs) ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, srcC, hsrcC, hsnn⟩
  have hdnm : cslotAddr (pd.bv, idxd) ∉ Z.G.chains.flatten := fun h => by
    obtain ⟨-, c0, h0, hn⟩ := (hM.members _).1 h; rw [hdst] at h0; exact hn (eq_of_ok_eq h0).symm
  have hsd : cslotAddr (ps.bv, idxs) ≠ cslotAddr (pd.bv, idxd) := fun e => by
    rw [e, hdst] at hsrcC; exact hsnn (eq_of_ok_eq hsrcC).symm
  refine WP.spec_mono (WP.spec_and (WP.spec_and (insert_full_finG Z.th s σ Z.G hSt hV hPl hM hC hI hFI hps hpd hls
    hld hsrcC hsnn hdst cc ac hca hcv he hcnn hsh hbd hut hzb hkey hv)
    (Vs.insert_trace hPl s Z.G hM hsm hAd.isSlot hdnm hsrcC cc he))
    (insert_delinv_imp hPl s Z.G hM hsm hAd.isSlot hdnm hsrcC cc he hcnn (by rw [isZb_of_shape hsh]; exact hzb))) ?_
  rintro s' ⟨⟨⟨σ', G', hci, hSt', hV', hM', hC', hI', hFI', hstep, hG'⟩, hF, hoth, hdc, hsc⟩, hdi⟩
  have hmem : ((), σ') ∈ (Fl4Spec.capInsert (Z := Unit) ac (ps.bv, idxs) (pd.bv, idxd) σ).1 := by rw [hci]; rfl
  have hcn := capInsert_nkn ac _ _ σ _ hmem
  have hkc : KeepC σ σ' := keepC_of hcn (capInsert_nko ac _ _ σ _ hmem) (by
    rintro p (rfl | hp)
    · obtain ⟨cs, h, -⟩ := hSt.cnode ps rs hps; exact ⟨rs, cs, h⟩
    · rw [Set.mem_singleton_iff.1 hp]; obtain ⟨cs, h, -⟩ := hSt.cnode pd rd hpd; exact ⟨rd, cs, h⟩)
  have hMO' : MdbOKV (L.ksb s) (L.mem s') G' := (hstep huc).okv hMO
  have hw : P1.WritesIn st s s' (InSlot Z.th) := by
    refine ⟨hF.1, hF.2.1, fun b hb hn => hF.2.2 b hb fun ⟨y, k, hy, hk', e⟩ => hn ⟨y, hy, ?_⟩⟩
    have hf := hy.fit hPl
    have := hk'.lt
    have hv := wordOf_val (a := y) (k := k) (by omega)
    rw [e, hv]; omega
  have hw' : P1.WritesIn st s s' (Sched.SlotWd Z.th) :=
    ⟨hw.1, hw.2.1, fun b hb hn => hw.2.2 b hb fun h => hn (Sched.slotSpan_wd hPl hb h)⟩
  have hsv : capV (L.mem s) (cslotAddr (ps.bv, idxs)) = srcC := capV_of_capAt hsrcC
  have hdv : capV (L.mem s) (cslotAddr (pd.bv, idxd)) = .Null := capV_of_capAt hdst
  have hsb : ∀ p sb fi d, srcC = .Untyped p sb fi d → sb.val < 64 := fun _ _ _ _ e => by
    have h := hsrcC; rw [capAt_words, e] at h; exact (decode_encWf h).2
  have hTS : ∀ n, n < tcbSlots → ∀ t, Z.th t = some .tcb →
      capAt (L.mem s') (slotOf t n) = capAt (L.mem s) (slotOf t n) := by
    intro n hn t ht
    have hi : IsSlotAt Z.th t n := Or.inr ⟨ht, hn⟩
    rw [capAt_capV, capAt_capV, hoth _ ⟨t, n, hi, rfl⟩ (slotOf_ne_cn hPl hi ht hps hls)
      (slotOf_ne_cn hPl hi ht hpd hld)]
  have hX1 := XTopAt.slotStep hX hw' hcn hkc ⟨hSt', hV', hM', hC', hI'⟩ hFI' hMO' (hTS 1 (by decide))
  have hCU := coverUt_ins hAs.isSlot hsd hsv hdv hdc hsc hoth hsh huc hsb
  have horig : ∀ sl, σ'.isOriginalCap sl = true → σ.isOriginalCap sl = true ∨ AbsSlot Z.th sl := by
    intro sl h
    by_cases e : sl = (pd.bv, idxd)
    · right; rw [e]; exact hAd
    · left; rw [← capInsert_orig ac _ _ σ ((), σ') hmem sl e]; exact h
  have hUS : UtSrc Z.th (L.mem s) (L.mem s') σ σ' :=
    utSrc_ins hPl hM hC hC' hAs hsv hdv hdc hsc hoth hsh huc hut hsb hG'
      (fun hu => by rw [huc hu]; exact isPF_ut hI hsm hsv hu _)
  have hW : ∀ sl ∈ [(ps.bv, idxs), (pd.bv, idxd)], ∃ p r, sl.1 = p.bv ∧ Z.th p = some (.cnode r) ∧
      sl.2.length = r ∧ DestCap Z.th (L.mem s) p := by
    intro sl hsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl
    exacts [⟨ps, rs, rfl, hps, hls, hDs⟩, ⟨pd, rd, rfl, hpd, hld, hDd⟩]
  have hWC := hW
  replace hW : ∀ sl ∈ [(ps.bv, idxs), (pd.bv, idxd)], ∃ p r, sl.1 = p.bv ∧ Z.th p = some (.cnode r) ∧
      sl.2.length = r ∧ DestLive Z.th (L.mem s) (L.ksb s) p := fun sl hsl => by
    obtain ⟨p, r, h1, h2, h3, h4⟩ := hWC sl hsl
    exact ⟨p, r, h1, h2, h3, h4.live _⟩
  have hcW : ∀ y, IsSlot Z.th y → (∀ sl ∈ [(ps.bv, idxs), (pd.bv, idxd)], y ≠ cslotAddr sl) →
      capV (L.mem s') y = capV (L.mem s) y :=
    fun y hy hne => hoth y hy (hne _ (by simp)) (hne _ (by simp))
  have hoW : ∀ sl, σ'.isOriginalCap sl = true → σ.isOriginalCap sl = true ∨ sl ∈ [(ps.bv, idxs), (pd.bv, idxd)] := by
    intro sl h
    by_cases e : sl = (pd.bv, idxd)
    · right; rw [e]; simp
    · left; rw [← capInsert_orig ac _ _ σ ((), σ') hmem sl e]; exact h
  have hkcT : KeepCT σ σ' := KeepCT.of_cnK hcn
  have hX1' : XTopAt (L := L) AR (Z.mv G' Z.vs) s' a σ' := hX1
  have hgp : σ'.archState.x64GlobalPml4 = σ.archState.x64GlobalPml4 := by
    have e := congrArg (fun z => z.archState.x64GlobalPml4) hcn.1; exact e
  have hutc := J.cn_utc arI [(ps.bv, idxs), (pd.bv, idxd)] hW hcW hoW hUS hw hgp hM'
  have hKd : P1.DbgKeep st (P1.Heap.tcbs H) Cs s s' := dbgKeep_of_writes J.blk hw fun _ hb => J.inSlot_notDbg hb
  have hjc := J.jcov_cover hw.1 hM' hCU.1 hCU.2
    (fun q hq => J.deadP_slot hX1' hcn hkcT hw (J.jcov.dead q hq))
    (J.idleW_keep hX1'.fin.1.1.1 (CnStep.of_cnK hcn).idle (CnStep.of_cnK hcn).isc)
    (DXKeep.of_dbg hKd (J.tdkeep_slot hw))
  have hfh' : ∀ t, Z.th t = some .tcb → capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 3)) = .Null ∨
      ∃ ep b0 b1 b2 b3 b4, capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 3)) =
        .Endpoint ep b0 b1 b2 b3 b4 := by
    intro t ht
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    have e := hTS 3 (by decide) t ht
    rw [capAt_capV, capAt_capV] at e
    rw [cslot_tcb3, eq_of_ok_eq e, ← cslot_tcb3]; exact hJ.fh t ht
  obtain ⟨hJC, R⟩ := jowes_slotDFB J hX1' hcn hkcT hw hFI' hMO' (capInsert_nkz ac _ _ σ _ hmem)
    (typedKept_ins hAs.isSlot hsv hoth hdc hsc hsh) hfh'
    (let ⟨_, _, hJ⟩ := J.jpl; hJ.bfsT fun t ht => Or.inl (hTS 2 (by decide) t ht)) (hdi J.del) hCU.2 hjc horig hutc
  have hvT := vsSlotsT_insert hAs.isSlot hoth hdc (by rw [hsv]; exact hsc) (by rw [hsv]; exact hv)
    (by rw [hsv]; exact htu) (by rw [hsv]; exact hkey) (by rw [hsv]; exact hnat)
  -- `LiveDN` after (LiveFrame's `wstepC`: both written slots in CNodes named by CNode caps)
  have hsA : CapSimL ((fullF srcC cc).getD srcC) srcC := capSimL_fullF srcC cc
  have hZf : ∀ y, IsSlot Z.th y → ∀ p zt n, capV (L.mem s') y = .Zombie p zt n →
      ∃ y0, IsSlot Z.th y0 ∧ capV (L.mem s) y0 = .Zombie p zt n := fun y hy p zt n h => by
    by_cases eD : y = cslotAddr (pd.bv, idxd)
    · subst eD; rw [hdc] at h; subst h
      have := isZb_of_shape hsh; rw [hzb] at this; simp [isZb] at this
    by_cases eS : y = cslotAddr (ps.bv, idxs)
    · subst eS; rw [hsc] at h
      exact ⟨_, hAs.isSlot, by rw [hsv]; exact (hsA.zombie p zt n).1 h⟩
    · exact ⟨y, hy, by rw [← hoth y hy eS eD]; exact h⟩
  have hLv' := LiveDN.wstepCB J J.live hX1'
    (fun q hq => J.deadP_slot hX1' hcn hkcT hw (J.jcov.dead q (J.zD q hq))) hcn.idle hw
    [(ps.bv, idxs), (pd.bv, idxd)] hWC hcW hoW
    (fun sl hsl h => by
      exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl
      · rw [hsc] at h; exact hsnn ((hsA.null).1 h)
      · rw [hdc] at h; exact hcnn h)
    hZf
    (fun y0 hy0 hn => by
      by_cases eD : y0 = cslotAddr (pd.bv, idxd)
      · subst eD; exact absurd hdv hn
      by_cases eS : y0 = cslotAddr (ps.bv, idxs)
      · subst eS
        exact ⟨_, hAd.isSlot, by rw [hdc]; exact hcnn, by rw [hdc, hsv]; exact hsh⟩
      · exact ⟨y0, hy0, by rw [hoth y0 hy0 eS eD]; exact hn, by rw [hoth y0 hy0 eS eD]⟩)
  refine ⟨σ', hci, hcn.keepCV hkc, hcn, hw.1, hoth, hdc, hsc, G', ?_, hstep huc, hw', hTS⟩
  exact
    J.cs_frameV (hvn := J.vsShr hX1' hw.1
        (Vs.vsKeep_insert hAs.isSlot hoth hdc (by rw [hsv]; exact hsc) (by rw [hdv]; rfl) (by rw [hsv]; exact hkr) hnt)
        (Vs.ArchShr.of_objCn hcn.2 (by have e := congrArg Fl4Spec.AbstractState.archState hcn.1; exact e)))
      hw.1 hX1' (KBack.of_keepCT hkcT)
      (J.bfK (J.slot2Fr hkcT hX1'.rel.2.1.1 fun q hq => Or.inl (hTS 2 (by decide) q hq)) hvT) hJC R
      (J.vsc.step hvT) hLv' (fun p hp => J.zD p (ZTcb.of_zombies hZf hp)) (J.carry.of_objCn hkcT)
      (devFrom_kept J.mdbL hM' J.ut hCU.2) (J.carry.vsStep rfl hvT subset_rfl subset_rfl subset_rfl subset_rfl rfl hw.1 (ArchFwd.of_objCn hkcT)) (ArchFwd.of_objCn hkcT)

set_option maxHeartbeats 8000000 in
/-- **A wake in the frame `DWFr` up to `σa`, then a spec step to `σ'`, keeps
`JAtZ`** (XTopJointSendCall's `JAtZ.wake_postCI` for any step `σa → σ'`
with its frame facts; the scheduler invariants after given). -/
theorem JAtZB.wake_postGB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {n t : Fl4Spec.ObjRef}
    {s' : S} {σa σ' : Fl4Spec.State Unit}
    (hIR : IRel st Z.th σ.archState.x64CurrentCr3 Z.N Z.T Z.C Z.E Z.R Z.B Z.c s' σ')
    (hF : IFrame (L := L) Z.th s s') (hw : P1.WritesIn st s s' (CnW (st := st) Z.T Z.N Z.C Z.E Z.R Z.c s σ))
    (hblk : P1.BlkOK st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H) (P1.Heap.replies H)
      (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac s')
    (hfoot : P1.WritesIn st s s' (P1.KW st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H)
      (P1.EH H) s))
    (F : DWFr n t σ σa) (G : SkD σa σ') (hks1 : KSub σa σ') (hsz1 : SzKeep σa σ') (hyk1 : YKeep σa σ')
    (hmk1 : McpKeep σa σ')
    (hbk1 : ∀ p x, σa.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbIpcBuffer = x.tcbIpcBuffer)
    (hrb1 : KhRB σa σ') (hkz1 : KSz σa σ') (hkb1 : KBack σa σ') (hfk1 : IpcFrKeep σa σ')
    (hck1 : (∀ q y n, σa.kheap q = some (.schedContext y n) → ∃ y', σ'.kheap q = some (.schedContext y' n) ∧
      y'.scReplies = y.scReplies) ∧
      (∀ q x, σa.kheap q = some (.reply x) → ∃ x', σ'.kheap q = some (.reply x') ∧ x'.replySc = x.replySc) ∧
      (∀ p x n, σ'.kheap p = some (.schedContext x n) → ∃ x0, σa.kheap p = some (.schedContext x0 n)))
    (hrep1 : ∀ q x, σ'.kheap q = some (.reply x) → σa.kheap q = some (.reply x))
    (hao1 : ∀ q ao, σa.kheap q = some (.archObj ao) → σ'.kheap q = some (.archObj ao))
    (hkq : ∀ q ∈ D, σ'.kheap q.bv = σa.kheap q.bv)
    (I3 : Inv σ') (B3 : BlockedScActive σ') (hAI3 : ActIdle σ')
    (hcur3 : σ'.schedulerAction = .chooseNewThread ∨ CurInv σ') (hrun3 : CurRunM σ')
    (hown3 : CurOwnW Z.T Z.C σ') (hoff3 : OffOK σ') (hnsc3 : NSC Z.N Z.C σ') (hiso3 : IpcSorted σ')
    (hRR : ∀ d ∈ Z.R, ∀ xr, σ.kheap d.bv = some (.reply xr) → xr.replyTcb = some t →
      Detached Z.C Lst d ∧ L.mem s (rNextA d) = 0#u64 ∧ L.mem s (rPrevA d) = 0#u64)
    (ht : ∀ q ∈ D, q.bv ≠ t) :
    ∃ V' : XVs, JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac Lst D s' a σ' := by
  have hAR : AR a σ.archState.x64CurrentCr3 := J.xtop.fin.1.1.2.2.2.2.2.2
  obtain ⟨V', hX3⟩ := XTopAt.irel_same J.xtop hIR hAR hF.1 (G.cdt.trans F.sk.cdt) (G.orig.trans F.sk.orig)
    (F.ksub.trans hks1) hF.2
  have hks : L.ksb s' = L.ksb s := hF.2
  obtain ⟨k1, k2, kb, k3, k4⟩ := J.cnW_keeps hw
  have ck0 := F.callKeep
  have ck : (∀ q y n, σ.kheap q = some (.schedContext y n) → ∃ y', σ'.kheap q = some (.schedContext y' n) ∧
      y'.scReplies = y.scReplies) ∧
      (∀ q x, σ.kheap q = some (.reply x) → ∃ x', σ'.kheap q = some (.reply x') ∧ x'.replySc = x.replySc) ∧
      (∀ p x n, σ'.kheap p = some (.schedContext x n) → ∃ x0, σ.kheap p = some (.schedContext x0 n)) := by
    refine ⟨fun q y n hq => ?_, fun q x hq => ?_, fun p x n hp => ?_⟩
    · obtain ⟨y', h1, h2⟩ := ck0.1 q y n hq
      obtain ⟨y'', h1', h2'⟩ := hck1.1 q y' n h1
      exact ⟨y'', h1', h2'.trans h2⟩
    · obtain ⟨x', h1, h2⟩ := ck0.2.1 q x hq
      obtain ⟨x'', h1', h2'⟩ := hck1.2.1 q x' h1
      exact ⟨x'', h1', h2'.trans h2⟩
    · obtain ⟨x0, h0⟩ := hck1.2.2 p x n hp
      exact ck0.2.2 p x0 n h0
  have hCR' : CallRel (L.mem s') Z.R Z.C σ' Lst :=
    J.call.frame k3 k4 (fun q _ y n hy => ck.1 _ y n hy) (fun d _ x hx => ck.2.1 _ x hx)
  have hRP' := J.rp.frame hks ck.2.2
  have hRF' : RFree (L.mem s') Z.R Z.C σ' Lst := by
    intro d hd hfd
    obtain ⟨y, hy, hyt⟩ := hfd
    have hy' : σa.kheap d.bv = some (.reply y) := hrep1 _ _ hy
    obtain ⟨x, hx, -, hc⟩ := F.replyB hy'
    obtain ⟨e1, e2⟩ := k4 d hd
    rcases hc with e | ⟨hxt, -⟩
    · obtain ⟨h1, h2, h3⟩ := J.rfree d hd ⟨x, hx, e ▸ hyt⟩
      exact ⟨h1, by rw [e2]; exact h2, by rw [e1]; exact h3⟩
    · obtain ⟨h1, h2, h3⟩ := hRR d hd x hx hxt
      exact ⟨h1, by rw [e2]; exact h2, by rw [e1]; exact h3⟩
  have hDbg := J.kw_dbg hfoot
  have hKd := J.kw_dbgKeep hfoot
  have hS3 : SchedRel st Z.N Z.T Z.C Z.c s' σ' := hIR.2.2.1
  have hidl0 : σ'.idleThread = σ.idleThread := G.idle.trans F.sk.idle
  have hisc0 : σ'.idleSc = σ.idleSc := G.isc.trans F.sk.isc
  have hdead : ∀ q ∈ D, DeadP (L := L) H s' q :=
    J.deadP_dfrCI F hkq hidl0 hS3 hIR.1 hw k3 hAI3.1
      (J.yld.frame k2 (F.ykeep.trans hyk1)) (F.ykeep.trans hyk1) ht
  have hsz : SzKeep σ σ' := fun p y n hp => by
    obtain ⟨y0, hy0⟩ := hsz1 p y n hp
    exact F.szKeep p y0 n hy0
  have hjpl : ∃ Tr Cq, JPlaced (L := L) Z.th H Tr Cq s' σ' := by
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    exact ⟨Tr, Cq, hJ.same hF.1 (fun q y n _ hq => hsz q.bv y n hq) hks (J.cnW_irq hw)
      (J.idleW_keep hS3 hidl0 hisc0).2⟩
  have hkern := J.kern_keep hks hw.2.1 hS3 (G.ct.trans F.sk.ct) (G.csc.trans F.sk.csc)
    (fun sl h => Or.inl (by rw [← F.sk.orig, ← G.orig]; exact h))
    (by rw [G.arch, F.sk.arch])
    (fun q ao h => hao1 q ao (F.othF h (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e)
        (fun _ e => by cases e) (fun _ e => by cases e))) hDbg
    (D' := D)
  have hRR' := J.rrecv.frame k4 (F.khrb.trans hrb1)
  have hbuf : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbIpcBuffer = x.tcbIpcBuffer :=
    fun p x hp => by
      obtain ⟨y, hy, e⟩ := F.bufKeep p x hp
      obtain ⟨z, hz, e'⟩ := hbk1 p y hy
      exact ⟨z, hz, e'.trans e⟩
  have R : JRest (L := L) arI (Z.mv Z.G V') H Cs Ac Lst D s' σ' :=
    ⟨hCR', hRF', hRR', J.yld.frame k2 (F.ykeep.trans hyk1),
      J.mcp.frame k1 (F.mcpKeep.trans hmk1), J.buf.frame kb hbuf, hRP',
      J.apart.sc_frame hks hsz, hjpl, J.jcov_keep hks hF.1 hdead (J.idleW_keep hS3 hidl0 hisc0)
        (DXKeep.of_dbg hKd (J.cnW_td hw)), hkern,
      J.cnW_utc hw hF.1 (G.cdt.trans F.sk.cdt) (G.orig.trans F.sk.orig) (G.arch.trans F.sk.arch) hDbg,
      hnsc3, I3, hcur3, hown3, hoff3, hAI3, B3, hiso3, hrun3, hblk⟩
  have hC0 := JCs.sameB J hF.1 (F.ksz.trans hkz1)
  have hC : JCs (L := L) (Z.mv Z.G V') s' σ' := ⟨hC0.del, hC0.ut, hC0.finM, hC0.sfree⟩
  exact ⟨Z.vs, J.cs_frameI hks hX3 hw (fun b hb => Ipc.CnW.oobj J.xtop.fin.1.1.1 hb) (fun b hb => J.cnW_nv hb) (G.arch.trans F.sk.arch) (fun q ao h => hao1 q ao (F.othF h (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e)
        (fun _ e => by cases e) (fun _ e => by cases e))) hsz hF.1 (F.kback.trans' hkb1) (F.ipcFr.trans hfk1) hC R hKd (G.orig.trans F.sk.orig) (J.idleW_keep hS3 hidl0 hisc0).1 J.zD⟩

end

section XferG
open Fl4Proofs.P1
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 64000000 in
/-- **The transfer step of `send_ipc` to a waiting receiver at `J`, any
grant, with the base step's data (`XferBase`)** (module docstring): on `IRel` inside the dequeued interval
(`xferStepJ` without a receive buffer, `do_ipc_transfer_grantG` with one),
P1's hole by `xfer_all`/`blkX_bufw` (an insert's slot words first by
`capw_bx`, split by `mixS`); and a base `(y, σy)` for the way back to `JAtZ`:
`(s, σ)` without an insert, else FL4's insert redone at `s` (`JAtZ.insDJ`, the
same slot words as the actual insert's by `insWords_cong`) and the spec's
`cap_insert` at `σ` (the actual one's outcome patched, `capInsert_patch`),
from which the writes are again `CnW`/`KW` and the receiver's buffer words. -/
theorem JAtZB.xferStepGJXB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {e : U64} {ep0 : Fl4Spec.Endpoint} (hk : σ.kheap e.bv = some (.endpoint ep0)) (o : Fl4Spec.Endpoint)
    {s1 : S} (hR1 : EpStateRel Z.T Z.E Z.R Z.B (L.mem s1) (Notif.updK σ e.bv (.endpoint o)))
    (hS1 : SRN st Z.N Z.T (SRS st Z.T (SRT st Z.th σ.archState.x64CurrentCr3 Z.N Z.T Z.C Z.E Z.R Z.B Z.c
      (SRE st Z.N Z.T Z.C Z.E Z.R Z.B Z.c))) s1 (Notif.updK σ e.bv (.endpoint o)))
    (hW1 : P1.WritesIn st s s1 (CnW (st := st) Z.T Z.N Z.C Z.E Z.R Z.c s σ))
    (F1 : P1.Foot st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s1)
    {snd rcv : U64} (hs : snd ∈ Z.T) (hr : rcv ∈ Z.T) (hne : snd ≠ rcv) {xs xr : Fl4Spec.Tcb}
    (hks : σ.kheap snd.bv = some (.tcb xs)) (hkr : σ.kheap rcv.bv = some (.tcb xr)) (hf : xs.tcbFault = none)
    (badge : U64) (grant : Bool) {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (h : P1.SchedQueuesInvX st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H X s1 Q Rq)
    (hB : P1.BoundInv st (P1.Heap.tcbs H) Ac s1)
    (hX : P1.XInv st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) (P1.Heap.frame H) (P1.Heap.replies H) (P1.Heap.scs H)
      (P1.Heap.ntfns H) (P1.Heap.scBits H) s1)
    (hSc : P1.SCsOK st (P1.Heap.tcbs H) (P1.Heap.omega H) (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) Ac s1)
    (hSg : P1.SgOK st (P1.Heap.omega H) (P1.Heap.frame H) s1) :
    ipc.do_ipc_transfer st arI s1 a snd e badge grant rcv ⦃ s2 => ∃ (x' : Fl4Spec.Tcb)
      (um : Fl4Spec.Word → Fl4Spec.Word8) (y : S) (σy : Fl4Spec.State Unit) (G' : MdbGhost),
      JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac Lst D y a σy ∧
      XferBase (L := L) Z s y σ σy G' ∧
      Fl4Spec.doIpcTransfer (Z := Unit) snd.bv (some e.bv) badge.bv grant rcv.bv (Notif.updK σ e.bv (.endpoint o)) =
        ({((), Notif.updK (Endp.setUm (Notif.updK σy e.bv (.endpoint o)) um) rcv.bv (.tcb x'))}, False) ∧
      x' = { xr with tcbArch := x'.tcbArch } ∧
      EpStateRel Z.T Z.E Z.R Z.B (L.mem s2)
        (Notif.updK (Endp.setUm (Notif.updK σy e.bv (.endpoint o)) um) rcv.bv (.tcb x')) ∧
      SRN st Z.N Z.T (SRS st Z.T (SRT st Z.th σ.archState.x64CurrentCr3 Z.N Z.T Z.C Z.E Z.R Z.B Z.c
        (SRE st Z.N Z.T Z.C Z.E Z.R Z.B Z.c))) s2
        (Notif.updK (Endp.setUm (Notif.updK σy e.bv (.endpoint o)) um) rcv.bv (.tcb x')) ∧
      Agree (L.mem s1) (L.mem s2) (fun b => AllTF Z.T b ∧ ¬ RcvReg rcv b ∧ ¬ BufW Z.B b) ∧
      P1.WritesIn st y s2 (fun b => CnW (st := st) Z.T Z.N Z.C Z.E Z.R Z.c y σy b ∨ RcvBufW xr b) ∧
      P1.WritesIn st y s2 (fun b => P1.KW st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H)
        (P1.Heap.scBits H) (P1.EH H) y b ∨ RcvBufW xr b) ∧
      P1.SchedQueuesInvX st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H X s2 Q Rq ∧
      P1.BoundInv st (P1.Heap.tcbs H) Ac s2 ∧
      P1.XInv st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) (P1.Heap.frame H) (P1.Heap.replies H) (P1.Heap.scs H)
        (P1.Heap.ntfns H) (P1.Heap.scBits H) s2 ∧
      P1.SCsOK st (P1.Heap.tcbs H) (P1.Heap.omega H) (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) Ac s2 ∧
      P1.SgOK st (P1.Heap.omega H) (P1.Heap.frame H) s2 ∧
      (∀ y' ∈ P1.Heap.tcbs H, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 →
        L.mem s2 (core.num.U64.wrapping_add y' K) = L.mem s1 (core.num.U64.wrapping_add y' K)) ∧
      L.ksb y = L.ksb s ∧ KeepCV σ σy ∧ CnK σ σy ∧
      (∀ q, (∀ r cs, σ.kheap q ≠ some (.cnode r cs)) → σy.kheap q = σ.kheap q) ⦄ := by
  have hI := J.xtop.irelK J.ks J.buf
  have hP0 := J.ip
  have hP := hP0.e
  have hH := ipcCore_top (st := st) (th := Z.th) (cr := σ.archState.x64CurrentCr3) (N := Z.N) (C := Z.C)
    (c := Z.c) hP
  have hTe : Z.T = P1.Heap.tcbs H := J.tcbs_eq.1
  have hTP : P1.TcbPlaced (P1.Heap.tcbs H) := h.tcbs
  have hr1 : rcv ∈ P1.Heap.tcbs H := J.zH.1 rcv hr
  have hse : snd.bv ≠ e.bv := kheap_ne hks hk (fun _ h1 h2 => by subst h1; cases h2)
  have hre : rcv.bv ≠ e.bv := kheap_ne hkr hk (fun _ h1 h2 => by subst h1; cases h2)
  have hks1 : (Notif.updK σ e.bv (.endpoint o)).kheap snd.bv = some (.tcb xs) := by simp [hse, hks]
  have hkr1 : (Notif.updK σ e.bv (.endpoint o)).kheap rcv.bv = some (.tcb xr) := by simp [hre, hkr]
  obtain ⟨hOK, hBC, -⟩ := J.xferH
  have hOK1 : Endp.IpcBufCapOK (Notif.updK σ e.bv (.endpoint o)) := ipcBufCapOK_epStep hOK (EpStep.ep hk)
  have hBC1 : Endp.BufCover Z.T Z.B (Notif.updK σ e.bv (.endpoint o)) := bufCover_epStep hBC (EpStep.ep hk)
  have hdth : Z.th rcv = some .tcb := by
    obtain ⟨⟨⟨G0, hB0'⟩, -⟩, -⟩ := (IpcRel.toSRN hI.1 hI.2).1.1
    exact Ipc.RelTopB.tcbT hB0' hkr
  have hUd := J.rbufU hr hdth hkr
  have hIF : IFrame (L := L) Z.th s s1 := IRel.iframe_of hI hW1 fun b hb => CnW.oobj hI.2.2.1 hb
  have cXr : ∀ {s' : S} {σ' : Fl4Spec.State Unit} {b : U64}, XferRegW (P1.Heap.tcbs H) ∅ b →
      CnW (st := st) Z.T Z.N Z.C Z.E Z.R Z.c s' σ' b := by
    intro s' σ' b hb
    rcases hb with ⟨y, hy, K, h1', h2', -, eb⟩ | hb
    · have hyT : y ∈ Z.T := by rw [hTe]; exact hy
      refine Or.inl (Or.inr ⟨y, hyT, K.val, h1', by omega, by omega, by omega, by omega, ?_⟩)
      rw [eb]; exact tfield_val (hP.tcb y hyT) (by omega)
    · exact absurd hb (Set.notMem_empty _)
  have kXr : ∀ {s' : S} {b : U64}, XferRegW (P1.Heap.tcbs H) ∅ b → P1.KW st (P1.Heap.tcbs H) Cs (P1.Heap.frame H)
      (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s' b := by
    intro s' b hb
    rcases hb with ⟨y, hy, K, h1', h2', h3', eb⟩ | hb
    · exact Or.inl ⟨y, hy, K, by omega, by omega, by omega, by omega, eb⟩
    · exact absurd hb (Set.notMem_empty _)
  cases hrb : Endp.ipcBufOf true xr with
  | none =>
    refine WP.spec_mono (xferStepJ hP0 hP (hH.epHyps hP0) s1 a _ hR1 hS1 hOK1 hBC1 hs hr hne hks1 hkr1 hf e badge
      grant (Or.inr (Or.inr (Or.inr hrb))) hTP hr1 h hB hX hSc hSg
      (fun b hb => ⟨(hUd b hb).1.ksb hW1.1, (hUd b hb).2⟩)) ?_
    rintro s2 ⟨x2, um2, e2, hx2, hR2, hS2, hA2, w2, h2, hB2, hX2, hSc2, hSg2, f2⟩
    have hN2 := ntfn_lift_rcv (x' := x2) hP0.toC hS1.2 hR2 hr hA2 (fun p hp => by simp [hp]) hkr1 (by simp)
      (by rw [hx2])
    exact ⟨x2, um2, s, σ, Z.G, J, Or.inl ⟨rfl, rfl, rfl⟩, e2, hx2, hR2, ⟨hS2.1, hN2⟩, hA2.mono fun b hb => ⟨hb.2.1, hb.2.2⟩,
      (hW1.mono fun b hb => Or.inl hb).trans1 (w2.mono fun b hb => hb.imp_left cXr),
      footW_trans (footW_of F1) (w2.mono fun b hb => hb.imp_left kXr), h2, hB2, hX2, hSc2, hSg2, f2, rfl,
      KeepCV.refl σ, CnK.refl σ, fun q _ => rfl⟩
  | some rp =>
    have hU' : ∀ b ∈ rbList ⟨rp⟩, P1.OutsideObjs st (P1.Heap.tcbs H) Cs s1 b ∧
        (∀ e, (H e = some .ep ∨ H e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val) ∧
        b ∉ P1.Heap.frame H := fun b hb =>
      ⟨(hUd b ⟨rp, hrb, mem_rbList.1 hb⟩).1.ksb hW1.1, (hUd b ⟨rp, hrb, mem_rbList.1 hb⟩).2⟩
    refine WP.spec_mono (do_ipc_transfer_grantGV hH (epBufHyps_bufC Z.T) (epBufMapHyps_bufC hP0) hP0 hP s1 a _ hR1 hS1
      hs hr hne hks1 hkr1 hf hrb hOK1 hBC1 e badge grant hTP hr1) ?_
    rintro s2 ⟨σ', x', hspec, hR2, hS2, hA2, -, -, hx', hWg, htr⟩
    rcases htr with ⟨um, rfl, hSS⟩ | ⟨s1', x1, um0, caps, slots, sk', σc, um, hS1', hks1', hrec, rfl, hSSk, hsrcL, hDL⟩
    · -- no insert
      have hWg' : P1.WritesIn st s1 s2 (fun b => XferRegW (P1.Heap.tcbs H) ∅ b ∨ RBufW ⟨rp⟩ b) := by
        refine ⟨hWg.1, hWg.2.1, fun b hb hn => ?_⟩
        by_cases hsw : SlotWd Z.th b
        · obtain ⟨a', ha', k, hk', rfl⟩ := hsw
          exact SlotsSame.wd hSS ha' hk'
        · exact hWg.2.2 b hb fun h' => h'.elim (fun h' => hn (Or.inl h')) fun h' => h'.elim (fun h' => hn (Or.inr h')) hsw
      obtain ⟨h2, hB2, hX2, hSc2, hSg2, -, -, -, -, f2⟩ := blkX_bufw (l := rbList ⟨rp⟩) h hB hX hSc hSg hU'
        (hWg'.mono fun b hb => hb.imp_right mem_rbList.2)
      exact ⟨x', um, s, σ, Z.G, J, Or.inl ⟨rfl, rfl, rfl⟩, hspec, hx', hR2, hS2, hA2,
        (hW1.mono fun b hb => Or.inl hb).trans1 (hWg'.mono fun b hb => hb.imp cXr fun h' => ⟨rp, hrb, h'⟩),
        footW_trans (footW_of F1) (hWg'.mono fun b hb => hb.imp kXr fun h' => ⟨rp, hrb, h'⟩), h2, hB2, hX2, hSc2,
        hSg2, f2, rfl, KeepCV.refl σ, CnK.refl σ, fun q _ => rfl⟩
    · -- one insert: the base `(y, σy)`
      obtain ⟨cv, c', a', ps, pd, rs, rd, idx, idxd, sk, σk, hps, hpd, hls, hld, ⟨j, hj, hsl⟩, hslots, hsrcC1, hsnn,
        hdst1, hca, hcv, he', hcnn, hsh, hbd, hnu, hzb, hkey, hv, htu, hkr2, hnt2, huc, hnat, hvt, hSk, hiw, -, ⟨um1, hσk⟩, hci⟩ := hrec
      have hX0 := J.xtop
      obtain ⟨hPl, ⟨hSt, hV, hM, hC, hI'⟩, -, -, -, -, -⟩ := hX0.rel
      have hAs : AbsSlot Z.th (ps.bv, idx) := ⟨ps, rfl, Or.inl (by simpa [hls] using hps)⟩
      have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl (by simpa [hld] using hpd)⟩
      have hSs1 : SlotsSame Z.th (L.mem s) (L.mem s1') := SlotsSame.trans' hIF.1 hS1'
      have hSsk : SlotsSame Z.th (L.mem s) (L.mem sk) := SlotsSame.trans' hSs1 hSk
      have hsrcC : capAt (L.mem s) (cslotAddr (ps.bv, idx)) = ok cv := by
        rw [← SlotsSame.capAt hSs1 hAs.isSlot]; exact hsrcC1
      have hdst : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null := by
        rw [← SlotsSame.capAt hSs1 hAd.isSlot]; exact hdst1
      have hsd : cslotAddr (ps.bv, idx) ≠ cslotAddr (pd.bv, idxd) := fun e0 => by
        rw [e0, hdst] at hsrcC; exact hsnn (eq_of_ok_eq hsrcC).symm
      have hsm : cslotAddr (ps.bv, idx) ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, cv, hsrcC, hsnn⟩
      have hdnm : cslotAddr (pd.bv, idxd) ∉ Z.G.chains.flatten := fun h0 => by
        obtain ⟨-, c0, h0', hn0⟩ := (hM.members _).1 h0
        rw [hdst] at h0'; exact hn0 (eq_of_ok_eq h0').symm
      have hnxS : nextOf (L.mem s) (cslotAddr (ps.bv, idx)) = 0#u64 ∨
          (IsSlot Z.th (nextOf (L.mem s) (cslotAddr (ps.bv, idx))) ∧
            nextOf (L.mem s) (cslotAddr (ps.bv, idx)) ≠ cslotAddr (pd.bv, idxd) ∧
            nextOf (L.mem s) (cslotAddr (ps.bv, idx)) ≠ cslotAddr (ps.bv, idx)) := by
        rcases hM.next_mem hsm with h0 | ⟨h1', h2'⟩
        · exact Or.inl h0
        · exact Or.inr ⟨((hM.members _).1 h1').1, fun e0 => hdnm (e0 ▸ h1'), h2'⟩
      have hnxW : nextOf (L.mem s) (cslotAddr (ps.bv, idx)) = 0#u64 ∨
          IsSlot Z.th (nextOf (L.mem s) (cslotAddr (ps.bv, idx))) := hnxS.imp_right And.left
      have hut : isUt cv = true → ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (ps.bv, idx)) := by
        intro hu0 y hy
        obtain ⟨z, hz⟩ := desc_tail_child hy
        exact hnu hu0 ((hC.has_child_iff hPl hAs).2 ⟨z, hz⟩)
      obtain ⟨ps', hps1, hDs⟩ := hsrcL j hj
      have eps : ps' = ps := P1.eq_of_bv (by rw [← hps1, hsl])
      rw [eps] at hDs
      obtain ⟨pd', hpd1, hDd⟩ := hDL (pd.bv, idxd) (by rw [hslots]; exact List.mem_singleton_self _)
      have epd : pd' = pd := P1.eq_of_bv hpd1.symm
      rw [epd] at hDd
      obtain ⟨y, -, ⟨⟨σy, hci', hKCV, hCnK, hksy, hothy, hdcy, hscy, G', Jy, hmSy, hwSy, hTSy⟩, hiwy⟩, hwy⟩ := spec_exists
        (WP.spec_and (WP.spec_and (J.insDJXB hps hpd hls hld hsrcC hsnn hdst c' a' hca hcv he' hcnn hsh (Or.inl hbd) hut
          hzb hkey hv htu hkr2 hnt2 huc hnat (hDs.same (SlotsSame.symm' hIF.1)) (hDd.same (SlotsSame.symm' hIF.1))) (insert_mem hPl s c' _ _ hAs.isSlot hAd.isSlot hsd cv hsrcC hnxS))
          (insert_ws hPl s c' _ _ hAs.isSlot hAd.isSlot cv hsrcC hnxW))
      have hSy2 : SlotsSame Z.th (L.mem y) (L.mem s2) :=
        SlotsSame.trans' (insWords_cong hSsk hAs.isSlot hAd.isSlot hiwy hiw) hSSk
      -- the spec: the actual insert's outcome is `σy` patched
      obtain ⟨css, hkps, hwfs, hslS⟩ := hSt.cnode ps rs hps
      obtain ⟨csd, hkpd, hwfd, hslD⟩ := hSt.cnode pd rd hpd
      obtain ⟨c0, srcA, hc0, hcs0, -⟩ := hslS idx hls
      obtain ⟨c1, ac1, hc1, hcs1, hr1'⟩ := hslD idxd hld
      have hc1n : c1 = .Null := by
        have : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok c1 := hc1
        rw [hdst] at this; exact (eq_of_ok_eq this).symm
      subst hc1n
      have hac1 : ac1 = .nullCap := by rw [← hr1'.2]; rfl
      subst hac1
      have hne' : (ps.bv, idx) ≠ (pd.bv, idxd) := fun e0 => hsd (congrArg cslotAddr e0)
      have hpse : ps.bv ≠ e.bv := kheap_ne hkps hk (fun _ h1 h2 => by subst h1; cases h2)
      have hpde : pd.bv ≠ e.bv := kheap_ne hkpd hk (fun _ h1 h2 => by subst h1; cases h2)
      have hpsr : ps.bv ≠ rcv.bv := kheap_ne hkps hkr (fun _ h1 h2 => by subst h1; cases h2)
      have hpdr : pd.bv ≠ rcv.bv := kheap_ne hkpd hkr (fun _ h1 h2 => by subst h1; cases h2)
      have hτs : σk.kheap ps.bv = σ.kheap ps.bv := by rw [hσk]; simp [hpse, hpsr]
      have hτd : σk.kheap pd.bv = σ.kheap pd.bv := by rw [hσk]; simp [hpde, hpdr]
      have hτc : σk.cdt = σ.cdt := by rw [hσk]; rfl
      have hτo : σk.isOriginalCap = σ.isOriginalCap := by rw [hσk]; rfl
      obtain ⟨σ'', h1'', h2''⟩ := capInsert_patch a' hkps hwfs hls hcs0 hkpd hwfd hld hcs1 hne' hτs hτd hτc hτo
      obtain ⟨σ3, h13, h23⟩ := capInsert_patch a' hkps hwfs hls hcs0 hkpd hwfd hld hcs1 hne' rfl rfl rfl rfl
      have e1 : σ'' = σy := by
        rw [hci'] at h1''; have := congrArg Prod.fst h1''
        simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at this; exact this.symm
      have e3 : σ3 = σy := by
        rw [hci'] at h13; have := congrArg Prod.fst h13
        simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at this; exact this.symm
      subst e3 e1
      have hself : patchK (fun q => q = ps.bv ∨ q = pd.bv) σ'' σ = σ'' := patchK_self_of h13 h23
      have hσc : σc = patchK (fun q => q = ps.bv ∨ q = pd.bv) σ'' σk := by
        rw [hci] at h2''; have := congrArg Prod.fst h2''
        simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, true_and] at this; exact this
      have hrP : ¬ (rcv.bv = ps.bv ∨ rcv.bv = pd.bv) := fun h0 => h0.elim (fun h0 => hpsr h0.symm) fun h0 => hpdr h0.symm
      have heP : ¬ (e.bv = ps.bv ∨ e.bv = pd.bv) := fun h0 => h0.elim (fun h0 => hpse h0.symm) fun h0 => hpde h0.symm
      have hfin : Notif.updK (Endp.setUm σc um) rcv.bv (.tcb x') =
          Notif.updK (Endp.setUm (Notif.updK σ'' e.bv (.endpoint o)) um) rcv.bv (.tcb x') := by
        rw [hσc, hσk, patchK_setUm, patchK_updK _ _ hrP, patchK_setUm, patchK_updK _ _ heP, hself,
          Endp.setUm_setUm, updK_um_updK]
      rw [hfin] at hspec hR2 hS2
      have hksy' : L.ksb s = L.ksb y := hksy.symm
      have hzC : SzKeepC Z.C σ'' σ := fun sc _ x n hx =>
        ⟨x, hCnK.other hx (fun r cs h0 => by cases h0) (fun x h0 => by cases h0)⟩
      have hyk : ∀ q, (∀ r cs, σ.kheap q ≠ some (.cnode r cs)) → σ''.kheap q = σ.kheap q := by
        intro q hq
        rw [← hself, patchK_kheap]
        by_cases hq' : q = ps.bv ∨ q = pd.bv
        · rcases hq' with rfl | rfl
          · exact absurd hkps (hq _ _)
          · exact absurd hkpd (hq _ _)
        · rw [if_neg hq']
      -- P1: the insert's slot words first, by `capw_bx`
      set lI := insWl (L.mem sk) (cslotAddr (ps.bv, idx)) (cslotAddr (pd.bv, idxd)) with hlI
      have hnxk : nextOf (L.mem sk) (cslotAddr (ps.bv, idx)) = nextOf (L.mem s) (cslotAddr (ps.bv, idx)) := by
        unfold nextOf; rw [SlotsSame.wd hSsk hAs.isSlot off24]
      have hlW : ∀ b ∈ lI, SlotWd Z.th b := by
        intro b hb
        simp only [hlI, insWl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hb
        · exact ⟨_, hAd.isSlot, _, off0, rfl⟩
        · exact ⟨_, hAd.isSlot, _, off8, rfl⟩
        · exact ⟨_, hAd.isSlot, _, off16, rfl⟩
        · exact ⟨_, hAd.isSlot, _, off24, rfl⟩
        · exact ⟨_, hAs.isSlot, _, off0, rfl⟩
        · exact ⟨_, hAs.isSlot, _, off8, rfl⟩
        · exact ⟨_, hAs.isSlot, _, off24, rfl⟩
        · split at hb
          · simp at hb
          · rename_i h0
            simp only [List.mem_singleton] at hb
            subst hb
            rw [hnxk] at h0 ⊢
            exact ⟨_, hnxW.resolve_left h0, _, off16, rfl⟩
      have halI : ∀ b ∈ lI, P1.Aligned b := fun b hb => by
        obtain ⟨a', ha', k, hk', rfl⟩ := hlW b hb
        exact slot_word_aligned hPl ha' hk'
      have hSC := J.slotCapW (fun t ht K hK => P1.tlow_slots t ht K hK)
      obtain ⟨hu1, hBu, hXu, hScu, hSgu, -, -, -, -, fu, -⟩ := P1.capw_bx h hB hX hSc hSg
        (mixS_from (s := s1) (t := s2) halI) fun b hb => hSC b (hlW b hb)
      have hS1k : SlotsSame Z.th (L.mem s1) (L.mem sk) := SlotsSame.trans' hS1' hSk
      have hwu : P1.WritesIn st (mixS (L := L) s1 s2 lI) s2
          (fun b => XferRegW (P1.Heap.tcbs H) ∅ b ∨ b ∈ rbList ⟨rp⟩) := by
        refine ⟨by rw [mixS_ksb]; exact hWg.1, by rw [mixS_cpu]; exact hWg.2.1, fun b hb hn => ?_⟩
        rw [mixS_mem s1 s2 lI halI hb]
        split
        · rfl
        · rename_i hbl
          by_cases hsw : SlotWd Z.th b
          · obtain ⟨a', ha', k, hk', rfl⟩ := hsw
            rw [SlotsSame.wd hSSk ha' hk', insWords_out hiw ha' hk' hbl]
            exact SlotsSame.wd hS1k ha' hk'
          · exact hWg.2.2 b hb fun h' => h'.elim (fun h' => hn (Or.inl h'))
              fun h' => h'.elim (fun h' => hn (Or.inr (mem_rbList.2 h'))) hsw
      obtain ⟨h2, hB2, hX2, hSc2, hSg2, -, -, -, -, f2⟩ := blkX_bufw (l := rbList ⟨rp⟩) hu1 hBu hXu hScu hSgu
        (fun b hb => ⟨(hU' b hb).1.ksb (mixS_ksb s1 s2 lI), (hU' b hb).2⟩) hwu
      refine ⟨x', um, y, σ'', G', Jy, Or.inr ⟨hmSy, hwSy, hTSy, cv, c', _, _, hAs.isSlot, hAd.isSlot, hsd,
        capV_of_capAt hsrcC, capV_of_capAt hdst, hdcy, hscy, hothy, hvt⟩, hspec, hx', hR2, hS2, hA2, ⟨?_, ?_, fun b hb hn => ?_⟩,
        ⟨?_, ?_, fun b hb hn => ?_⟩, h2, hB2, hX2, hSc2, hSg2,
        fun y' hy' K h1' h2' h3' => (f2 y' hy' K h1' h2' h3').trans (fu y' hy' K (by omega) h2' h3'), hksy, hKCV, hCnK,
        hyk⟩
      · exact hWg.1.trans (hW1.1.trans hksy')
      · exact hWg.2.1.trans (hW1.2.1.trans hwy.2.1.symm)
      · by_cases hsw : SlotWd Z.th b
        · obtain ⟨a', ha', k, hk', rfl⟩ := hsw
          exact SlotsSame.wd hSy2 ha' hk'
        · rw [hwy.2.2 b hb hsw, hWg.2.2 b hb ?_]
          · exact hW1.2.2 b hb fun hc => hn (Or.inl (cnW_back hksy' hzC hc))
          · rintro (h' | h' | h')
            · exact hn (Or.inl (cXr h'))
            · exact hn (Or.inr ⟨rp, hrb, h'⟩)
            · exact hsw h'
      · exact hWg.1.trans (hW1.1.trans hksy')
      · exact hWg.2.1.trans (hW1.2.1.trans hwy.2.1.symm)
      · by_cases hsw : SlotWd Z.th b
        · obtain ⟨a', ha', k, hk', rfl⟩ := hsw
          exact SlotsSame.wd hSy2 ha' hk'
        · rw [hwy.2.2 b hb hsw, hWg.2.2 b hb ?_]
          · exact F1.2.2 b hb fun hc => hn (Or.inl (P1.KW.ksb hksy' hc))
          · rintro (h' | h' | h')
            · exact hn (Or.inl (kXr h'))
            · exact hn (Or.inr ⟨rp, hrb, h'⟩)
            · exact hsw h'

end XferG

end

end Fl4Proofs.P3

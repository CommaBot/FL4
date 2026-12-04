/-
The endpoint receive proof carries the actual checked reply, optional
cancellation and scheduling-context return into the matched endpoint read.
The waiting, bound-notification and poll arms are produced from the shared
scheduler and IPC frames.

[J] Only the selected waiting sender's basic, pushed-reply and timeout
transfer producers are used as premises. [P] Architecture totality is
used by the native receive and cancellation leaves.
-/
import Fl4Proofs.P3.VmEntryS3Recv
import Fl4Proofs.P3.XTopJointRecvIpcRet
import Fl4Proofs.P3.VmHandle
import Fl4Proofs.P3.VsMakePoolRel
import Fl4Proofs.P3.XTopJointRecvIpcLink
import Fl4Proofs.P3.XTopJointRecvSendRet

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 16000000 in
theorem JAtZB.canBlockCurG {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv)
    {x : Fl4Spec.Tcb} (hk : σ.kheap ct.bv = some (.tcb x)) (hrn : Fl4Spec.runnable x.tcbState = true)
    (hti : σ.curThread ≠ σ.idleThread) (hnr : ct.bv ∉ σ.releaseQueue)
    (hsa : σ.schedulerAction = .resumeCurThread ∨
      (σ.schedulerAction = .chooseNewThread ∧ x.tcbSchedContext = none))
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p) :
    P1.CanBlock st (P1.Heap.tcbs H) Ac s ct := by
  have hS := J.xtop.fin.1.1.1
  have hI := J.xtop.irelK J.ks J.buf
  obtain ⟨Q, R, hcq, hs⟩ := hS.lists
  have htH : ct ∈ P1.Heap.tcbs H := J.zH.1 ct ht
  have hnq' : ∀ d p, ct.bv ∉ σ.readyQueues d p := by rw [← hcur]; exact hnq
  obtain ⟨bq, br⟩ := J.curBits ht hnq' hnr
  have hsw : ∀ u, σ.schedulerAction = .switchThread u → u ≠ ct.bv := fun u hu => by
    rcases hsa with h | ⟨h, -⟩ <;> rw [h] at hu <;> cases hu
  obtain ⟨hna, -⟩ := J.words_of_spec ht hsw (fun e => hti (by rw [hcur, e]))
  obtain ⟨x0, hk0, hTR⟩ := hI.1.tcb ct ht
  rw [hk] at hk0; cases hk0
  have hv : (L.mem s (P1.stA ct)).val = tsCode x.tcbState := by
    rw [P1.stA_eq, ← tStA_eq]; exact hTR.st
  obtain ⟨hnb, hnrp⟩ := P1.run_word (w := L.mem s (P1.stA ct)) (by rw [hv]; exact runnable_code hrn)
  have hcw : L.curW s = ct := by
    apply P1.eq_of_bv
    rw [← hcur, hs.curThread]
    unfold P1.LawfulStore.curW Sched.nodeW; rw [hcq.cur]
  obtain ⟨⟨Q0, R0, h0⟩, hB0, hX0, hS0, hSg0⟩ := J.blk
  refine ⟨htH, hnb, hnrp, bq, br, hna, ?_, ?_⟩
  · intro h
    have ei : L.idleW s = Sched.nodeW st s Z.c layout.node.IDLE_THREAD := by
      unfold P1.LawfulStore.idleW Sched.nodeW; rw [hcq.cur]
    exact hti (by rw [hcur, hs.idleTh, ← ei, h])
  · rcases hsa with hres | ⟨-, hsc0⟩
    · have ha0 : L.actionW s = 0#u64 := by
        have h := hS.act
        rw [hres] at h
        unfold P1.LawfulStore.actionW; rw [hcq.cur]; exact h
      exact fun h1 => hB0.sact ct htH (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, hcw⟩))))) h1
    · intro h1
      obtain ⟨xt0, hkt0, -, -, hsct, -⟩ := hs.tcb ct ht
      rw [hk] at hkt0; cases hkt0
      rw [hsc0] at hsct
      exact absurd (optRef_none hsct.symm) h1

set_option maxHeartbeats 16000000 in
theorem JAtZB.recvCov_ofW (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {s' : S}
    (hw : P1.WritesIn st s s' (Sched.TFoot st Z.T Z.N Z.C Z.c s σ)) {p b : U64} {sd g gr : Bool} (he : p ∈ Z.E)
    (hHd : JHeld (L := L) Z.th s (.Endpoint p b sd true g gr)) {rc : capability.Cap}
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc) {rc' : Fl4Spec.Cap} {rv : U64}
    (hra : ReplyArg Z.R (L.mem s) rc rc' rv) :
    ((∀ k, Z.th p = some k → Sched.Covered (L.mem s') Z.G p.val (p.val + max (objSize k) 1)) ∧
      (∀ k, H p = some k → Sched.Covered (L.mem s') Z.G p.val (p.val + 2 ^ k.bits))) ∧
    (rv ≠ 0#u64 →
      (∀ k, Z.th rv = some k → Sched.Covered (L.mem s') Z.G rv.val (rv.val + max (objSize k) 1)) ∧
      (∀ k, H rv = some k → Sched.Covered (L.mem s') Z.G rv.val (rv.val + 2 ^ k.bits))) := by
  have hHe : H p = some .ep := J.zH.2.1 p he
  have hfit := J.kern.heap.fits p _ hHe
  simp only [P1.HKind.bits] at hfit
  obtain ⟨y, hy, hcv⟩ := hHd
  refine ⟨J.cover_cap hw hy (by rw [capAt_capV, hcv]) (fun h => by cases h)
    (ok_inj (phys_eq _).symm) rfl (range_ep p b sd true g gr hfit) fun k hk' => by
      rw [hHe] at hk'; cases hk'
      exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩, fun h0 => ?_⟩
  rcases hra with ⟨-, -, rfl⟩ | ⟨g', r', rfl, -, hrR, -⟩
  · exact absurd rfl h0
  obtain ⟨y', hy', hcv'⟩ := hHr rv g' rfl
  have hHr' : H rv = some .reply := J.zH.2.2.1 rv hrR
  have hfit' := J.kern.heap.fits rv _ hHr'
  simp only [P1.HKind.bits] at hfit'
  exact J.cover_cap hw hy' (by rw [capAt_capV, hcv']) (fun h => by cases h)
    (ok_inj (phys_eq _).symm) rfl (range_reply rv g' hfit') fun k hk' => by
      rw [hHr'] at hk'; cases hk'
      exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩

set_option maxHeartbeats 16000000 in
theorem JAtZB.recvIpcWaitB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hti : σ.curThread ≠ σ.idleThread)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p) (hnrl : t.bv ∉ σ.releaseQueue)
    {xt : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb xt)) (hr : Fl4Spec.runnable xt.tcbState = true)
    (hsa : σ.schedulerAction = .resumeCurThread ∨
      (σ.schedulerAction = .chooseNewThread ∧ xt.tcbSchedContext = none))
    {e : U64} (he : e ∈ Z.E) {x : Fl4Spec.Endpoint} (hk : σ.kheap e.bv = some (.endpoint x))
    (hc : Endp.CanBlock true x)
    (hcov : (∀ k, Z.th e = some k → Covered (L.mem s) Z.G e.val (e.val + max (objSize k) 1)) ∧
      (∀ k, H e = some k → Covered (L.mem s) Z.G e.val (e.val + 2 ^ k.bits)))
    {rc : capability.Cap} {rc' : Fl4Spec.Cap} {rv : U64} (hrc : ReplyArg Z.R (L.mem s) rc rc' rv)
    (hcovR : rv ≠ 0#u64 → (∀ k, Z.th rv = some k → Covered (L.mem s) Z.G rv.val (rv.val + max (objSize k) 1)) ∧
      (∀ k, H rv = some k → Covered (L.mem s) Z.G rv.val (rv.val + 2 ^ k.bits)))
    (b : Fl4Spec.Badge) (rights : Fl4Spec.CapRights)
    (hsp : Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) true rc' σ =
      Fl4Spec.receiveIpcBlocked true t.bv e.bv (optRef rv) σ) :
    (do
      let s3 ← endpoint.wait_for_sender st s t e true rv
      ok (s3, a)) ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) true rc' σ).1,
        ∃ D', JAtZB (L := L) arI AR (Z.mv Z.G Z.vs) H Cs Ac Lst D' r.1 r.2 z.2 ∧
          NatFoot (L := L) Z s σ r.1 z.2 ⦄ := by
  have hI := J.xtop.irelK J.ks J.buf
  have hS := J.xtop.fin.1.1.1
  have hnb3 : tsCode xt.tcbState ≠ 3 ∧ tsCode xt.tcbState ≠ 4 := by
    rcases runnable_code hr with h | h | h <;> rw [h] <;> decide
  have hnn : ∀ m, xt.tcbState ≠ .blockedOnNotification m := fun m h => by rw [h] at hr; cases hr
  have htq : t.bv ∉ x.epQueue := Endp.not_queued hI.1.toE ht hkt hnb3 e he x hk
  have hq : ∀ y ∈ x.epQueue, ∃ z, σ.kheap y = some (.tcb z) := fun y hy => by
    obtain ⟨z, hz, -⟩ := (J.sv.epQ _ _ hk).2 y hy
    exact ⟨z, hz⟩
  obtain ⟨σ', heq, F, hik, -, hcn, hsrt, hcc⟩ :=
    recvIpcBlock_eq hkt hk hc htq hq hr (J.isorted.1 _ _ hk) b rights (replyArg_spec J.ip.e hI.1.toE hrc) hsp
  -- the reply object (if any): in `R`, linked to no thread
  have hrv : rv ≠ 0#u64 → rv ∈ Z.R ∧ L.mem s (Endp.rTcbA rv) = 0#u64 := fun h0 => replyArg_ne J.ip.e hrc h0
  have hcn' : σ'.schedulerAction = .chooseNewThread := by
    rcases hsa with h | ⟨h, -⟩
    · exact hcn hcur.symm h
    · exact hcc h
  -- P1's `BlkOK` after and footprint
  have hcb := J.canBlockCurG ht hcur hkt hr hti hnrl hsa hnq
  obtain ⟨⟨Q0, R0, h0⟩, hB0, hX0, hS0, hSg0⟩ := J.blk
  have hHe : H e = some .ep := J.zH.2.1 e he
  have hx := hI.1.toE.at_ep he hk
  have hst2 : stOf (L.mem s) e = 0#u64 ∨ stOf (L.mem s) e = 2#u64 := by
    cases x with
    | idleEP => exact Or.inl hx.1
    | recvEP q => exact Or.inr hx.1
    | sendEP q => simp [Endp.CanBlock] at hc
  have hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 2#u64 := by rw [epState_eq]; exact hst2
  have hrH : rv ≠ 0#u64 → rv ∈ P1.Heap.replies H := fun h => J.zH.2.2.1 rv (hrv h).1
  have p1b := spec_lift_ok (P1.endpoint.wait_for_sender.inv s t e true rv Q0 R0 h0 hB0 hX0 hS0 hSg0
    (J.zH.1 t ht) (fun _ => hcb) hHe hst0 (fun h => ⟨hrH h, Or.inl (hrv h).2⟩)) a
  have p1f := spec_lift_ok (P1.endpoint.wait_for_sender.footR (Sg := P1.Heap.frame H) (Scs := P1.Heap.scs H)
    (Z := P1.Heap.scBits H) s t e rv h0 hcb hHe
    (fun h => ⟨hSg0.sub _ (hX0.1.tcbW (hrH h)), hX0.1.tcbW (hrH h)⟩)) a
  have hsort := Sched.qSorted_of_spec (L := L) hI.1.toE hI.1.toN J.ip.e.tcb J.isorted
  refine WP.spec_mono (WP.spec_and (WP.spec_and (wait_for_sender_blockF J.ip s a σ hI ht hkt hnb3 hnn he hk hc
    (hsort e (Or.inl he)) b rights hrc hsp) p1b) p1f) ?_
  rintro ⟨s', a'⟩ ⟨⟨⟨ea, σ0, h0eq, hIR, hW⟩, hbk⟩, hfoot⟩
  simp only at ea hbk hfoot hIR hW
  subst a'
  obtain rfl : σ' = σ0 := by
    have e1 := (Prod.mk.inj (h0eq.symm.trans heq)).1
    exact (congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 e1)).symm
  have hblk : P1.BlkOK st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H) (P1.Heap.replies H)
      (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac s' := ⟨⟨Q0, R0, hbk.1⟩, hbk.2⟩
  have hDbg := J.kw_dbg hfoot
  have hKd := J.kw_dbgKeep hfoot
  -- the assembly (as XTopJointSendBlock's `JAtZ.sendBlockJ`)
  have hAR : AR a σ.archState.x64CurrentCr3 := J.xtop.fin.1.1.2.2.2.2.2.2
  have hF : IFrame (L := L) Z.th s s' := IRel.iframe_of hI hW fun b hb => CnW.oobj hI.2.2.1 hb
  obtain ⟨V', hX3⟩ := XTopAt.irel_same J.xtop hIR hAR hF.1 F.sk.cdt F.sk.orig F.ksub hF.2
  have hks : L.ksb s' = L.ksb s := hF.2
  obtain ⟨k1, k2, kb, k3, k4⟩ := J.cnW_keeps hW
  have ck := F.callKeep
  have hCR' : CallRel (L.mem s') Z.R Z.C σ' Lst :=
    J.call.frame k3 k4 (fun q _ y n hy => ck.1 _ y n hy) (fun d _ x hx => ck.2.1 _ x hx)
  have hRP' := J.rp.frame hks ck.2.2
  have hRF' : RFree (L.mem s') Z.R Z.C σ' Lst := by
    intro d hd hfd
    obtain ⟨y, hy, hyt⟩ := hfd
    obtain ⟨e1, e2⟩ := k4 d hd
    obtain ⟨h1, h2, h3⟩ := J.rfree d hd ⟨y, F.replyB_free hy hyt, hyt⟩
    exact ⟨h1, by rw [e2]; exact h2, by rw [e1]; exact h3⟩
  have hS3 : SchedRel st Z.N Z.T Z.C Z.c s' σ' := hIR.2.2.1
  have hAI3 : ActIdle σ' := ⟨fun u hu => (by rw [hcn'] at hu; cases hu), F.idleOK J.act.2⟩
  have hcur3 : σ'.schedulerAction = .chooseNewThread ∨ CurInv σ' := Or.inl hcn'
  have hrun3 : CurRunM σ' := Or.inl (by rw [hcn']; intro h; cases h)
  -- the dead: the thread is not dead (runnable); the endpoint and the reply leave the dead set
  have htD : ∀ q ∈ D, q.bv ≠ t.bv := J.notDead ht hkt (by rcases runnable_code hr with h | h | h <;> rw [h] <;> decide)
  set D' : Set U64 := if rv = 0#u64 then D \ {e} else (D \ {e}) \ {rv} with hD'
  have hD'D : ∀ q ∈ D', q ∈ D \ {e} ∧ Notif.optRef rv ≠ some q.bv := by
    intro q hq
    by_cases h0 : rv = 0#u64
    · rw [hD', if_pos h0] at hq
      exact ⟨hq, by rw [h0, optRef_zero]; intro h; cases h⟩
    · rw [hD', if_neg h0] at hq
      refine ⟨hq.1, fun h => hq.2 ?_⟩
      rw [Notif.optRef_ne h0] at h
      exact (P1.eq_of_bv (Option.some.inj h)).symm
  have hdead : ∀ q ∈ D', DeadP (L := L) H s' q := fun q hq' => by
    obtain ⟨hq, hqr⟩ := hD'D q hq'
    have hd := J.jcov.dead q hq.1
    have hqt : q.bv ≠ t.bv := htD q hq.1
    have hqe : q.bv ≠ e.bv := fun h => hq.2 (P1.eq_of_bv h)
    refine J.deadP_keep hS3 hIR.1 (fun x hx h0 => ?_) (fun x hx => ?_)
      (fun x hx => ⟨x, F.ntfnF hx, Or.inl rfl, rfl, Or.inl rfl⟩)
      (fun x hx => ⟨x, F.replyF' hx hqr, rfl⟩) (fun x n hx => ⟨x, F.scF hx, Or.inl rfl, Or.inl rfl⟩)
      (fun hqC => k3 q hqC) (fun z hz hqC K hK8 hK => J.cnW_scOut hW hz hqC hK8 hK) F.sk.idle hAI3.1
      (J.yld.frame k2 F.ykeep) (F.ykeep.dk q.bv) hd
    · obtain ⟨st', hk3, hs'⟩ := F.tcbF hx
      refine ⟨_, hk3, ?_, rfl, Or.inl rfl⟩
      show st' = x.tcbState
      rcases hs' with e1 | ⟨e1, -⟩
      · exact e1
      · exact absurd e1 hqt
    · obtain ⟨y, hy, hc'⟩ := F.epF hx
      rcases hc' with rfl | e1
      · exact hy
      · exact absurd e1 hqe
  have hidl := J.idleW_keep hS3 F.sk.idle F.sk.isc
  have hjpl : ∃ Tr Cq, JPlaced (L := L) Z.th H Tr Cq s' σ' := by
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    exact ⟨Tr, Cq, hJ.same hF.1 (fun q y n _ hq => F.szKeep q.bv y n hq) hks (J.cnW_irq hW) hidl.2⟩
  have hkern := J.kern_keep hks hW.2.1 hS3 F.sk.ct F.sk.csc (fun sl h => Or.inl (by rw [← F.sk.orig]; exact h))
    (by rw [F.sk.arch])
    (fun q ao h => F.othF h (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)) hDbg
    (D' := D')
  -- no reply names the runnable thread (`SchedValid.replyTcb`)
  have hnt : ∀ d ∈ Z.R, ∀ xr, σ.kheap d.bv = some (.reply xr) → xr.replyTcb ≠ some t.bv := by
    intro d _ xr hkr hrt
    obtain ⟨x', hk', hs'⟩ := J.sv.replyTcb _ xr _ hkr hrt
    rw [hkt] at hk'; cases hk'
    rcases hs' with hs' | ⟨ep, dd, hs'⟩ <;> rw [hs'] at hr <;> cases hr
  -- the reply (if any) was free, so it has null links
  have hrq : ∀ d ∈ Z.R, Notif.optRef rv = some d.bv → L.mem s' (rNextA d) = 0#u64 ∧ L.mem s' (rPrevA d) = 0#u64 := by
    intro d hd hdr
    have h0 : rv ≠ 0#u64 := fun h => by rw [h, optRef_zero] at hdr; cases hdr
    rw [Notif.optRef_ne h0] at hdr
    obtain rfl : rv = d := P1.eq_of_bv (Option.some.inj hdr)
    obtain ⟨xr, hkr, hxr⟩ := hI.1.toE.reply rv hd
    obtain ⟨-, h2, h3⟩ := J.rfree rv hd ⟨xr, hkr, by rw [hxr, (hrv h0).2, optRef_zero]⟩
    obtain ⟨e1, e2⟩ := k4 rv hd
    exact ⟨by rw [e2]; exact h2, by rw [e1]; exact h3⟩
  have hRR' := J.rrecv.frameR k4 F hnt hrq
  have hjcov : JCovD (L := L) Z.th H Z.G D' Cs s' := by
    obtain ⟨-, ⟨-, -, hM, -, -⟩, -⟩ := J.xtop.rel
    have hsl : ∀ x ∈ Z.G.chains.flatten, IsSlot Z.th x := fun x h => ((hM.members x).1 h).1
    have hcv : JCovD (L := L) Z.th H Z.G D' Cs s := by
      by_cases h0 : rv = 0#u64
      · rw [hD', if_pos h0]; exact J.jcov.undead hcov.1 hcov.2
      · rw [hD', if_neg h0]; exact (J.jcov.undead hcov.1 hcov.2).undead (hcovR h0).1 (hcovR h0).2
    exact hcv.same (fun y hy _ _ => ⟨hy, hF.1.capV (hsl y hy)⟩) (fun q hq _ => hdead q hq)
      (J.jcov.ks.keep hks fun x hx p sb fi d hc => ⟨x, hx, fi, by rw [← hF.1.capV (hsl x hx)]; exact hc⟩) hidl hks
      (J.jcov.idleOut.keep hidl fun x hx p sb fi d hc => ⟨x, hx, fi, by rw [← hF.1.capV (hsl x hx)]; exact hc⟩) (fun q _ h => h.keep (DXKeep.of_dbg hKd (J.cnW_td hW)))
  -- `Inv` (`InvBut.ik`; the thread's `RelIfBound` from a runnable state)
  have hnqT : NotQueued σ t.bv := ⟨by rw [← hcur]; exact hnq, hnrl⟩
  obtain ⟨hIB, -⟩ := (J.inv.toBut t.bv).ik hnqT hik
  have hrib : RelIfBound σ' t.bv := Ipc.RelIfBound.of_keep (J.inv.rd t.bv xt hkt (Or.inl hr)) F.skeep
  have I3 : Inv σ' := hIB.inv fun _ _ _ => hrib
  -- `BlockedScActive`: the thread's SC is the current SC, active
  have hscA : ∀ p y n, σ.kheap p = some (.schedContext y n) → y.scTcb = some t.bv →
      Fl4Spec.scActive y = true := by
    intro p y n hp hyt
    obtain ⟨q, hqC, eq⟩ := J.obj.sc p y n hp
    subst eq
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    have hq0 := J.c0 q hqC
    have hqS : q ∈ P1.Heap.scs H := ⟨_, (hJ.sc q y n hq0 hp).2⟩
    obtain ⟨u, -, -, xu, hku, hxs⟩ := scBack_of hS J.blk.2.2.1 J.tcbs_eq.1.symm hqC hqS hq0 hp hyt
    rw [hkt] at hku; cases hku
    rcases hsa with hres | ⟨-, hsc0⟩
    · have hC : CurInv σ := J.curInv (by rw [hres]; intro e; cases e)
      obtain ⟨xc, hkc, hscc, -⟩ := hC.tcb
      rw [hcur, hkt] at hkc; cases hkc
      have e1 : σ.curSc = q.bv := Option.some.inj (hscc.symm.trans hxs)
      rw [← e1] at hp
      exact hC.active (J.curSc_ne_idle hC hti) y n hp
    · rw [hsc0] at hxs; cases hxs
  have R : JRest (L := L) arI (Z.mv Z.G V') H Cs Ac Lst D' s' σ' :=
    ⟨hCR', hRF', hRR', J.yld.frame k2 F.ykeep, J.mcp.frame k1 F.mcpKeep, J.buf.frame kb F.bufKeep, hRP',
      J.apart.sc_frame hks F.szKeep, hjpl, hjcov, hkern,
      J.cnW_utc hW hF.1 F.sk.cdt F.sk.orig F.sk.arch hDbg, F.nsc J.nsc, I3, hcur3, F.own J.own, F.off J.off,
      hAI3, F.bsa J.bsa hscA, F.isorted J.isorted hsrt, hrun3, hblk⟩
  have hC0 := JCs.sameB J hF.1 F.ksz
  have hCs : JCs (L := L) (Z.mv Z.G V') s' σ' := ⟨hC0.del, hC0.ut, hC0.finM, hC0.sfree⟩
  have B' : JAtZB (L := L) arI AR (Z.mv Z.G Z.vs) H Cs Ac Lst D' s' a σ' := J.cs_frameI hks hX3 hW (fun b hb => Ipc.CnW.oobj J.xtop.fin.1.1.1 hb) (fun b hb => J.cnW_nv hb) F.sk.arch
    (fun q ao h => F.othF h (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)) F.szKeep hF.1 F.kback F.ipcFr hCs R hKd F.sk.orig hidl.1 (fun p hp => by
      have h1 := J.zD_diffE he p hp
      have hT : H p = some .tcb := J.zH.1 p (J.thT p (J.ztcb_tcb hp))
      rw [hD']
      split_ifs with h0
      · exact h1
      · exact ⟨h1, fun e' => by rw [Set.mem_singleton_iff.1 e', J.zH.2.2.1 rv (hrv h0).1] at hT; cases hT⟩)
  rw [heq]
  have hK : NatK σ σ' := natK_kh (R := BChgR t.bv e.bv (optRef rv)) (by
    intro p o o' h
    rcases h with ⟨xt, e, d, rfl, rfl, -, -⟩ | ⟨x, y, rfl, rfl, -⟩ | ⟨x, rfl, rfl, -⟩
    · exact zvChg_tcb fun h => by cases h
    · exact zvChg_ep
    · exact zvChg_reply) F.kh
  exact ⟨_, Set.mem_singleton _, D', B', NatFoot.ofWS hF.1 hW
    (fun _ h => Or.inl (Ipc.CnW.oobj hS h)) (fun _ h => J.cnW_nv h) (fun _ h => J.cnW_nh h) hK⟩

set_option maxHeartbeats 16000000 in
theorem JAtZB.recvIpcBlockBoundB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hti : σ.curThread ≠ σ.idleThread)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p) (hnrl : t.bv ∉ σ.releaseQueue)
    {xt : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb xt)) (hr : Fl4Spec.runnable xt.tcbState = true)
    (hsa : σ.schedulerAction = .resumeCurThread ∨
      (σ.schedulerAction = .chooseNewThread ∧ xt.tcbSchedContext = none))
    {n : U64} (hn : n ∈ Z.N) (hbn : xt.tcbBoundNotification = some n.bv)
    {xn : Fl4Spec.Notification} (hkn : σ.kheap n.bv = some (.notification xn))
    (hna : Fl4Spec.isActive xn = false) (hnr : ¬ (xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none))
    {e : U64} (he : e ∈ Z.E) {x : Fl4Spec.Endpoint} (hk : σ.kheap e.bv = some (.endpoint x))
    (hc : Endp.CanBlock true x)
    (hcov : (∀ k, Z.th e = some k → Covered (L.mem s) Z.G e.val (e.val + max (objSize k) 1)) ∧
      (∀ k, H e = some k → Covered (L.mem s) Z.G e.val (e.val + 2 ^ k.bits)))
    {rc : capability.Cap} {rc' : Fl4Spec.Cap} {rv : U64} (hrc : ReplyArg Z.R (L.mem s) rc rc' rv)
    (hcovR : rv ≠ 0#u64 → (∀ k, Z.th rv = some k → Covered (L.mem s) Z.G rv.val (rv.val + max (objSize k) 1)) ∧
      (∀ k, H rv = some k → Covered (L.mem s) Z.G rv.val (rv.val + 2 ^ k.bits)))
    (cb : U64) (c1 c2 c3 c4 : Bool) (b : Fl4Spec.Badge) (rights : Fl4Spec.CapRights) :
    endpoint.receive_ipc st arI s a t (.Endpoint e cb c1 c2 c3 c4) true rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) true rc' σ).1,
        ∃ D', JAtZB (L := L) arI AR (Z.mv Z.G Z.vs) H Cs Ac Lst D' r.1 r.2 z.2 ∧
          NatFoot (L := L) Z s σ r.1 z.2 ⦄ := by
  have hI := J.xtop.irelK J.ks J.buf
  have hns : ∀ q, x ≠ .sendEP q := fun q h => by subst h; simp [Endp.CanBlock] at hc
  have hx := hI.1.toE.at_ep he hk
  have hst2 : stOf (L.mem s) e = 0#u64 ∨ stOf (L.mem s) e = 2#u64 := by
    cases x with
    | idleEP => exact Or.inl hx.1
    | recvEP q => exact Or.inr hx.1
    | sendEP q => exact absurd rfl (hns q)
  have hxt := hI.1.toE.at_tcb ht hkt
  have hb1 : optRef (L.mem s (tBoundA t)) = some n.bv := hxt.bound.symm.trans hbn
  have hbz : L.mem s (tBoundA t) ≠ 0#u64 := fun e => by rw [e, optRef_zero] at hb1; cases hb1
  have hbound : L.mem s (tBoundA t) = n := by
    rw [Notif.optRef_ne hbz] at hb1; exact P1.eq_of_bv (Option.some.inj hb1)
  have hxn := hI.1.toN.at_ntfn hn hkn
  have hstN : stOf (L.mem s) n ≠ obj.NTFN_ACTIVE := by
    have ho := hxn.obj
    cases hxo : xn.ntfnObj with
    | activeNtfn b0 => simp [Fl4Spec.isActive, hxo] at hna
    | idleNtfn => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
    | waitingNtfn q => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
  have hwn : L.mem s (nScA n) = 0#u64 ∨ L.mem s (nScA n) ≠ L.mem s (P1.scA t) := by
    have hsN : xn.ntfnSc = optRef (L.mem s (nScA n)) := hxn.sc
    obtain ⟨Q0, R0, -, hs0⟩ := J.xtop.fin.1.1.1.lists
    obtain ⟨xt0, hkt0, -, -, hsct, -⟩ := hs0.tcb t ht
    rw [hkt] at hkt0; cases hkt0
    by_cases h0 : L.mem s (nScA n) = 0#u64
    · exact Or.inl h0
    · refine Or.inr fun he' => hnr ⟨?_, ?_⟩
      · rw [hsN, he']; exact hsct.symm
      · rw [hsN, Notif.optRef_ne h0]; simp
  exact receive_ipc_blockN_red hrc hbound (by rw [← hbound]; exact hbz) hstN hwn hst2
    (J.recvIpcWaitB ht hcur hti hnq hnrl hkt hr hsa he hk hc hcov hrc hcovR b rights
      (receiveIpc_boundNA b rights true (replyArg_spec J.ip.e hI.1.toE hrc) hkt hbn hk hns hkn hna (fun _ => hnr)))

set_option maxHeartbeats 16000000 in
theorem JAtZB.recvIpcRetB (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {t : U64} (ht : t ∈ Z.T) (hcur : σ.curThread = t.bv) (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {xt : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb xt))
    {n : U64} (hn : n ∈ Z.N) (hbn : xt.tcbBoundNotification = some n.bv)
    {xn : Fl4Spec.Notification} (hkn : σ.kheap n.bv = some (.notification xn))
    (hna : Fl4Spec.isActive xn = false) (hlend : xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none)
    {e : U64} (he : e ∈ Z.E) {x : Fl4Spec.Endpoint} (hk : σ.kheap e.bv = some (.endpoint x))
    (hc : Endp.CanBlock true x) {cb : U64} {sd g gr : Bool}
    (hHd : JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr)) {rc : capability.Cap}
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    {rc' : Fl4Spec.Cap} {rv : U64} (hrc : ReplyArg Z.R (L.mem s) rc rc' rv)
    (b : Fl4Spec.Badge) (rights : Fl4Spec.CapRights) :
    endpoint.receive_ipc st arI s a t (.Endpoint e cb sd true g gr) true rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) t.bv (.endpointCap e.bv b rights) true rc' σ).1,
        ∃ Ac' Lst' D', JAtZB (L := L) arI AR (Z.mv Z.G Z.vs) H Cs Ac' Lst' D' r.1 r.2 z.2 ∧
          NatFoot (L := L) Z s σ r.1 z.2 ⦄ := by
  have hI := J.xtop.irelK J.ks J.buf
  have hC : CurInv σ := J.curInv (by rw [hni.2]; intro e; cases e)
  have hnrl : t.bv ∉ σ.releaseQueue := by rw [← hcur]; exact hC.notRel
  have hr : Fl4Spec.runnable xt.tcbState = true := (J.curRun.run hni) xt (by rw [hcur]; exact hkt)
  have hns : ∀ q, x ≠ .sendEP q := fun q h => by subst h; simp [Endp.CanBlock] at hc
  -- the SC `i` lent by the notification, the thread's
  obtain ⟨hl1, hl2⟩ := hlend
  obtain ⟨i0, hi0⟩ := Option.ne_none_iff_exists'.1 hl2
  have hxs0 : xt.tcbSchedContext = some i0 := hl1.symm.trans hi0
  obtain ⟨y, m, hky, -⟩ := J.inv.back t.bv xt i0 hkt hxs0
  obtain ⟨i, hiC, rfl⟩ := J.obj.sc _ y m hky
  have hnqT : NotQueued σ t.bv := ⟨by rw [← hcur]; exact hnq, hnrl⟩
  obtain ⟨σ2, he2, kt, -, ko, ct, -, -, -, hidl, -, rq, a1, -, hrq2⟩ :=
    maybeReturn_shape J.inv hkn hkt hky hxs0 hi0 hnqT
  -- FL4's bound-notification words
  have hxt := hI.1.toE.at_tcb ht hkt
  have hb1 : optRef (L.mem s (tBoundA t)) = some n.bv := hxt.bound.symm.trans hbn
  have hbz : L.mem s (tBoundA t) ≠ 0#u64 := fun e => by rw [e, optRef_zero] at hb1; cases hb1
  have hbound : L.mem s (tBoundA t) = n := by
    rw [Notif.optRef_ne hbz] at hb1; exact P1.eq_of_bv (Option.some.inj hb1)
  have hxn := hI.1.toN.at_ntfn hn hkn
  have hstN : stOf (L.mem s) n ≠ obj.NTFN_ACTIVE := by
    have ho := hxn.obj
    cases hxo : xn.ntfnObj with
    | activeNtfn b0 => simp [Fl4Spec.isActive, hxo] at hna
    | idleNtfn => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
    | waitingNtfn q => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
  have hcb := (J.faultEntryBlock hni ht hcur hkt hr (by rw [← hcur]; exact hnq)).1
  have hsp1 := receiveIpc_boundR b rights (replyArg_spec J.ip.e hI.1.toE hrc) hkt hbn hk hns hkn hna he2
  refine receive_ipc_blockR_red hrc hbound (by rw [← hbound]; exact hbz) hstN ?_
  refine WP.spec_mono (J.maybeReturnBQ ht hn hiC hkt hkn hxs0 hi0 hnqT ⟨hcb.nq, hcb.nr, hcb.na⟩
    (fun u hu => by rw [hni.2] at hu; cases hu) (by rw [← hcur]; exact hni.1)) ?_
  rintro s' ⟨hW, σ', he', Ac', Lst', J2, F2⟩
  rw [the_result he2 he'] at J2 F2
  have hI2 := J2.xtop.irelK J2.ks J2.buf
  -- the objects kept by `maybe_return_sc`
  have hte : e.bv ≠ t.bv := fun h => by rw [h, hkt] at hk; cases hk
  have hie : e.bv ≠ i.bv := fun h => by rw [h, hky] at hk; cases hk
  have hk2 : σ2.kheap e.bv = some (.endpoint x) := by rw [ko _ hte hie]; exact hk
  have hnt : n.bv ≠ t.bv := fun h => by rw [h, hkt] at hkn; cases hkn
  have hni' : n.bv ≠ i.bv := fun h => by rw [h, hky] at hkn; cases hkn
  have hkn2 : σ2.kheap n.bv = some (.notification xn) := by rw [ko _ hnt hni']; exact hkn
  have hcur2 : σ2.curThread = t.bv := ct.trans hcur
  have hti2 : σ2.curThread ≠ σ2.idleThread := by rw [ct, hidl]; exact hni.1
  have hnq2 : ∀ d p, σ2.curThread ∉ σ2.readyQueues d p := by rw [hcur2]; exact hrq2
  -- the reply cap at the state after
  have hrc2 : ReplyArg Z.R (L.mem s') rc rc' rv := by
    rcases hrc with h | ⟨bb, r', h1, h2, hrR, h0⟩
    · exact Or.inl h
    refine Or.inr ⟨bb, r', h1, h2, hrR, ?_⟩
    obtain ⟨xr, hkr, hxr⟩ := hI.1.toE.reply rv hrR
    obtain ⟨xr2, hkr2, hxr2⟩ := hI2.1.toE.reply rv hrR
    have hrt : rv.bv ≠ t.bv := fun h => by rw [h, hkt] at hkr; cases hkr
    have hri : rv.bv ≠ i.bv := fun h => by rw [h, hky] at hkr; cases hkr
    rw [ko _ hrt hri, hkr] at hkr2; cases hkr2
    rw [h0, optRef_zero] at hxr
    exact optRef_none (hxr2.symm.trans hxr)
  obtain ⟨hcov, hcovR⟩ := J.recvCov_ofW hW he hHd hHr hrc
  have hx2 := hI2.1.toE.at_ep he hk2
  have hst2 : stOf (L.mem s') e = 0#u64 ∨ stOf (L.mem s') e = 2#u64 := by
    cases x with
    | idleEP => exact Or.inl hx2.1
    | recvEP q => exact Or.inr hx2.1
    | sendEP q => exact absurd rfl (hns q)
  have hsp2 := receiveIpc_boundNA b rights true (replyArg_spec J2.ip.e hI2.1.toE hrc2) kt hbn hk2 hns hkn2 hna
    (fun _ h => h.2 h.1)
  have key := recvTail_wait (ar := arI) hst2
    (J2.recvIpcWaitB ht hcur2 hti2 hnq2 (fun h => hnrl (rq _ h)) kt hr (Or.inr ⟨a1 hcur.symm, rfl⟩)
      he hk2 hc hcov hrc2 hcovR b rights hsp2)
  rw [hsp1, ← hsp2]
  exact WP.spec_mono key fun _ ⟨z, hz, D', B', F'⟩ =>
    ⟨z, hz, Ac', Lst', D', B', J.natTrans F2 F'⟩

set_option maxHeartbeats 16000000 in
/-- A checked null or unlinked reply gives the precise concrete and spec argument. -/
theorem JAtZB.checkedFreeArg {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {rc : capability.Cap} {rc' : Fl4Spec.Cap}
    (hrc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hrr : rc = .Null ∨ ∃ q g', rc = .Reply q g' ∧ L.mem s (Endp.rTcbA q) = 0#u64) :
    ∃ rv, ReplyArg Z.R (L.mem s) rc rc' rv := by
  rcases hrc with ⟨rfl, rfl⟩ | ⟨hcr, q, g', rfl, xr, hkr⟩
  · exact ⟨0#u64, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hrc' : rc' = absCap (.Reply q g') := hcr.abs
    subst hrc'
    obtain ⟨r, hr, h⟩ := J.obj.reply _ xr hkr
    rw [Sched.bv_inj h] at hr
    have h0 : L.mem s (Endp.rTcbA q) = 0#u64 := by
      rcases hrr with h | ⟨q', g'', h, h0⟩
      · cases h
      · cases h; exact h0
    exact ⟨q, Or.inr ⟨g', _, rfl, rfl, hr, h0⟩⟩

set_option maxHeartbeats 16000000 in
theorem VmEptState.recvIpcWaitCaseVE
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (blocking : Bool)
    (p b : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap p.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hHeld : JHeld (L := L) Z.th s (.Endpoint p b sd true g gr))
    (hReply : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    (hWait : RecvIpcBlockCase (L := L) ct blocking s σ p rc ∨ RecvIpcBoundCase (L := L) ct blocking s σ p rc) :
    endpoint.receive_ipc st arI s a ct (.Endpoint p b sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xe, hke⟩ := hEp
  obtain ⟨e, he, h⟩ := B.obj.ep _ xe hke
  rw [Sched.bv_inj h] at he
  have hb : blocking = true := hWait.elim (fun h => h.1) (fun h => h.1)
  subst blocking
  have hns : ∀ q, xe ≠ .sendEP q := hWait.elim (fun h => h.2.2.1 _ hke) (fun h => h.2.2.1 _ hke)
  have hrr : rc = .Null ∨ ∃ q g', rc = .Reply q g' ∧ L.mem s (Endp.rTcbA q) = 0#u64 :=
    hWait.elim (fun h => h.2.2.2) (fun h => h.2.2.2)
  obtain ⟨rv, hra⟩ := B.checkedFreeArg hRc hrr
  have hcB : Endp.CanBlock true xe := by
    cases xe with
    | idleEP => trivial
    | recvEP q => rfl
    | sendEP q => exact absurd rfl (hns q)
  have hnrl : ct.bv ∉ σ.releaseQueue := by
    rw [← hcur]
    exact (B.curInv (by rw [hni.2]; intro e; cases e)).notRel
  obtain ⟨hcE, hcR⟩ := B.recvCov_ofW (P1.WritesIn.refl s _) he hHeld hReply hra
  let rights := rightsOf sd true g gr
  rcases hWait with ⟨-, hb, -, -⟩ | ⟨-, ⟨xt, np, xn, hkt, hb, hkn, hna⟩, -, -⟩
  · obtain ⟨xt, hkt, -⟩ := hI.1.tcb ct ht
    have hrun := (B.curRun.run hni) xt (by rw [hcur]; exact hkt)
    have hx := hI.1.toE.at_ep he hke
    have hst : stOf (L.mem s) p = 0#u64 ∨ stOf (L.mem s) p = 2#u64 := by
      cases xe with
      | idleEP => exact Or.inl hx.1
      | recvEP q => exact Or.inr hx.1
      | sendEP q => exact absurd rfl (hns q)
    have hb0 := optRef_none ((hI.1.toE.at_tcb ht hkt).bound.symm.trans (hb xt hkt))
    have hsp := receiveIpc_noSend b.bv rights true (replyArg_spec B.ip.e hI.1.toE hra) hkt (hb xt hkt) hke hns
    exact receive_ipc_block_red hra hb0 hst (WP.spec_mono
      (B.recvIpcWaitB ht hcur hni.1 hnq hnrl hkt hrun (Or.inl hni.2) he hke hcB hcE hra hcR b.bv rights hsp)
      fun _ ⟨z, hz, D', B', F⟩ => ⟨z, hz, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩)
  · obtain ⟨n, hn, rfl⟩ := B.obj.ntfn _ xn hkn
    have hrun := (B.curRun.run hni) xt (by rw [hcur]; exact hkt)
    by_cases hret : xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none
    · exact WP.spec_mono (B.recvIpcRetB ht hcur hni hnq hkt hn hb hkn hna hret he hke hcB hHeld hReply hra
        b.bv rights) fun _ ⟨z, hz, Ac', Lst', D', B', F⟩ => ⟨z, hz, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩
    · exact WP.spec_mono (B.recvIpcBlockBoundB ht hcur hni.1 hnq hnrl hkt hrun (Or.inl hni.2) hn hb hkn hna hret
        he hke hcB hcE hra hcR b sd true g gr b.bv rights)
        fun _ ⟨z, hz, D', B', F⟩ => ⟨z, hz, (J.ofNat (V' := Z.vs) B' F).anyX arI⟩

end
end Fl4Proofs.P3

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
  Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- Cancel the exact TCB reached through the checked reply and keep the native footprint. -/
theorem JAtZB.cancelLinkForRecv
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {i : U64} (hi : i ∈ Z.T) {x : Fl4Spec.Tcb} (hk : σ.kheap i.bv = some (.tcb x))
    {q : Fl4Spec.ObjRef}
    (hst : x.tcbState = .blockedOnReply q ∨ ∃ e d, x.tcbState = .blockedOnReceive e (some q) d) :
    ipc.cancel_ipc st arI s a i ⦃ r =>
      r.2 = a ∧ ∃ σ', Fl4Spec.cancelIpc (Z := Unit) i.bv σ = ({((), σ')}, False) ∧
        (∃ y, σ'.kheap i.bv = some (.tcb y) ∧ y.tcbState = .inactive) ∧
        ∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64),
          JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst' D r.1 r.2 σ' ∧
          NatFoot (L := L) Z s σ r.1 σ' ⦄ := by
  rcases hst with hst | ⟨e, d, hst⟩
  · refine WP.spec_mono (B.cancelReplyJ hi hk hst) ?_
    rintro ⟨s', a'⟩ ⟨ha, σ', he, V', Ac', Lst', B', F⟩
    refine ⟨ha, σ', he, ?_, V', Ac', Lst', B', F⟩
    have hremove : Fl4Spec.cancelIpc (Z := Unit) i.bv σ =
        Fl4Spec.replyRemoveTcb i.bv q (updK σ i.bv (.tcb { x with tcbFault := none })) := by
      unfold Fl4Spec.cancelIpc
      rw [Notif.nd_bind_one (Notif.getThreadState_eq hk), Notif.nd_bind_one (Notif.threadSet_eq _ hk), hst]
    have hm : ((), σ') ∈ (Fl4Spec.replyRemoveTcb (Z := Unit) i.bv q
        (updK σ i.bv (.tcb { x with tcbFault := none }))).1 := by
      rw [← hremove, he]
      exact Set.mem_singleton _
    exact postI_replyRemoveTcb _ _ _ _ hm
  · refine WP.spec_mono (B.cancelRecvJ hi hk hst) ?_
    rintro ⟨s', a'⟩ ⟨ha, σ', he, V', Ac', Lst', B', F⟩
    refine ⟨ha, σ', he, ?_, V', Ac', Lst', B', F⟩
    obtain ⟨xe, hke, hq⟩ := B.sv.recvQ i.bv x e (some q) d hk hst
    have hm : ((), σ') ∈ (Fl4Spec.cancelIpc (Z := Unit) i.bv σ).1 := by
      rw [he]
      exact Set.mem_singleton _
    exact ⟨_, (Sched.cancelIpc_recv_cfr (r := i.bv) hk hst hke hq
      (fun rp h => B.sv.recvReply i.bv x e rp d hk (by rw [hst, h])) hm).2.1, rfl⟩

set_option maxHeartbeats 4000000 in
/-- The endpoint receive with a checked reply linked to another thread. Replay
only the same selected endpoint and reply after the matched cancellation. -/
theorem VmEptState.recvIpcLinkedVE
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (blocking : Bool) (p b : U64) (sd g gr : Bool) (q : U64) (g' : Bool)
    (rc' : Fl4Spec.Cap) (hcr : CapRel (.Reply q g') rc')
    (hEp : ∃ x, σ.kheap p.bv = some (.endpoint x))
    {xr : Fl4Spec.Reply} (hkr : σ.kheap q.bv = some (.reply xr))
    (hHd : JHeld (L := L) Z.th s (.Endpoint p b sd true g gr))
    (hHr : JHeld (L := L) Z.th s (.Reply q g')) (hi0 : L.mem s (rTcbA q) ≠ 0#u64)
    (afterFree : ∀ i V' Ac' Lst' s' a' σ',
      L.mem s (rTcbA q) = i → i ≠ 0#u64 → i ≠ ct →
      ipc.cancel_ipc st arI s a i = ok (s', a') →
      Fl4Spec.cancelIpc (Z := Unit) i.bv σ = ({((), σ')}, False) →
      VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D s' a' σ' →
      σ'.curThread = ct.bv → Entered σ' → (∀ d p, σ'.curThread ∉ σ'.readyQueues d p) →
      (∃ xe, σ'.kheap p.bv = some (.endpoint xe)) →
      (∃ xr', σ'.kheap q.bv = some (.reply xr') ∧ xr'.replyTcb = none) →
      L.mem s' (rTcbA q) = 0#u64 →
      JHeld (L := L) Z.th s' (.Endpoint p b sd true g gr) →
      JHeld (L := L) Z.th s' (.Reply q g') →
      endpoint.receive_ipc st arI s' a' ct (.Endpoint p b sd true g gr) blocking (.Reply q g') ⦃ r =>
        ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking rc' σ').1,
          VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄) :
    endpoint.receive_ipc st arI s a ct (.Endpoint p b sd true g gr) blocking (.Reply q g') ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  have B := J.1.1
  have hR := (B.xtop.irelK B.ks B.buf).1.toE
  obtain ⟨q0, hq, hqe⟩ := B.obj.reply _ xr hkr
  rw [Sched.bv_inj hqe] at hq
  have hrt : xr.replyTcb = some (L.mem s (rTcbA q)).bv := (hR.at_reply hq hkr).trans (Notif.optRef_ne hi0)
  obtain ⟨xi, hki, hsti⟩ := B.sv.replyTcb q.bv xr _ hkr hrt
  obtain ⟨i, hiT, hie⟩ := B.obj.tcb _ xi hki
  have hiq : L.mem s (rTcbA q) = i := (P1.eq_of_bv hie).symm
  rw [hiq] at hrt hki hi0
  have hict : i ≠ ct := by
    intro e
    subst e
    have hr := (B.curRun.run hni) xi (by rw [hcur]; exact hki)
    rcases hsti with h | ⟨_, _, h⟩ <;> rw [h] at hr <;> simp [Fl4Spec.runnable] at hr
  have hne : σ.curThread ≠ i.bv := fun e => hict (P1.eq_of_bv (e.symm.trans hcur))
  refine receive_ipc_linked hiq hi0 hict ?_
  refine WP.spec_mono (Vs.spec_eq_mp (B.cancelLinkForRecv hiT hki hsti)) ?_
  rintro ⟨s1, a1⟩ ⟨hconc, ha, σ', he, hin, V', Ac', Lst', B', F⟩
  dsimp only at ha B' ⊢
  subst a1
  have hm : ((), σ') ∈ (Fl4Spec.cancelIpc (Z := Unit) i.bv σ).1 := by
    rw [he]
    exact Set.mem_singleton _
  obtain ⟨hct', hid', hact', hrq', -⟩ := cancelOther_keep hm hne
  have hR' := (B'.xtop.irelK B'.ks B'.buf).1.toE
  obtain ⟨xr', hkr', hrl⟩ := hR'.reply q hq
  have hnone : xr'.replyTcb = none := cancelOther_reply B.sv B'.sv hm hkr hrt hin hkr'
  have h0' : L.mem s1 (rTcbA q) = 0#u64 := optRef_none (hrl.symm.trans hnone)
  refine ⟨h0', ?_⟩
  have hcr' : rc' = absCap (.Reply q g') := hcr.abs
  subst rc'
  have hsp : Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking
      (absCap (.Reply q g')) σ =
      Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint p b sd true g gr)) blocking
        (absCap (.Reply q g')) σ' :=
    receiveIpc_linked _ _ _ _ hkr hrt (fun e => hne (hcur.trans e.symm)) he hkr' hnone
  rw [hsp]
  obtain ⟨xe, hke⟩ := hEp
  obtain ⟨e, he', h⟩ := B.obj.ep _ xe hke
  rw [Sched.bv_inj h] at he'
  obtain ⟨xe', hke', -⟩ := hR'.ep p he'
  exact afterFree i V' Ac' Lst' s1 a σ' hiq hi0 hict hconc he (J.ofNat (V' := V') B' F)
    (hct'.trans hcur) ⟨by rw [hct', hid']; exact hni.1, by rw [hact']; exact hni.2⟩
    (by rw [hct', hrq']; exact hnq) ⟨xe', hke'⟩ ⟨xr', hkr', hnone⟩ h0'
    (jHeld_of_same F.ss hHd) (jHeld_of_same F.ss hHr)

end
end Fl4Proofs.P3

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The blocked TCB at the head of an actual sending endpoint, on both sides. -/
theorem JAtZB.recvSenderHead
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {e : U64} (he : e ∈ Z.E)
    {queue : List Fl4Spec.ObjRef} (hk : σ.kheap e.bv = some (.endpoint (.sendEP queue))) :
    ∃ sd : U64, ∃ xs pl tl, sd ∈ Z.T ∧ queue = sd.bv :: tl ∧ (L.epQ s e).head = sd ∧
      σ.kheap sd.bv = some (.tcb xs) ∧ xs.tcbState = .blockedOnSend e.bv pl := by
  have hI := B.xtop.irelK B.ks B.buf
  have hR := hI.1.toE
  obtain ⟨-, qs, hqs, hq, hQ, hB⟩ := hR.at_ep he hk
  obtain ⟨sd, qs', rfl⟩ := List.exists_cons_of_ne_nil hqs
  have hsT : sd ∈ Z.T := hQ.mem sd (by simp)
  obtain ⟨xs, hks, -⟩ := hI.1.tcb sd hsT
  have hx := hR.at_tcb hsT hks
  obtain ⟨h4, hback⟩ := hB sd (by simp)
  obtain ⟨e', pl, hsend⟩ := tsCode_four (hx.st.symm.trans h4)
  have hb : e' = e.bv := by
    have h := hx.blk e' (by rw [hsend]; rfl)
    rw [hback] at h
    exact h.symm
  subst e'
  exact ⟨sd, xs, pl, qs'.map UScalar.bv, hsT, by rw [hq]; rfl, by rw [epQ_eq]; exact hQ.head, hks, hsend⟩

/-- A receiver that will go straight to the endpoint state read. -/
def RecvNoReturn (ct : U64) (blocking : Bool) (σ : Fl4Spec.State Unit) : Prop :=
  ∀ xt, σ.kheap ct.bv = some (.tcb xt) →
    xt.tcbBoundNotification = none ∨ ∃ n xn, xt.tcbBoundNotification = some n ∧
      σ.kheap n = some (.notification xn) ∧ Fl4Spec.isActive xn = false ∧
      (blocking = true → ¬ (xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none))

/-- One [J] sender-transfer leaf, at the matched concrete queue head and reply.
The expected spec outcome is the selected receive after any prior cancellation
and scheduling-context return. -/
def RecvFromSenderFor (ar : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets)
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (ct e cb : U64) (sd g gr blocking : Bool)
    (rc : capability.Cap) (rc' : Fl4Spec.Cap) (senderCase : Fl4Spec.Tcb → Prop) : Prop :=
  ∀ (r head : U64) (queue : List Fl4Spec.ObjRef) (sender receiver : Fl4Spec.Tcb) (pl : Fl4Spec.SenderPayload),
    ct ∈ Z.T → e ∈ Z.E → head ∈ Z.T → σ.curThread = ct.bv →
    σ.kheap ct.bv = some (.tcb receiver) → Fl4Spec.runnable receiver.tcbState = true →
    (σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread ∨
      ∃ u, σ.schedulerAction = .switchThread u ∧ u ≠ ct.bv) →
    (∀ dom prio, ct.bv ∉ σ.readyQueues dom prio) → ct.bv ∉ σ.releaseQueue →
    (L.epQ s e).head = head →
    σ.kheap e.bv = some (.endpoint (.sendEP (head.bv :: queue))) →
    σ.kheap head.bv = some (.tcb sender) → sender.tcbState = .blockedOnSend e.bv pl →
    RecvNoReturn ct blocking σ →
    ReplyArg Z.R (L.mem s) rc rc' r →
    JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr) →
    (∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc) →
    senderCase sender →
    endpoint.receive_from_sender st ar s a ct e r ⦃ out =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint e cb sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) ar AR out.1 out.2 z.2 ⦄

/-- The unresolved [J] producer for a basic, pushed-reply or timeout transfer
from the selected head. It is called only by the sender branch. -/
structure RecvSenderLeaves (ar : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets)
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (ct e cb : U64) (sd g gr blocking : Bool)
    (rc : capability.Cap) (rc' : Fl4Spec.Cap) : Prop where
  basic : RecvFromSenderFor (L := L) ar AR Z s a σ ct e cb sd g gr blocking rc rc' (fun x => SendOK x rc)
  push : RecvFromSenderFor (L := L) ar AR Z s a σ ct e cb sd g gr blocking rc rc' (fun x => PushOK x rc)
  timeout : RecvFromSenderFor (L := L) ar AR Z s a σ ct e cb sd g gr blocking rc rc' TmoOK

theorem RecvSenderLeaves.run
    {ct e cb r head : U64} {sd g gr blocking : Bool} {rc : capability.Cap} {rc' : Fl4Spec.Cap}
    (hs : RecvSenderLeaves (L := L) arI AR Z s a σ ct e cb sd g gr blocking rc rc')
    (ht : ct ∈ Z.T) (he : e ∈ Z.E) (hh : head ∈ Z.T) (hcur : σ.curThread = ct.bv)
    {recv sender : Fl4Spec.Tcb} (hkt : σ.kheap ct.bv = some (.tcb recv))
    (hrun : Fl4Spec.runnable recv.tcbState = true)
    (hact : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread ∨
      ∃ u, σ.schedulerAction = .switchThread u ∧ u ≠ ct.bv)
    (hnq : ∀ d p, ct.bv ∉ σ.readyQueues d p) (hnrl : ct.bv ∉ σ.releaseQueue)
    (hhead : (L.epQ s e).head = head)
    {queue : List Fl4Spec.ObjRef} (hk : σ.kheap e.bv = some (.endpoint (.sendEP (head.bv :: queue))))
    (hks : σ.kheap head.bv = some (.tcb sender)) {pl : Fl4Spec.SenderPayload}
    (hss : sender.tcbState = .blockedOnSend e.bv pl)
    (hnr : RecvNoReturn ct blocking σ) (hra : ReplyArg Z.R (L.mem s) rc rc' r)
    (hHd : JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr))
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc) :
    endpoint.receive_from_sender st arI s a ct e r ⦃ out =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint e cb sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) arI AR out.1 out.2 z.2 ⦄ := by
  rcases sendOK_split rc hss with h | h | h
  · exact hs.basic r head queue sender recv pl ht he hh hcur hkt hrun hact hnq hnrl hhead hk hks hss hnr hra hHd hHr h
  · exact hs.push r head queue sender recv pl ht he hh hcur hkt hrun hact hnq hnrl hhead hk hks hss hnr hra hHd hHr h
  · exact hs.timeout r head queue sender recv pl ht he hh hcur hkt hrun hact hnq hnrl hhead hk hks hss hnr hra hHd hHr h

theorem recvAtSendHead {ct e r : U64} (blocking : Bool)
    (h : stOf (L.mem s) e = 1#u64) {P : S × A → Prop}
    (hLeaf : endpoint.receive_from_sender st arI s a ct e r ⦃ P ⦄) :
    (do
      let st1 ← obj.Ep.state st e s
      if st1 = obj.EP_IDLE then do
        let s3 ← endpoint.wait_for_sender st s ct e blocking r
        ok (s3, a)
      else if st1 = obj.EP_RECV then do
        let s3 ← endpoint.wait_for_sender st s ct e blocking r
        ok (s3, a)
      else endpoint.receive_from_sender st arI s a ct e r) ⦃ P ⦄ := by
  refine WP.spec_bind (P1.obj.Ep.state.spec s e) ?_
  rintro v rfl
  rw [epState_eq, h]
  rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.2]; decide)]
  exact hLeaf

set_option maxHeartbeats 4000000 in
/-- The endpoint has a waiting sender, with no state change before the endpoint read. -/
theorem VmEptState.recvSendingNoReturnV
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct e cb r : U64} {sd g gr blocking : Bool} {rc : capability.Cap} {rc' : Fl4Spec.Cap}
    (ht : ct ∈ Z.T) (he : e ∈ Z.E) (hcur : σ.curThread = ct.bv)
    {recv : Fl4Spec.Tcb} (hkt : σ.kheap ct.bv = some (.tcb recv))
    (hrun : Fl4Spec.runnable recv.tcbState = true)
    (hact : σ.schedulerAction = .resumeCurThread ∨ σ.schedulerAction = .chooseNewThread ∨
      ∃ u, σ.schedulerAction = .switchThread u ∧ u ≠ ct.bv)
    (hnq : ∀ d p, ct.bv ∉ σ.readyQueues d p) (hnrl : ct.bv ∉ σ.releaseQueue)
    {queue : List Fl4Spec.ObjRef} (hk : σ.kheap e.bv = some (.endpoint (.sendEP queue)))
    (hnr : RecvNoReturn ct blocking σ) (hra : ReplyArg Z.R (L.mem s) rc rc' r)
    (hHd : JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr))
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    (hs : RecvSenderLeaves (L := L) arI AR Z s a σ ct e cb sd g gr blocking rc rc') :
    endpoint.receive_ipc st arI s a ct (.Endpoint e cb sd true g gr) blocking rc ⦃ out =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint e cb sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) arI AR out.1 out.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨head, sender, pl, tl, hh, rfl, hhead, hks, hss⟩ := B.recvSenderHead he hk
  have htail := recvAtSendHead blocking (hI.1.toE.at_ep he hk).1
    (hs.run ht he hh hcur hkt hrun hact hnq hnrl hhead hk hks hss hnr hra hHd hHr)
  have hxt := hI.1.toE.at_tcb ht hkt
  rcases hnr recv hkt with hb | ⟨np, xn, hb, hkn, hna, hnor⟩
  · exact receive_ipc_pre s a ct e cb sd true g gr blocking rc rc' r hra
      (optRef_none (hxt.bound.symm.trans hb)) htail
  · obtain ⟨n, hn, rfl⟩ := B.obj.ntfn _ xn hkn
    have hb1 : optRef (L.mem s (tBoundA ct)) = some n.bv := hxt.bound.symm.trans hb
    have hbz : L.mem s (tBoundA ct) ≠ 0#u64 := fun h => by rw [h, optRef_zero] at hb1; cases hb1
    have hbound : L.mem s (tBoundA ct) = n := by
      rw [Notif.optRef_ne hbz] at hb1
      exact P1.eq_of_bv (Option.some.inj hb1)
    have hxn := hI.1.toN.at_ntfn hn hkn
    have hstN : stOf (L.mem s) n ≠ obj.NTFN_ACTIVE := by
      have ho := hxn.obj
      cases hxo : xn.ntfnObj with
      | activeNtfn b => simp [Fl4Spec.isActive, hxo] at hna
      | idleNtfn => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
      | waitingNtfn q => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
    refine receive_ipc_preN hra hbound (by rw [← hbound]; exact hbz) hstN ?_ htail
    cases blocking
    · exact Or.inl rfl
    · right
      have hsN : xn.ntfnSc = optRef (L.mem s (nScA n)) := hxn.sc
      obtain ⟨Q, R, -, hS⟩ := B.xtop.fin.1.1.1.lists
      obtain ⟨xt, hkt', -, -, hsc, -⟩ := hS.tcb ct ht
      rw [hkt] at hkt'
      cases hkt'
      by_cases hz : L.mem s (nScA n) = 0#u64
      · exact Or.inl hz
      · refine Or.inr fun eh => hnor rfl ⟨?_, ?_⟩
        · rw [hsN, eh]; exact hsc.symm
        · rw [hsN, Notif.optRef_ne hz]; simp

set_option maxHeartbeats 6000000 in
/-- Return the bound notification's scheduling context, then reduce to the
same selected endpoint's actual sender transfer at that matched state. -/
theorem VmEptState.recvSendingReturnV
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct e cb r n : U64} {sd g gr : Bool} {rc : capability.Cap} {rc' : Fl4Spec.Cap}
    (ht : ct ∈ Z.T) (he : e ∈ Z.E) (hcur : σ.curThread = ct.bv) (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {recv : Fl4Spec.Tcb} (hkt : σ.kheap ct.bv = some (.tcb recv))
    (hn : n ∈ Z.N) {xn : Fl4Spec.Notification} (hkn : σ.kheap n.bv = some (.notification xn))
    (hbn : recv.tcbBoundNotification = some n.bv) (hna : Fl4Spec.isActive xn = false)
    (hlend : xn.ntfnSc = recv.tcbSchedContext ∧ xn.ntfnSc ≠ none)
    {queue : List Fl4Spec.ObjRef} (hk : σ.kheap e.bv = some (.endpoint (.sendEP queue)))
    (hra : ReplyArg Z.R (L.mem s) rc rc' r)
    (hHd : JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr))
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    (afterReturn : ∀ s' σ' Ac' Lst',
      L.mem s (tBoundA ct) = n →
      notification.maybe_return_sched_context st s n ct = ok s' →
      Fl4Spec.maybeReturnSc (Z := Unit) n.bv ct.bv σ = ({((), σ')}, False) →
      VmEptState (L := L) arI V X XL AR (Z.mv Z.G Z.vs) H Cs Ac' Lst' D s' a σ' →
      RecvSenderLeaves (L := L) arI AR Z s' a σ' ct e cb sd g gr true rc rc') :
    endpoint.receive_ipc st arI s a ct (.Endpoint e cb sd true g gr) true rc ⦃ out =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint e cb sd true g gr)) true rc' σ).1,
        VEAnyX (L := L) arI AR out.1 out.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  have hC : CurInv σ := B.curInv (by rw [hni.2]; intro e; cases e)
  have hnrl : ct.bv ∉ σ.releaseQueue := by rw [← hcur]; exact hC.notRel
  have hrun := (B.curRun.run hni) recv (by rw [hcur]; exact hkt)
  have hnqT : NotQueued σ ct.bv := ⟨by rw [← hcur]; exact hnq, hnrl⟩
  obtain ⟨i0, hi0⟩ := Option.ne_none_iff_exists'.1 hlend.2
  have hxs0 : recv.tcbSchedContext = some i0 := hlend.1.symm.trans hi0
  obtain ⟨y, m, hky, -⟩ := B.inv.back ct.bv recv i0 hkt hxs0
  obtain ⟨i, hiC, rfl⟩ := B.obj.sc _ y m hky
  obtain ⟨σ2, he2, kt, ki, ko, ct2, csc2, -, -, _, -, hrel, hact2, -, hnq2⟩ :=
    maybeReturn_shape B.inv hkn hkt hky hxs0 hi0 hnqT
  have hxt := hI.1.toE.at_tcb ht hkt
  have hb : optRef (L.mem s (tBoundA ct)) = some n.bv := hxt.bound.symm.trans hbn
  have hb0 : L.mem s (tBoundA ct) ≠ 0#u64 := fun h => by rw [h, optRef_zero] at hb; cases hb
  have hbound : L.mem s (tBoundA ct) = n := by
    rw [Notif.optRef_ne hb0] at hb
    exact P1.eq_of_bv (Option.some.inj hb)
  have hxn := hI.1.toN.at_ntfn hn hkn
  have hstN : stOf (L.mem s) n ≠ obj.NTFN_ACTIVE := by
    have ho := hxn.obj
    cases hxo : xn.ntfnObj with
    | activeNtfn b => simp [Fl4Spec.isActive, hxo] at hna
    | idleNtfn => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
    | waitingNtfn q => rw [hxo] at ho; rw [ho.1, ntfn_consts.2.2]; decide
  have hcb := (B.faultEntryBlock hni ht hcur hkt hrun (by rw [← hcur]; exact hnq)).1
  refine receive_ipc_blockR_red hra hbound (by rw [← hbound]; exact hb0) hstN ?_
  refine WP.spec_mono (Vs.spec_eq_mp (B.maybeReturnBQ ht hn hiC hkt hkn hxs0 hi0 hnqT
    ⟨hcb.nq, hcb.nr, hcb.na⟩ (fun u hu => by rw [hni.2] at hu; cases hu)
    (by rw [← hcur]; exact hni.1))) ?_
  rintro s' ⟨hconc, -, σ', he', Ac', Lst', B2, F2⟩
  rw [the_result he2 he'] at B2 F2
  have hI2 := B2.xtop.irelK B2.ks B2.buf
  have het : e.bv ≠ ct.bv := fun h => by rw [h, hkt] at hk; cases hk
  have hei : e.bv ≠ i.bv := fun h => by rw [h, hky] at hk; cases hk
  have hk2 : σ2.kheap e.bv = some (.endpoint (.sendEP queue)) := by rw [ko _ het hei]; exact hk
  have hnt : n.bv ≠ ct.bv := fun h => by rw [h, hkt] at hkn; cases hkn
  have hnic : n.bv ≠ i.bv := fun h => by rw [h, hky] at hkn; cases hkn
  have hkn2 : σ2.kheap n.bv = some (.notification xn) := by rw [ko _ hnt hnic]; exact hkn
  have hra2 : ReplyArg Z.R (L.mem s') rc rc' r := by
    rcases hra with h | ⟨bb, r', h1, h2, hrR, h0⟩
    · exact Or.inl h
    refine Or.inr ⟨bb, r', h1, h2, hrR, ?_⟩
    obtain ⟨xr, hkr, hxr⟩ := hI.1.toE.reply r hrR
    obtain ⟨xr2, hkr2, hxr2⟩ := hI2.1.toE.reply r hrR
    have hrt : r.bv ≠ ct.bv := fun h => by rw [h, hkt] at hkr; cases hkr
    have hri : r.bv ≠ i.bv := fun h => by rw [h, hky] at hkr; cases hkr
    rw [ko _ hrt hri, hkr] at hkr2
    cases hkr2
    rw [h0, optRef_zero] at hxr
    exact optRef_none (hxr2.symm.trans hxr)
  have hnr2 : ¬ (xn.ntfnSc = (Fl4Spec.tcbSchedContextUpdate (fun _ => none) recv).tcbSchedContext ∧
      xn.ntfnSc ≠ none) := fun h => h.2 h.1
  have hno : RecvNoReturn ct true σ2 := by
    intro xt hkt'
    rw [kt] at hkt'
    cases hkt'
    exact Or.inr ⟨n.bv, xn, hbn, hkn2, hna, fun _ => hnr2⟩
  have hsp := receiveIpc_lend_eq cb.bv (rightsOf sd true g gr) (replyArg_spec B.ip.e hI.1.toE hra)
    (replyArg_spec B2.ip.e hI2.1.toE hra2) hkt kt hbn hbn hk hk2 hkn hkn2 hna he2 hnr2
  rw [show absCap (.Endpoint e cb sd true g gr) = .endpointCap e.bv cb.bv (rightsOf sd true g gr) from rfl, hsp]
  obtain ⟨head, sender, pl, tl, hh, l, hhead, hks, hss⟩ := B2.recvSenderHead he hk2
  rw [l] at hk2
  have hLeaf := (afterReturn s' σ2 Ac' Lst' hbound hconc he2 (J.ofNat (V' := Z.vs) B2 F2)).run
    ht he hh (ct2.trans hcur) kt hrun (Or.inr (Or.inl (hact2 hcur.symm))) hnq2 (fun h => hnrl (hrel _ h))
    hhead hk2 hks hss hno hra2 (jHeld_of_same F2.ss hHd) (fun q g' h => jHeld_of_same F2.ss (hHr q g' h))
  unfold Endp.recvTail
  exact recvAtSendHead true (hI2.1.toE.at_ep he hk2).1 hLeaf

end
end Fl4Proofs.P3

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The checked reply leaves the initial state unchanged, or cancels the
other TCB reached through that same reply with both results matched. -/
def RecvReplyReached (ar : machine.Arch A) (ct : U64) (rc : capability.Cap)
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (s1 : S) (a1 : A) (σ1 : Fl4Spec.State Unit) : Prop :=
  (s1 = s ∧ a1 = a ∧ σ1 = σ) ∨
  ∃ q g' i, rc = .Reply q g' ∧ L.mem s (Endp.rTcbA q) = i ∧ i ≠ 0#u64 ∧ i ≠ ct ∧
    ipc.cancel_ipc st ar s a i = ok (s1, a1) ∧ Fl4Spec.cancelIpc (Z := Unit) i.bv σ = ({((), σ1)}, False)

/-- The optional scheduling-context return follows the actual bound notification read. -/
def RecvCtxReached (ct : U64) (blocking : Bool) (s : S) (σ : Fl4Spec.State Unit)
    (s1 : S) (σ1 : Fl4Spec.State Unit) : Prop :=
  (s1 = s ∧ σ1 = σ) ∨
  ∃ n, blocking = true ∧ L.mem s (tBoundA ct) = n ∧
    notification.maybe_return_sched_context st s n ct = ok s1 ∧
    Fl4Spec.maybeReturnSc (Z := Unit) n.bv ct.bv σ = ({((), σ1)}, False)

/-- Actual reply handling followed by the optional scheduling-context return. -/
def RecvSenderReached (ar : machine.Arch A) (ct : U64) (blocking : Bool) (rc : capability.Cap)
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (s2 : S) (a2 : A) (σ2 : Fl4Spec.State Unit) : Prop :=
  ∃ s1 σ1, RecvReplyReached (L := L) ar ct rc s a σ s1 a2 σ1 ∧
    RecvCtxReached (L := L) ct blocking s1 σ1 s2 σ2

/-- The [J] sender-transfer leaves along the actual receive prefix,
for the endpoint and reply that were checked at the start. -/
def RecvSenderPrefixes (ar : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (H : P1.Heap) (Cs : Set U64)
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (ct e cb : U64) (sd g gr blocking : Bool)
    (rc : capability.Cap) (rc' : Fl4Spec.Cap) : Prop :=
  ∀ (V X : Set U64) (XL : U64 → Nat) (Z : XSets) [VxE Z] (Ac : Set U64) (Lst : U64 → List U64) (D : Set U64)
    (s' : S) (a' : A) (σ' : Fl4Spec.State Unit),
    RecvSenderReached (L := L) ar ct blocking rc s a σ s' a' σ' →
    VmEptState (L := L) ar V X XL AR Z H Cs Ac Lst D s' a' σ' →
    RecvSenderLeaves (L := L) ar AR Z s' a' σ' ct e cb sd g gr blocking rc rc'

set_option maxHeartbeats 8000000 in
private theorem VmEptState.recvFreeEndpointV [VxE Z]
    (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (blocking : Bool) (e cb : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap e.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hHd : JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr))
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    (hFree : rc = .Null ∨ ∃ q g', rc = .Reply q g' ∧ L.mem s (Endp.rTcbA q) = 0#u64)
    (hSender : ∀ s' σ' Z' [VxE Z'] Ac' Lst',
      RecvCtxReached (L := L) ct blocking s σ s' σ' →
      VmEptState (L := L) arI V X XL AR Z' H Cs Ac' Lst' D s' a σ' →
      RecvSenderLeaves (L := L) arI AR Z' s' a σ' ct e cb sd g gr blocking rc rc') :
    endpoint.receive_ipc st arI s a ct (.Endpoint e cb sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint e cb sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  by_cases hPoll : RecvIpcPollCase (L := L) ct blocking s σ e rc
  · exact J.recvIpcPollCaseVE ht blocking e cb sd g gr rc rc' hEp hRc hPoll
  by_cases hAct : RecvIpcActCase (L := L) ct s σ rc
  · exact J.recvIpcActCaseVE hAT hni hnq ht hcur blocking e cb sd g gr rc rc' hEp hRc hAct
  by_cases hWait : RecvIpcBlockCase (L := L) ct blocking s σ e rc ∨ RecvIpcBoundCase (L := L) ct blocking s σ e rc
  · exact J.recvIpcWaitCaseVE hni hnq ht hcur blocking e cb sd g gr rc rc' hEp hRc hHd hHr hWait
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨xt, hkt, -⟩ := hI.1.tcb ct ht
  have hrun := (B.curRun.run hni) xt (by rw [hcur]; exact hkt)
  have hq : ∀ d p, ct.bv ∉ σ.readyQueues d p := by rw [← hcur]; exact hnq
  have hrl : ct.bv ∉ σ.releaseQueue := by rw [← hcur]; exact (B.curInv (by rw [hni.2]; intro e; cases e)).notRel
  have hbN : xt.tcbBoundNotification = none ∨ ∃ n xn, xt.tcbBoundNotification = some n ∧
      σ.kheap n = some (.notification xn) ∧ Fl4Spec.isActive xn = false := by
    cases hbn : xt.tcbBoundNotification with
    | none => exact Or.inl rfl
    | some n =>
      obtain ⟨xn, hkn⟩ := B.sv.tcbNtfn ct.bv xt n hkt hbn
      refine Or.inr ⟨n, xn, rfl, hkn, ?_⟩
      cases hxo : xn.ntfnObj with
      | activeNtfn b => exact (hAct ⟨⟨xt, n, xn, b, hkt, hbn, hkn, hxo⟩, hFree⟩).elim
      | idleNtfn => simp [Fl4Spec.isActive, hxo]
      | waitingNtfn q => simp [Fl4Spec.isActive, hxo]
  have hkSend : ∃ queue, σ.kheap e.bv = some (.endpoint (.sendEP queue)) := by
    by_contra hSend
    have hn : ∀ x, σ.kheap e.bv = some (.endpoint x) → ∀ queue, x ≠ .sendEP queue := by
      rintro x hx q rfl
      exact hSend ⟨q, hx⟩
    cases blocking
    · refine hPoll ⟨rfl, ?_, hn, hFree⟩
      intro xt' hkt'
      rw [hkt] at hkt'
      cases hkt'
      exact hbN
    · rcases hbN with hb | ⟨n, xn, hb, hkn, hna⟩
      · refine hWait (Or.inl ⟨rfl, ?_, hn, hFree⟩)
        intro xt' hkt'
        rw [hkt] at hkt'
        cases hkt'
        exact hb
      · exact hWait (Or.inr ⟨rfl, ⟨xt, n, xn, hkt, hb, hkn, hna⟩, hn, hFree⟩)
  obtain ⟨queue, hk⟩ := hkSend
  obtain ⟨ee, he, eq⟩ := B.obj.ep _ (.sendEP queue) hk
  rw [Sched.bv_inj eq] at he
  obtain ⟨rv, hra⟩ := B.checkedFreeArg hRc hFree
  by_cases hReturn : blocking = true ∧ ∃ n xn, xt.tcbBoundNotification = some n ∧
      σ.kheap n = some (.notification xn) ∧ xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none
  · obtain ⟨rfl, np, xn, hb, hkn, hsc⟩ := hReturn
    have hna : Fl4Spec.isActive xn = false := by
      rcases hbN with h | ⟨n', xn', hb', hkn', h⟩
      · rw [hb] at h
        cases h
      · rw [hb] at hb'
        cases hb'
        rw [hkn] at hkn'
        cases hkn'
        exact h
    obtain ⟨n, hn, rfl⟩ := B.obj.ntfn _ xn hkn
    exact J.recvSendingReturnV ht he hcur hni hnq hkt hn hkn hb hna hsc hk hra hHd hHr
      (fun s' σ' Ac' Lst' hread hc hs J' =>
        hSender s' σ' (Z.mv Z.G Z.vs) Ac' Lst' (Or.inr ⟨n, rfl, hread, hc, hs⟩) J')
  · have hno : RecvNoReturn ct blocking σ := by
      intro xt' hkt'
      rw [hkt] at hkt'
      cases hkt'
      rcases hbN with hb | ⟨n, xn, hb, hkn, hna⟩
      · exact Or.inl hb
      · exact Or.inr ⟨n, xn, hb, hkn, hna, fun hbl hsc => hReturn ⟨hbl, n, xn, hb, hkn, hsc⟩⟩
    exact J.recvSendingNoReturnV ht he hcur hkt hrun (Or.inl hni.2) hq hrl hk hno
      hra hHd hHr
      (hSender s σ Z Ac Lst (Or.inl ⟨rfl, rfl⟩) J)

set_option maxHeartbeats 8000000 in
/-- The endpoint leaf of receive obtained from only the three exact
sender-transfer premises at the reached states. -/
theorem VmEptState.recvEndpointReachedV [VxE Z]
    (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (ht : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (hni : Entered σ)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (blocking : Bool) (e cb : U64) (sd g gr : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap)
    (hEp : ∃ x, σ.kheap e.bv = some (.endpoint x))
    (hRc : (rc = .Null ∧ rc' = .nullCap) ∨
      (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x)))
    (hHd : JHeld (L := L) Z.th s (.Endpoint e cb sd true g gr))
    (hHr : ∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc)
    (hSender : RecvSenderPrefixes (L := L) arI AR H Cs s a σ ct e cb sd g gr blocking rc rc') :
    endpoint.receive_ipc st arI s a ct (.Endpoint e cb sd true g gr) blocking rc ⦃ r =>
      ∃ z ∈ (Fl4Spec.receiveIpc (Z := Unit) ct.bv (absCap (.Endpoint e cb sd true g gr)) blocking rc' σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  by_cases hFree : rc = .Null ∨ ∃ q g', rc = .Reply q g' ∧ L.mem s (Endp.rTcbA q) = 0#u64
  · exact J.recvFreeEndpointV hAT ht hcur hni hnq blocking e cb sd g gr rc rc' hEp hRc hHd hHr hFree
      (fun s' σ' Z' [VxE Z'] Ac' Lst' hCtx J' =>
        hSender V X XL Z' Ac' Lst' D s' a σ' ⟨s, σ, Or.inl ⟨rfl, rfl, rfl⟩, hCtx⟩ J')
  rcases hRc with ⟨hr, -⟩ | ⟨hcr, q, g', rfl, xr, hkr⟩
  · exact (hFree (Or.inl hr)).elim
  · have hne : L.mem s (Endp.rTcbA q) ≠ 0#u64 := fun h => hFree (Or.inr ⟨q, g', rfl, h⟩)
    refine J.recvIpcLinkedVE ht hcur hni hnq blocking e cb sd g gr q g' rc' hcr hEp hkr hHd (hHr q g' rfl) hne ?_
    intro i V' Ac' Lst' s' a' σ' hread hi0 hiNe hc hs J' hcur' hni' hnq' hEp' hx h0' hHd' hHr'
    obtain ⟨xr', hkr', -⟩ := hx
    exact J'.recvFreeEndpointV hAT ht hcur' hni' hnq' blocking e cb sd g gr (.Reply q g') rc' hEp'
      (Or.inr ⟨hcr, q, g', rfl, xr', hkr'⟩) hHd' (fun _ _ _ => hHr') (Or.inr ⟨q, g', rfl, h0'⟩)
      (fun s2 σ2 Z2 [VxE Z2] Ac2 Lst2 hCtx J2 =>
        hSender V X XL Z2 Ac2 Lst2 D s2 a' σ2
          ⟨s', σ', Or.inr ⟨q, g', i, rfl, hread, hi0, hiNe, hc, hs⟩, hCtx⟩ J2)

/-- Refine `handle_recv` using only the reached sender-transfer leaves. -/
theorem VmEptState.handleRecvReachedV [VxE Z]
    (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (blocking canReply : Bool)
    (hSender : ∀ e b sd g gr rc rc',
      (∃ x, σ.kheap e.bv = some (.endpoint x)) →
      ((rc = .Null ∧ rc' = .nullCap) ∨
        (CapRel rc rc' ∧ ∃ q g', rc = .Reply q g' ∧ ∃ x, σ.kheap q.bv = some (.reply x))) →
      JHeld (L := L) Z.th s (.Endpoint e b sd true g gr) →
      (∀ q g', rc = .Reply q g' → JHeld (L := L) Z.th s rc) →
      RecvSenderPrefixes (L := L) arI AR H Cs s a σ ct e b sd g gr blocking rc rc') :
    syscall.handle_recv st arI s a blocking canReply ⦃ r =>
      ∃ z ∈ (Fl4Spec.handleRecv (Z := Unit) blocking canReply σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄ := by
  obtain ⟨hcur, -⟩ := J.1.1.curEq hct
  have ht := TopSR.cur_mem J.1.1.xtop.fin.1 hcur.symm
  refine J.handleRecvV hAT hni hct hnq hvfh blocking canReply ?_
  intro e b sd g gr rc rc' hEp hRc hHd hHr _ _
  exact J.recvEndpointReachedV hAT ht hcur hni hnq blocking e b sd g gr rc rc' hEp hRc hHd hHr
    (hSender e b sd g gr rc rc' hEp hRc hHd hHr)

end
end Fl4Proofs.P3

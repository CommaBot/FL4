import Fl4Proofs.P3.VmEntryS3Decode
import Fl4Proofs.P3.XTopJointSendBlock
import Fl4Proofs.P3.IpcSendTop
import Fl4Proofs.P3.NatFoot

/-!
Selected Endpoint invocation at the shared joint state. Idle and sending
endpoints need no callback. The waiting branch reads the actual endpoint
queue and reaches the selected receiver before its transfer obligation.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P1 Vs Notif Endp Ipc Sched

noncomputable section

variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {MR : A → Fl4Spec.MachineState → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 16000000 in
/-- Blocking send at the VM-compatible joint state, with the native frame. -/
theorem JAtZB.sendBlockFoot (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    {xt : Fl4Spec.Tcb} (hkt : σ.kheap t.bv = some (.tcb xt)) (hrs : xt.tcbState = .restart)
    (hct : σ.curThread = t.bv) (hres : σ.schedulerAction = .resumeCurThread)
    (hti : σ.curThread ≠ σ.idleThread) (hnq : ∀ d p, t.bv ∉ σ.readyQueues d p)
    {e : U64} (he : e ∈ Z.E) {x : Fl4Spec.Endpoint} (hk : σ.kheap e.bv = some (.endpoint x))
    (hc : Endp.CanBlock false x)
    (hcov : (∀ k, Z.th e = some k → Covered (L.mem s) Z.G e.val (e.val + max (objSize k) 1)) ∧
      (∀ k, H e = some k → Covered (L.mem s) Z.G e.val (e.val + 2 ^ k.bits)))
    (call : Bool) (b : U64) (g gr don : Bool) :
    endpoint.send_ipc st arI s a true call b g gr don t e ⦃ r => r.2 = a ∧
      ∃ σ', Fl4Spec.sendIpc (Z := Unit) true call b.bv g gr don t.bv e.bv σ = ({((), σ')}, False) ∧
        JAtZB (L := L) arI AR Z H Cs Ac Lst (D \ {e}) r.1 r.2 σ' ∧
        NatFoot (L := L) Z s σ r.1 σ' ⦄ := by
  have hI := J.xtop.irelK J.ks J.buf
  have hS := J.xtop.fin.1.1.1
  have hC : CurInv σ := J.cur.resolve_left (by rw [hres]; intro h; cases h)
  have hr : Fl4Spec.runnable xt.tcbState = true := by rw [hrs]; rfl
  have hnb : tsCode xt.tcbState ≠ 3 ∧ tsCode xt.tcbState ≠ 4 := by rw [hrs]; decide
  have hnn : ∀ m, xt.tcbState ≠ .blockedOnNotification m := fun m h => by rw [hrs] at h; cases h
  have htq : t.bv ∉ x.epQueue := Endp.not_queued hI.1.toE ht hkt hnb e he x hk
  have hq : ∀ y ∈ x.epQueue, ∃ z, σ.kheap y = some (.tcb z) := fun y hy => by
    obtain ⟨z, hz, -⟩ := (J.sv.epQ _ _ hk).2 y hy
    exact ⟨z, hz⟩
  obtain ⟨σ', heq, F, hik, -, -, hact, hcn, hsrt⟩ :=
    sendIpcBlock_eq hkt hk hc htq hq hr (J.isorted.1 _ _ hk) call b.bv g gr don
  have hcn' : σ'.schedulerAction = .chooseNewThread := hcn hct.symm hres
  -- P1's `CanBlock` of the current thread
  obtain ⟨⟨Q0, R0, h0⟩, hB0, hX0, hS0, hSg0⟩ := J.blk
  have htH : t ∈ P1.Heap.tcbs H := J.zH.1 t ht
  have hcb : P1.CanBlock st (P1.Heap.tcbs H) Ac s t := by
    obtain ⟨Q, R, hcq, hs⟩ := hS.lists
    have h3 := (hI.1.toN.at_tcb ht hkt).st
    have hsw : L.mem s (P1.stA t) = sched.TS_RESTART := by
      rw [P1.stA_eq, ← tStA_eq]; apply UScalar.eq_of_val_eq; rw [h3, hrs, tsVals.2.1]; rfl
    have ha0 : L.actionW s = 0#u64 := by
      have h := hS.act
      rw [hres] at h
      unfold P1.LawfulStore.actionW; rw [hcq.cur]; exact h
    have hcw : L.curW s = t := by
      apply P1.eq_of_bv
      rw [← hct, hs.curThread]
      unfold P1.LawfulStore.curW Sched.nodeW; rw [hcq.cur]
    refine ⟨htH, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsw]; unfold P1.Blocked; rw [tsVals.2.1, tsVals.2.2.2.1, tsVals.2.2.1, tsVals.2.2.2.2]; decide
    · rw [hsw, tsVals.2.1]; unfold sched.TS_BLOCKED_ON_REPLY; decide
    · by_contra hq'
      have hm := (hcq.queued t ht).1 hq'
      exact hnq 0 _ (by rw [hs.rq _ (hcq.prio t ht), mem_map_bv]; exact hm)
    · by_contra hq'
      have hm := (hcq.released t ht).1 hq'
      exact hC.notRel (by rw [hct, hs.rel, mem_map_bv]; exact hm)
    · rw [ha0]; intro h; exact (hcq.tcbs t ht).ne0 (by rw [← h]; rfl)
    · intro h
      have ei : L.idleW s = Sched.nodeW st s Z.c layout.node.IDLE_THREAD := by
        unfold P1.LawfulStore.idleW Sched.nodeW; rw [hcq.cur]
      exact hti (by rw [hct, hs.idleTh, ← ei, h])
    · exact fun h1 => hB0.sact t htH (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, hcw⟩))))) h1
  have hHe : H e = some .ep := J.zH.2.1 e he
  have hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64 := by
    have hx := hI.1.toE.at_ep he hk
    rw [epState_eq]
    cases x with
    | idleEP => exact Or.inl hx.1
    | sendEP q => exact Or.inr hx.1
    | recvEP q => simp [Endp.CanBlock] at hc
  have p1b := P1.endpoint.send_ipc.block arI s a true call b g gr don t e Q0 R0 h0 hB0 hX0 hS0 hSg0
    (fun _ => hcb) hHe hst0
  have p1f : endpoint.send_ipc st arI s a true call b g gr don t e ⦃ s' _ => P1.Foot st (P1.Heap.tcbs H) Cs
      (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s s' ⦄ :=
    P1.endpoint.send_ipc.blockFoot arI s a true call b g gr don t e h0 (fun _ => hcb) hHe hst0
  refine WP.spec_mono (WP.spec_and (WP.spec_and (send_ipc_blockF (ar := arI) J.ip s a σ hI ht hkt hnb hnn he hk hc
    (fun xs hq => Sched.qSorted_of_spec (L := L) hI.1.toE hI.1.toN J.ip.e.tcb J.isorted e (Or.inl he) xs hq) call b g gr don) p1b) p1f) ?_
  rintro ⟨s', a'⟩ ⟨⟨⟨ea, σ0, h0eq, hIR, hW⟩, hbk⟩, hfoot⟩
  simp only [WP.uncurry'_pair] at ea hbk hfoot hIR hW
  subst a'
  obtain rfl : σ' = σ0 := by
    have e1 := (Prod.mk.inj (h0eq.symm.trans heq)).1
    exact (congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 e1)).symm
  have hblk : P1.BlkOK st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H) (P1.Heap.replies H)
      (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac s' := ⟨⟨Q0, R0, hbk.1⟩, hbk.2⟩
  -- the assembly (as XTopJointCancel's `JAtZ.kfrStep`)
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
    obtain ⟨h1, h2, h3⟩ := J.rfree d hd ⟨y, F.replyB hy, hyt⟩
    exact ⟨h1, by rw [e2]; exact h2, by rw [e1]; exact h3⟩
  have hDbg := J.kw_dbg hfoot
  have hKd := J.kw_dbgKeep hfoot
  have hS3 : SchedRel st Z.N Z.T Z.C Z.c s' σ' := hIR.2.2.1
  have hAI3 : ActIdle σ' := ⟨fun u hu => (by rw [hcn'] at hu; cases hu), F.idleOK J.act.2⟩
  have hcur3 : σ'.schedulerAction = .chooseNewThread ∨ CurInv σ' := Or.inl hcn'
  have hrun3 : CurRunM σ' := Or.inl (by rw [hcn']; intro h; cases h)
  -- the dead: the thread is not dead (`Restart`); the endpoint leaves the dead set
  have htD : ∀ q ∈ D, q.bv ≠ t.bv := J.notDead ht hkt (by rw [hrs]; simp [tsCode])
  have hdead : ∀ q ∈ D \ {e}, DeadP (L := L) H s' q := fun q hq => by
    have hd := J.jcov.dead q hq.1
    have hqt : q.bv ≠ t.bv := htD q hq.1
    have hqe : q.bv ≠ e.bv := fun h => hq.2 (P1.eq_of_bv h)
    refine J.deadP_keep hS3 hIR.1 (fun x hx h0 => ?_) (fun x hx => ?_)
      (fun x hx => ⟨x, F.ntfnF hx, Or.inl rfl, rfl, Or.inl rfl⟩)
      (fun x hx => ⟨x, F.replyF hx, rfl⟩) (fun x n hx => ⟨x, F.scF hx, Or.inl rfl, Or.inl rfl⟩)
      (fun hqC => k3 q hqC) (fun z hz hqC K hK8 hK => J.cnW_scOut hW hz hqC hK8 hK) F.sk.idle hAI3.1 (J.yld.frame k2 F.ykeep) (F.ykeep.dk q.bv) hd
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
    (fun q ao h => F.othF h (fun _ e => by cases e) (fun _ e => by cases e)) hDbg
    (D' := D \ {e})
  have hRR' := J.rrecv.frame k4 F.khrb
  have hjcov : JCovD (L := L) Z.th H Z.G (D \ {e}) Cs s' := by
    obtain ⟨-, ⟨-, -, hM, -, -⟩, -⟩ := J.xtop.rel
    have hsl : ∀ x ∈ Z.G.chains.flatten, IsSlot Z.th x := fun x h => ((hM.members x).1 h).1
    exact (J.jcov.undead hcov.1 hcov.2).same (fun y hy _ _ => ⟨hy, hF.1.capV (hsl y hy)⟩) (fun q hq _ => hdead q hq)
      (J.jcov.ks.keep hks fun x hx p sb fi d hc => ⟨x, hx, fi, by rw [← hF.1.capV (hsl x hx)]; exact hc⟩) hidl hks
      (J.jcov.idleOut.keep hidl fun x hx p sb fi d hc => ⟨x, hx, fi, by rw [← hF.1.capV (hsl x hx)]; exact hc⟩)
      (fun q _ h => h.keep (DXKeep.of_dbg hKd (J.cnW_td hW)))
  -- `Inv` (`InvBut.ik`; the thread's `RelIfBound` from `Restart`)
  have hnqT : NotQueued σ t.bv := ⟨hnq, by rw [← hct]; exact hC.notRel⟩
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
    obtain ⟨xc, hkc, hcs, -⟩ := hC.tcb
    rw [hct, hkt] at hkc; cases hkc
    have e1 : σ.curSc = q.bv := Option.some.inj (hcs.symm.trans hxs)
    rw [← e1] at hp
    exact hC.active (J.curSc_ne_idle hC hti) y n hp
  have R : JRest (L := L) arI (Z.mv Z.G V') H Cs Ac Lst (D \ {e}) s' σ' :=
    ⟨hCR', hRF', hRR', J.yld.frame k2 F.ykeep, J.mcp.frame k1 F.mcpKeep, J.buf.frame kb F.bufKeep, hRP',
      J.apart.sc_frame hks F.szKeep, hjpl, hjcov, hkern,
      J.cnW_utc hW hF.1 F.sk.cdt F.sk.orig F.sk.arch hDbg, F.nsc J.nsc, I3, hcur3, F.own J.own, F.off J.off,
      hAI3, F.bsa J.bsa hscA, F.isorted J.isorted hsrt, hrun3, hblk⟩
  have hC0 := JCs.sameB J hF.1 F.ksz
  have hCs : JCs (L := L) (Z.mv Z.G V') s' σ' := ⟨hC0.del, hC0.ut, hC0.finM, hC0.sfree⟩
  refine ⟨rfl, σ', heq, J.cs_frameI hks hX3 hW (fun b hb => Ipc.CnW.oobj J.xtop.fin.1.1.1 hb)
    (fun b hb => J.cnW_nv hb) F.sk.arch
    (fun q ao h => F.othF h (fun _ e => by cases e) (fun _ e => by cases e))
    F.szKeep hF.1 F.kback F.ipcFr hCs R hKd F.sk.orig hidl.1 (J.zD_diffE he), ?_⟩
  have hK : NatK σ σ' := natK_kh (R := BChg t.bv e.bv) (by
    intro p o o' h
    rcases h with ⟨x, ep, d, rfl, rfl, -, -⟩ | ⟨x, y, rfl, rfl, -⟩
    · exact zvChg_tcb (fun h => by cases h)
    · exact zvChg_ep) F.kh
  exact NatFoot.ofWS hF.1 hW (fun _ h => Or.inl (Ipc.CnW.oobj J.xtop.fin.1.1.1 h))
    (fun _ h => J.cnW_nv h) (fun _ h => J.cnW_nh h) hK

/-- The concrete branch after reading a receiving endpoint's queue at its head. -/
def sendWaitingBody (st : machine.Store S) (arI : machine.Arch A) (s : S) (a : A)
    (do_call : Bool) (badge : U64) (can_grant can_grant_reply can_donate : Bool)
    (thread ep_ptr receiver : U64) : Result (S × A) := do
  let s1 ← endpoint.ep_dequeue st s ep_ptr receiver
  let s2 ←
    ipc.do_ipc_transfer st arI s1 a thread ep_ptr
      badge can_grant receiver
  let i ← obj.Tcb.reply_obj st receiver s2
  let s3 ←
    if i != 0#u64
    then ipc.reply_unlink st s2 i receiver
    else ok s2
  let (s4, a1) ←
    if do_call
    then
      if i != 0#u64
      then
        if can_grant
        then
          ipc.reply_push st arI s3 a thread
            receiver i can_donate
        else
          if can_grant_reply
          then
            ipc.reply_push st arI s3 a thread
              receiver i can_donate
          else
            do
            let s5 ←
              sched.set_thread_state st s3 thread
                sched.TS_INACTIVE
            ok (s5, a)
      else
        do
        let s5 ←
          sched.set_thread_state st s3 thread
            sched.TS_INACTIVE
        ok (s5, a)
    else
      do
      let i1 ← obj.Tcb.fault_type st thread s3
      if i1 != fl4_abi.consts.fault.NullFault
      then
        if i != 0#u64
        then
          if can_grant
          then
            ipc.reply_push st arI s3 a thread
              receiver i can_donate
          else
            if can_grant_reply
            then
              ipc.reply_push st arI s3 a thread
                receiver i can_donate
            else
              let s5 ←
                sched.set_thread_state st s3 thread
                  sched.TS_INACTIVE
              ok (s5, a)
        else
          let s5 ←
            sched.set_thread_state st s3 thread
              sched.TS_INACTIVE
          ok (s5, a)
      else
        if can_donate
        then
          let i2 ← obj.Tcb.sc st receiver s3
          if i2 = 0#u64
          then
            let i3 ← obj.Tcb.sc st thread s3
            schedcontext.donate st arI s3 a i3
              receiver
          else ok (s3, a)
        else ok (s3, a)
  let s5 ←
    sched.set_thread_state st s4 receiver sched.TS_RUNNING
  let s6 ← endpoint.unblock_sporadic st s5 receiver
  let s7 ← sched.possible_switch_to st s6 receiver
  ok (s7, a1)

/-- [J] The pending transfer at the actual head of a selected receiving
endpoint. The state's restart and the endpoint and receiver reads have
already matched. -/
def SendWaitingVE (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets)
    (s : S) (a : A) (σ : Fl4Spec.State Unit) (ct ep badge : U64) (blk call g gr don : Bool) : Prop :=
  ∀ (d : U64) (queue : List Fl4Spec.ObjRef) (receiver sender : Fl4Spec.Tcb) (reply : Option Fl4Spec.ObjRef)
    (data : Fl4Spec.ReceiverPayload),
    ct ∈ Z.T → ep ∈ Z.E → d ∈ Z.T → σ.curThread = ct.bv →
    σ.kheap ct.bv = some (.tcb sender) → sender.tcbState = .restart →
    σ.kheap ep.bv = some (.endpoint (.recvEP (d.bv :: queue))) →
    (L.epQ s ep).head = d → σ.kheap d.bv = some (.tcb receiver) →
    receiver.tcbState = .blockedOnReceive ep.bv reply data →
    sendWaitingBody st arI s a call badge g gr don ct ep d ⦃ r =>
      ∃ z ∈ (Fl4Spec.sendIpc (Z := Unit) blk call badge.bv g gr don ct.bv ep.bv σ).1,
        VEAnyX (L := L) arI AR r.1 r.2 z.2 ⦄

set_option maxHeartbeats 12000000 in
/-- Match the endpoint-state and queue-head reads before the waiting transfer. -/
theorem VmEptState.sendWaitingV
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct ep badge : U64} {blk call g gr don : Bool}
    (ht : ct ∈ Z.T) (he : ep ∈ Z.E) (hcur : σ.curThread = ct.bv)
    {sender : Fl4Spec.Tcb} (hks : σ.kheap ct.bv = some (.tcb sender)) (hr : sender.tcbState = .restart)
    {queue : List Fl4Spec.ObjRef} (hk : σ.kheap ep.bv = some (.endpoint (.recvEP queue)))
    (hTail : SendWaitingVE (L := L) arI AR Z s a σ ct ep badge blk call g gr don) :
    endpoint.send_ipc st arI s a blk call badge g gr don ct ep ⦃ out =>
      ∃ z ∈ (Fl4Spec.sendIpc (Z := Unit) blk call badge.bv g gr don ct.bv ep.bv σ).1,
        VEAnyX (L := L) arI AR out.1 out.2 z.2 ⦄ := by
  have B := J.1.1
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨hst, qs, hqs, hq, hQ, hB⟩ := hI.1.toE.at_ep he hk
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hqs
  have hdT : d ∈ Z.T := hQ.mem d (by simp)
  obtain ⟨xd, hkd, hxd⟩ := hI.1.tcb d hdT
  have hx := hI.1.toE.at_tcb hdT hkd
  obtain ⟨h3, hback⟩ := hB d (by simp)
  obtain ⟨p, reply, data, hrecv⟩ := tsCode_three (hx.st.symm.trans h3)
  have hp : p = ep.bv := by
    have h := hx.blk p (by rw [hrecv]; rfl)
    rw [hback] at h
    exact h.symm
  subst p
  have hhead : (L.epQ s ep).head = d := by rw [epQ_eq]; exact hQ.head
  have heq : σ.kheap ep.bv = some (.endpoint (.recvEP (d.bv :: ds.map UScalar.bv))) := by
    rw [hq] at hk
    exact hk
  unfold endpoint.send_ipc
  refine WP.spec_bind (Fl4Proofs.P1.obj.Ep.state.spec s ep) ?_
  rintro _ rfl
  rw [epState_eq, hst]
  rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.1]; decide)]
  refine WP.spec_bind (Fl4Proofs.P1.endpoint.get_queue.spec s ep) ?_
  rintro _ rfl
  rw [hhead]
  exact hTail d (ds.map UScalar.bv) xd sender reply data ht he hdT hcur hks hr heq hhead hkd hrecv

/-- [J] A waiting transfer reached from the same selected Endpoint cap by
the matched concrete and abstract restart. -/
def SelectedSendWaitingVE (arI : machine.Arch A) (AR : A → Fl4Spec.Cr3 → Prop)
    (Z : XSets) (H : P1.Heap) (Cs : Set U64) (s : S) (a : A) (σ : Fl4Spec.State Unit)
    (ct ep badge : U64) (blk call g gr don : Bool) : Prop :=
  ∀ V X XL Ac Lst D s1 σ1,
    sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
    Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
    VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s1 a σ1 →
    SendWaitingVE (L := L) arI AR Z s1 a σ1 ct ep badge blk call g gr don

set_option maxHeartbeats 16000000 in
/-- Invoke the selected Endpoint. The missing [J] transfer is limited to
the actual waiting receiver at the matched Restart state. -/
theorem VmEptState.selectedEndpointS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hnq : ∀ dm prio, σ.curThread ∉ σ.readyQueues dm prio)
    {ct cptr len buf lbl ep badge : U64} {send recv g gr : Bool} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.Endpoint ep badge send recv g gr) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don fp : Bool)
    (hWait : send = true → SelectedSendWaitingVE (L := L) arI AR Z H Cs s a σ ct ep badge blk call g gr don) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl)
      (.Endpoint ep badge send recv g gr) blk call don fp buf ex ⦃ res =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.Endpoint ep badge send recv g gr) exs buffer) s res ⦄ := by
  rw [syscall.decode_invocation, q.current, bind_ok]
  cases send
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
    exact run_liftME_err (specDec_endpoint fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl ep badge false recv g gr exs buffer σ)
  simp only [↓reduceIte]
  obtain ⟨s1, σ1, Lst1, x, hcur, hk, hs1, hst, J1, eσ1, hslots, _, hni1⟩ := J.restartK hni
  have hct : ct = L.curW s := eq_of_ok_eq (q.current.symm.trans (cur_thread_eq s))
  rw [← hct] at hcur hk hs1 eσ1
  rw [hs1, bind_ok]
  have B := J.1.1
  have B1 := J1.1.1
  have ht : ct ∈ Z.T := B.thT ct (B.xtop.curTcb hcur).1
  have he := B.slotE q.absSlot q.capAt
  have hcur1 : σ1.curThread = ct.bv := by
    rw [eσ1]; unfold Notif.stsAct; split <;> exact hcur
  have hk1 : σ1.kheap ct.bv = some (.tcb { x with tcbState := .restart }) := by
    rw [eσ1, stsAct_kheap]
    simp [Notif.updK]
  have hrq1 : σ1.readyQueues = σ.readyQueues := by
    rw [eσ1]; unfold Notif.stsAct; split <;> rfl
  have hnq1 : ∀ dm prio, ct.bv ∉ σ1.readyQueues dm prio := by
    rw [hrq1, ← hcur]
    exact hnq
  have hI := B1.xtop.irelK B1.ks B1.buf
  obtain ⟨xe, hke, -⟩ := hI.1.ep ep he
  have hsend : endpoint.send_ipc st arI s1 a blk call badge g gr don ct ep ⦃ out =>
      ∃ z ∈ (Fl4Spec.sendIpc (Z := Unit) blk call badge.bv g gr don ct.bv ep.bv σ1).1,
        VEAnyX (L := L) arI AR out.1 out.2 z.2 ⦄ := by
    by_cases hcb : Endp.CanBlock false xe
    · cases blk
      · refine WP.spec_mono (send_ipc_noblock (ar := arI) s1 a σ1 hI.1.toE he hke hcb call badge g gr don ct) ?_
        rintro r ⟨rfl, h2⟩
        exact ⟨((), σ1), by rw [h2]; exact Set.mem_singleton _, J1.anyX arI⟩
      · have hc1 : capAt (L.mem s1) (cslotAddr sl) = ok (.Endpoint ep badge true recv g gr) := by
          rw [hslots.capAt q.absSlot.isSlot]
          exact q.capAt
        have hHe : H ep = some .ep := B1.zH.2.1 ep he
        have hfit := B1.kern.heap.fits ep _ hHe
        simp only [P1.HKind.bits] at hfit
        have hcov := B1.cover_cap (P1.WritesIn.refl s1 _) q.absSlot.isSlot hc1
          (fun h => by cases h) (ok_inj (phys_eq _).symm) rfl (range_ep ep badge true recv g gr hfit)
          fun k hk => by
            rw [hHe] at hk; cases hk
            exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩
        refine WP.spec_mono (B1.sendBlockFoot ht hk1 rfl hcur1 hni1.2 hni1.1 hnq1 he hke hcb hcov call badge g gr don) ?_
        rintro out ⟨-, σ2, hs, B2, F⟩
        exact ⟨((), σ2), by rw [hs]; exact Set.mem_singleton _, (J1.ofNat (V' := Z.vs) B2 F).anyX arI⟩
    · cases xe with
      | idleEP => exact False.elim (hcb trivial)
      | sendEP xs => exact False.elim (hcb rfl)
      | recvEP xs =>
          exact J1.sendWaitingV ht he hcur1 hk1 rfl hke (hWait rfl _ _ _ _ _ _ s1 σ1 hs1 hst J1)
  refine WP.spec_bind hsend ?_
  rintro ⟨s2, a2⟩ ⟨z, hz, J2⟩
  apply (WP.spec_ok _).2
  refine Or.inr ⟨.base (.invokeEndpoint ep.bv badge.bv g gr), ?_, σ1, hst,
    (.ok [], z.2), ?_, Or.inl ⟨rfl, rfl, J2⟩⟩
  · exact (DecOut.of_eq
      (specDec_endpoint fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl ep badge true recv g gr exs buffer σ)).liftME
  · rw [← hcur1] at hz
    exact mem_perform_endpoint hz

end
end Fl4Proofs.P3

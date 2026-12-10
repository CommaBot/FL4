/-
P4 (DESIGN.md §9), S3a, AArch64: **the reply with grant** (l4v `do_reply_transfer_integrity_autarch`, grant case). A
Grant reply cap confers every authority over the caller (`replyCapRightsToAuth`), so the subject holding it has
`control` of the caller and the caller is the subject (`PolicyWf`'s first clause): the whole reply is the subject's own.
`fl4DoReplyTransfer_grant_inv` derives that from the cap in the subject's slot; no G15 edge is needed to reply.

Not covered: the timeout-fault branch. No [J]/[P]/[W] premises.
-/
import Fl4Proofs.P4.AcIpcInv
import Fl4Proofs.P4.AcIpcTmoOwn

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}
variable {σ σ' : State Z}

/-- What `doReplyTransfer` does with the caller after scheduling it (its text, verbatim). -/
def replyResume (c : ObjRef) (fault : Option Fault) : SMonad Z Unit :=
  getTcbObjRef Tcb.tcbSchedContext c >>= fun scOpt => getThreadState c >>= fun state =>
    NonDet.when (scOpt ≠ none ∧ runnable state) (NonDet.assertOpt scOpt >>= fun scPtr =>
      getSchedContext scPtr >>= fun sc => NonDet.gets (fun s : State Z => s.curTime) >>= fun curtime =>
      if refillReady curtime (refillHd sc) ∧ refillSufficient 0 (refillHd sc) then possibleSwitchTo c
      else NonDet.getsThe (getTcb c) >>= fun tcb =>
        if isEpCap tcb.tcbTimeoutHandler ∧ ¬(fault.elim false isTimeoutFault = true)
        then handleTimeout c (.timeout sc.scBadge) else postpone scPtr)

theorem EpIff.of_capFrame (F : CapFrame σ σ') : EpIff σ σ' := fun q e =>
  ⟨F.other q _ (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h), F.epRev q e⟩

theorem TcbKeep.of_keepH {c : ObjRef} (h : TcbKeepH σ σ') : TcbKeep c σ σ' := fun q t _ hk => by
  obtain ⟨t', k', _, s, b, f⟩ := h q t hk
  exact ⟨t', k', s, b, f⟩

/-- Resuming a subject caller, with the timeout fault it may get (every endpoint state of its handler). -/
theorem replyResume_own_t (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {c : ObjRef}
    (hc : aag.objAbs c = aag.subject) {t : Tcb} (ht : σ.kheap c = some (.tcb t)) {fault : Option Fault}
    (hT : TmoFacts σ t fault) {y : Unit × State Z} (hy : y ∈ ((replyResume c fault : SMonad Z Unit) σ).1) :
    Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  have k : SendK aag σ c ∅ σ := SendK.start hp ht
  have same : Integrity aag σ σ ∧ PasRefined aag σ := ⟨Integrity.refl _ _, hp⟩
  have fcase : ∀ f : SMonad Z Unit, FCOp f → y ∈ (f σ).1 → Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
    intro f hf hy'
    have F := hf _ _ hy'
    have k' := k.fc hm F
    exact ⟨k'.close_own hm hc ht (F.keep_obj ht (fun _ _ e => by cases e)) (fun _ => rfl), k'.pas⟩
  unfold replyResume at hy
  obtain ⟨⟨sco, b1⟩, c1, d1⟩ := bind_mem hy
  have eb1 : b1 = σ := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext c)).ro σ _ c1
  rw [eb1] at d1
  obtain ⟨⟨st', b2⟩, c2, d2⟩ := bind_mem d1
  have eb2 : b2 = σ := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbState c)).ro σ _ c2
  have est : st' = t.tcbState := by
    obtain ⟨t3, ht3, e3⟩ := threadGet_memT c2
    rw [ht] at ht3
    cases ht3
    exact (Prod.mk.inj e3).1
  rw [eb2] at d2
  rcases when_memS d2 with ⟨hcw, d2⟩ | ⟨_, d2⟩
  swap
  · have e : y.2 = σ := (Prod.mk.inj d2).2
    rw [e]; exact same
  obtain ⟨⟨scPtr, b3⟩, c3, d3⟩ := bind_mem d2
  have eb3 : b3 = σ := (inferInstance : IsRO (NonDet.assertOpt sco : SMonad Z ObjRef)).ro σ _ c3
  rw [eb3] at d3
  obtain ⟨⟨sc, b4⟩, c4, d4⟩ := bind_mem d3
  obtain ⟨_, _, eb4⟩ := getSchedContext_mem c4
  have eb4' : b4 = σ := eb4
  rw [eb4'] at d4
  obtain ⟨⟨curtime, b5⟩, c5, d5⟩ := bind_mem d4
  have eb5 : b5 = σ := (Prod.mk.inj (c5 : (curtime, b5) = (σ.curTime, σ))).2
  rw [eb5] at d5
  split at d5
  · exact fcase _ IsFC.fc d5
  obtain ⟨⟨tcb, b6⟩, c6, d6⟩ := bind_mem d5
  obtain ⟨hg, eb6⟩ := getsThe_mem' c6
  simp only at hg eb6
  rw [eb6] at d6
  have htcb : tcb.tcbTimeoutHandler = t.tcbTimeoutHandler := by
    have := getTcb_eq.mp hg
    rw [ht] at this
    cases this
    rfl
  by_cases hcond : isEpCap tcb.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true)
  swap
  · rw [if_neg hcond] at d6
    exact fcase _ IsFC.fc d6
  rw [if_pos hcond] at d6
  rw [htcb] at hcond
  obtain ⟨hvh, hw⟩ := hT hcond
  exact fl4HandleTimeout_own hm hp hvh hc ⟨ht, fun ep r pl e => by
    have := hcw.2
    rw [est, e] at this
    simp [runnable] at this, hw⟩ d6

/-- **`doReplyTransfer` with grant** (the caller is the subject): the timeout fault it may get is the subject's own
send (`TmoFacts` at the entry state). -/
theorem fl4DoReplyTransfer_grant_t (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {sender r c : ObjRef}
    {tc : Tcb} (H : ReplyHyp aag sender r c tc σ) (hT : TmoFacts σ tc tc.tcbFault)
    (hc : aag.objAbs c = aag.subject) (hw : CnWfA σ)
    {x : Unit × State Z} (h : x ∈ ((doReplyTransfer sender r true : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have k0 : SendK aag σ c ∅ σ := SendK.start hp H.rcv
  have same : x.2 = σ → Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
    intro e
    rw [e]
    exact ⟨Integrity.refl _ _, hp⟩
  unfold doReplyTransfer at h
  obtain ⟨⟨recvOpt, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨ro, hr, hrt⟩ := H.link
  have h1' : recvOpt = some c ∧ s1 = σ := by
    unfold getReplyTcb NonDet.liftM at h1
    obtain ⟨y, hy, h1b⟩ := h1
    obtain ⟨hk, e⟩ := getSimpleKo_val KernelObject.reply hy
    have e1 : (recvOpt, s1) = (Reply.replyTcb y.1, y.2) := h1b
    rw [hr] at hk
    have ey : ro = y.1 := by injection hk with h; injection h
    exact ⟨(Prod.mk.inj e1).1.trans (by rw [← ey]; exact hrt), (Prod.mk.inj e1).2.trans e⟩
  rw [h1'.1, h1'.2] at h2
  dsimp only [NonDet.maybeM] at h2
  obtain ⟨⟨state, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_memT h3
  rw [H.rcv] at ht3
  cases ht3
  have est : state = tc.tcbState := (Prod.mk.inj e3).1
  have es2 : s2 = σ := (Prod.mk.inj e3).2
  rw [es2, est] at h4
  cases hs : tc.tcbState with
  | blockedOnReply r' =>
    rw [hs] at h4
    dsimp only at h4
    obtain ⟨⟨u1, s3⟩, a1, a2⟩ := bind_mem h4
    have es3 : s3 = σ := (Prod.mk.inj (assert_memS a1).2).2
    rw [es3] at a2
    obtain ⟨⟨u2, s4⟩, a3, a4⟩ := bind_mem a2
    obtain ⟨k4, osc, -, h4c⟩ := k0.replyRemove hm H.rOwn H.reply H.rcv H.remove a3
    obtain ⟨⟨scOpt, s5⟩, a5, a6⟩ := bind_mem a4
    have e5 : s5 = s4 := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext c)).ro s4 _ a5
    rw [e5] at a6
    obtain ⟨⟨u3, s6⟩, a7, a8⟩ := bind_mem a6
    have f6 := (inferInstance : IsFC (ifSporadicCurScTestRefillUnblockCheck (Z := Z) scOpt)).fc _ _ a7
    have k6 := k4.fc hm f6
    have h6c := f6.keep_obj h4c (fun _ _ e => by cases e)
    have i6 : Integrity aag σ s6 := k6.close_own hm hc H.rcv h6c (fun _ => rfl)
    have hE6 : EpIff σ s6 := (epOp_replyRemove c r σ _ a3).trans (EpIff.of_frameC f6)
    have hK6 : TcbKeep c σ s6 := (tkOp_replyRemove c r σ _ a3).trans (TcbKeep.of_frameC f6)
    obtain ⟨⟨fault, s7⟩, a9, a10⟩ := bind_mem a8
    obtain ⟨t7, ht7, e7⟩ := threadGet_memT a9
    rw [h6c] at ht7
    cases ht7
    have efault : fault = tc.tcbFault := (Prod.mk.inj e7).1
    have es7 : s7 = s6 := (Prod.mk.inj e7).2
    rw [es7] at a10
    -- from a state `s8` reached with integrity: set the caller's state and resume it
    have done : ∀ (s9 : State Z) (t9 : Tcb), EpIff σ s9 → TcbKeep c σ s9 → Integrity aag σ s9 → PasRefined aag s9 →
        s9.kheap c = some (.tcb t9) →
        (isEpCap t9.tcbTimeoutHandler = true → t9.tcbTimeoutHandler = tc.tcbTimeoutHandler) →
        x ∈ ((replyResume c tc.tcbFault : SMonad Z Unit) s9).1 → Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
      intro s9 t9 hE hK i9 p9 h9 hh hx
      have R := replyResume_own_t hm p9 hc h9 (fault := tc.tcbFault)
        (hT.transport hE hK H.rcv (fun ep r pl e => by rw [hs] at e; cases e) hh) hx
      exact ⟨Integrity.trans i9 R.1, R.2⟩
    cases hf : tc.tcbFault with
    | none =>
      rw [efault, hf] at a10
      dsimp only at a10
      obtain ⟨⟨u4, s8⟩, b1, b2⟩ := bind_mem a10
      have xf : Integrity aag s6 s8 ∧ PasRefined aag s8 ∧ CapFrame s6 s8 ∧ TcbKeepH s6 s8 := by
        unfold doIpcTransfer at b1
        obtain ⟨⟨rbuf, c1⟩, d1, g1⟩ := bind_mem b1
        obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv k6.pas d1 h6c H.al (fun p R sz dev md mt => H.nw dev p R mt sz md)
        simp only at ea hbuf
        rw [ea] at g1
        let B : Set ObjRef := {a | aag.hasAuthTo {aag.subject} .write a}
        have hB : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B := by
          intro b hb
          obtain ⟨w, _, wr⟩ := hbuf b hb
          exact ⟨w, fun a ha => ⟨aag.subject, rfl, by rw [← hc]; exact wr a ha⟩⟩
        obtain ⟨⟨sf, c2⟩, d2, g2⟩ := bind_mem g1
        have ec2 : c2 = s6 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault sender)).ro s6 _ d2
        rw [ec2] at g2
        cases sf with
        | none =>
          obtain ⟨⟨sbuf, c3⟩, d3, g3⟩ := bind_mem g2
          have ec3 : c3 = s6 := (lookupIpcBuffer_ro (Z := Z) false sender).ro s6 _ d3
          rw [ec3] at g3
          have R := doNormalTransfer_own k6.pas H.own hc
            (fun b hb => ⟨(hB b hb).1, fun a ha => Or.inr ((hB b hb).2 ha)⟩) g3
          exact ⟨R.1, R.2, doNormalTransfer_cf k6.pas H.own hB g3,
            doNormalTransfer_tkh k6.pas (hw.of_caps k6.caps k6.cn) H.own hB g3⟩
        | some f =>
          obtain ⟨σ1, f1, X⟩ := fl4DoFaultTransfer_xfer hB g2
          have i0 : Integrity aag s6 σ1 := Integrity.of_frameC f1 hm
          have p1 : PasRefined aag σ1 := PasRefined.of_frameC k6.pas f1
          have t1 : TcbKeepH s6 σ1 := fun q t hq =>
            ⟨t, f1.keep_obj hq (fun _ _ e => by cases e), Or.inl rfl, rfl, rfl, Or.inl rfl⟩
          exact ⟨Integrity.trans i0 (X.integrity_own hc (fun a ha => Or.inr ha)), X.pas p1,
            (CapFrame.of_frameC f1).trans (CapFrame.of_xfer X), t1.trans (TcbKeepH.of_xfer X)⟩
      obtain ⟨i8, p8, F, K⟩ := xf
      obtain ⟨t8, h8c, _⟩ := F.tcb c _ h6c
      obtain ⟨t8', h8c', hh, -⟩ := K c _ h6c
      rw [h8c] at h8c'
      cases h8c'
      have k8 : SendK aag s8 c ∅ s8 := SendK.start p8 h8c
      obtain ⟨⟨u5, s9⟩, b3, b4⟩ := bind_mem b2
      obtain ⟨t9, ht9, k9, f9⟩ := k8.setState hm (st := .running) rfl b3 (fun e => absurd rfl e)
      rw [h8c] at ht9
      cases ht9
      have h9c := f9.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
      have i9 : Integrity aag s8 s9 := k9.close_own hm hc h8c h9c (fun _ => rfl)
      have hE9 : EpIff σ s9 := (hE6.trans (EpIff.of_capFrame F)).trans (epOp_setThreadState c .running s8 _ b3)
      have hK9 : TcbKeep c σ s9 := (hK6.trans (TcbKeep.of_keepH K)).trans (tkOp_setThreadState_self c .running s8 _ b3)
      refine done s9 _ hE9 hK9 (Integrity.trans i6 (Integrity.trans i8 i9)) k9.pas h9c (fun a => ?_)
        (by rw [hf]; exact b4)
      rcases hh with e | ⟨_, e⟩
      · exact e
      · exfalso
        have a' : isEpCap t8.tcbTimeoutHandler = true := a
        revert a' e
        cases t8.tcbTimeoutHandler <;> simp [isEpCap, isUntypedCap]
    | some f =>
      rw [efault, hf] at a10
      dsimp only at a10
      obtain ⟨⟨mi, s8⟩, b1, b2⟩ := bind_mem a10
      have e8 : s8 = s6 := (roGetMessageInfo (Z := Z) sender).ro s6 _ b1
      rw [e8] at b2
      obtain ⟨⟨buf, s9⟩, b3, b4⟩ := bind_mem b2
      have e9 : s9 = s6 := (lookupIpcBuffer_ro (Z := Z) false sender).ro s6 _ b3
      rw [e9] at b4
      obtain ⟨⟨mrs, s10⟩, b5, b6⟩ := bind_mem b4
      have e10 : s10 = s6 := (getMrs_ro (Z := Z) sender buf mi).ro s6 _ b5
      rw [e10] at b6
      obtain ⟨⟨restart, s11⟩, b7, b8⟩ := bind_mem b6
      have X := fl4HandleFaultReply_xfer ∅ b7
      have k11 := k6.xfer hm X
      have d11 : ∃ regs, s11.kheap c = some (.tcb { tc with
          tcbArch := setRegs tc.tcbArch regs
          tcbState := .inactive
          tcbSchedContext := osc }) := by
        rcases X.heap with e | ⟨t, regs, ht, e⟩
        · exact ⟨tc.tcbArch.tcbContext.userRegs, by rw [show s11.kheap = s6.kheap from e]; exact h6c⟩
        · rw [h6c] at ht
          cases ht
          exact ⟨regs, by rw [show s11.kheap = _ from e, Function.update_self]⟩
      obtain ⟨regs, h11c⟩ := d11
      obtain ⟨⟨u12, s12⟩, b9, b10⟩ := bind_mem b8
      obtain ⟨t12, ht12, k12, h12c⟩ := k11.clearFault hm b9
      rw [h11c] at ht12
      cases ht12
      obtain ⟨⟨u13, s13⟩, b11, b12⟩ := bind_mem b10
      have hst : tcbStToAuth (if restart then ThreadState.restart else ThreadState.inactive) = ∅ := by
        cases restart <;> rfl
      obtain ⟨t13, ht13, k13, f13⟩ := k12.setState hm hst b11 (fun e => absurd rfl e)
      rw [h12c] at ht13
      cases ht13
      have h13c := f13.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
      have hE13 : EpIff σ s13 := ((hE6.trans (EpIff.of_xfer X)).trans (epOp_threadSet _ _ s11 _ b9)).trans
        (epOp_setThreadState c _ s12 _ b11)
      have hK13 : TcbKeep c σ s13 := ((hK6.trans (TcbKeep.of_xfer X)).trans (tkOp_threadSet_self c _ s11 _ b9)).trans
        (tkOp_setThreadState_self c _ s12 _ b11)
      exact done s13 _ hE13 hK13 (k13.close_own hm hc H.rcv h13c (fun _ => rfl)) k13.pas h13c (fun _ => rfl)
        (by rw [hf]; exact b12)
  | _ =>
    rw [hs] at h4
    dsimp only at h4
    exact same (Prod.mk.inj (pure_mem h4)).2

/-- **`doReplyTransfer` with grant**, with no timeout fault. -/
theorem fl4DoReplyTransfer_grant (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {sender r c : ObjRef}
    {tc : Tcb} (H : ReplyHyp aag sender r c tc σ)
    (hnt : ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true)
    (hc : aag.objAbs c = aag.subject) (hw : CnWfA σ)
    {x : Unit × State Z} (h : x ∈ ((doReplyTransfer sender r true : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  fl4DoReplyTransfer_grant_t hm hp H (TmoFacts.of_no hnt) hc hw h

end

section
variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

/-- **Reply by the current thread through a Grant Reply cap it holds**, with no timeout fault. -/
theorem fl4DoReplyTransfer_grant_inv (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    {r c : ObjRef} {rsl : CslotPtr} {rr : CapRights} (hcap : capsOfState σ rsl = some (.replyCap r rr))
    (hgr : Rights.allowGrant ∈ rr)
    (hholder : aag.objAbs rsl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    {tc : Tcb} (htc : σ.kheap c = some (.tcb tc))
    (hnt : ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true)
    {x : Unit × State Unit} (h : x ∈ ((doReplyTransfer σ.curThread r true : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨hal, hnw⟩ := I.buf htc
  have edge : ∀ a, a ∈ replyCapRightsToAuth rr → (aag.subject, a, aag.objAbs c) ∈ aag.policy := fun a ha => by
    rw [← hholder]
    exact hp.objs _ _ _ (.replyCapTcb rsl r c a ⟨rr, hcap, ha, ro, hr, hrt⟩)
  have hc : aag.objAbs c = aag.subject := (hp.wf.1 _ (edge .control (Or.inr hgr))).symm
  refine fl4DoReplyTransfer_grant hm hp (c := c) (tc := tc) ?_ hnt hc I.cn h
  exact
  { own := hown
    rOwn := (hp.replyCapLabel rsl r rr hcap).symm.trans hholder
    reply := edge .reply (Or.inl rfl)
    rcv := htc
    link := ⟨ro, hr, hrt⟩
    remove := fun sc _ => I.removeHyp r sc
    al := hal
    nw := hnw }

/-- **Reply by the current thread through a Grant Reply cap it holds**, with the timeout fault the caller may get:
the caller is the subject, so the fault is its own send (every state of its handler endpoint). -/
theorem fl4DoReplyTransfer_grant_inv_t (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    (hv : VfhSpecA σ) {r c : ObjRef} {rsl : CslotPtr} {rr : CapRights}
    (hcap : capsOfState σ rsl = some (.replyCap r rr)) (hgr : Rights.allowGrant ∈ rr)
    (hholder : aag.objAbs rsl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    {tc : Tcb} (htc : σ.kheap c = some (.tcb tc))
    {x : Unit × State Unit} (h : x ∈ ((doReplyTransfer σ.curThread r true : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨hal, hnw⟩ := I.buf htc
  have edge : ∀ a, a ∈ replyCapRightsToAuth rr → (aag.subject, a, aag.objAbs c) ∈ aag.policy := fun a ha => by
    rw [← hholder]
    exact hp.objs _ _ _ (.replyCapTcb rsl r c a ⟨rr, hcap, ha, ro, hr, hrt⟩)
  have hc : aag.objAbs c = aag.subject := (hp.wf.1 _ (edge .control (Or.inr hgr))).symm
  refine fl4DoReplyTransfer_grant_t hm hp (c := c) (tc := tc) ?_ ?_ hc I.cn h
  · exact
    { own := hown
      rOwn := (hp.replyCapLabel rsl r rr hcap).symm.trans hholder
      reply := edge .reply (Or.inl rfl)
      rcv := htc
      link := ⟨ro, hr, hrt⟩
      remove := fun sc _ => I.removeHyp r sc
      al := hal
      nw := hnw }
  · intro _
    refine ⟨(hv c tc htc).2, fun ref badge rights hcap' dest q hep => ?_⟩
    have hh : HolderOkA σ (getTcbTimeoutHandlerPtr c).1 := Or.inl ⟨tc, htc⟩
    have hc3 : capsOfState σ (getTcbTimeoutHandlerPtr c) = some (.endpointCap ref badge rights) := by
      rw [capsOfState_timeout htc, hcap']
    obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead hh hc3 hep
    obtain ⟨hal', hnw'⟩ := I.buf hd
    exact ⟨reply, td, pl, hd, hst, hal', hnw'⟩

end

end Fl4Proofs.P4

/-
P4 (DESIGN.md §9), S3a, AArch64: **the send dispatcher**: `fl4SendIpc` (and l4v's `sendIpc`, which `handleFault`
calls) on every endpoint state, with or without grant, for the subject's current thread sending through an endpoint cap
in one of its slots. Every edge on the endpoint comes from that cap (`SendCap.edge`); with grant the receiver is the
subject.

The Reply link of a grant-reply send comes from **G15** (`ReplyLinkOk.of_edges`). No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcInv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ σ' σ'' : State Z}

/-- The message transfer, with the fault message `FT`. -/
def xferG (FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit) (sender : ObjRef) (ep : Option ObjRef)
    (badge : Badge) (grant : Bool) (receiver : ObjRef) : SMonad Z Unit := do
  let recvBuffer ← lookupIpcBuffer true receiver
  let fault ← threadGet Tcb.tcbFault sender
  match fault with
  | none => do
    let sendBuffer ← lookupIpcBuffer false sender
    doNormalTransfer sender sendBuffer ep badge grant receiver recvBuffer
  | some _f => FT badge sender receiver recvBuffer

/-- `fl4SendIpc` / `sendIpc` (their text, with the fault message `FT`). -/
def sendG (FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit)
    (block call : Bool) (badge : Badge) (canGrant canGrantReply canDonate : Bool)
    (thread epptr : ObjRef) : SMonad Z Unit := do
  let ep ← getEndpoint epptr
  match ep, block with
  | .idleEP, true => sendIpcBlocked thread epptr badge canGrant canGrantReply call
  | .sendEP _queue, true => sendIpcBlocked thread epptr badge canGrant canGrantReply call
  | .idleEP, false => return ()
  | .sendEP _queue, false => return ()
  | .recvEP (dest :: _queue), _ => do
    tcbEpDequeue dest epptr
    let recvState ← getThreadState dest
    let reply ← match recvState with
      | .blockedOnReceive _ reply _data => pure reply
      | _ => NonDet.fail
    xferG FT thread (some epptr) badge canGrant dest
    NonDet.maybeM (replyUnlinkTcb dest) reply
    let scOpt ← getTcbObjRef Tcb.tcbSchedContext dest
    let fault ← threadGet Tcb.tcbFault thread
    if call ∨ fault ≠ none then
      if (canGrant ∨ canGrantReply) ∧ reply ≠ none then
        replyPush thread dest (the reply) canDonate
      else
        setThreadState thread .inactive
    else NonDet.when (canDonate ∧ scOpt = none) <| do
      let threadSc ← getTcbObjRef Tcb.tcbSchedContext thread
      schedContextDonate (the threadSc) dest
    setThreadState dest .running
    let destSc ← getTcbObjRef Tcb.tcbSchedContext dest
    ifSporadicCurScTestRefillUnblockCheck destSc
    possibleSwitchTo dest
  | .recvEP [], _ => NonDet.fail

theorem fl4SendIpc_eqG : (fl4SendIpc : _ → _ → _ → _ → _ → _ → _ → _ → SMonad Z Unit) = sendG fl4DoFaultTransfer := rfl

theorem sendIpc_eqG : (sendIpc : _ → _ → _ → _ → _ → _ → _ → _ → SMonad Z Unit) = sendG doFaultTransfer := rfl

/-- A fault message writes only the receiver's registers and buffer, after scheduler-neutral steps. -/
def FaultXfer (FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit) : Prop :=
  ∀ {σ : State Z} {badge : Badge} {sender recv : ObjRef} {buf : Option ObjRef} {B : Set ObjRef} {x : Unit × State Z},
    (∀ b, buf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B) →
    x ∈ ((FT badge sender recv buf : SMonad Z Unit) σ).1 → ∃ σ1, FrameC σ σ1 ∧ XferA recv B σ1 x.2

theorem faultXfer_fl4 : FaultXfer (Z := Z) fl4DoFaultTransfer := fun hb h => fl4DoFaultTransfer_xfer hb h

theorem faultXfer_l4v : FaultXfer (Z := Z) doFaultTransfer := fun hb h => doFaultTransfer_xfer hb h

/-- **A send with grant to a waiting receiver**, FL4's fault message or l4v's. -/
theorem sendG_recv_grant {FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit} (hFT : FaultXfer FT)
    (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {block call cgr donate : Bool}
    {badge : Badge} {thread ep dest : ObjRef} {q : List ObjRef} {reply : Option ObjRef} {tc td : Tcb} {pl}
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q))))
    (hd : σ.kheap dest = some (.tcb td)) (hst : td.tcbState = .blockedOnReceive ep reply pl)
    (hown : aag.objAbs thread = aag.subject) (hne : thread ≠ dest)
    (hsend : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy)
    (hgrant : (aag.subject, .grant, aag.objAbs ep) ∈ aag.policy)
    (hcall : (call ∨ tc.tcbFault ≠ none) → reply ≠ none → (aag.subject, .call, aag.objAbs ep) ∈ aag.policy)
    (htc : σ.kheap thread = some (.tcb tc))
    (hdon : donate = true → ∀ sc, tc.tcbSchedContext = some sc → DonOk σ thread sc)
    (hbound : donate = true → tc.tcbSchedContext ≠ none)
    (hal : td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    {x : Unit × State Z}
    (h : x ∈ ((sendG FT block call badge true cgr donate thread ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have hrecv : (aag.objAbs dest, .receive, aag.objAbs ep) ∈ aag.policy :=
    hp.objs _ _ _ (.threadSt dest ep td.tcbState .receive (by unfold tcbStates tcbOf; rw [hd]; rfl)
      (by rw [hst]; exact Or.inl rfl))
  have hdo : aag.objAbs dest = aag.subject :=
    PolicyWf.grant_receiver_subject hp.wf ⟨aag.subject, rfl, hgrant⟩ hrecv
  have k0 : SendK aag σ dest ∅ σ := SendK.start hp hd
  unfold sendG at h
  obtain ⟨⟨e0, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
  simp only at hk es
  rw [es] at g2
  rw [hep] at hk
  have ee : e0 = .recvEP (dest :: q) := by injection hk with a; injection a with b; exact b.symm
  rw [ee] at g2
  cases block <;> dsimp only at g2
  all_goals
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem g2
  obtain ⟨k1, keep1⟩ := k0.epDequeue hm hsend h1
  have hd1 : s1.kheap dest = some (.tcb td) := keep1 dest _ (fun _ e => by cases e) hd
  have i1 : Integrity aag σ s1 := k1.close_own hm hdo hd hd1 (fun _ => rfl)
  obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_memT h3
  rw [hd1] at ht3
  cases ht3
  have ers : rs = .blockedOnReceive ep reply pl := (Prod.mk.inj e3).1.trans hst
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [ers, es2] at h4
  dsimp only at h4
  have h6 : x ∈ ((xferG FT thread (some ep) badge true dest >>= fun _ =>
      sendTail call true cgr donate thread dest reply : SMonad Z Unit) s1).1 := by
    first
      | exact h4
      | (obtain ⟨⟨rp, s3⟩, h5, h6⟩ := bind_mem h4
         have e5 : (rp, s3) = (reply, s1) := pure_mem h5
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h6
         exact h6)
  obtain ⟨⟨u2, sT⟩, h7, h8⟩ := bind_mem h6
  have xf : Integrity aag s1 sT ∧ PasRefined aag sT ∧ CapFrame s1 sT := by
    unfold xferG at h7
    obtain ⟨⟨rbuf, a1⟩, b1, c1⟩ := bind_mem h7
    obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv k1.pas b1 hd1 hal hnw
    simp only at ea hbuf
    rw [ea] at c1
    let B : Set ObjRef := {a | aag.hasAuthTo {aag.subject} .write a}
    have hB : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B := by
      intro b hb
      obtain ⟨w, _, wr⟩ := hbuf b hb
      exact ⟨w, fun a ha => ⟨aag.subject, rfl, by rw [← hdo]; exact wr a ha⟩⟩
    obtain ⟨⟨fault, a2⟩, b2, c2⟩ := bind_mem c1
    have ea2 : a2 = s1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault thread)).ro s1 _ b2
    rw [ea2] at c2
    cases fault with
    | none =>
      obtain ⟨⟨sbuf, a3⟩, b3, c3⟩ := bind_mem c2
      have ea3 : a3 = s1 := (lookupIpcBuffer_ro (Z := Z) false thread).ro s1 _ b3
      rw [ea3] at c3
      have R := doNormalTransfer_own k1.pas hown hdo
        (fun b hb => ⟨(hB b hb).1, fun a ha => Or.inr ((hB b hb).2 ha)⟩) c3
      exact ⟨R.1, R.2, doNormalTransfer_cf k1.pas hown hB c3⟩
    | some f =>
      obtain ⟨σ1, f1, X⟩ := hFT hB c2
      have i0 : Integrity aag s1 σ1 := Integrity.of_frameC f1 hm
      have p1 : PasRefined aag σ1 := PasRefined.of_frameC k1.pas f1
      exact ⟨Integrity.trans i0 (X.integrity_own hdo (fun a ha => Or.inr ha)), X.pas p1,
        (CapFrame.of_frameC f1).trans (CapFrame.of_xfer X)⟩
  obtain ⟨iT, pT, F⟩ := xf
  obtain ⟨td', hdT, est, esc, _⟩ := F.tcb dest td hd1
  obtain ⟨tc', htT, _, esc', ef'⟩ := F.tcb thread tc (keep1 thread _ (fun _ e => by cases e) htc)
  have kT : SendK aag sT dest ∅ sT := SendK.start pT hdT
  have keepR : ∀ q ro, σ.kheap q = some (.reply ro) → sT.kheap q = some (.reply ro) := fun q ro hq =>
    F.other q _ (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      (keep1 q _ (fun _ e => by cases e) hq)
  have HT : SendHyp aag call true cgr donate thread ep dest reply tc' td' sT :=
  { own := hown
    ne := hne
    send := hsend
    thr := htT
    link := fun r er hc _ => by
      refine ⟨hcall (by rw [← ef']; exact hc) (by rw [er]; simp), ReplyLinkOk.own pT ?_ hown⟩
      have hlab : aag.objAbs dest = aag.objAbs r :=
        pT.recvReplyLabel dest td' ep r pl hdT (est.trans (er ▸ hst))
      rw [← hlab]
      exact hdo
    don := fun sc a _ hdn => by
      have D := hdon hdn sc (esc'.symm.trans a)
      obtain ⟨s, n, hsc, hh, hhd⟩ := D.sc
      obtain ⟨s', hsc', ce⟩ := F.sc sc s n (keep1 sc _ (fun _ e => by cases e) hsc)
      refine ⟨⟨tc', htT, a⟩, s', n, hsc', ce.2.2.1.trans hh, fun r0 rs e => ?_⟩
      rw [ce.2.2.2.2.2.2.1] at e
      obtain ⟨ro, hro, h0⟩ := hhd r0 rs e
      exact ⟨ro, keepR _ _ hro, h0⟩
    bound := fun hdn _ _ => by rw [esc']; exact hbound hdn }
  obtain ⟨kf, osc, hdf, _⟩ := kT.tail hm hdT (est.trans hst) HT (fun _ h => h) h8
  refine ⟨Integrity.trans i1 (Integrity.trans iT ?_), kf.pas⟩
  exact kf.close_own hm hdo hdT hdf (fun _ => rfl)


/-- **A send without grant to a waiting receiver**, FL4's fault message or l4v's. -/
theorem sendG_recv_noGrant {FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit} (hFT : FaultXfer FT)
    (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {block call cgr donate : Bool}
    {badge : Badge} {thread ep dest : ObjRef} {q : List ObjRef} {reply : Option ObjRef} {tc td : Tcb} {pl}
    (hep : σ.kheap ep = some (.endpoint (.recvEP (dest :: q))))
    (hd : σ.kheap dest = some (.tcb td)) (hst : td.tcbState = .blockedOnReceive ep reply pl)
    (H : SendHyp aag call false cgr donate thread ep dest reply tc td σ)
    (hal : td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    {x : Unit × State Z}
    (h : x ∈ ((sendG FT block call badge false cgr donate thread ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have k0 : SendK aag σ dest (recvB aag dest σ) σ := SendK.start hp hd
  unfold sendG at h
  obtain ⟨⟨e0, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
  simp only at hk es
  rw [es] at g2
  rw [hep] at hk
  have ee : e0 = .recvEP (dest :: q) := by injection hk with a; injection a with b; exact b.symm
  rw [ee] at g2
  cases block <;> dsimp only at g2
  all_goals
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem g2
  obtain ⟨k1, keep1⟩ := k0.epDequeue hm H.send h1
  have hd1 : s1.kheap dest = some (.tcb td) := keep1 dest _ (fun _ e => by cases e) hd
  obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_memT h3
  rw [hd1] at ht3
  cases ht3
  have ers : rs = .blockedOnReceive ep reply pl := (Prod.mk.inj e3).1.trans hst
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [ers, es2] at h4
  dsimp only at h4
  have h6 : x ∈ ((xferG FT thread (some ep) badge false dest >>= fun _ =>
      sendTail call false cgr donate thread dest reply : SMonad Z Unit) s1).1 := by
    first
      | exact h4
      | (obtain ⟨⟨rp, s3⟩, h5, h6⟩ := bind_mem h4
         have e5 : (rp, s3) = (reply, s1) := pure_mem h5
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h6
         exact h6)
  obtain ⟨⟨u2, sT⟩, h7, h8⟩ := bind_mem h6
  have xf : ∃ σ1, FrameC s1 σ1 ∧ XferA dest (recvB aag dest σ) σ1 sT := by
    refine ipcXfer_noGrant (thread := thread) (ep := some ep) (badge := badge) (y := (u2, sT)) hd hd1 k1.pas hal hnw
      (fun s d buf => FT badge s d buf) (fun B s buf y hb hy => hFT hb hy) ?_
    unfold xferG at h7
    exact h7
  exact sendArm hm hd hst H k1 keep1 xf h8


/-- What the send uses of the sending thread and of a waiting receiver. -/
structure DispBase (thread ep : ObjRef) (tc : Tcb) (σ : State Z) : Prop where
  thr : σ.kheap thread = some (.tcb tc)
  waiting : ∀ dest q, σ.kheap ep = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
    σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ep reply pl ∧ thread ≠ dest ∧
    td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
    (∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)

/-- `DispBase` and the donation facts (needed only when the send donates). -/
structure DispFacts (thread ep : ObjRef) (tc : Tcb) (σ : State Z) : Prop extends DispBase thread ep tc σ where
  bound : tc.tcbSchedContext ≠ none
  don : ∀ sc, tc.tcbSchedContext = some sc → DonOk σ thread sc

/-- **The send dispatcher** (every endpoint state) for rights `R` of a cap on `ep` whose edges the subject has;
the donation facts are needed only when `donate`. -/
theorem sendG_dispatch' {FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit} (hFT : FaultXfer FT)
    (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {block call donate : Bool} {badge : Badge}
    {thread ep : ObjRef} {tc : Tcb} {R : CapRights} (hown : aag.objAbs thread = aag.subject)
    (hw : Rights.allowWrite ∈ R) (edge : ∀ a, a ∈ capRightsToAuth R true → (aag.subject, a, aag.objAbs ep) ∈ aag.policy)
    (F : DispBase thread ep tc σ) (hdon : donate = true → ∀ sc, tc.tcbSchedContext = some sc → DonOk σ thread sc)
    (hbound : donate = true → tc.tcbSchedContext ≠ none)
    {x : Unit × State Z}
    (h : x ∈ ((sendG FT block call badge (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R))
      donate thread ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have hsend : (aag.subject, .syncSend, aag.objAbs ep) ∈ aag.policy :=
    edge _ (Or.inr (Or.inr (Or.inl ⟨rfl, hw, rfl⟩)))
  have hcallG : Rights.allowGrant ∈ R → (aag.subject, .call, aag.objAbs ep) ∈ aag.policy := fun g =>
    edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
  have hcallR : Rights.allowGrantReply ∈ R → (aag.subject, .call, aag.objAbs ep) ∈ aag.policy := fun g =>
    edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, g, hw⟩)))))))
  have h0 := h
  unfold sendG at h
  obtain ⟨⟨e0, s0⟩, g1, g2⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
  simp only at hk es
  rw [es] at g2
  have blocked : x ∈ ((sendIpcBlocked thread ep badge (decide (Rights.allowGrant ∈ R))
        (decide (Rights.allowGrantReply ∈ R)) call : SMonad Z Unit) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun hb => by
    refine sendIpcBlocked_iv hm thread ep badge _ _ call hown ⟨aag.subject, rfl, hsend⟩ (fun y hy => ?_) σ hp x hb
    rw [hown]
    rcases hy with e | ⟨g, e | e⟩ | ⟨g, e⟩ <;> rw [e]
    · exact hsend
    · exact edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true g))))))
    · exact hcallG (of_decide_eq_true g)
    · exact hcallR (of_decide_eq_true g)
  have idle : x ∈ ((pure () : SMonad Z Unit) σ).1 → Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
    intro hb
    rw [(Prod.mk.inj (pure_mem hb)).2]
    exact ⟨Integrity.refl _ _, hp⟩
  cases e0 with
  | idleEP =>
    cases block
    · exact idle g2
    · exact blocked g2
  | sendEP q =>
    cases block
    · exact idle g2
    · exact blocked g2
  | recvEP q =>
    cases q with
    | nil => cases block <;> exact absurd g2 (by simp [NonDet.fail])
    | cons dest q =>
      obtain ⟨reply, td, pl, hd, hst, hne, hal, hnw⟩ := F.waiting dest q hk
      by_cases hg : Rights.allowGrant ∈ R
      · rw [decide_eq_true hg] at h0
        exact sendG_recv_grant hFT hm hp hk hd hst hown hne hsend
          (edge _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg)))))) (fun _ _ => hcallG hg) F.thr hdon hbound hal hnw h0
      · rw [decide_eq_false hg] at h0
        refine sendG_recv_noGrant (tc := tc) hFT hm hp hk hd hst ?_ hal hnw h0
        exact
        { own := hown
          ne := hne
          send := hsend
          thr := F.thr
          link := fun r er _ c => by
            have gr : Rights.allowGrantReply ∈ R := by
              rcases c with c | c
              · cases c
              · exact of_decide_eq_true c
            have hrr : (aag.objAbs r, .receive, aag.objAbs ep) ∈ aag.policy := by
              rw [← hp.recvReplyLabel dest td ep r pl hd (er ▸ hst)]
              exact hp.objs _ _ _ (.threadSt dest ep td.tcbState .receive (by unfold tcbStates tcbOf; rw [hd]; rfl)
                (by rw [hst]; exact Or.inl rfl))
            exact ⟨hcallR gr, ReplyLinkOk.of_edges hp (by rw [hown]; exact hcallR gr) hrr⟩
          don := fun sc a _ hdn => hdon hdn sc a
          bound := fun hdn _ _ => hbound hdn }

/-- **The send dispatcher** with the donation facts. -/
theorem sendG_dispatch {FT : Badge → ObjRef → ObjRef → Option ObjRef → SMonad Z Unit} (hFT : FaultXfer FT)
    (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {block call donate : Bool} {badge : Badge}
    {thread ep : ObjRef} {tc : Tcb} {R : CapRights} (hown : aag.objAbs thread = aag.subject)
    (hw : Rights.allowWrite ∈ R) (edge : ∀ a, a ∈ capRightsToAuth R true → (aag.subject, a, aag.objAbs ep) ∈ aag.policy)
    (F : DispFacts thread ep tc σ)
    {x : Unit × State Z}
    (h : x ∈ ((sendG FT block call badge (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R))
      donate thread ep : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  sendG_dispatch' hFT hm hp hown hw edge F.toDispBase (fun _ => F.don) (fun _ => F.bound) h

end

section
variable {L : Type} {aag : PASA L} {σ : State Unit}

/-- The dispatcher's facts for the current thread, from the invariants. -/
theorem IpcInvA.dispFacts (I : IpcInvA σ) {sl : CslotPtr} {ep : ObjRef} {b : Badge} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R)) {tc : Tcb}
    (htc : σ.kheap σ.curThread = some (.tcb tc)) : DispFacts σ.curThread ep tc σ where
  thr := htc
  bound := I.cur.hasSc htc
  don _ a := I.donOk htc a
  waiting dest q hep := by
    obtain ⟨td, reply, pl, hd, hst⟩ := I.recvHead hh hc hep
    obtain ⟨hal, hnw⟩ := I.buf hd
    exact ⟨reply, td, pl, hd, hst, I.cur.ne_queued hd (by rw [hst]; rfl), hal, hnw⟩

/-- **`fl4SendIpc` by the current thread through an endpoint cap it holds**, every endpoint state. -/
theorem fl4SendIpc_inv (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ)
    {block call donate : Bool} {badge b : Badge} {ep : ObjRef} {sl : CslotPtr} {R : CapRights}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R))
    (hholder : aag.objAbs sl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    (hw : Rights.allowWrite ∈ R)
    {x : Unit × State Unit}
    (h : x ∈ ((fl4SendIpc block call badge (decide (Rights.allowGrant ∈ R)) (decide (Rights.allowGrantReply ∈ R))
      donate σ.curThread ep : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨tc, _, htc, _, _⟩ := I.cur.cur
  have edge : ∀ a, a ∈ capRightsToAuth R true → (aag.subject, a, aag.objAbs ep) ∈ aag.policy := fun a ha => by
    rw [← hholder]
    exact hp.objs _ _ _ (.caps sl _ ep a hc (by simp [objRefsAc, objRefs]) ha)
  rw [fl4SendIpc_eqG] at h
  exact sendG_dispatch faultXfer_fl4 hm hp hown hw edge (I.dispFacts hh hc htc) h

end

end Fl4ProofsA64.P4

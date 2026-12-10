/-
P4 (DESIGN.md §9), S3a, AArch64: **a receive from a sender blocked with grant.** The blocked sender has `grant` on the
endpoint and the subject receives on it, so the subject has `control` of the sender (`PolicyWf`): sender and receiver are
both the subject, the transfer is the subject's own, and the Reply link needs no G15 edge.

No [J]/[P]/[W] premises.
-/
import Fl4Proofs.P4.AcIpcInv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}
variable {σ σ' : State Z}

/-- What `recvTail` does after the message transfer (its text, verbatim). -/
def recvAfter (thread sender : ObjRef) (reply : Option ObjRef) (data : SenderPayload) : SMonad Z Unit :=
  getTcbObjRef Tcb.tcbSchedContext sender >>= fun scPtr =>
  ifSporadicCurScAssertRefillUnblockCheck scPtr >>= fun _ =>
  threadGet Tcb.tcbFault sender >>= fun fault =>
  if data.senderIsCall ∨ fault ≠ none then
    if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ reply ≠ none then
      getTcbObjRef Tcb.tcbSchedContext sender >>= fun senderSc =>
      pure (decide (senderSc ≠ none ∧ ¬(fault.elim false isTimeoutFault = true))) >>= fun donate =>
      Fl4Spec.replyPush sender thread (the reply) donate
    else setThreadState sender .inactive
  else setThreadState sender .running >>= fun _ => possibleSwitchTo sender

/-- `recvAfter` when sender, receiver and Reply object are all the subject's. -/
theorem recvAfter_own (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {thread sender : ObjRef}
    {reply : Option ObjRef} {data : SenderPayload} {ts tr : Tcb} (hs : aag.objAbs sender = aag.subject)
    (ht : aag.objAbs thread = aag.subject) (hne : thread ≠ sender)
    (hsnd : σ.kheap sender = some (.tcb ts)) (hrcv : σ.kheap thread = some (.tcb tr))
    (hro : ∀ r, reply = some r → aag.objAbs r = aag.subject)
    (hdon : ∀ sc, ts.tcbSchedContext = some sc → tr.tcbSchedContext = none →
      DonOk σ sender sc ∧ (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy)
    {x : Unit × State Z} (h : x ∈ ((recvAfter thread sender reply data : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have k0 : SendK aag σ sender ∅ σ := SendK.start hp hsnd
  have close : ∀ (sf : State Z) (t : Tcb), SendK aag σ sender ∅ sf → sf.kheap sender = some (.tcb t) →
      (∀ hw, objFpu hw (.tcb ts) = objFpu hw (.tcb t)) → Integrity aag σ sf ∧ PasRefined aag sf :=
    fun sf t kf hf hfpu => ⟨kf.close_own hm hs hsnd hf hfpu, kf.pas⟩
  unfold recvAfter at h
  obtain ⟨⟨scPtr, s3⟩, h9, h10⟩ := bind_mem h
  have e9 : s3 = σ := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext sender)).ro σ _ h9
  rw [e9] at h10
  obtain ⟨⟨u8, s4⟩, h11, h12⟩ := bind_mem h10
  have f4 := (inferInstance : IsFC (ifSporadicCurScAssertRefillUnblockCheck (Z := Z) scPtr)).fc _ _ h11
  have k4 := k0.fc hm f4
  have hs4 : s4.kheap sender = some (.tcb ts) := f4.keep_obj hsnd (fun _ _ e => by cases e)
  have hr4 : s4.kheap thread = some (.tcb tr) := f4.keep_obj hrcv (fun _ _ e => by cases e)
  obtain ⟨⟨fault, s5⟩, h13, h14⟩ := bind_mem h12
  obtain ⟨t5, ht5, e5⟩ := threadGet_memT h13
  rw [hs4] at ht5
  cases ht5
  have efault : fault = ts.tcbFault := (Prod.mk.inj e5).1
  have es5 : s5 = s4 := (Prod.mk.inj e5).2
  rw [es5, efault] at h14
  by_cases hc : (data.senderIsCall : Prop) ∨ ts.tcbFault ≠ none
  · rw [if_pos hc] at h14
    by_cases hc2 : ((data.senderCanGrant : Prop) ∨ (data.senderCanGrantReply : Prop)) ∧ reply ≠ none
    · rw [if_pos hc2] at h14
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hc2.2
      obtain ⟨⟨senderSc, s6⟩, a1, a2⟩ := bind_mem h14
      have e6 : s6 = s4 := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext sender)).ro s4 _ a1
      rw [e6] at a2
      obtain ⟨⟨donate, s7⟩, a3, a4⟩ := bind_mem a2
      have e7 : s7 = s4 := (Prod.mk.inj (pure_mem a3)).2
      rw [e7, hr] at a4
      change x ∈ ((Fl4Spec.replyPush sender thread r donate : SMonad Z Unit) s4).1 at a4
      have hr_o : aag.objAbs r = aag.subject := hro r hr
      have hsubr : aag.objAbs r ∈ ({aag.subject} : Set L) := by rw [hr_o]; rfl
      have hlk : ReplyLinkOk aag r sender (capsOfState σ) := ReplyLinkOk.own hp hr_o hs
      obtain ⟨kf, res⟩ := k4.replyPush hm (c := sender) (d := thread) (fun e => absurd rfl e) (fun _ => ht)
        (Ne.symm hne) hlk (fun e => absurd rfl e) (fun _ => IntegrityAtomic.lrefl _ _ hsubr)
        (fun _ _ _ _ => IntegrityAtomic.lrefl _ _ hsubr) hs4 hr4
        (fun sc hsc hnone _ => by
          obtain ⟨D, h2⟩ := hdon sc hsc hnone
          refine ⟨?_, h2, by rw [ht]; exact h2, by rw [hr_o]; exact h2⟩
          obtain ⟨s, n, hsck, hh, hhd⟩ := D.sc
          obtain ⟨s', hsc4, ce⟩ := f4.keep_sc hsck
          refine ⟨⟨ts, hs4, hsc⟩, s', n, hsc4, ce.2.2.1.trans hh, fun r0 rs e => ?_⟩
          rw [ce.2.2.2.2.2.2.1] at e
          obtain ⟨ro0, hr0, h0⟩ := hhd r0 rs e
          exact ⟨ro0, f4.keep_obj hr0 (fun _ _ e => by cases e), h0⟩) a4
      rcases res with ⟨hc4, _⟩ | ⟨sc, _, _, _, hc4, _⟩
      · exact close _ _ kf hc4 (fun _ => rfl)
      · exact close _ _ kf hc4 (fun _ => rfl)
    · rw [if_neg hc2] at h14
      obtain ⟨t7, ht7, kf, f⟩ := k4.setState hm (st := .inactive) rfl h14 (fun e => absurd rfl e)
      rw [hs4] at ht7
      cases ht7
      exact close _ _ kf (f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)) (fun _ => rfl)
  · rw [if_neg hc] at h14
    obtain ⟨⟨u9, s6⟩, a1, a2⟩ := bind_mem h14
    obtain ⟨t7, ht7, k6, f⟩ := k4.setState hm (st := .running) rfl a1 (fun e => absurd rfl e)
    rw [hs4] at ht7
    cases ht7
    have f8 := (inferInstance : IsFC (possibleSwitchTo (Z := Z) sender)).fc _ _ a2
    exact close _ _ (k6.fc hm f8)
      (f8.keep_obj (f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)) (fun _ _ e => by cases e))
      (fun _ => rfl)

/-- **The receive from a waiting sender with grant** (from the dequeue on). -/
theorem recvTail_grant (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {thread ep sender : ObjRef}
    {reply : Option ObjRef} {data : SenderPayload} {ts tr : Tcb} (hown : aag.objAbs thread = aag.subject)
    (hne : thread ≠ sender) (hrecv : (aag.subject, .receive, aag.objAbs ep) ∈ aag.policy)
    (hsnd : σ.kheap sender = some (.tcb ts)) (hst : ts.tcbState = .blockedOnSend ep data)
    (hgr : data.senderCanGrant = true) (hrcv : σ.kheap thread = some (.tcb tr))
    (hro : ∀ r, reply = some r → aag.objAbs r = aag.subject)
    (hdon : ∀ sc, ts.tcbSchedContext = some sc → tr.tcbSchedContext = none → DonOk σ sender sc)
    (hal : tr.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ dev p R mt sz md, tr.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
      (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)
    {x : Unit × State Z} (h : x ∈ ((recvTail thread sender ep reply : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have hsync : (aag.objAbs sender, .syncSend, aag.objAbs ep) ∈ aag.policy :=
    hp.objs _ _ _ (.threadSt sender ep ts.tcbState .syncSend (by unfold tcbStates tcbOf; rw [hsnd]; rfl)
      (by rw [hst]; exact Or.inl rfl))
  have hsg : (aag.objAbs sender, .grant, aag.objAbs ep) ∈ aag.policy :=
    hp.objs _ _ _ (.threadSt sender ep ts.tcbState .grant (by unfold tcbStates tcbOf; rw [hsnd]; rfl)
      (by rw [hst]; exact Or.inr (Or.inl ⟨hgr, Or.inl rfl⟩)))
  have hs : aag.objAbs sender = aag.subject := (hp.wf.1 _ (hp.wf.2.2.1 _ _ _ hsg hrecv).2).symm
  have k0 : SendK aag σ sender ∅ σ := SendK.start hp hsnd
  unfold recvTail at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  have dq : SendK aag σ sender ∅ s1 ∧ ∀ q ko, (∀ e, ko ≠ .endpoint e) → σ.kheap q = some ko → s1.kheap q = some ko := by
    unfold tcbEpDequeue at h1
    obtain ⟨⟨e0, a1⟩, b1, c1⟩ := bind_mem h1
    obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint b1
    simp only at hk es
    rw [es] at c1
    obtain ⟨⟨q0, a2⟩, b2, c2⟩ := bind_mem c1
    have e2 : a2 = σ := (Prod.mk.inj (pure_mem b2)).2
    rw [e2] at c2
    obtain ⟨⟨u2, a3⟩, b3, c3⟩ := bind_mem c2
    have e3 : a3 = σ := (Prod.mk.inj (assert_memS b3).2).2
    rw [e3] at c3
    obtain ⟨⟨q1, a4⟩, b4, c4⟩ := bind_mem c3
    have e4 : a4 = σ := (Prod.mk.inj (pure_mem b4)).2
    rw [e4] at c4
    obtain ⟨⟨new, a5⟩, b5, c5⟩ := bind_mem c4
    have e5 : a5 = σ := (Prod.mk.inj (pure_mem b5)).2
    rw [e5] at c5
    change (u1, s1) ∈ ((setSimpleKo KernelObject.endpoint ep new : SMonad Z Unit) σ).1 at c5
    have hpas := (IV.setEndpoint_auth (Z := Z) hm ep new (a := .receive) (by simp)
      ⟨aag.subject, rfl, hrecv⟩ σ hp _ c5).2
    obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.endpoint c5
    have ex2 : s1 = updHeap σ ep (.endpoint new) := (Prod.mk.inj ex).2
    have hep : ep ≠ sender := by intro e; have := hsnd; rw [← e, hold] at this; cases this
    refine ⟨?_, fun q ko hn hq => ?_⟩
    · have hpas' : PasRefined aag (updHeap σ ep (.endpoint new)) := ex2 ▸ hpas
      rw [ex2]
      exact k0.write hm hold trivial trivial (fun _ => rfl) rfl hpas' (fun e => absurd e hep)
        (fun _ => IntegrityAtomic.ep old new .receive aag.subject (by simp) rfl hrecv)
    · have hne : q ≠ ep := by
        intro e
        rw [e, hold] at hq
        cases hq
        exact hn _ rfl
      rw [ex2, updHeap_ne hne]
      exact hq
  obtain ⟨k1, keep1⟩ := dq
  have hs1 : s1.kheap sender = some (.tcb ts) := keep1 _ _ (fun _ e => by cases e) hsnd
  have hr1 : s1.kheap thread = some (.tcb tr) := keep1 _ _ (fun _ e => by cases e) hrcv
  have i1 : Integrity aag σ s1 := k1.close_own hm hs hsnd hs1 (fun _ => rfl)
  obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_memT h3
  rw [hs1] at ht3
  cases ht3
  have ers : rs = .blockedOnSend ep data := (Prod.mk.inj e3).1.trans hst
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [ers, es2] at h4
  dsimp only at h4
  have h6 : x ∈ ((doIpcTransfer sender (some ep) data.senderBadge data.senderCanGrant thread >>= fun _ =>
      recvAfter thread sender reply data : SMonad Z Unit) s1).1 := by
    first
      | exact h4
      | (obtain ⟨⟨d, a3⟩, b3, c3⟩ := bind_mem h4
         have e5 : (d, a3) = (data, s1) := pure_mem b3
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at c3
         exact c3)
  obtain ⟨⟨u7, sT⟩, h7, h8⟩ := bind_mem h6
  have xf : Integrity aag s1 sT ∧ PasRefined aag sT ∧ CapFrame s1 sT := by
    rw [hgr] at h7
    unfold doIpcTransfer at h7
    obtain ⟨⟨rbuf, a1⟩, b1, c1⟩ := bind_mem h7
    obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv k1.pas b1 hr1 hal (fun p R sz dev md mt => hnw dev p R mt sz md)
    simp only at ea hbuf
    rw [ea] at c1
    let B : Set ObjRef := {a | aag.hasAuthTo {aag.subject} .write a}
    have hB : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B := by
      intro b hb
      obtain ⟨w, _, wr⟩ := hbuf b hb
      exact ⟨w, fun a ha => ⟨aag.subject, rfl, by rw [← hown]; exact wr a ha⟩⟩
    obtain ⟨⟨fault, a2⟩, b2, c2⟩ := bind_mem c1
    have ea2 : a2 = s1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault sender)).ro s1 _ b2
    rw [ea2] at c2
    cases fault with
    | none =>
      obtain ⟨⟨sbuf, a3⟩, b3, c3⟩ := bind_mem c2
      have ea3 : a3 = s1 := (lookupIpcBuffer_ro (Z := Z) false sender).ro s1 _ b3
      rw [ea3] at c3
      have R := doNormalTransfer_own k1.pas hs hown
        (fun b hb => ⟨(hB b hb).1, fun a ha => Or.inr ((hB b hb).2 ha)⟩) c3
      exact ⟨R.1, R.2, doNormalTransfer_cf k1.pas hs hB c3⟩
    | some f =>
      obtain ⟨σ1, f1, X⟩ := doFaultTransfer_xfer hB c2
      have i0 : Integrity aag s1 σ1 := Integrity.of_frameC f1 hm
      have p1 : PasRefined aag σ1 := PasRefined.of_frameC k1.pas f1
      exact ⟨Integrity.trans i0 (X.integrity_own hown (fun a ha => Or.inr ha)), X.pas p1,
        (CapFrame.of_frameC f1).trans (CapFrame.of_xfer X)⟩
  obtain ⟨iT, pT, F⟩ := xf
  obtain ⟨tr', hrT, _, esr, _⟩ := F.tcb thread tr hr1
  obtain ⟨ts', hsT, _, ess, _⟩ := F.tcb sender ts hs1
  have R := recvAfter_own (data := data) hm pT hs hown hne hsT hrT hro (fun sc hsc hnone => by
    have hsc0 : ts.tcbSchedContext = some sc := ess.symm.trans hsc
    have D := hdon sc hsc0 (esr.symm.trans hnone)
    have h1 : (aag.objAbs sc, .schedBind, aag.objAbs sender) ∈ aag.policy :=
      hp.objs _ _ _ (.tcbSc sender sc ⟨ts, by unfold tcbOf; rw [hsnd], hsc0⟩)
    have h2 : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy :=
      hp.wf.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ hsync hrecv h1
    refine ⟨?_, h2⟩
    obtain ⟨s, n, hsck, hh, hhd⟩ := D.sc
    obtain ⟨s', hsc', ce⟩ := F.sc sc s n (keep1 sc _ (fun _ e => by cases e) hsck)
    refine ⟨⟨ts', hsT, hsc⟩, s', n, hsc', ce.2.2.1.trans hh, fun r0 rs e => ?_⟩
    rw [ce.2.2.2.2.2.2.1] at e
    obtain ⟨ro0, hr0, h0⟩ := hhd r0 rs e
    exact ⟨ro0, F.other r0 _ (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e)
      (keep1 r0 _ (fun _ e => by cases e) hr0), h0⟩) h8
  exact ⟨Integrity.trans i1 (Integrity.trans iT R.1), R.2⟩

end

end Fl4Proofs.P4

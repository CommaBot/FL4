/-
P4 (DESIGN.md §9), S3a, AArch64: **the receive dispatcher**: `receiveIpc` by the subject's current thread through an
endpoint cap it holds: the bound notification's pending signal, `maybeReturnSc`, a waiting sender (with or without
grant), or blocking / the failed non-blocking receive.

Not covered: **Reply reuse** (the Reply object still links another thread, which `cancelIpc` cancels first). Named
hypothesis left: `ReplyLinkOk` on a grant-reply sender without grant (**G15**, S0 delta 3). No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcRecvGrant

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ σ' : State Z}

/-- What `maybeReturnSc` leaves alone: everything but the thread's context link and that context. -/
structure ReturnKeep (thread : ObjRef) (tr : Tcb) (σ σ' : State Z) : Prop where
  thr : ∃ osc, σ'.kheap thread = some (.tcb { tr with tcbSchedContext := osc })
  obj : ∀ q ko, q ≠ thread → (∀ s n, ko ≠ KernelObject.schedContext s n) → σ.kheap q = some ko → σ'.kheap q = some ko
  sc : ∀ q s n, tr.tcbSchedContext ≠ some q → σ.kheap q = some (.schedContext s n) →
    ∃ s', σ'.kheap q = some (.schedContext s' n) ∧ ChargeEq s s'

theorem ReturnKeep.refl {thread : ObjRef} {tr : Tcb} (h : σ.kheap thread = some (.tcb tr)) :
    ReturnKeep thread tr σ σ :=
  ⟨⟨tr.tcbSchedContext, h⟩, fun _ _ _ _ h => h, fun _ s _ _ h => ⟨s, h, ChargeEq.refl _⟩⟩

theorem maybeReturnSc_keep {n thread : ObjRef} {tr : Tcb} (htr : σ.kheap thread = some (.tcb tr))
    {x : Unit × State Z} (h : x ∈ ((maybeReturnSc n thread : SMonad Z Unit) σ).1) : ReturnKeep thread tr σ x.2 := by
  unfold maybeReturnSc at h
  obtain ⟨⟨nsc, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨nt, hnt, e1⟩ := getNtfnObjRef_mem h1
  have es1 : s1 = σ := (Prod.mk.inj e1).2
  rw [es1] at h2
  obtain ⟨⟨tsc, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := getTcbObjRef_mem h3
  rw [htr] at ht3
  cases ht3
  have etsc : tsc = tr.tcbSchedContext := (Prod.mk.inj e3).1
  have es2 : s2 = σ := (Prod.mk.inj e3).2
  rw [es2] at h4
  rcases when_memS h4 with ⟨⟨heq, hne⟩, h4⟩ | ⟨_, h4⟩
  swap
  · rw [h4]
    exact ReturnKeep.refl htr
  obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨⟨scp, s3⟩, a1, a2⟩ := bind_mem h4
  rw [hsc] at a1
  have a1' : (scp, s3) = (sc, σ) := a1
  have escp : scp = sc := (Prod.mk.inj a1').1
  have es3 : s3 = σ := (Prod.mk.inj a1').2
  rw [escp, es3] at a2
  have htsc : tr.tcbSchedContext = some sc := etsc.symm.trans (heq.symm.trans hsc)
  obtain ⟨⟨u1, s4⟩, b1, b2⟩ := bind_mem a2
  have e4 : s4 = updHeap σ thread (.tcb { tr with tcbSchedContext := none }) := by
    obtain ⟨t, hk, e⟩ := threadSet_mem b1
    rw [htr] at hk
    cases hk
    exact (Prod.mk.inj e).2
  obtain ⟨⟨u2, s5⟩, c1, c2⟩ := bind_mem b2
  obtain ⟨s, m, hk, e⟩ := updateSchedContext_mem c1
  have e5 := (Prod.mk.inj e).2
  have hts : sc ≠ thread := by
    intro e'
    rw [e4, e', updHeap_eq] at hk
    cases hk
  have h5t : s5.kheap thread = some (.tcb { tr with tcbSchedContext := none }) := by
    rw [e5, updHeap_ne (Ne.symm hts), e4, updHeap_eq]
  have h5o : ∀ q, q ≠ thread → q ≠ sc → s5.kheap q = σ.kheap q := fun q a b => by
    rw [e5, updHeap_ne b, e4, updHeap_ne a]
  have K5 : ReturnKeep thread tr σ s5 := by
    refine ⟨⟨none, h5t⟩, fun q ko a b hq => ?_, fun q s0 n0 a hq => ?_⟩
    · have : q ≠ sc := by
        intro e'
        rw [e4, updHeap_ne hts] at hk
        rw [e', hk] at hq
        cases hq
        exact b _ _ rfl
      rw [h5o q a this]
      exact hq
    · have hq1 : q ≠ sc := fun e' => a (e' ▸ htsc)
      have hq2 : q ≠ thread := by
        intro e'
        rw [e', htr] at hq
        cases hq
      exact ⟨s0, by rw [h5o q hq2 hq1]; exact hq, ChargeEq.refl _⟩
  obtain ⟨⟨ct, s6⟩, d1, d2⟩ := bind_mem c2
  have es6 : s6 = s5 := (Prod.mk.inj (d1 : (ct, s6) = (s5.curThread, s5))).2
  rw [es6] at d2
  rcases when_memS d2 with ⟨_, d2⟩ | ⟨_, d2⟩
  swap
  · rw [d2]
    exact K5
  have f := (inferInstance : IsFC (rescheduleRequired (Z := Z))).fc _ _ d2
  obtain ⟨osc, ht⟩ := K5.thr
  refine ⟨⟨osc, f.keep_obj ht (fun _ _ e => by cases e)⟩, fun q ko a b hq => f.keep_obj (K5.obj q ko a b hq) b,
    fun q s0 n0 a hq => ?_⟩
  obtain ⟨s', h', ce⟩ := K5.sc q s0 n0 a hq
  obtain ⟨s'', h'', ce'⟩ := f.keep_sc h'
  exact ⟨s'', h'', ce.trans ce'⟩

end

section
variable {L : Type} {aag : PASA L} {σ : State Unit}

/-- The Reply cap argument of a receive: none, or one the subject holds whose object links no other thread. -/
def RecvReplyA (aag : PASA L) (σ : State Unit) (rcap : Cap) (reply : Option ObjRef) : Prop :=
  (rcap = .nullCap ∧ reply = none) ∨
  ∃ r rr rsl, rcap = .replyCap r rr ∧ reply = some r ∧ capsOfState σ rsl = some (.replyCap r rr) ∧
    aag.objAbs rsl.1 = aag.subject ∧
    ∀ z, σ.kheap r = some (.reply z) → z.replyTcb = none ∨ z.replyTcb = some σ.curThread

/-- `receiveIpc` from the bound notification's state on (its text, verbatim). -/
noncomputable def recvBody (thread epptr : ObjRef) (reply : Option ObjRef) (isBlocking : Bool) (ep : Endpoint)
    (ntfnptr : Option ObjRef) (ntfn : Notification) : SMonad Unit Unit := do
  if ntfnptr ≠ none ∧ isActive ntfn
  then
    completeSignal (the ntfnptr) thread
  else do
    NonDet.when (ntfnptr ≠ none ∧ isBlocking) <| maybeReturnSc (the ntfnptr) thread
    match ep with
    | .sendEP q => do
      NonDet.assert (q ≠ [])
      let sender ← pure (the q.head?)
      recvTail thread sender epptr reply
    | _ => receiveIpcBlocked isBlocking thread epptr reply

/-- `receiveIpc` after the Reply cap has been looked at (its text, verbatim). -/
noncomputable def recvRest (thread epptr : ObjRef) (reply : Option ObjRef) (isBlocking : Bool) : SMonad Unit Unit := do
  let ep ← getEndpoint epptr
  let ntfnptr ← getTcbObjRef Tcb.tcbBoundNotification thread
  let ntfn ← match ntfnptr with
    | none => pure defaultNotification
    | some p => getNotification p
  if ntfnptr ≠ none ∧ isActive ntfn
  then
    completeSignal (the ntfnptr) thread
  else do
    NonDet.when (ntfnptr ≠ none ∧ isBlocking) <| maybeReturnSc (the ntfnptr) thread
    match ep with
    | .sendEP q => do
      NonDet.assert (q ≠ [])
      let sender ← pure (the q.head?)
      tcbEpDequeue sender epptr
      let senderState ← getThreadState sender
      let data ← match senderState with
        | .blockedOnSend _ref data => pure data
        | _ => NonDet.fail
      doIpcTransfer sender (some epptr)
        data.senderBadge data.senderCanGrant
        thread
      let scPtr ← getTcbObjRef Tcb.tcbSchedContext sender
      ifSporadicCurScAssertRefillUnblockCheck scPtr
      let fault ← threadGet Tcb.tcbFault sender
      if data.senderIsCall ∨ fault ≠ none
      then
        if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ reply ≠ none
        then do
          let senderSc ← getTcbObjRef Tcb.tcbSchedContext sender
          let donate ← pure (decide (senderSc ≠ none ∧ ¬(fault.elim false isTimeoutFault = true)))
          Fl4SpecA64.replyPush sender thread (the reply) donate
        else setThreadState sender .inactive
      else do
        setThreadState sender .running
        possibleSwitchTo sender
    | _ => receiveIpcBlocked isBlocking thread epptr reply

/-- **`receiveIpc` by the current thread** through an endpoint cap with the read right it holds, with no Reply reuse. -/
theorem receiveIpc_inv (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) (I : IpcInvA σ) {blocking : Bool}
    {ep : ObjRef} {b : Badge} {R : CapRights} {sl : CslotPtr} {rcap : Cap} {reply : Option ObjRef}
    (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some (.endpointCap ep b R))
    (hholder : aag.objAbs sl.1 = aag.subject) (hown : aag.objAbs σ.curThread = aag.subject)
    (hread : Rights.allowRead ∈ R) (hrep : RecvReplyA aag σ rcap reply)
    (hlink : ∀ sender ts data r, σ.kheap sender = some (.tcb ts) → ts.tcbState = .blockedOnSend ep data →
      data.senderCanGrant = false → data.senderCanGrantReply = true → reply = some r →
      ReplyLinkOk aag r sender (capsOfState σ))
    {x : Unit × State Unit}
    (h : x ∈ ((receiveIpc σ.curThread (.endpointCap ep b R) blocking rcap : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨tr, _, htr, _, _⟩ := I.cur.cur
  have hrecv : (aag.subject, .receive, aag.objAbs ep) ∈ aag.policy := by
    rw [← hholder]
    exact hp.objs _ _ _ (.caps sl _ ep .receive hc (by simp [objRefsAc, objRefs])
      (Or.inr (Or.inl ⟨rfl, hread⟩)))
  have hro : ∀ r, reply = some r → ∃ rsl rr, capsOfState σ rsl = some (.replyCap r rr) ∧
      aag.objAbs rsl.1 = aag.subject := by
    intro r er
    rcases hrep with ⟨_, e⟩ | ⟨r', rr, rsl, _, e, hcp, ho, _⟩
    · rw [e] at er; cases er
    · rw [e] at er
      cases er
      exact ⟨rsl, rr, hcp, ho⟩
  -- the part after the Reply cap has been looked at
  have rest : x ∈ ((recvRest σ.curThread ep reply blocking : SMonad Unit Unit) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
    intro h
    unfold recvRest at h
    obtain ⟨⟨e0, s1⟩, g1, g2⟩ := bind_mem h
    obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint g1
    simp only at hk es
    rw [es] at g2
    obtain ⟨⟨np, s2⟩, g3, g4⟩ := bind_mem g2
    obtain ⟨t3, ht3, e3⟩ := getTcbObjRef_mem g3
    rw [htr] at ht3
    cases ht3
    have enp : np = tr.tcbBoundNotification := (Prod.mk.inj e3).1
    have es2 : s2 = σ := (Prod.mk.inj e3).2
    rw [es2] at g4
    have g6' : ∃ ntfn, x ∈ ((recvBody σ.curThread ep reply blocking e0 np ntfn : SMonad Unit Unit) σ).1 := by
      cases np with
      | none =>
        obtain ⟨⟨ntfn, s3⟩, g5, g6⟩ := bind_mem g4
        have es3 : s3 = σ := (Prod.mk.inj (pure_mem g5)).2
        rw [es3] at g6
        exact ⟨ntfn, g6⟩
      | some p =>
        obtain ⟨⟨ntfn, s3⟩, g5, g6⟩ := bind_mem g4
        have es3 : s3 = σ := (getSimpleKo_val KernelObject.notification g5).2
        rw [es3] at g6
        exact ⟨ntfn, g6⟩
    obtain ⟨ntfn, g6⟩ := g6'
    unfold recvBody at g6
    by_cases hact : np ≠ none ∧ (isActive ntfn : Prop)
    · rw [if_pos hact] at g6
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hact.1
      rw [hn] at g6
      have hrn : (aag.subject, .receive, aag.objAbs n) ∈ aag.policy := by
        rw [← hown]
        exact hp.objs _ _ _ (.bound σ.curThread n .receive
          ⟨tr, by unfold tcbOf; rw [htr], enp.symm.trans hn⟩ (Or.inl rfl))
      exact completeSignal_integrity hm hp hown hrn htr g6
    rw [if_neg hact] at g6
    obtain ⟨⟨u4, s4⟩, g7, g8⟩ := bind_mem g6
    have pre : Integrity aag σ s4 ∧ PasRefined aag s4 ∧ capsOfState s4 = capsOfState σ ∧
        ReturnKeep σ.curThread tr σ s4 := by
      rcases when_memS g7 with ⟨_, g7⟩ | ⟨_, g7⟩
      swap
      · have e : s4 = σ := (Prod.mk.inj g7).2
        rw [e]
        exact ⟨Integrity.refl _ _, hp, rfl, ReturnKeep.refl htr⟩
      have k0 : SendK aag σ σ.curThread ∅ σ := SendK.start hp htr
      obtain ⟨k, osc, hf⟩ := k0.maybeReturn hm hown htr g7
      exact ⟨k.close_own hm hown htr hf (fun _ => rfl), k.pas, k.caps, maybeReturnSc_keep htr g7⟩
    obtain ⟨i4, p4, c4, K⟩ := pre
    have fin : ∀ y : Unit × State Unit, Integrity aag s4 y.2 ∧ PasRefined aag y.2 →
        Integrity aag σ y.2 ∧ PasRefined aag y.2 := fun _ R => ⟨Integrity.trans i4 R.1, R.2⟩
    have blocked : x ∈ ((receiveIpcBlocked blocking σ.curThread ep reply : SMonad Unit Unit) s4).1 →
        Integrity aag σ x.2 ∧ PasRefined aag x.2 := fun hb => by
      refine fin x (receiveIpcBlocked_iv hm blocking _ ep reply hown ⟨aag.subject, rfl, hrecv⟩ s4
        ⟨p4, fun r er => ?_⟩ x hb)
      obtain ⟨rsl, rr, hcp, ho⟩ := hro r er
      exact (ReplyLocalA.of_cap hp hcp ho).of_caps c4
    cases e0 with
    | idleEP => exact blocked g8
    | recvEP q => exact blocked g8
    | sendEP q =>
      obtain ⟨⟨u5, s5⟩, a1, a2⟩ := bind_mem g8
      have es5 : s5 = s4 := (Prod.mk.inj (assert_memS a1).2).2
      have hq : q ≠ [] := (assert_memS a1).1
      rw [es5] at a2
      obtain ⟨⟨sender, s6⟩, a3, a4⟩ := bind_mem a2
      have es6 : s6 = s4 := (Prod.mk.inj (pure_mem a3)).2
      have esn : sender = the q.head? := (Prod.mk.inj (pure_mem a3)).1
      rw [es6] at a4
      obtain ⟨s0, q', eq⟩ := List.exists_cons_of_ne_nil hq
      have esn' : sender = s0 := by rw [esn, eq]; rfl
      rw [esn'] at a4
      rw [eq] at hk
      obtain ⟨ts, data, hs, hst⟩ := I.sendHead hh hc hk
      have hne : σ.curThread ≠ s0 := I.cur.ne_queued hs (by rw [hst]; rfl)
      obtain ⟨osc, htr4⟩ := K.thr
      have hs4 : s4.kheap s0 = some (.tcb ts) := K.obj _ _ (Ne.symm hne) (fun _ _ e => by cases e) hs
      obtain ⟨hal, hnw⟩ := I.buf htr
      have hro' : ∀ r, reply = some r → aag.objAbs r = aag.subject := fun r er => by
        obtain ⟨rsl, rr, hcp, ho⟩ := hro r er
        exact (hp.replyCapLabel rsl r rr hcp).symm.trans ho
      have don : ∀ sc, ts.tcbSchedContext = some sc → DonOk s4 s0 sc := by
        intro sc a
        obtain ⟨_, s, n, hsc, hhold, hhd⟩ := I.donOk hs a
        have hns : tr.tcbSchedContext ≠ some sc := by
          intro e
          obtain ⟨y, k, hy, hyt⟩ := I.q.tcbSc _ _ _ htr e
          rw [hsc] at hy
          cases hy
          rw [hhold] at hyt
          exact hne (Option.some.inj hyt).symm
        obtain ⟨s', hsc', ce⟩ := K.sc sc s n hns hsc
        refine ⟨⟨ts, hs4, a⟩, s', n, hsc', ce.2.2.1.trans hhold, fun r0 rs e => ?_⟩
        rw [ce.2.2.2.2.2.2.1] at e
        obtain ⟨ro, hr0, h0⟩ := hhd r0 rs e
        have h0t : r0 ≠ σ.curThread := by
          intro e'
          rw [e', htr] at hr0
          cases hr0
        exact ⟨ro, K.obj _ _ h0t (fun _ _ e => by cases e) hr0, h0⟩
      cases hg : data.senderCanGrant with
      | true =>
        exact fin x (recvTail_grant hm p4 (data := data) (ts := ts) (tr := { tr with tcbSchedContext := osc })
          hown hne hrecv hs4 hst hg htr4 hro' (fun sc a _ => don sc a) hal hnw a4)
      | false =>
        refine fin x (recvTail_integrity hm p4 (data := data) (ts := ts)
          (tr := { tr with tcbSchedContext := osc }) ?_ a4)
        exact
        { own := hown
          ne := hne
          recv := hrecv
          snd := hs4
          st := hst
          noGrant := hg
          rcv := htr4
          replyOwn := hro'
          link := fun r e _ gr => by
            rw [c4]
            exact hlink s0 ts data r hs hst hg gr e
          don := fun sc a _ => don sc a
          al := hal
          nw := hnw }
  unfold receiveIpc at h
  dsimp only at h
  obtain ⟨⟨p, s1⟩, a1, a2⟩ := bind_mem h
  have ep1 : p = (ep, R) := (Prod.mk.inj (pure_mem a1)).1
  have es1 : s1 = σ := (Prod.mk.inj (pure_mem a1)).2
  rw [ep1, es1] at a2
  dsimp only at a2
  rcases hrep with ⟨erc, er⟩ | ⟨r, rr, rsl, erc, er, hcp, ho, hfree⟩
  · rw [erc] at a2
    rw [er] at rest
    dsimp only at a2
    refine rest ?_
    first
      | exact a2
      | (obtain ⟨⟨rp, s2⟩, b1, b2⟩ := bind_mem a2
         have e5 : (rp, s2) = ((none : Option ObjRef), σ) := pure_mem b1
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at b2
         exact b2)
  · rw [erc] at a2
    rw [er] at rest
    dsimp only at a2
    refine rest ?_
    have skip : ∀ {β : Type} (k : SMonad Unit β) (y : β × State Unit),
        y ∈ ((getReplyTcb r >>= fun tptr =>
          NonDet.when (tptr ≠ none ∧ the tptr ≠ σ.curThread) (cancelIpc (the tptr)) >>= fun _ => k :
            SMonad Unit β) σ).1 → y ∈ (k σ).1 := by
      intro β k y hy
      obtain ⟨⟨tptr, s2⟩, b1, b2⟩ := bind_mem hy
      have b1' : (∃ z, σ.kheap r = some (.reply z) ∧ tptr = z.replyTcb) ∧ s2 = σ := by
        unfold getReplyTcb NonDet.liftM at b1
        obtain ⟨w, hw, h1b⟩ := b1
        obtain ⟨hk, e⟩ := getSimpleKo_val KernelObject.reply hw
        have e1 : (tptr, s2) = (Reply.replyTcb w.1, w.2) := h1b
        exact ⟨⟨_, hk, (Prod.mk.inj e1).1⟩, (Prod.mk.inj e1).2.trans e⟩
      obtain ⟨⟨z, hz, et⟩, es2⟩ := b1'
      rw [es2] at b2
      obtain ⟨⟨u, s3⟩, b3, b4⟩ := bind_mem b2
      rcases when_memS b3 with ⟨⟨c1, c2⟩, _⟩ | ⟨_, b3⟩
      · rcases hfree z hz with e | e
        · exact absurd (et.trans e) c1
        · exact absurd (by rw [et, e]; rfl) c2
      · have es3 : s3 = σ := (Prod.mk.inj b3).2
        rw [es3] at b4
        exact b4
    have h3 := skip _ _ a2
    first
      | exact h3
      | (obtain ⟨⟨rp, s2⟩, b1, b2⟩ := bind_mem h3
         have e5 : (rp, s2) = (some r, σ) := pure_mem b1
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at b2
         exact b2)

end

end Fl4ProofsA64.P4

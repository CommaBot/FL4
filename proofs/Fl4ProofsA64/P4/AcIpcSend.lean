/-
P4 (DESIGN.md §9), S3a, AArch64: **`fl4SendIpc` to a waiting receiver, after the message transfer**: the receiver's
reserved Reply object is unlinked, then `replyPush` (with donation), the sender is made inactive, or its context is
donated; the receiver is made running. `SendK` is kept throughout, and the receiver's TCB ends as the one after the
transfer with `tcbState := running` and possibly the sender's context.

Hypotheses (state `σ`, after the transfer): the sender is the subject's, with `syncSend` on the endpoint; the receiver is
blocked on it; link facts of the sender's context (`DonOk`: its holder and its reply-stack head); on the `replyPush`
path `call` on the endpoint and `ReplyLinkOk` (**G15**). No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcPush

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

theorem assert_memS {c : Prop} {y : Unit × State Z} (h : y ∈ ((NonDet.assert c : SMonad Z Unit) σ).1) :
    c ∧ y = ((), σ) :=
  ⟨h.1, h.2⟩

/-- The message transfer to the deferred receiver. -/
theorem SendK.xfer (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) (x : XferA p B σ σ') :
    SendK aag σ0 p B σ' where
  pas := x.pas k.pas
  hold := k.hold.xfer hm x
  mem a ha := (x.mem a ha).trans (k.mem a ha)
  caps := by
    rcases x.heap with e | ⟨t, regs, h, e⟩
    · funext ptr
      refine Eq.trans ?_ (congrFun k.caps ptr)
      unfold capsOfState
      rw [e]
    · exact (capsOfState_update_same (σ' := σ') h e rfl).trans k.caps
  tcbp := by
    rcases x.heap with e | ⟨t, regs, h, e⟩
    · rw [e]; exact k.tcbp
    · exact ⟨{ t with tcbArch := setRegs t.tcbArch regs }, by rw [e, Function.update_self]⟩
  cn q r cs := (k.cn q r cs).trans (x.cnode q r cs)

/-- The receiver's context after the send: unchanged, or one donated by the subject to a receiver that had none. -/
def DonRes (aag : PASA L) (old new : Option ObjRef) : Prop :=
  new = old ∨ (old = none ∧ ∃ sc, new = some sc ∧ (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy)

/-- The donating thread `c`'s context `sc`: held by `c`, and the head of its reply stack points back. -/
structure DonOk (σ : State Z) (c sc : ObjRef) : Prop where
  holds : ∃ t, σ.kheap c = some (.tcb t) ∧ t.tcbSchedContext = some sc
  sc : ∃ s n, σ.kheap sc = some (.schedContext s n) ∧ s.scTcb = some c ∧
    ∀ r0 rs, s.scReplies = r0 :: rs → ∃ ro, σ.kheap r0 = some (.reply ro) ∧ ro.replySc = some sc

/-- `replyUnlinkTcb` of the receiver's reserved Reply object. -/
theorem SendK.replyUnlink (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {r : ObjRef}
    (hatR : ∀ y : Reply, IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r) (some (.reply y))
      (some (.reply { y with replyTcb := none })))
    {x : Unit × State Z} (h : x ∈ ((replyUnlinkTcb p r : SMonad Z Unit) σ).1) :
    ∃ ro tp, σ.kheap r = some (.reply ro) ∧ σ.kheap p = some (.tcb tp) ∧ SendK aag σ0 p B x.2 ∧
      FrameC (updHeap (updHeap σ r (.reply { ro with replyTcb := none })) p (.tcb { tp with tcbState := .inactive }))
        x.2 := by
  unfold replyUnlinkTcb at h
  obtain ⟨⟨ro, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨hr, e1⟩ := getSimpleKo_reply h1
  simp only at hr e1
  rw [e1] at h2
  obtain ⟨⟨u, s2⟩, h3, h4⟩ := bind_mem h2
  have e3 : s2 = σ := (Prod.mk.inj (assert_memS h3).2).2
  rw [e3] at h4
  obtain ⟨⟨ts, s3⟩, h5, h6⟩ := bind_mem h4
  have e5 : s3 = σ := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbState p)).ro σ _ h5
  rw [e5] at h6
  obtain ⟨⟨u2, s4⟩, h7, h8⟩ := bind_mem h6
  have e7 : s4 = σ := (Prod.mk.inj (assert_memS h7).2).2
  rw [e7] at h8
  obtain ⟨⟨u3, s5⟩, h9, h10⟩ := bind_mem h8
  obtain ⟨ro', hr', k5, e9⟩ := k.reply hm replyTcbUpdate h9 (fun _ _ t ht => by cases ht)
    (fun y _ => hatR y)
  rw [hr] at hr'
  cases hr'
  have e9' : s5 = updHeap σ r (.reply { ro with replyTcb := none }) := e9
  obtain ⟨tp, htp, k6, f⟩ := k5.setState hm (st := .inactive) rfl h10 (fun hq => absurd rfl hq)
  have hpr : p ≠ r := by
    intro e'
    obtain ⟨t, ht⟩ := k.tcbp
    rw [e', hr] at ht
    cases ht
  have htp' : σ.kheap p = some (.tcb tp) := by
    have : s5.kheap p = some (.tcb tp) := htp
    rwa [e9', updHeap_ne hpr] at this
  refine ⟨ro, tp, hr, htp', k6, ?_⟩
  rw [← e9']
  exact f

/-- **`bindScReply`**: `r` (already linked to the subject's thread) becomes the head of the context's reply stack. -/
theorem SendK.bindScReply (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {sc r c : ObjRef}
    {s : SchedContext} {n : Nat} (hsc : σ.kheap sc = some (.schedContext s n))
    (hhead : ∀ r0 rs, s.scReplies = r0 :: rs → ∃ ro, σ.kheap r0 = some (.reply ro) ∧ ro.replySc = some sc)
    {ro : Reply} (hr : σ.kheap r = some (.reply ro)) (hrt : ro.replyTcb = some c)
    (hatS : ∀ z : Reply, z.replyTcb = some c → IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r)
      (some (.reply z)) (some (.reply { z with replySc := some sc })))
    (hbs : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy)
    (hbr : (aag.objAbs sc, .schedBind, aag.objAbs r) ∈ aag.policy)
    {x : Unit × State Z} (h : x ∈ ((Fl4SpecA64.bindScReply sc r : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ (∃ s' , x.2.kheap sc = some (.schedContext s' n) ∧ s'.scTcb = s.scTcb) ∧
      (∀ q t, σ.kheap q = some (.tcb t) → x.2.kheap q = some (.tcb t)) := by
  unfold Fl4SpecA64.bindScReply at h
  obtain ⟨⟨rs, s1⟩, h1, h2⟩ := bind_mem h
  have h1' : rs = s.scReplies ∧ s1 = σ := by
    unfold NonDet.liftM at h1
    obtain ⟨y, hy, h1b⟩ := h1
    obtain ⟨m, hm', e'⟩ := getSchedContext_mem hy
    have e1 : (rs, s1) = (SchedContext.scReplies y.1, y.2) := h1b
    rw [hsc] at hm'
    have ey : s = y.1 := by injection hm' with h; injection h
    exact ⟨(Prod.mk.inj e1).1.trans (by rw [← ey]), (Prod.mk.inj e1).2.trans e'⟩
  obtain ⟨ers, es1⟩ := h1'
  rw [es1, ers] at h2
  have hsr : sc ≠ r := by
    intro e'
    rw [e', hr] at hsc
    cases hsc
  have rest : ∀ (σ1 : State Z) (ro1 : Reply), SendK aag σ0 p B σ1 → σ1.kheap sc = some (.schedContext s n) →
      σ1.kheap r = some (.reply ro1) → ro1.replyTcb = some c →
      (∀ q t, σ.kheap q = some (.tcb t) → σ1.kheap q = some (.tcb t)) →
      ∀ (y : Unit × State Z), y ∈ ((setScObjRef scRepliesUpdate sc (r :: s.scReplies) >>= fun _ =>
        setReplyObjRef replyScUpdate r (some sc) : SMonad Z Unit) σ1).1 →
      SendK aag σ0 p B y.2 ∧ (∃ s', y.2.kheap sc = some (.schedContext s' n) ∧ s'.scTcb = s.scTcb) ∧
        (∀ q t, σ.kheap q = some (.tcb t) → y.2.kheap q = some (.tcb t)) := by
    intro σ1 ro1 k1 hsc1 hr1 hrt1 ht1 y hy
    obtain ⟨⟨u, s2⟩, a1, a2⟩ := bind_mem hy
    obtain ⟨s', n', hk', k2, e2⟩ := k1.sc hm a1 (fun _ _ _ t ht => Or.inl ht)
      (fun s' n' hk r' hr' => by
        rw [hsc1] at hk
        cases hk
        rcases List.mem_cons.1 hr' with e | e
        · exact Or.inr (e ▸ hbr)
        · exact Or.inl e)
      (fun y m _ => IntegrityAtomic.scSubjectBound y m y.scTcb y.scYieldFrom (r :: s.scReplies) aag.subject rfl hbs
        (Or.inl rfl))
    rw [hsc1] at hk'
    cases hk'
    have e2' : s2 = updHeap σ1 sc (.schedContext { s with scReplies := r :: s.scReplies } n) := e2
    have hr2 : s2.kheap r = some (.reply ro1) := by rw [e2', updHeap_ne (Ne.symm hsr)]; exact hr1
    obtain ⟨ro', hro', k3, e3⟩ := k2.reply hm replyScUpdate a2 (fun _ _ t ht => Or.inl ht)
      (fun z hz => by
        have hz' : s2.kheap r = some (.reply z) := hz
        rw [hr2] at hz'
        cases hz'
        exact hatS ro1 hrt1)
    have hro2 : s2.kheap r = some (.reply ro') := hro'
    rw [hr2] at hro2
    cases hro2
    refine ⟨k3, ⟨{ s with scReplies := r :: s.scReplies }, ?_, rfl⟩, fun q t hq => ?_⟩
    · rw [e3, updHeap_ne hsr, e2', updHeap_eq]
    · have h1q := ht1 q t hq
      have hqs : q ≠ sc := by intro e'; rw [e', hsc1] at h1q; cases h1q
      have hqr : q ≠ r := by intro e'; rw [e', hr1] at h1q; cases h1q
      rw [e3, updHeap_ne hqr, e2', updHeap_ne hqs]
      exact h1q
  cases hrs : s.scReplies with
  | nil =>
    rw [hrs] at h2 rest
    exact rest σ ro k hsc hr hrt (fun _ _ h => h) x h2
  | cons r0 tl =>
    rw [hrs] at h2 rest
    obtain ⟨⟨u, s2⟩, a1, a2⟩ := bind_mem h2
    obtain ⟨ro0, hr0, hro0⟩ := hhead r0 tl hrs
    obtain ⟨ro0', hr0', k2, e2⟩ := k.reply hm replyScUpdate a1 (fun _ _ t ht => Or.inl ht)
      (fun z hz => by
        rw [hr0] at hz
        cases hz
        exact IntegrityAtomic.replyScUnlink ro0 sc hro0 ⟨aag.subject, rfl, hbs⟩)
    have e2' : s2 = updHeap σ r0 (.reply { ro0' with replySc := none }) := e2
    have hs0 : sc ≠ r0 := by intro e'; rw [← e', hsc] at hr0; cases hr0
    have hr' : ∃ ro1, s2.kheap r = some (.reply ro1) ∧ ro1.replyTcb = some c := by
      by_cases h0 : r0 = r
      · rw [h0, hr] at hr0'
        have e : ro = ro0' := by injection hr0' with h; injection h
        refine ⟨{ ro0' with replySc := none }, by rw [e2', h0, updHeap_eq], ?_⟩
        show ro0'.replyTcb = some c
        rw [← e]
        exact hrt
      · exact ⟨ro, by rw [e2', updHeap_ne (Ne.symm h0)]; exact hr, hrt⟩
    obtain ⟨ro1, hro1, hrt1⟩ := hr'
    refine rest s2 ro1 k2 (by rw [e2', updHeap_ne hs0]; exact hsc) hro1 hrt1 (fun q t hq => ?_) x a2
    have hq0 : q ≠ r0 := by intro e'; rw [e', hr0] at hq; cases hq
    rw [e2', updHeap_ne hq0]
    exact hq

/-- **`replyPush`** of the caller `c` to the callee `d`, with or without donation; each of the two threads is the
deferred one or the subject's. `hatL` / `hatS` are the rules for the Reply object (`replyLink` when the subject calls,
`lrefl` when it receives). -/
theorem SendK.replyPush (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {c d r : ObjRef} {donate : Bool}
    (hownc : c ≠ p → aag.objAbs c = aag.subject) (hownd : d ≠ p → aag.objAbs d = aag.subject) (hne : c ≠ d)
    (hlink : ReplyLinkOk aag r c (capsOfState σ0))
    (hatC : c ≠ p → ∀ t : Tcb, σ.kheap c = some (.tcb t) → IntegrityAtomic aag aag.mayActivate {aag.subject}
      (aag.objAbs c) (some (.tcb t)) (some (.tcb { t with tcbState := .blockedOnReply r })))
    (hatL : ∀ z : Reply, IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r)
      (some (.reply z)) (some (.reply { z with replyTcb := some c })))
    (hatS : ∀ (sc : ObjRef) (z : Reply), z.replyTcb = some c → (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy →
      IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs r)
        (some (.reply z)) (some (.reply { z with replySc := some sc })))
    {tc td : Tcb} (htc : σ.kheap c = some (.tcb tc)) (htd : σ.kheap d = some (.tcb td))
    (hdon : ∀ sc, tc.tcbSchedContext = some sc → td.tcbSchedContext = none → donate = true →
      DonOk σ c sc ∧ (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy ∧
        (aag.objAbs sc, .schedBind, aag.objAbs d) ∈ aag.policy ∧
        (aag.objAbs sc, .schedBind, aag.objAbs r) ∈ aag.policy)
    {x : Unit × State Z} (h : x ∈ ((Fl4SpecA64.replyPush c d r donate : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧
      ((x.2.kheap c = some (.tcb { tc with tcbState := .blockedOnReply r }) ∧ x.2.kheap d = some (.tcb td)) ∨
        ∃ sc, td.tcbSchedContext = none ∧ tc.tcbSchedContext = some sc ∧
          (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy ∧
          x.2.kheap c = some (.tcb { tc with tcbState := .blockedOnReply r, tcbSchedContext := none }) ∧
          x.2.kheap d = some (.tcb { td with tcbSchedContext := some sc })) := by
  unfold Fl4SpecA64.replyPush at h
  obtain ⟨⟨scc, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨tc0, htc0, e1⟩ := getTcbObjRef_mem h1
  rw [htc] at htc0
  cases htc0
  have escc : scc = tc.tcbSchedContext := (Prod.mk.inj e1).1
  have es1 : s1 = σ := (Prod.mk.inj e1).2
  rw [es1] at h2
  obtain ⟨⟨scp, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨td0, htd0, e3⟩ := getTcbObjRef_mem h3
  rw [htd] at htd0
  cases htd0
  have escp : scp = td.tcbSchedContext := (Prod.mk.inj e3).1
  have es2 : s2 = σ := (Prod.mk.inj e3).2
  rw [es2] at h4
  obtain ⟨⟨u1, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨ro, hr, k3, e5⟩ := k.reply hm replyTcbUpdate h5
    (fun _ _ t ht => Or.inr (by
      have : c = t := Option.some.inj ht
      exact this ▸ hlink))
    (fun z _ => hatL z)
  have e5' : s3 = updHeap σ r (.reply { ro with replyTcb := some c }) := e5
  have hcr : c ≠ r := by intro e'; rw [e', hr] at htc; cases htc
  have hdr : d ≠ r := by intro e'; rw [e', hr] at htd; cases htd
  have htc3 : s3.kheap c = some (.tcb tc) := by rw [e5', updHeap_ne hcr]; exact htc
  obtain ⟨⟨u2, s4⟩, h7, h8⟩ := bind_mem h6
  obtain ⟨tc', htc', k4, f4⟩ := k3.setState hm (st := .blockedOnReply r) rfl h7
    (fun hq t ht => by
      rw [htc3] at ht
      cases ht
      exact hatC hq tc htc)
  rw [htc3] at htc'
  cases htc'
  have keep : ∀ q ko, (∀ a b, ko ≠ KernelObject.schedContext a b) → q ≠ r → q ≠ c → σ.kheap q = some ko →
      s4.kheap q = some ko := by
    intro q ko hn hqr hqc hq
    exact f4.keep_obj (by rw [updHeap_ne hqc, e5', updHeap_ne hqr]; exact hq) hn
  have htd4 : s4.kheap d = some (.tcb td) := keep d _ (fun _ _ e => by cases e) hdr (Ne.symm hne) htd
  have htc4 : s4.kheap c = some (.tcb { tc with tcbState := .blockedOnReply r }) :=
    f4.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
  rcases when_memS h8 with ⟨⟨hs1, hs2, hd⟩, h8⟩ | ⟨_, h8⟩
  swap
  · have ex : x.2 = s4 := (Prod.mk.inj h8).2
    rw [ex]
    exact ⟨k4, Or.inl ⟨htc4, htd4⟩⟩
  obtain ⟨sc, hsc0⟩ := Option.ne_none_iff_exists'.1 hs1
  rw [hsc0] at h8
  change x ∈ ((Fl4SpecA64.bindScReply sc r >>= fun _ => schedContextDonate sc d : SMonad Z Unit) s4).1 at h8
  have etc : tc.tcbSchedContext = some sc := escc.symm.trans hsc0
  have etd : td.tcbSchedContext = none := escp.symm.trans hs2
  obtain ⟨dok, hbs, hbd, hbr⟩ := hdon sc etc etd hd
  obtain ⟨s, n, hsck, hhold, hhead⟩ := dok.sc
  have hsr : sc ≠ r := by intro e'; rw [e', hr] at hsck; cases hsck
  have hsc_c : sc ≠ c := by intro e'; rw [e', htc] at hsck; cases hsck
  have hsc3 : (updHeap s3 c (.tcb { tc with tcbState := .blockedOnReply r })).kheap sc =
      some (.schedContext s n) := by
    rw [updHeap_ne hsc_c, e5', updHeap_ne hsr]
    exact hsck
  obtain ⟨s4s, hsc4, ceq⟩ := f4.keep_sc hsc3
  have htc4s : s4s.scTcb = some c := ceq.2.2.1.trans hhold
  have hreps : s4s.scReplies = s.scReplies := ceq.2.2.2.2.2.2.1
  have hr4 : s4.kheap r = some (.reply { ro with replyTcb := some c }) := by
    refine f4.keep_obj ?_ (fun _ _ e => by cases e)
    rw [updHeap_ne (Ne.symm hcr), e5', updHeap_eq]
  have hhead4 : ∀ r0 rs, s4s.scReplies = r0 :: rs →
      ∃ ro0, s4.kheap r0 = some (.reply ro0) ∧ ro0.replySc = some sc := by
    intro r0 rs e
    rw [hreps] at e
    obtain ⟨ro0, hr0, h0⟩ := hhead r0 rs e
    by_cases h0r : r0 = r
    · rw [h0r, hr] at hr0
      have e : ro = ro0 := by injection hr0 with h; injection h
      refine ⟨{ ro with replyTcb := some c }, by rw [h0r]; exact hr4, ?_⟩
      show ro.replySc = some sc
      rw [e]
      exact h0
    have h0c : r0 ≠ c := by intro e'; rw [e', htc] at hr0; cases hr0
    exact ⟨ro0, keep r0 _ (fun _ _ e => by cases e) h0r h0c hr0, h0⟩
  obtain ⟨⟨u3, s5⟩, h9, h10⟩ := bind_mem h8
  obtain ⟨k5, ⟨s5s, hsc5, htc5⟩, htcbs⟩ := k4.bindScReply hm (c := c) hsc4 hhead4 hr4 rfl
    (fun z hz => hatS sc z hz hbs) hbs hbr h9
  obtain ⟨k6, htd6, htc6⟩ := k5.donate hm hsc5 (htc5.trans htc4s)
    (fun hq _ _ => IntegrityAtomic.lrefl _ _ (by rw [hownc hq]; rfl)) hownd hbs hbd
    (htcbs c _ htc4) (htcbs d _ htd4) hne h10
  exact ⟨k6, Or.inr ⟨sc, etd, etc, hbs, htc6, htd6⟩⟩

end

end Fl4ProofsA64.P4

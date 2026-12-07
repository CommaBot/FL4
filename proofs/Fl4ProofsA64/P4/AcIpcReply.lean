/-
P4 (DESIGN.md §9), S3a, AArch64: **the reply**: `replyUnlinkSc`, `replyRemove`, and `fl4DoReplyTransfer` without grant
on the paths with no timeout fault (l4v `do_reply_transfer_integrity_autarch`). The replier is the subject and holds the
Reply object (its label is the subject's, G2); every context write is justified by `(sc, schedBind, r)` (G5) and the
return of the context by `PolicyWf`'s G1 closure.

Link facts of the entry state (`RemoveHyp`): the Reply below the head is another Reply object, and the context's holder
points back to it. Not covered: grant (G9/G15, after S0 delta 3) and the timeout-fault branch (`AcIpcFault`). No
[J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcRecv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- Link facts of the context `sc` whose reply stack holds `r`. -/
structure RemoveHyp (σ : State Z) (r sc : ObjRef) : Prop where
  next : ∀ s n, σ.kheap sc = some (.schedContext s n) → ∀ r' rs, s.scReplies = r :: r' :: rs →
    r' ≠ r ∧ ∃ ro, σ.kheap r' = some (.reply ro)
  holder : ∀ s n, σ.kheap sc = some (.schedContext s n) → ∀ f, s.scTcb = some f →
    ∃ tf, σ.kheap f = some (.tcb tf) ∧ tf.tcbSchedContext = some sc

/-- **`replyUnlinkSc`** of the subject's Reply object: the stack is popped or cut; the context's links to threads are
unchanged. -/
theorem SendK.replyUnlinkSc (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {sc r : ObjRef}
    (hown : aag.objAbs r = aag.subject) (hbs : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy)
    {s : SchedContext} {n : Nat} (hsc : σ.kheap sc = some (.schedContext s n))
    (hnext : ∀ r' rs, s.scReplies = r :: r' :: rs → r' ≠ r ∧ ∃ ro, σ.kheap r' = some (.reply ro))
    {x : Unit × State Z} (h : x ∈ ((Fl4SpecA64.replyUnlinkSc sc r : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ (∃ s', x.2.kheap sc = some (.schedContext s' n) ∧ s'.scTcb = s.scTcb) ∧
      (∀ q t, σ.kheap q = some (.tcb t) → x.2.kheap q = some (.tcb t)) ∧
      (∀ ro, σ.kheap r = some (.reply ro) → ∃ ro', x.2.kheap r = some (.reply ro') ∧ ro'.replyTcb = ro.replyTcb) := by
  have hsubr : aag.objAbs r ∈ ({aag.subject} : Set L) := by rw [hown]; rfl
  unfold Fl4SpecA64.replyUnlinkSc at h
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
  obtain ⟨⟨reply, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨hr, es2⟩ := getSimpleKo_val KernelObject.reply h3
  simp only at hr es2
  rw [es2] at h4
  have hsr : sc ≠ r := by intro e; rw [e, hr] at hsc; cases hsc
  -- one stack write of the context
  have scW : ∀ (σ1 : State Z) (g : List ObjRef → List ObjRef), SendK aag σ0 p B σ1 →
      σ1.kheap sc = some (.schedContext s n) → (∀ q ∈ g s.scReplies, q ∈ s.scReplies) → ∀ y : Unit × State Z,
      y ∈ ((updateSchedContext sc (scRepliesUpdate g) : SMonad Z Unit) σ1).1 →
      SendK aag σ0 p B y.2 ∧ y.2 = updHeap σ1 sc (.schedContext { s with scReplies := g s.scReplies } n) := by
    intro σ1 g k1 h1s hg y hy
    obtain ⟨s', n', hk, k2, e⟩ := k1.sc hm hy (fun _ _ _ t ht => Or.inl ht)
      (fun s' n' hk q hq => by
        rw [h1s] at hk
        cases hk
        exact Or.inl (hg q hq))
      (fun y m _ => IntegrityAtomic.scSubjectBound y m y.scTcb y.scYieldFrom (g y.scReplies) aag.subject rfl hbs
        (Or.inl rfl))
    rw [h1s] at hk
    cases hk
    exact ⟨k2, e⟩
  by_cases hhead : (the s.scReplies.head?) = r
  · rw [if_pos hhead] at h4
    obtain ⟨⟨u1, s3⟩, a1, a2⟩ := bind_mem h4
    have es3 : s3 = σ := (Prod.mk.inj (assert_memS a1).2).2
    rw [es3] at a2
    obtain ⟨⟨u2, s4⟩, a3, a4⟩ := bind_mem a2
    obtain ⟨k4, e4⟩ := scW σ List.tail k hsc (fun q hq => List.mem_of_mem_tail hq) _ a3
    have e4' : s4 = updHeap σ sc (.schedContext { s with scReplies := s.scReplies.tail } n) := e4
    have hr4 : s4.kheap r = some (.reply reply) := by rw [e4', updHeap_ne (Ne.symm hsr)]; exact hr
    have hsc4 : s4.kheap sc = some (.schedContext { s with scReplies := s.scReplies.tail } n) := by
      rw [e4', updHeap_eq]
    have tk4 : ∀ q t, σ.kheap q = some (.tcb t) → s4.kheap q = some (.tcb t) := by
      intro q t hq
      have : q ≠ sc := by intro e; rw [e, hsc] at hq; cases hq
      rw [e4', updHeap_ne this]; exact hq
    -- the last write: `r.reply_sc := none`
    have last : ∀ (σ5 : State Z), SendK aag σ0 p B σ5 →
        σ5.kheap r = some (.reply reply) →
        σ5.kheap sc = some (.schedContext { s with scReplies := s.scReplies.tail } n) →
        (∀ q t, σ.kheap q = some (.tcb t) → σ5.kheap q = some (.tcb t)) → ∀ y : Unit × State Z,
        y ∈ ((setReplyObjRef replyScUpdate r none : SMonad Z Unit) σ5).1 →
        SendK aag σ0 p B y.2 ∧ (∃ s', y.2.kheap sc = some (.schedContext s' n) ∧ s'.scTcb = s.scTcb) ∧
          (∀ q t, σ.kheap q = some (.tcb t) → y.2.kheap q = some (.tcb t)) ∧
          (∀ ro, σ.kheap r = some (.reply ro) → ∃ ro', y.2.kheap r = some (.reply ro') ∧ ro'.replyTcb = ro.replyTcb) := by
      intro σ5 k5 h5r h5s t5 y hy
      obtain ⟨ro', hro', k6, e6⟩ := k5.reply hm replyScUpdate hy (fun _ _ t ht => Or.inl ht)
        (fun z _ => IntegrityAtomic.lrefl _ _ hsubr)
      rw [h5r] at hro'
      cases hro'
      refine ⟨k6, ⟨{ s with scReplies := s.scReplies.tail }, ?_, rfl⟩, fun q t hq => ?_, fun ro hro => ?_⟩
      · rw [e6, updHeap_ne hsr]; exact h5s
      · have h5q := t5 q t hq
        have : q ≠ r := by intro e; rw [e, h5r] at h5q; cases h5q
        rw [e6, updHeap_ne this]; exact h5q
      · rw [hr] at hro
        have e : reply = ro := by injection hro with h; injection h
        exact ⟨{ reply with replySc := none }, by rw [e6, updHeap_eq]; rfl, by rw [← e]⟩
    cases htl : s.scReplies.tail with
    | nil =>
      rw [htl] at a4
      have a5 : x ∈ ((setReplyObjRef replyScUpdate r none : SMonad Z Unit) s4).1 := by
        first
          | exact a4
          | (obtain ⟨y, hy, a5⟩ := bind_mem a4
             have e := pure_mem hy
             subst e
             exact a5)
      exact last s4 k4 hr4 hsc4 tk4 x a5
    | cons r' rest =>
      rw [htl] at a4
      have hfull : s.scReplies = r :: r' :: rest := by
        cases hl : s.scReplies with
        | nil => rw [hl] at htl; cases htl
        | cons a l =>
          rw [hl] at htl hhead
          have e1 : a = r := hhead
          have e2 : l = r' :: rest := htl
          rw [e1, e2]
      obtain ⟨hne', ro1, hr1⟩ := hnext r' rest hfull
      have h1s : r' ≠ sc := by intro e; rw [e, hsc] at hr1; cases hr1
      have hr1' : s4.kheap r' = some (.reply ro1) := by rw [e4', updHeap_ne h1s]; exact hr1
      have hbr' : (aag.objAbs sc, .schedBind, aag.objAbs r') ∈ aag.policy :=
        k.pas.objs _ _ _ (.scReply sc r' ⟨s, n, hsc, by rw [hfull]; simp⟩)
      obtain ⟨⟨u3, s5⟩, b1, b2⟩ := bind_mem a4
      change (u3, s5) ∈ ((setReplyObjRef replyScUpdate r' (some sc) : SMonad Z Unit) s4).1 at b1
      obtain ⟨ro2, hro2, k5, e5⟩ := k4.reply hm replyScUpdate b1 (fun _ _ t ht => Or.inl ht)
        (fun z _ => IntegrityAtomic.replySetSc z sc (some sc) aag.subject rfl hbs hbr' (Or.inl rfl))
      have e5' : s5 = updHeap s4 r' (.reply { ro2 with replySc := some sc }) := e5
      have hsc5 : sc ≠ r' := Ne.symm h1s
      refine last s5 k5 (by rw [e5', updHeap_ne (Ne.symm hne')]; exact hr4)
        (by rw [e5', updHeap_ne hsc5]; exact hsc4) (fun q t hq => ?_) x b2
      have h4q := tk4 q t hq
      have : q ≠ r' := by intro e; rw [e, hr1'] at h4q; cases h4q
      rw [e5', updHeap_ne this]; exact h4q
  · rw [if_neg hhead] at h4
    obtain ⟨⟨u1, s3⟩, a1, a2⟩ := bind_mem h4
    have es3 : s3 = σ := (Prod.mk.inj (assert_memS a1).2).2
    rw [es3] at a2
    obtain ⟨k4, e4⟩ := scW σ (List.takeWhile fun q => decide (q ≠ r)) k hsc
      (fun q hq => (List.takeWhile_prefix _).subset hq) _ a2
    refine ⟨k4, ⟨{ s with scReplies := s.scReplies.takeWhile fun q => decide (q ≠ r) }, by rw [e4, updHeap_eq], rfl⟩,
      fun q t hq => ?_, fun ro hro => ⟨ro, ?_, rfl⟩⟩
    · have : q ≠ sc := by intro e; rw [e, hsc] at hq; cases hq
      rw [e4, updHeap_ne this]; exact hq
    · rw [e4, updHeap_ne (Ne.symm hsr)]; exact hro

/-- **`replyRemove`** of the caller `p` (deferred) from the subject's Reply object `r`: `p` ends `inactive`, with its
context possibly returned. -/
theorem SendK.replyRemove (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {r : ObjRef}
    (hown : aag.objAbs r = aag.subject) (hrep : (aag.subject, .reply, aag.objAbs p) ∈ aag.policy)
    {tp : Tcb} (htp : σ.kheap p = some (.tcb tp)) (hR : ∀ sc, scWithReply r σ = some sc → RemoveHyp σ r sc)
    {x : Unit × State Z} (h : x ∈ ((Fl4SpecA64.replyRemove p r : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∃ osc, x.2.kheap p = some (.tcb { tp with tcbState := .inactive, tcbSchedContext := osc }) := by
  have hsubr : aag.objAbs r ∈ ({aag.subject} : Set L) := by rw [hown]; rfl
  unfold Fl4SpecA64.replyRemove at h
  obtain ⟨⟨reply, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨hr, es1⟩ := getSimpleKo_val KernelObject.reply h1
  simp only at hr es1
  rw [es1] at h2
  obtain ⟨⟨u1, s2⟩, h3, h4⟩ := bind_mem h2
  have es2 : s2 = σ := (Prod.mk.inj (assert_memS h3).2).2
  rw [es2] at h4
  obtain ⟨⟨scOpt, s3⟩, h5, h6⟩ := bind_mem h4
  have h5' : (scOpt, s3) = (scWithReply r σ, σ) := h5
  have escOpt : scOpt = scWithReply r σ := (Prod.mk.inj h5').1
  have es3 : s3 = σ := (Prod.mk.inj h5').2
  rw [es3] at h6
  -- the final unlink of the caller
  have fin : ∀ (σ1 : State Z) (osc : Option ObjRef), SendK aag σ0 p B σ1 →
      σ1.kheap p = some (.tcb { tp with tcbSchedContext := osc }) → ∀ y : Unit × State Z,
      y ∈ ((replyUnlinkTcb p r : SMonad Z Unit) σ1).1 →
      SendK aag σ0 p B y.2 ∧ ∃ osc, y.2.kheap p = some (.tcb { tp with tcbState := .inactive, tcbSchedContext := osc }) := by
    intro σ1 osc k1 h1p y hy
    obtain ⟨ro, t1, hro, ht1, k2, f⟩ := k1.replyUnlink hm (fun _ => IntegrityAtomic.lrefl _ _ hsubr) hy
    rw [h1p] at ht1
    cases ht1
    exact ⟨k2, osc, f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)⟩
  cases hsco : scOpt with
  | none =>
    rw [hsco] at h6
    have h7 : x ∈ ((replyUnlinkTcb p r : SMonad Z Unit) σ).1 := by
      first
        | exact h6
        | (obtain ⟨y, hy, h7⟩ := bind_mem h6
           have e := pure_mem hy
           subst e
           exact h7)
    exact fin σ tp.tcbSchedContext k htp x h7
  | some sc =>
    rw [hsco] at h6
    have hw : scWithReply r σ = some sc := escOpt.symm.trans hsco
    have hin : ∃ s n, σ.kheap sc = some (.schedContext s n) ∧ r ∈ s.scReplies := by
      have := partialInv_spec hw
      exact of_decide_eq_true this
    obtain ⟨s, n, hsc, hmem⟩ := hin
    have R := hR sc hw
    have hbr : (aag.objAbs sc, .schedBind, aag.objAbs r) ∈ aag.policy :=
      k.pas.objs _ _ _ (.scReply sc r ⟨s, n, hsc, hmem⟩)
    have hbs : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy := by rw [hown] at hbr; exact hbr
    have hbp : (aag.objAbs sc, .schedBind, aag.objAbs p) ∈ aag.policy :=
      k.pas.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hrep hbs
    dsimp only at h6
    obtain ⟨⟨replies, s4⟩, a1, a2⟩ := bind_mem h6
    have a1' : replies = s.scReplies ∧ s4 = σ := by
      unfold NonDet.liftM at a1
      obtain ⟨y, hy, a1b⟩ := a1
      obtain ⟨m, hm', e'⟩ := getSchedContext_mem hy
      have e1 : (replies, s4) = (SchedContext.scReplies y.1, y.2) := a1b
      rw [hsc] at hm'
      have ey : s = y.1 := by injection hm' with h; injection h
      exact ⟨(Prod.mk.inj e1).1.trans (by rw [← ey]), (Prod.mk.inj e1).2.trans e'⟩
    obtain ⟨erep, es4⟩ := a1'
    rw [es4, erep] at a2
    obtain ⟨⟨callerSc, s5⟩, a3, a4⟩ := bind_mem a2
    obtain ⟨t5, ht5, e5⟩ := getTcbObjRef_mem a3
    rw [htp] at ht5
    cases ht5
    have ecs : callerSc = tp.tcbSchedContext := (Prod.mk.inj e5).1
    have es5 : s5 = σ := (Prod.mk.inj e5).2
    rw [es5] at a4
    obtain ⟨⟨u6, s6⟩, a5, a6⟩ := bind_mem a4
    obtain ⟨k6, ⟨s6s, hsc6, htcb6⟩, tk6, _⟩ := k.replyUnlinkSc hm hown hbs hsc (R.next s n hsc) a5
    have htp6 : s6.kheap p = some (.tcb tp) := tk6 p tp htp
    obtain ⟨⟨u7, s7⟩, a7, a8⟩ := bind_mem a6
    rcases when_memS a7 with ⟨⟨_, hnone⟩, a7⟩ | ⟨_, a7⟩
    swap
    · have e : s7 = s6 := (Prod.mk.inj a7).2
      rw [e] at a8
      exact fin s6 tp.tcbSchedContext k6 htp6 x a8
    have hnone' : tp.tcbSchedContext = none := ecs.symm.trans hnone
    cases hf : s.scTcb with
    | none =>
      obtain ⟨k7, h7p⟩ : SendK aag σ0 p B s7 ∧ s7.kheap p = some (.tcb { tp with tcbSchedContext := some sc }) := by
        unfold schedContextDonate at a7
        obtain ⟨⟨fo, b0⟩, b1, b2⟩ := bind_mem a7
        obtain ⟨s', n', hk', e⟩ := getScObjRef_mem b1
        have e1 : fo = s'.scTcb := (Prod.mk.inj e).1
        have e2 : b0 = s6 := (Prod.mk.inj e).2
        rw [e2] at b2
        rw [hsc6] at hk'
        cases hk'
        rw [htcb6, hf] at e1
        obtain ⟨⟨u, b3⟩, c1, c2⟩ := bind_mem b2
        have eb3 : b3 = s6 := by
          rcases when_memS c1 with ⟨c, _⟩ | ⟨_, c1⟩
          · exact absurd e1 c
          · exact (Prod.mk.inj c1).2
        rw [eb3] at c2
        obtain ⟨⟨u5, b7⟩, c3, c4⟩ := bind_mem c2
        obtain ⟨s3', n3, hk3, k7, e7⟩ := k6.sc hm c3
          (fun _ _ _ t ht => by
            have : p = t := Option.some.inj ht
            exact Or.inr (this ▸ hbp))
          (fun _ _ _ q hq => Or.inl hq)
          (fun y m _ => IntegrityAtomic.scSubjectBound y m (some p) y.scYieldFrom y.scReplies aag.subject rfl hbs
            (Or.inl rfl))
        have hsp : p ≠ sc := by intro e'; rw [e', hsc6] at htp6; cases htp6
        have htp7 : b7.kheap p = some (.tcb tp) := by rw [show b7 = _ from e7, updHeap_ne hsp]; exact htp6
        obtain ⟨tq, htq, k8, e8⟩ := k7.setSc hm c4 (fun c e => by cases e; exact hbp) (fun hq => absurd rfl hq)
        rw [htp7] at htq
        cases htq
        exact ⟨k8, by rw [show s7 = _ from e8, updHeap_eq]⟩
      exact fin s7 (some sc) k7 h7p x a8
    | some f =>
      obtain ⟨tf, htf, htfsc⟩ := R.holder s n hsc f hf
      have hfp : f ≠ p := by
        intro e
        rw [e, htp] at htf
        cases htf
        rw [hnone'] at htfsc
        cases htfsc
      obtain ⟨k7, h7p, _⟩ := k6.donate hm hsc6 (htcb6.trans hf)
        (fun _ t ht => by
          rw [tk6 f tf htf] at ht
          cases ht
          exact IntegrityAtomic.tcbScReclaim tf sc htfsc ⟨aag.subject, rfl, hbs⟩)
        (fun e => absurd rfl e) hbs hbp (tk6 f tf htf) htp6 hfp a7
      exact fin s7 (some sc) k7 h7p x a8

end

end Fl4ProofsA64.P4

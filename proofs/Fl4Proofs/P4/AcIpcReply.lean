/-
P4 (DESIGN.md §9), S3a, AArch64: **the reply**: `replyUnlinkSc`, `replyRemove`, and `doReplyTransfer` without grant
on the paths with no timeout fault (l4v `do_reply_transfer_integrity_autarch`). The replier is the subject and holds the
Reply object (its label is the subject's, G2); every context write is justified by `(sc, schedBind, r)` (G5) and the
return of the context by `PolicyWf`'s G1 closure.

Link facts of the entry state (`RemoveHyp`): the Reply below the head is another Reply object, and the context's holder
points back to it. Grant is `AcIpcReplyGrant`. Not covered: the timeout-fault branch. No
[J]/[P]/[W] premises.
-/
import Fl4Proofs.P4.AcIpcRecv
import Fl4Proofs.P4.AcIpcBuf
import Fl4Proofs.P4.AcIpcTmoKeep
import Fl4Proofs.P4.AcIpcTmo2

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}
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
    {x : Unit × State Z} (h : x ∈ ((Fl4Spec.replyUnlinkSc sc r : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ (∃ s', x.2.kheap sc = some (.schedContext s' n) ∧ s'.scTcb = s.scTcb) ∧
      (∀ q t, σ.kheap q = some (.tcb t) → x.2.kheap q = some (.tcb t)) ∧
      (∀ ro, σ.kheap r = some (.reply ro) → ∃ ro', x.2.kheap r = some (.reply ro') ∧ ro'.replyTcb = ro.replyTcb) := by
  have hsubr : aag.objAbs r ∈ ({aag.subject} : Set L) := by rw [hown]; rfl
  unfold Fl4Spec.replyUnlinkSc at h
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
    {x : Unit × State Z} (h : x ∈ ((Fl4Spec.replyRemove p r : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∃ osc, ScBack aag (aag.objAbs p) tp.tcbSchedContext osc ∧
      x.2.kheap p = some (.tcb { tp with tcbState := .inactive, tcbSchedContext := osc }) := by
  have hsubr : aag.objAbs r ∈ ({aag.subject} : Set L) := by rw [hown]; rfl
  unfold Fl4Spec.replyRemove at h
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
  have fin : ∀ (σ1 : State Z) (osc : Option ObjRef), ScBack aag (aag.objAbs p) tp.tcbSchedContext osc →
      SendK aag σ0 p B σ1 →
      σ1.kheap p = some (.tcb { tp with tcbSchedContext := osc }) → ∀ y : Unit × State Z,
      y ∈ ((replyUnlinkTcb p r : SMonad Z Unit) σ1).1 →
      SendK aag σ0 p B y.2 ∧ ∃ osc, ScBack aag (aag.objAbs p) tp.tcbSchedContext osc ∧
        y.2.kheap p = some (.tcb { tp with tcbState := .inactive, tcbSchedContext := osc }) := by
    intro σ1 osc hsb k1 h1p y hy
    obtain ⟨ro, t1, hro, ht1, k2, f⟩ := k1.replyUnlink hm (fun _ => IntegrityAtomic.lrefl _ _ hsubr) hy
    rw [h1p] at ht1
    cases ht1
    exact ⟨k2, osc, hsb, f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)⟩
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
    exact fin σ tp.tcbSchedContext (Or.inl rfl) k htp x h7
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
      exact fin s6 tp.tcbSchedContext (Or.inl rfl) k6 htp6 x a8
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
      exact fin s7 (some sc) (Or.inr (Or.inr ⟨sc, rfl, hbp⟩)) k7 h7p x a8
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
          exact IntegrityAtomic.tcbScReclaim tf (aag.objAbs sc) ⟨aag.subject, rfl, hbs⟩
            (k.pas.objs _ _ _ (.tcbSc f sc ⟨tf, by simp [tcbOf, htf], htfsc⟩)))
        (fun e => absurd rfl e) hbs hbp (tk6 f tf htf) htp6 hfp a7
      exact fin s7 (some sc) (Or.inr (Or.inr ⟨sc, rfl, hbp⟩)) k7 h7p x a8

theorem getMrs_ro (t : ObjRef) (buf : Option ObjRef) (mi : MessageInfo) :
    IsRO (getMrs t buf mi : SMonad Z (List Message)) := by
  unfold getMrs
  refine roBind _ _ (h1 := inferInstance) (h2 := fun _ => roBind _ _ (h1 := roPure _) (h2 := fun _ => ?_))
  have key : ∀ (q : ObjRef) (l : List Nat), IsRO (NonDet.mapM (fun x => loadWordOffs q x) l : SMonad Z (List Word)) := by
    intro q l
    induction l with
    | nil => exact roPure _
    | cons a l ih =>
      exact roBind _ _ (h1 := inferInstance) (h2 := fun _ => roBind _ _ (h1 := ih) (h2 := fun _ => roPure _))
  cases buf with
  | none => exact roBind _ _ (h1 := roPure _) (h2 := fun _ => roPure _)
  | some q => exact roBind _ _ (h1 := key q _) (h2 := fun _ => roPure _)

/-- The subject's reply writes the caller's fault field: `PasRefined` and the deferred integrity are kept. -/
theorem SendK.clearFault (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {x : Unit × State Z}
    (h : x ∈ ((threadSet (fun tcb => { tcb with tcbFault := none }) p : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap p = some (.tcb t) ∧ SendK aag σ0 p B x.2 ∧ x.2.kheap p = some (.tcb { t with tcbFault := none }) := by
  obtain ⟨t, hk, e⟩ := threadSet_memT h
  have ex : x.2 = updHeap σ p (.tcb { t with tcbFault := none }) := by rw [e]
  refine ⟨t, hk, ?_, by rw [ex, updHeap_eq]⟩
  rw [ex]
  refine k.write hm hk trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => absurd rfl hq)
  exact PasRefined.of_tcbLink (p := p) (t := t) (t' := { t with tcbFault := none }) k.pas hk rfl rfl rfl rfl rfl rfl rfl
      (fun sc h => Or.inl h) (fun y hy => Or.inl hy) (fun _ _ _ _ => Or.inl rfl)

/-- Hypotheses of a reply by `sender` through its Reply object `r` to the caller `c` (entry TCB `tc`). -/
structure ReplyHyp (aag : PASX L) (sender r c : ObjRef) (tc : Tcb) (σ : State Z) : Prop where
  own : aag.objAbs sender = aag.subject
  rOwn : aag.objAbs r = aag.subject
  reply : (aag.subject, .reply, aag.objAbs c) ∈ aag.policy
  rcv : σ.kheap c = some (.tcb tc)
  link : ∃ ro, σ.kheap r = some (.reply ro) ∧ ro.replyTcb = some c
  remove : ∀ sc, scWithReply r σ = some sc → RemoveHyp σ r sc
  al : tc.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0
  nw : ∀ dev p R mt sz md, tc.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
    (vmReadOnly ⊆ R → dev = false) ∧ p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64

/-- **`doReplyTransfer`** without grant, with the timeout fault the caller may get. -/
theorem fl4DoReplyTransfer_noGrant_t (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {sender r c : ObjRef}
    {tc : Tcb} (H : ReplyHyp aag sender r c tc σ)
    (hT : TmoFacts σ tc tc.tcbFault)
    {x : Unit × State Z}
    (h : x ∈ ((doReplyTransfer sender r false : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  let B : Set ObjRef := {a | a ∈ authIpcBuffers σ c ∧ (aag.objAbs c, .write, aag.objAbs a) ∈ aag.policy}
  have k0 : SendK aag σ c B σ := SendK.start hp H.rcv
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
    have er : r' = r := (assert_memS a1).1
    have es3 : s3 = σ := (Prod.mk.inj (assert_memS a1).2).2
    rw [es3] at a2
    obtain ⟨⟨u2, s4⟩, a3, a4⟩ := bind_mem a2
    obtain ⟨k4, osc, hsb, h4c⟩ := k0.replyRemove hm H.rOwn H.reply H.rcv H.remove a3
    obtain ⟨⟨scOpt, s5⟩, a5, a6⟩ := bind_mem a4
    have e5 : s5 = s4 := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext c)).ro s4 _ a5
    rw [e5] at a6
    obtain ⟨⟨u3, s6⟩, a7, a8⟩ := bind_mem a6
    have f6 := (inferInstance : IsFC (ifSporadicCurScTestRefillUnblockCheck (Z := Z) scOpt)).fc _ _ a7
    have k6 := k4.fc hm f6
    have h6c := f6.keep_obj h4c (fun _ _ e => by cases e)
    have hE6 : EpIff σ s6 := (epOp_replyRemove c r σ _ a3).trans (EpIff.of_frameC f6)
    have hK6 : TcbKeep c σ s6 := (tkOp_replyRemove c r σ _ a3).trans (TcbKeep.of_frameC f6)
    obtain ⟨⟨fault, s7⟩, a9, a10⟩ := bind_mem a8
    obtain ⟨t7, ht7, e7⟩ := threadGet_memT a9
    rw [h6c] at ht7
    cases ht7
    have efault : fault = tc.tcbFault := (Prod.mk.inj e7).1
    have es7 : s7 = s6 := (Prod.mk.inj e7).2
    rw [es7] at a10
    -- schedule the caller; the timeout-fault branch is excluded
    have fin : ∀ (σ1 : State Z) (regs : UserRegs) (st : ThreadState), SendK aag σ c B σ1 → EpIff σ σ1 → TcbKeep c σ σ1 →
        σ1.kheap c = some (.tcb { tc with
          tcbArch := setRegs tc.tcbArch regs
          tcbState := st
          tcbFault := none
          tcbSchedContext := osc }) →
        (st = .running ∨ st = .inactive ∨ (tc.tcbFault ≠ none ∧ st = .restart)) → ∀ y : Unit × State Z,
        y ∈ ((getTcbObjRef Tcb.tcbSchedContext c >>= fun scOpt => getThreadState c >>= fun state =>
          NonDet.when (scOpt ≠ none ∧ runnable state) (NonDet.assertOpt scOpt >>= fun scPtr =>
            getSchedContext scPtr >>= fun sc => NonDet.gets (fun s : State Z => s.curTime) >>= fun curtime =>
            if refillReady curtime (refillHd sc) ∧ refillSufficient 0 (refillHd sc) then possibleSwitchTo c
            else NonDet.getsThe (getTcb c) >>= fun tcb =>
              if isEpCap tcb.tcbTimeoutHandler ∧ ¬(fault.elim false isTimeoutFault = true)
              then handleTimeout c (.timeout sc.scBadge) else postpone scPtr) : SMonad Z Unit) σ1).1 →
        Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
      intro σ1 regs st k1 hE hK h1c hst y hy
      have hrep : aag.hasAuthToLabel {aag.subject} .reply (aag.objAbs c) := ⟨aag.subject, rfl, H.reply⟩
      have closeG : ∀ (sf : State Z) (Tf : Tcb), SendK aag σ c B sf → sf.kheap c = some (.tcb Tf) →
          (∀ hw, objFpu hw (.tcb tc) = objFpu hw (.tcb Tf)) →
          IntegrityObj (IntegrityAtomic aag aag.mayActivate {aag.subject} (aag.objAbs c)) (some (.tcb tc))
            (some (.tcb Tf)) → Integrity aag σ sf ∧ PasRefined aag sf := by
        intro sf Tf kf hf hfpu hat
        refine ⟨?_, kf.pas⟩
        refine kf.hold.close hm H.rcv hf hfpu hat (fun a => ?_)
        by_cases ha : a ∈ B
        swap
        · exact .orefl (kf.mem a ha).symm
        by_cases hl : aag.objAbs c ∈ ({aag.subject} : Set L)
        · refine .write ⟨aag.subject, rfl, ?_⟩
          have es : aag.objAbs c = aag.subject := hl
          rw [← es]
          exact ha.2
        · exact .replyBuf c ⟨tc.tcbState, by unfold tcbStates tcbOf; rw [H.rcv]; rfl, by rw [hs]; trivial⟩ hrep ha.1 hl
      have close : ∀ sf : State Z, SendK aag σ c B sf → sf.kheap c = some (.tcb { tc with
            tcbArch := setRegs tc.tcbArch regs
            tcbState := st
            tcbFault := none
            tcbSchedContext := osc }) → Integrity aag σ sf ∧ PasRefined aag sf := by
        intro sf kf hf
        have hdir : directReply aag {aag.subject} (aag.objAbs c) tc :=
          ⟨Or.inl (by rw [hs]; trivial), hrep⟩
        exact closeG sf _ kf hf (fun _ => rfl)
          (Relation.ReflTransGen.single (IntegrityAtomic.tcbReply tc regs st osc hst hdir hsb))
      obtain ⟨⟨sco, b1⟩, c1, d1⟩ := bind_mem hy
      have eb1 : b1 = σ1 := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext c)).ro σ1 _ c1
      rw [eb1] at d1
      obtain ⟨⟨st', b2⟩, c2, d2⟩ := bind_mem d1
      have eb2 : b2 = σ1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbState c)).ro σ1 _ c2
      rw [eb2] at d2
      rcases when_memS d2 with ⟨_, d2⟩ | ⟨_, d2⟩
      swap
      · have e : y.2 = σ1 := (Prod.mk.inj d2).2
        rw [e]
        exact close σ1 k1 h1c
      obtain ⟨⟨scPtr, b3⟩, c3, d3⟩ := bind_mem d2
      have eb3 : b3 = σ1 := (inferInstance : IsRO (NonDet.assertOpt sco : SMonad Z ObjRef)).ro σ1 _ c3
      rw [eb3] at d3
      obtain ⟨⟨sc, b4⟩, c4, d4⟩ := bind_mem d3
      obtain ⟨_, _, eb4⟩ := getSchedContext_mem c4
      have eb4' : b4 = σ1 := eb4
      rw [eb4'] at d4
      obtain ⟨⟨curtime, b5⟩, c5, d5⟩ := bind_mem d4
      have eb5 : b5 = σ1 := (Prod.mk.inj (c5 : (curtime, b5) = (σ1.curTime, σ1))).2
      rw [eb5] at d5
      have fcase : ∀ f : SMonad Z Unit, FCOp f → y ∈ (f σ1).1 → Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
        intro f hf hy'
        have F := hf _ _ hy'
        exact close _ (k1.fc hm F) (F.keep_obj h1c (fun _ _ e => by cases e))
      split at d5
      · exact fcase _ IsFC.fc d5
      obtain ⟨⟨tcb, b6⟩, c6, d6⟩ := bind_mem d5
      obtain ⟨hg, eb6⟩ := getsThe_mem' c6
      simp only at hg eb6
      rw [eb6] at d6
      have htcb : tcb.tcbTimeoutHandler = tc.tcbTimeoutHandler := by
        have := getTcb_eq.mp hg
        rw [h1c] at this
        cases this
        rfl
      by_cases hcond : isEpCap tcb.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true)
      swap
      · rw [if_neg hcond] at d6
        exact fcase _ IsFC.fc d6
      rw [if_pos hcond] at d6
      rw [htcb, efault] at hcond
      have hnr : ∀ ep r0 pl, tc.tcbState ≠ .blockedOnReceive ep r0 pl := fun ep r0 pl e => by rw [hs] at e; cases e
      cases hth : tc.tcbTimeoutHandler with
      | endpointCap ref badge rights =>
        obtain ⟨hv, _⟩ := hT hcond
        have hcap : tc.tcbTimeoutHandler = .endpointCap ref badge rights := hth
        have hw : Rights.allowWrite ∈ rights := validFaultHandler_send hv hth
        have hcs : capsOfState σ (getTcbTimeoutHandlerPtr c) = some (.endpointCap ref badge rights) := by
          rw [capsOfState_timeout H.rcv, hcap]
        have edge : ∀ a, a ∈ capRightsToAuth rights true → (aag.objAbs c, a, aag.objAbs ref) ∈ aag.policy :=
          fun a ha => hp.objs _ _ _ (.caps (getTcbTimeoutHandlerPtr c) _ ref a hcs (by simp [objRefsAc, objRefs]) ha)
        by_cases hwait : ∃ dest q', σ1.kheap ref = some (.endpoint (.recvEP (dest :: q')))
        · obtain ⟨dest, q', hep⟩ := hwait
          have W := tmoWait_of hT hE hK H.rcv hnr hcond hcap hep
          exact fl4HandleTimeout_waiting hm k1 H.rcv h1c (regs := regs) (stX := st) (osc := osc) hsb rfl
            (by rw [hs]; exact trivial) rfl (ex := .timeout sc.scBadge) hcap hw edge hrep hep W d6
        · have hnw : ∀ dest q, σ1.kheap ref ≠ some (.endpoint (.recvEP (dest :: q))) := fun dest q e =>
            hwait ⟨dest, q, e⟩
          obtain ⟨pl, hpl, kT, hTc⟩ := fl4HandleTimeout_blocked hm k1 h1c (ex := .timeout sc.scBadge) hcap hw edge hrep hnw d6
          refine closeG y.2 _ kT hTc (fun _ => rfl) (Relation.ReflTransGen.single ?_)
          exact IntegrityAtomic.tcbTimeoutBlock tc (.timeout sc.scBadge) ref pl regs osc (by rw [hs]; trivial) hrep
            (edge .reset (Or.inl rfl)) hsb hpl
      | _ => rw [hth] at hcond; simp [isEpCap] at hcond
    cases hf : tc.tcbFault with
    | none =>
      rw [efault, hf] at a10
      dsimp only at a10
      obtain ⟨⟨u4, s8⟩, b1, b2⟩ := bind_mem a10
      have xf : ∃ σ1, FrameC s6 σ1 ∧ XferA c B σ1 s8 := by
        unfold doIpcTransfer at b1
        obtain ⟨⟨rbuf, c1⟩, d1, g1⟩ := bind_mem b1
        obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv k6.pas d1 h6c H.al (fun p R sz dev md mt => H.nw dev p R mt sz md)
        simp only at ea hbuf
        rw [ea] at g1
        have hauth : authIpcBuffers s6 c = authIpcBuffers σ c := by
          unfold authIpcBuffers tcbOf
          rw [h6c, H.rcv]
        have hB : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B := by
          intro b hb
          obtain ⟨w, sub, wr⟩ := hbuf b hb
          exact ⟨w, fun a ha => ⟨hauth ▸ sub ha, wr a ha⟩⟩
        obtain ⟨⟨sf, c2⟩, d2, g2⟩ := bind_mem g1
        have ec2 : c2 = s6 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault sender)).ro s6 _ d2
        rw [ec2] at g2
        cases sf with
        | none =>
          obtain ⟨⟨sbuf, c3⟩, d3, g3⟩ := bind_mem g2
          have ec3 : c3 = s6 := (lookupIpcBuffer_ro (Z := Z) false sender).ro s6 _ d3
          rw [ec3] at g3
          exact ⟨s6, FrameC.refl _, doNormalTransfer_noGrant hB g3⟩
        | some f => exact fl4DoFaultTransfer_xfer hB g2
      obtain ⟨σ1, f1, X⟩ := xf
      have k8 := (k6.fc hm f1).xfer hm X
      have d1c := f1.keep_obj h6c (fun _ _ e => by cases e)
      have d8 : ∃ regs, s8.kheap c = some (.tcb { tc with
          tcbArch := setRegs tc.tcbArch regs
          tcbState := .inactive
          tcbSchedContext := osc }) := by
        rcases X.heap with e | ⟨t, regs, ht, e⟩
        · exact ⟨tc.tcbArch.tcbContext.userRegs, by rw [e]; exact d1c⟩
        · rw [d1c] at ht
          cases ht
          exact ⟨regs, by rw [e, Function.update_self]⟩
      obtain ⟨regs, h8c⟩ := d8
      obtain ⟨⟨u5, s9⟩, b3, b4⟩ := bind_mem b2
      obtain ⟨t9, ht9, k9, f9⟩ := k8.setState hm (st := .running) rfl b3 (fun e => absurd rfl e)
      rw [h8c] at ht9
      cases ht9
      have h9c := f9.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)
      have hE9 : EpIff σ s9 := ((hE6.trans (EpIff.of_frameC f1)).trans (EpIff.of_xfer X)).trans
        (epOp_setThreadState c .running s8 _ b3)
      have hK9 : TcbKeep c σ s9 := ((hK6.trans (TcbKeep.of_frameC f1)).trans (TcbKeep.of_xfer X)).trans
        (tkOp_setThreadState_self c .running s8 _ b3)
      refine fin s9 regs .running k9 hE9 hK9 (h9c.trans ?_) (Or.inl rfl) x (by rw [efault, hf]; exact b4)
      rw [← hf]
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
      have X := fl4HandleFaultReply_xfer B b7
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
      refine fin s13 regs (if restart then .restart else .inactive) k13 hE13 hK13 h13c ?_ x
        (by rw [efault, hf]; exact b12)
      cases restart
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨by rw [hf]; simp, rfl⟩)
  | _ =>
    rw [hs] at h4
    dsimp only at h4
    exact same (Prod.mk.inj (pure_mem h4)).2

/-- **`doReplyTransfer`** without grant and with no timeout fault. -/
theorem fl4DoReplyTransfer_noGrant (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {sender r c : ObjRef}
    {tc : Tcb} (H : ReplyHyp aag sender r c tc σ)
    (hnt : ¬(isEpCap tc.tcbTimeoutHandler = true) ∨ tc.tcbFault.elim false isTimeoutFault = true)
    {x : Unit × State Z}
    (h : x ∈ ((doReplyTransfer sender r false : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  fl4DoReplyTransfer_noGrant_t hm hp H (TmoFacts.of_no hnt) h

end

end Fl4Proofs.P4

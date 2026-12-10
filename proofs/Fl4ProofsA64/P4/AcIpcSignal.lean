/-
P4 (DESIGN.md §9), S3a, AArch64: **receiving on a notification** (`completeSignal`, `receiveSignal`) keeps `Integrity`
and `PasRefined` (l4v `receive_signal_integrity_autarch`, `receive_signal_pas_refined`, plus MCS's `maybeDonateSc` /
`maybeReturnSc`). The thread is the subject's and holds `receive` on the notification; the donated or returned context's
`schedBind` edge comes from `PolicyWf`'s notification donation closure and the thread's own link. No premises.
-/
import Fl4ProofsA64.P4.AcIpcSendTop
import Fl4ProofsA64.P4.AcWake4

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- Close for the subject's own thread: no memory changed. -/
theorem SendK.close_own (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p ∅ σ) (hown : aag.objAbs p = aag.subject)
    {t0 t : Tcb} (h0 : σ0.kheap p = some (.tcb t0)) (ht : σ.kheap p = some (.tcb t))
    (hfpu : ∀ hw, objFpu hw (.tcb t0) = objFpu hw (.tcb t)) : Integrity aag σ0 σ :=
  k.hold.close hm h0 ht hfpu (Relation.ReflTransGen.single (.lrefl _ _ (by rw [hown]; rfl)))
    (fun a => .orefl (k.mem a (by simp)).symm)

/-- The subject's own thread state write, with the edges of the new state in the policy. -/
theorem SendK.setStateOwn (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) (hown : aag.objAbs p = aag.subject)
    {st : ThreadState} (hst : ∀ y ∈ tcbStToAuth st, (aag.objAbs p, y.2, aag.objAbs y.1) ∈ aag.policy)
    (hrr : ∀ ep r pl, st = .blockedOnReceive ep (some r) pl → aag.objAbs p = aag.objAbs r)
    {x : Unit × State Z} (h : x ∈ ((setThreadState p st : SMonad Z Unit) σ).1) :
    ∃ t, σ.kheap p = some (.tcb t) ∧ SendK aag σ0 p B x.2 ∧ x.2.kheap p = some (.tcb { t with tcbState := st }) := by
  unfold setThreadState at h
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨t, hk, e⟩ := threadSet_memT h1
  have es : s1 = updHeap σ p (.tcb { t with tcbState := st }) := (Prod.mk.inj e).2
  subst es
  have f := (inferInstance : IsFC (setThreadStateAct (Z := Z) p)).fc _ x h2
  refine ⟨t, hk, SendK.fc hm ?_ f, f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)⟩
  refine k.write hm hk trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => absurd rfl hq)
  exact PasRefined.of_tcbLink (p := p) (t := t) (t' := { t with tcbState := st }) k.pas hk rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (fun sc h => Or.inl h) (fun y hy => Or.inr (hst y hy)) (fun ep r pl e => Or.inr (hrr ep r pl e))

/-- A notification write by a subject with `receive` on it, keeping its context link. -/
theorem SendK.ntfnW (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {n : ObjRef} {v : Notification}
    (hrecv : (aag.subject, .receive, aag.objAbs n) ∈ aag.policy)
    (hsc : ∀ old, σ.kheap n = some (.notification old) → v.ntfnSc = old.ntfnSc)
    {x : Unit × State Z} (h : x ∈ ((setNotification n v : SMonad Z Unit) σ).1) :
    ∃ old, σ.kheap n = some (.notification old) ∧ SendK aag σ0 p B x.2 ∧ x.2 = updHeap σ n (.notification v) := by
  obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.notification h
  have ex2 : x.2 = updHeap σ n (.notification v) := by rw [ex]
  have hnp : n ≠ p := by
    intro e
    obtain ⟨t, ht⟩ := k.tcbp
    rw [← e, hold] at ht
    cases ht
  refine ⟨old, hold, ?_, ex2⟩
  rw [ex2]
  exact k.write hm hold trivial trivial (fun _ => rfl) rfl
    (k.pas.of_ntfnScUpd hold (fun sc h => Or.inl ((hsc old hold) ▸ h))) (fun e => absurd e hnp)
    (fun _ => IntegrityAtomic.ntfn old v .receive aag.subject (by simp) rfl hrecv)

/-- Donation of a context nobody holds to the subject's thread `p`. -/
theorem SendK.donateFree (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {sc : ObjRef} {s : SchedContext}
    {n : Nat} (hsc : σ.kheap sc = some (.schedContext s n)) (hfree : s.scTcb = none)
    (hbs : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy)
    (hbp : (aag.objAbs sc, .schedBind, aag.objAbs p) ∈ aag.policy)
    {tp : Tcb} (htp : σ.kheap p = some (.tcb tp))
    {x : Unit × State Z} (h : x ∈ ((schedContextDonate sc p : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ x.2.kheap p = some (.tcb { tp with tcbSchedContext := some sc }) := by
  unfold schedContextDonate at h
  obtain ⟨⟨fo, s0⟩, h1, h2⟩ := bind_mem h
  obtain ⟨s', n', hk', e⟩ := getScObjRef_mem h1
  have e1 : fo = s'.scTcb := (Prod.mk.inj e).1
  have e2 : s0 = σ := (Prod.mk.inj e).2
  rw [e2] at h2
  rw [hsc] at hk'
  cases hk'
  rw [hfree] at e1
  obtain ⟨⟨u, s1⟩, h3, h4⟩ := bind_mem h2
  have es1 : s1 = σ := by
    rcases when_memS h3 with ⟨c, _⟩ | ⟨_, h3⟩
    · exact absurd e1 c
    · exact (Prod.mk.inj h3).2
  rw [es1] at h4
  obtain ⟨⟨u5, s7⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨s3, n3, hk3, k7, e7⟩ := k.sc hm h5
    (fun _ _ _ t ht => by
      have : p = t := Option.some.inj ht
      exact Or.inr (this ▸ hbp))
    (fun _ _ _ r hr => Or.inl hr)
    (fun y m _ => IntegrityAtomic.scSubjectBound y m (some p) y.scYieldFrom y.scReplies aag.subject rfl hbs (Or.inl rfl))
  have hsp : p ≠ sc := by
    intro e'
    rw [e', hsc] at htp
    cases htp
  have htp7 : s7.kheap p = some (.tcb tp) := by
    rw [show s7 = _ from e7, updHeap_ne hsp]
    exact htp
  obtain ⟨tq, htq, k8, e8⟩ := k7.setSc hm h6 (fun c e => by cases e; exact hbp) (fun hq => absurd rfl hq)
  refine ⟨k8, ?_⟩
  have htq' : s7.kheap p = some (.tcb tq) := htq
  rw [htp7] at htq'
  cases htq'
  rw [e8, updHeap_eq]

/-- **`maybeDonateSc`** to the subject's thread from a notification it may receive on. -/
theorem SendK.maybeDonate (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {n : ObjRef}
    (hown : aag.objAbs p = aag.subject) (hrecv : (aag.subject, .receive, aag.objAbs n) ∈ aag.policy)
    {tp : Tcb} (htp : σ.kheap p = some (.tcb tp))
    {x : Unit × State Z} (h : x ∈ ((maybeDonateSc p n : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∃ osc, x.2.kheap p = some (.tcb { tp with tcbSchedContext := osc }) := by
  unfold maybeDonateSc at h
  obtain ⟨⟨scOpt, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨t1, ht1, e1⟩ := getTcbObjRef_mem h1
  have es1 : s1 = σ := (Prod.mk.inj e1).2
  rw [es1] at h2
  have same : ∀ y : Unit × State Z, y = ((), σ) →
      SendK aag σ0 p B y.2 ∧ ∃ osc, y.2.kheap p = some (.tcb { tp with tcbSchedContext := osc }) := by
    intro y e
    rw [e]
    exact ⟨k, tp.tcbSchedContext, htp⟩
  rcases when_memS h2 with ⟨_, h2⟩ | ⟨_, h2⟩
  swap
  · exact same x h2
  obtain ⟨⟨nsc, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨nt, hnt, e3⟩ := getNtfnObjRef_mem h3
  have ensc : nsc = nt.ntfnSc := (Prod.mk.inj e3).1
  have es2 : s2 = σ := (Prod.mk.inj e3).2
  rw [es2] at h4
  cases hs : nsc with
  | none =>
    rw [hs] at h4
    exact same x h4
  | some sc =>
    rw [hs] at h4
    change x ∈ ((getScObjRef SchedContext.scTcb sc >>= fun scTcb =>
      NonDet.when (scTcb = none) (schedContextDonate sc p >>= fun _ => schedContextResume sc) : SMonad Z Unit) σ).1 at h4
    obtain ⟨⟨st, s3⟩, a1, a2⟩ := bind_mem h4
    obtain ⟨s, m, hsc, e5⟩ := getScObjRef_mem a1
    have est : st = s.scTcb := (Prod.mk.inj e5).1
    have es3 : s3 = σ := (Prod.mk.inj e5).2
    rw [es3] at a2
    rcases when_memS a2 with ⟨hfree, a2⟩ | ⟨_, a2⟩
    swap
    · exact same x a2
    obtain ⟨⟨u, s4⟩, b1, b2⟩ := bind_mem a2
    have hlink : (aag.objAbs n, .sigDonate, aag.objAbs sc) ∈ aag.policy :=
      k.pas.objs _ _ _ (.ntfnSc n sc ⟨nt, hnt, ensc.symm.trans hs⟩)
    have hbs : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy := PolicyWf.donate k.pas.wf hrecv hlink
    obtain ⟨k4, hp4⟩ := k.donateFree hm hsc (est.symm.trans hfree) hbs (by rw [hown]; exact hbs) htp b1
    have f := (inferInstance : IsFC (schedContextResume (Z := Z) sc)).fc _ _ b2
    exact ⟨k4.fc hm f, some sc, f.keep_obj hp4 (fun _ _ e => by cases e)⟩

/-- Receiving an active notification: the badge, the notification idle, and a bound context donated. -/
theorem activeNtfn_k (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p ∅ σ) {n : ObjRef} {nt : Notification}
    (hown : aag.objAbs p = aag.subject) (hrecv : (aag.subject, .receive, aag.objAbs n) ∈ aag.policy)
    (hnt : σ.kheap n = some (.notification nt)) {tp : Tcb} (htp : σ.kheap p = some (.tcb tp)) {badge : Word}
    {f : SMonad Z Unit} (hf : FCOp f)
    {x : Unit × State Z} (h : x ∈ ((asUser p (setRegister badge_register badge) >>= fun _ =>
      setNotification n (ntfnObjUpdate (fun _ => .idleNtfn) nt) >>= fun _ =>
      maybeDonateSc p n >>= fun _ => f : SMonad Z Unit) σ).1) :
    SendK aag σ0 p ∅ x.2 ∧ ∃ regs osc, x.2.kheap p =
      some (.tcb { tp with tcbArch := setRegs tp.tcbArch regs, tcbSchedContext := osc }) := by
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  have X := asUser_setRegister_xfer p (∅ : Set ObjRef) h1
  have k1 := k.xfer hm X
  have d1 : ∃ regs, s1.kheap p = some (.tcb { tp with tcbArch := setRegs tp.tcbArch regs }) := by
    rcases X.heap with e | ⟨t, regs, ht, e⟩
    · exact ⟨tp.tcbArch.tcbContext.userRegs, by rw [show s1.kheap = σ.kheap from e]; exact htp⟩
    · rw [htp] at ht
      cases ht
      exact ⟨regs, by rw [show s1.kheap = _ from e, Function.update_self]⟩
  obtain ⟨regs, hp1⟩ := d1
  have hnp : n ≠ p := by intro e; rw [e, htp] at hnt; cases hnt
  have hnt1 : s1.kheap n = some (.notification nt) := by
    rcases X.heap with e | ⟨t, r, _, e⟩
    · rw [show s1.kheap = σ.kheap from e]; exact hnt
    · rw [show s1.kheap = _ from e, Function.update_of_ne hnp]; exact hnt
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨old, hold, k2, e2⟩ := k1.ntfnW hm hrecv
    (fun old ho => by rw [hnt1] at ho; cases ho; rfl) h3
  have hp2 : s2.kheap p = some (.tcb { tp with tcbArch := setRegs tp.tcbArch regs }) := by
    rw [show s2 = _ from e2, updHeap_ne (Ne.symm hnp)]
    exact hp1
  obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
  obtain ⟨k3, osc, hp3⟩ := k2.maybeDonate hm hown hrecv hp2 h5
  have f6 := hf _ _ h6
  exact ⟨k3.fc hm f6, regs, osc, f6.keep_obj hp3 (fun _ _ e => by cases e)⟩

/-- **`completeSignal`**. -/
theorem completeSignal_integrity (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {n t : ObjRef}
    (hown : aag.objAbs t = aag.subject) (hrecv : (aag.subject, .receive, aag.objAbs n) ∈ aag.policy)
    {tp : Tcb} (htp : σ.kheap t = some (.tcb tp)) {x : Unit × State Z}
    (h : x ∈ ((completeSignal n t : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold completeSignal at h
  obtain ⟨⟨nt, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨hnt, es⟩ := getSimpleKo_val KernelObject.notification h1
  simp only at hnt es
  rw [es] at h2
  cases ho : nt.ntfnObj with
  | activeNtfn badge =>
    rw [ho] at h2
    dsimp only at h2
    have k0 : SendK aag σ t ∅ σ := SendK.start hp htp
    obtain ⟨k, regs, osc, hf⟩ := activeNtfn_k (badge := badge) hm k0 hown hrecv hnt htp
      (f := getTcbObjRef Tcb.tcbSchedContext t >>= fun scOpt => NonDet.maybeM (fun scp => do
        let sc ← getSchedContext scp
        NonDet.when sc.scSporadic <| do
          let ntfnScp ← getNtfnObjRef Notification.ntfnSc n
          let curScPtr ← NonDet.gets fun s : State Z => s.curSc
          NonDet.when (scOpt = ntfnScp ∧ scp ≠ curScPtr) <| refillUnblockCheck scp) scOpt)
      (by
        refine FCOp.bind IsFC.fc fun scOpt => ?_
        cases scOpt with
        | none => exact FCOp.pure ()
        | some scp =>
          show FCOp (getSchedContext scp >>= fun sc => NonDet.when sc.scSporadic
            (getNtfnObjRef Notification.ntfnSc n >>= fun ntfnScp =>
              NonDet.gets (fun s : State Z => s.curSc) >>= fun curScPtr =>
              NonDet.when (some scp = ntfnScp ∧ scp ≠ curScPtr) (refillUnblockCheck scp)))
          refine FCOp.bind IsFC.fc fun sc => ?_
          unfold NonDet.when
          split
          · refine FCOp.bind (fun σ y hy => ?_) fun a => FCOp.bind IsFC.fc fun b => ?_
            · obtain ⟨_, _, e⟩ := getNtfnObjRef_mem hy
              rw [(Prod.mk.inj e).2]
              exact FrameC.refl _
            · split
              · exact IsFC.fc
              · exact FCOp.pure ()
          · exact FCOp.pure ()) h2
    exact ⟨k.close_own hm hown htp hf (fun _ => rfl), k.pas⟩
  | _ =>
    rw [ho] at h2
    exact absurd h2 (by simp [NonDet.fail])

/-- **`maybeReturnSc`**: the subject's thread gives back the notification's context. -/
theorem SendK.maybeReturn (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {n : ObjRef}
    (hown : aag.objAbs p = aag.subject) {tp : Tcb} (htp : σ.kheap p = some (.tcb tp))
    {x : Unit × State Z} (h : x ∈ ((maybeReturnSc n p : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∃ osc, x.2.kheap p = some (.tcb { tp with tcbSchedContext := osc }) := by
  unfold maybeReturnSc at h
  obtain ⟨⟨nsc, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨nt, hnt, e1⟩ := getNtfnObjRef_mem h1
  have es1 : s1 = σ := (Prod.mk.inj e1).2
  rw [es1] at h2
  obtain ⟨⟨tsc, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := getTcbObjRef_mem h3
  rw [htp] at ht3
  cases ht3
  have etsc : tsc = tp.tcbSchedContext := (Prod.mk.inj e3).1
  have es2 : s2 = σ := (Prod.mk.inj e3).2
  rw [es2] at h4
  rcases when_memS h4 with ⟨⟨heq, hne⟩, h4⟩ | ⟨_, h4⟩
  swap
  · rw [h4]
    exact ⟨k, tp.tcbSchedContext, htp⟩
  obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨⟨scp, s3⟩, a1, a2⟩ := bind_mem h4
  rw [hsc] at a1
  have a1' : (scp, s3) = (sc, σ) := a1
  have escp : scp = sc := (Prod.mk.inj a1').1
  have es3 : s3 = σ := (Prod.mk.inj a1').2
  rw [escp, es3] at a2
  have htsc : tp.tcbSchedContext = some sc := etsc.symm.trans (heq.symm.trans hsc)
  have hbs : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy := by
    rw [← hown]
    exact k.pas.objs _ _ _ (.tcbSc p sc ⟨tp, by unfold tcbOf; rw [htp], htsc⟩)
  obtain ⟨⟨u1, s4⟩, b1, b2⟩ := bind_mem a2
  obtain ⟨tq, htq, k4, e4⟩ := k.setSc hm b1 (fun _ e => by cases e) (fun hq => absurd rfl hq)
  rw [htp] at htq
  cases htq
  have hp4 : s4.kheap p = some (.tcb { tp with tcbSchedContext := none }) := by
    rw [show s4 = _ from e4, updHeap_eq]
  obtain ⟨⟨u2, s5⟩, c1, c2⟩ := bind_mem b2
  obtain ⟨s, m, hk, k5, e5⟩ := k4.sc hm c1 (fun _ _ _ t ht => by cases ht) (fun _ _ _ r hr => Or.inl hr)
    (fun y m _ => IntegrityAtomic.scSubjectBound y m none y.scYieldFrom y.scReplies aag.subject rfl hbs (Or.inl rfl))
  have hps : p ≠ sc := by
    intro e
    rw [← e, hp4] at hk
    cases hk
  have hp5 : s5.kheap p = some (.tcb { tp with tcbSchedContext := none }) := by
    rw [show s5 = _ from e5, updHeap_ne hps]
    exact hp4
  obtain ⟨⟨ct, s6⟩, d1, d2⟩ := bind_mem c2
  have es6 : s6 = s5 := (Prod.mk.inj (d1 : (ct, s6) = (s5.curThread, s5))).2
  rw [es6] at d2
  rcases when_memS d2 with ⟨_, d2⟩ | ⟨_, d2⟩
  · have f := (inferInstance : IsFC (rescheduleRequired (Z := Z))).fc _ _ d2
    exact ⟨k5.fc hm f, none, f.keep_obj hp5 (fun _ _ e => by cases e)⟩
  · rw [d2]
    exact ⟨k5, none, hp5⟩

/-- **`receiveSignal`**, blocking or not, with or without a pending badge. -/
theorem receiveSignal_integrity (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {n t : ObjRef} {badge : Badge}
    {R : CapRights} {blocking : Bool} (hown : aag.objAbs t = aag.subject)
    (hrecv : (aag.subject, .receive, aag.objAbs n) ∈ aag.policy)
    {tp : Tcb} (htp : σ.kheap t = some (.tcb tp)) {x : Unit × State Z}
    (h : x ∈ ((receiveSignal t (.notificationCap n badge R) blocking : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold receiveSignal at h
  dsimp only at h
  have h' : x ∈ ((getNotification n >>= fun ntfn => match ntfn.ntfnObj with
      | .activeNtfn badge => do
        asUser t <| setRegister badge_register badge
        setNotification n <| ntfnObjUpdate (fun _ => .idleNtfn) ntfn
        maybeDonateSc t n
        let scPtr ← getTcbObjRef Tcb.tcbSchedContext t
        ifSporadicCurScTestRefillUnblockCheck scPtr
      | _ => receiveSignalBlocked t n blocking : SMonad Z Unit) σ).1 := by
    first
      | exact h
      | (obtain ⟨y, hy, h'⟩ := bind_mem h
         have e := pure_mem hy
         subst e
         exact h')
  obtain ⟨⟨nt, s1⟩, h1, h2⟩ := bind_mem h'
  obtain ⟨hnt, es⟩ := getSimpleKo_val KernelObject.notification h1
  simp only at hnt es
  rw [es] at h2
  have k0 : SendK aag σ t ∅ σ := SendK.start hp htp
  have blocked : x ∈ ((receiveSignalBlocked t n blocking : SMonad Z Unit) σ).1 →
      Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
    intro hb
    unfold receiveSignalBlocked at hb
    cases blocking with
    | false =>
      rw [if_neg (by simp)] at hb
      unfold doNbrecvFailedTransfer at hb
      obtain ⟨⟨u, s2⟩, a1, a2⟩ := bind_mem hb
      have X := asUser_setRegister_xfer t (∅ : Set ObjRef) a1
      have e2 : x.2 = s2 := (Prod.mk.inj (pure_mem a2)).2
      have k1 := k0.xfer hm X
      have d1 : ∃ regs, s2.kheap t = some (.tcb { tp with tcbArch := setRegs tp.tcbArch regs }) := by
        rcases X.heap with e | ⟨t', regs, ht, e⟩
        · exact ⟨tp.tcbArch.tcbContext.userRegs, by rw [show s2.kheap = σ.kheap from e]; exact htp⟩
        · rw [htp] at ht
          cases ht
          exact ⟨regs, by rw [show s2.kheap = _ from e, Function.update_self]⟩
      obtain ⟨regs, hp1⟩ := d1
      rw [e2]
      exact ⟨k1.close_own hm hown htp hp1 (fun _ => rfl), k1.pas⟩
    | true =>
      rw [if_pos rfl] at hb
      obtain ⟨⟨u, s2⟩, a1, a2⟩ := bind_mem hb
      obtain ⟨t1, ht1, k1, hp1⟩ := k0.setStateOwn hm hown (st := .blockedOnNotification n)
        (fun y hy => by
          have e : y = (n, .receive) := hy
          rw [e, hown]
          exact hrecv)
        (fun _ _ _ e => by cases e) a1
      rw [htp] at ht1
      cases ht1
      obtain ⟨⟨u2, s3⟩, b1, b2⟩ := bind_mem a2
      have ap : SendK aag σ t ∅ s3 ∧ s3.kheap t = some (.tcb { tp with tcbState := .blockedOnNotification n }) := by
        unfold tcbNtfnAppend at b1
        obtain ⟨⟨nt2, s4⟩, c1, c2⟩ := bind_mem b1
        obtain ⟨hnt2, e4⟩ := getSimpleKo_val KernelObject.notification c1
        simp only at hnt2 e4
        rw [e4] at c2
        obtain ⟨⟨qs, s5⟩, c3, c4⟩ := bind_mem c2
        have e5 : s5 = s2 := (Prod.mk.inj (pure_mem c3)).2
        rw [e5] at c4
        obtain ⟨⟨qs', s6⟩, c5, c6⟩ := bind_mem c4
        have f := (inferInstance : IsFC (tcbAppend (Z := Z) t qs)).fc _ _ c5
        have k2 := k1.fc hm f
        have hp2 := f.keep_obj hp1 (fun _ _ e => by cases e)
        have hnt6 := f.keep_obj hnt2 (fun _ _ e => by cases e)
        obtain ⟨old, hold, k3, e7⟩ := k2.ntfnW hm hrecv
          (fun old ho => by rw [hnt6] at ho; cases ho; rfl) c6
        have htn : t ≠ n := by intro e; rw [← e, hp2] at hnt6; cases hnt6
        refine ⟨k3, ?_⟩
        rw [show s3 = _ from e7, updHeap_ne htn]
        exact hp2
      obtain ⟨k3, hp3⟩ := ap
      obtain ⟨k4, osc, hp4⟩ := k3.maybeReturn hm hown hp3 b2
      exact ⟨k4.close_own hm hown htp hp4 (fun _ => rfl), k4.pas⟩
  cases ho : nt.ntfnObj with
  | activeNtfn b =>
    rw [ho] at h2
    dsimp only at h2
    obtain ⟨k, regs, osc, hf⟩ := activeNtfn_k (badge := b) hm k0 hown hrecv hnt htp
      (f := getTcbObjRef Tcb.tcbSchedContext t >>= fun scPtr => ifSporadicCurScTestRefillUnblockCheck scPtr)
      (FCOp.bind IsFC.fc fun _ => IsFC.fc) h2
    exact ⟨k.close_own hm hown htp hf (fun _ => rfl), k.pas⟩
  | idleNtfn =>
    rw [ho] at h2
    exact blocked h2
  | waitingNtfn q =>
    rw [ho] at h2
    exact blocked h2

end

end Fl4ProofsA64.P4

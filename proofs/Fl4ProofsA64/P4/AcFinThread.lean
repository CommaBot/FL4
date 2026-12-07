/-
P4 (DESIGN.md §9), S2f, AArch64: **the thread-cap arm's pieces for a thread of the subject**: `cancelIpc` in the three
endpoint / notification states (the queue write is under the thread's own `receive` / `syncSend` edge,
`StateObjsToPolicy.threadSt`; a reserved Reply object has the thread's label, G2), the yield cancel of `suspend`
(`schedContextCancelYieldTo`: the context's `schedBind` to the subject is delta 5's `scYieldFrom` edge, the link is
`Links.yl`), and `suspend`'s remaining steps. No premise beyond `aag.mayEditReadyQueues`.
-/
import Fl4ProofsA64.P4.AcFinScFin
import Fl4ProofsA64.P4.AcFinReplyArm
import Fl4ProofsA64.P4.AcTcbFpu
import Fl4ProofsA64.P4.AcFinIrqArm
import Fl4ProofsA64.P4.AcTcbPrio

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- **`tcbNtfnDequeue`** under the thread's own `receive` edge to the notification. -/
theorem tcbNtfnDequeue_pik {t n : ObjRef} (hauth : (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy) :
    PIK aag (tcbNtfnDequeue t n : SMonad Unit Unit) := by
  intro σ hp x hx
  unfold tcbNtfnDequeue at hx
  obtain ⟨⟨y, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, -, e1⟩ := setNotification_mem d5
  subst e1
  exact ⟨Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single
      (.ntfn y _ .receive aag.subject (by simp) rfl hauth)), hp.of_shrink hk (new := .notification _) (Or.inl rfl),
    tcbStates_upd_nonTcb hk (fun _ => by simp) (fun _ => by simp)⟩

/-- **`blockedCancelIpc`** of a thread of the subject blocked on an endpoint: the dequeue is under the thread's own edge
to the endpoint, a reserved Reply has the thread's label. -/
theorem blockedCancelIpc_own_fin {σ : State Unit} {t ep : ObjRef} {st : ThreadState} {rr : Option ObjRef} {a : Auth}
    {x : Unit × State Unit} (hp : PasRefined aag σ) (hown : aag.objAbs t = aag.subject) (hb : epBlocked st = some ep)
    (ha : a ∈ ({.receive, .syncSend, .reset} : Set Auth)) (hauth : (aag.subject, a, aag.objAbs ep) ∈ aag.policy)
    (hr : ∀ r, rr = some r → aag.objAbs r = aag.subject)
    (h : x ∈ ((blockedCancelIpc st t rr : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have hrep : (aag.subject, Auth.reply, aag.objAbs t) ∈ aag.policy := by rw [hown]; exact hp.wf.2.1 _
  unfold blockedCancelIpc getBlockingObject at h
  obtain ⟨⟨epp, s3⟩, h5, h6⟩ := bind_mem h
  have e5 : epp = ep ∧ s3 = σ := by
    have := assertOpt_spec h5
    rw [hb] at this
    exact ⟨(Option.some.inj this.1).symm, this.2⟩
  rw [e5.2, e5.1] at h6
  obtain ⟨⟨u3, s4⟩, h7, h8⟩ := bind_mem h6
  obtain ⟨I2, P2, -⟩ := tcbEpDequeue_pik (t := t) (ep := ep) ha hauth σ hp _ h7
  dsimp only at h8
  cases rr with
  | none =>
    obtain ⟨I4, P4⟩ := setInactive_owned_fin P2 hown h8
    exact ⟨Integrity.trans I2 I4, P4⟩
  | some r =>
    obtain ⟨⟨u4, s5⟩, h9, h10⟩ := bind_mem h8
    obtain ⟨I3, P3⟩ := replyUnlinkTcb_fin P2 (hr r rfl) hrep (Or.inr hown) h9
    obtain ⟨I4, P4⟩ := setInactive_owned_fin P3 hown h10
    exact ⟨Integrity.trans I2 (Integrity.trans I3 I4), P4⟩

/-- **`cancelIpc`** of a thread of the subject that is not blocked on a Reply object. -/
theorem cancelIpc_own_fin {σ : State Unit} {t : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (hnr : ∀ r, tcbStates σ t ≠ some (.blockedOnReply r))
    (h : x ∈ ((cancelIpc t : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold cancelIpc at h
  obtain ⟨⟨st, s1⟩, h1, h2⟩ := bind_mem h
  unfold getThreadState at h1
  obtain ⟨tc, htc, e1⟩ := threadGet_memF h1
  have es : st = tc.tcbState ∧ s1 = σ := ⟨(Prod.mk.inj e1).1, (Prod.mk.inj e1).2⟩
  rw [es.2, es.1] at h2
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨I1, P1, T1⟩ := threadSetOwned_pik (f := fun tcb => { tcb with tcbFault := none }) hown
    (fun x => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) σ hp _ h3
  dsimp only at h4
  have hst : tcbStates σ t = some tc.tcbState := by simp [tcbStates, tcbOf, htc]
  have hts : (aag.subject, Auth.reply, aag.objAbs t) ∈ aag.policy := by rw [hown]; exact hp.wf.2.1 _
  revert h4
  cases hs : tc.tcbState with
  | blockedOnSend ep pl =>
    intro h4
    have hauth : (aag.subject, Auth.syncSend, aag.objAbs ep) ∈ aag.policy := by
      have := hp.objs _ _ _ (.threadSt t ep (.blockedOnSend ep pl) .syncSend (hst.trans (by rw [hs])) (by simp [tcbStToAuth]))
      rwa [hown] at this
    obtain ⟨I, P⟩ := blockedCancelIpc_own_fin (a := .syncSend) (rr := none) P1 hown (by simp [epBlocked]) (by simp) hauth
      (fun r h => by cases h) h4
    exact ⟨Integrity.trans I1 I, P⟩
  | blockedOnReceive ep rr pl =>
    intro h4
    have hauth : (aag.subject, Auth.receive, aag.objAbs ep) ∈ aag.policy := by
      have := hp.objs _ _ _ (.threadSt t ep (.blockedOnReceive ep rr pl) .receive (hst.trans (by rw [hs]))
        (by simp [tcbStToAuth]))
      rwa [hown] at this
    obtain ⟨I, P⟩ := blockedCancelIpc_own_fin (a := .receive) (rr := rr) P1 hown (by simp [epBlocked]) (by simp) hauth
      (fun r hr => by
        subst hr
        rw [← hown]; exact (hp.recvReplyLabel t tc ep r pl htc hs).symm) h4
    exact ⟨Integrity.trans I1 I, P⟩
  | blockedOnNotification n =>
    intro h4
    have hauth : (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy := by
      have := hp.objs _ _ _ (.threadSt t n (.blockedOnNotification n) .receive (hst.trans (by rw [hs]))
        (by simp [tcbStToAuth]))
      rwa [hown] at this
    unfold cancelSignal at h4
    obtain ⟨⟨u3, s3⟩, h5, h6⟩ := bind_mem h4
    obtain ⟨I2, P2, -⟩ := tcbNtfnDequeue_pik hauth s2 P1 _ h5
    obtain ⟨I3, P3⟩ := setInactive_owned_fin P2 hown h6
    exact ⟨Integrity.trans I1 (Integrity.trans I2 I3), P3⟩
  | blockedOnReply r => exact fun _ => (hnr r (hst.trans (by rw [hs]))).elim
  | _ =>
    intro h4
    have e : x = ((), s2) := h4
    rw [e]; exact ⟨I1, P1⟩

/-- **`schedContextCancelYieldTo`** of a thread of the subject: the context it yielded to names it back (`Links.yl`), and
has `schedBind` to it (delta 5's `scYieldFrom` edge), so it has `schedBind` to the subject. -/
theorem cancelYieldTo_own_fin {σ : State Unit} {t : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (hl : YL σ)
    (h : x ∈ ((schedContextCancelYieldTo t : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold Fl4SpecA64.schedContextCancelYieldTo getTcbObjRef setScObjRef setTcbObjRef at h
  obtain ⟨⟨o, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨tc, htc, e⟩ := threadGet_memF h1
  have eo : o = tc.tcbYieldTo := (Prod.mk.inj e).1
  have es : s1 = σ := (Prod.mk.inj e).2
  rw [es, eo] at h2
  cases hyt : tc.tcbYieldTo with
  | none =>
    rw [hyt] at h2
    have e2 : x = ((), σ) := h2
    rw [e2]; exact ⟨Integrity.refl _ _, hp⟩
  | some sc =>
    rw [hyt] at h2
    obtain ⟨⟨u, s2⟩, w1, w2⟩ := bind_mem h2
    obtain ⟨y0, k0, hy0, hys0⟩ := hl.yBwd t tc sc htc hyt
    have hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy := by
      have := hp.objs _ _ _ (.scYieldFrom sc t ⟨y0, k0, hy0, hys0⟩)
      rwa [hown] at this
    obtain ⟨y, k, hk, e1⟩ := updateSchedContext_mem w1
    have e1' : s2 = updHeap σ sc (.schedContext (scYieldFromUpdate (fun _ => none) y) k) := (Prod.mk.inj e1).2
    obtain ⟨I1, P1⟩ : Integrity aag σ s2 ∧ PasRefined aag s2 := by
      rw [e1']
      exact ⟨Integrity.of_scUpd σ sc y _ k hk (IntegrityAtomic.scSubjectBound y k y.scTcb none y.scReplies aag.subject
        rfl hbs (Or.inr rfl)), hp.of_scPol hk (Or.inl rfl) (fun r h => h) (Or.inr rfl)⟩
    obtain ⟨I2, P2, -⟩ := threadSetOwned_pik (f := tcbYieldToUpdate fun _ => none) hown
      (fun x => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) s2 P1 _ w2
    exact ⟨Integrity.trans I1 I2, P2⟩

/-- **`unbindFromSc`** of a thread of the subject: the context it is bound to has `schedBind` to it (`tcbSc`, so to the
subject), and so does the context's yielder. -/
theorem unbindFromSc_own_fin (hm : aag.mayEditReadyQueues) {σ : State Unit} {t : ObjRef} {x : Unit × State Unit}
    (hp : PasRefined aag σ) (hown : aag.objAbs t = aag.subject) (hl : Links σ)
    (h : x ∈ ((unbindFromSc t : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold Fl4SpecA64.unbindFromSc getTcbObjRef at h
  obtain ⟨⟨o, s1⟩, h1, h2⟩ := bind_mem h
  obtain ⟨tc, htc, e⟩ := threadGet_memF h1
  have eo : o = tc.tcbSchedContext := (Prod.mk.inj e).1
  have es : s1 = σ := (Prod.mk.inj e).2
  rw [es, eo] at h2
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  cases hsc : tc.tcbSchedContext with
  | none =>
    rw [hsc] at h3 h4
    have e3 : (u2, s2) = ((), σ) := h3
    have e4 : x = ((), s2) := h4
    rw [e4, (Prod.mk.inj e3).2]; exact ⟨Integrity.refl _ _, hp⟩
  | some sc =>
    rw [hsc] at h3 h4
    have hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy := by
      have := hp.objs _ _ _ (.tcbSc t sc ⟨tc, by simp [tcbOf, htc], hsc⟩)
      rwa [hown] at this
    obtain ⟨I1, P1⟩ := schedContextUnbindTcb_bound_fin hm hp hbs h3
    have L2 : Links s2 := hl.of_KL (KL.ofKB (KB.schedContextUnbindTcb schedKeepB sc)) h3
    obtain ⟨I2, P2⟩ := schedContextUnbindYieldFrom_fin hm P1 hbs (fun y k t' hy hs => L2.yl.yFwd sc y k t' hy hs) h4
    exact ⟨Integrity.trans I1 I2, P2⟩

theorem schedLeaf_fin (hm : aag.mayEditReadyQueues) {m : SMonad Unit Unit} [IsFC m] {σ : State Unit}
    (hp : PasRefined aag σ) {x : Unit × State Unit} (h : x ∈ (m σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨I, P, -, -⟩ := schedLeaf_of_fc hm m σ hp x h
  exact ⟨I, P⟩

/-- **`suspend`** of a thread of the subject, given its `cancelIpc` (`cancelIpc_own_fin`, or the Reply case). -/
theorem suspend_own_fin (hm : aag.mayEditReadyQueues) {σ : State Unit} {t : ObjRef} {x : Unit × State Unit}
    (hp : PasRefined aag σ) (hown : aag.objAbs t = aag.subject) (hl : Links σ)
    (hci : ∀ y ∈ ((cancelIpc t : SMonad Unit Unit) σ).1, Integrity aag σ y.2 ∧ PasRefined aag y.2)
    (h : x ∈ ((suspend t : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold Fl4SpecA64.suspend at h
  obtain ⟨⟨u1, s1⟩, w1, g1⟩ := bind_mem h
  obtain ⟨I1, P1⟩ := hci _ w1
  have L1 : Links s1 := hl.of_KL (KL.cancelIpc t) w1
  obtain ⟨⟨st, s2⟩, w2, g2⟩ := bind_mem g1
  have es2 : s2 = s1 := by
    unfold getThreadState at w2
    obtain ⟨tc, -, e⟩ := threadGet_memF w2
    exact (Prod.mk.inj e).2
  rw [es2] at g2
  obtain ⟨⟨u3, s3⟩, w3, g3⟩ := bind_mem g2
  unfold updateRestartPc at w3
  obtain ⟨I3, P3⟩ : Integrity aag s1 s3 ∧ PasRefined aag s3 := by
    rcases when_mem w3 with w | w
    · exact asUser_owned P1 hown w
    · rw [(Prod.mk.inj w).2]; exact ⟨Integrity.refl _ _, P1⟩
  have L3 : Links s3 := L1.of_KL (KL.ofKB (KB.when (KB.asUser _ _))) w3
  obtain ⟨⟨u4, s4⟩, w4, g4⟩ := bind_mem g3
  obtain ⟨I4, P4⟩ := schedLeaf_fin hm P3 w4
  have L4 : Links s4 := L3.of_KL (KL.ofKB (KB.tcbSchedAction _ _)) w4
  obtain ⟨⟨u5, s5⟩, w5, g5⟩ := bind_mem g4
  obtain ⟨I5, P5⟩ := schedLeaf_fin hm P4 w5
  have L5 : Links s5 := L4.of_KL (KL.ofKB (KB.tcbReleaseRemove _)) w5
  obtain ⟨⟨u6, s6⟩, w6, g6⟩ := bind_mem g5
  obtain ⟨I6, P6⟩ := cancelYieldTo_own_fin P5 hown L5.yl w6
  obtain ⟨I7, P7⟩ := setInactive_owned_fin P6 hown g6
  exact ⟨Integrity.trans I1 (Integrity.trans I3 (Integrity.trans I4 (Integrity.trans I5 (Integrity.trans I6 I7)))), P7⟩

/-! ## The thread cap's hook and delete -/

theorem fl4CancelRun_K (t : ObjRef) : KP (fl4CancelRun t : SMonad Unit Unit) := by
  refine KP.ofFKV ?_
  unfold fl4CancelRun getRunVcpu
  refine FKV.bind (FKV.same fun _ _ w => by obtain ⟨_, -, e⟩ := threadGet_memF w; rw [e]) fun o => ?_
  cases o with
  | none => exact FKV.pure _
  | some v =>
    unfold fl4VcpuExtUpdate
    exact FKV.bind (FKV.bind (FKV.getVcpu _) fun _ => FKV.setVcpu _ _) fun _ => FKV.setRunVcpu _ _

/-- **`fl4CancelRun`** of a thread of the subject: the VCPU it runs is the subject's. -/
theorem fl4CancelRun_fin {σ : State Unit} {t : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (h : x ∈ ((fl4CancelRun t : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4CancelRun getRunVcpu at h
  obtain ⟨⟨o, s1⟩, g1, g2⟩ := bind_mem h
  obtain ⟨tc, htc, e⟩ := threadGet_memF g1
  have eo : o = tc.tcbExt.tcbRunVcpu := (Prod.mk.inj e).1
  have es : s1 = σ := (Prod.mk.inj e).2
  rw [es, eo] at g2
  cases hr : tc.tcbExt.tcbRunVcpu with
  | none =>
    rw [hr] at g2
    have e2 : x = ((), σ) := g2
    rw [e2]; exact ⟨Integrity.refl _ _, hp⟩
  | some vc =>
    rw [hr] at g2
    obtain ⟨⟨u3, s3⟩, h3, h4⟩ := bind_mem g2
    obtain ⟨I1, P1⟩ := fl4VcpuExtUpdate_fin hp (hp.run_vcpu_owned hown htc hr) h3
    obtain ⟨I2, P2⟩ := setRunVcpuNone_fin P1 hown h4
    exact ⟨Integrity.trans I1 I2, P2⟩

/-- `archThreadGet tcbVcpu t` reads the thread's VCPU and keeps the state. -/
theorem archThreadGetVcpu_mem {σ : State Unit} {t : ObjRef} {x : Option ObjRef × State Unit}
    (h : x ∈ ((Fl4SpecA64.archThreadGet ArchTcb.tcbVcpu t : SMonad Unit (Option ObjRef)) σ).1) :
    ∃ tc, σ.kheap t = some (.tcb tc) ∧ x = (tc.tcbArch.tcbVcpu, σ) := by
  unfold Fl4SpecA64.archThreadGet at h
  obtain ⟨⟨tc, s0⟩, hz, hz'⟩ := bind_mem h
  obtain ⟨hk, es0⟩ := getsTheTcb_mem hz
  dsimp only at hk es0 hz'
  subst es0
  exact ⟨tc, hk, pure_mem hz'⟩

/-- **`prepareThreadDelete`** of a thread of the subject: its VCPU is the subject's (`hrefTcb`). -/
theorem prepareThreadDelete_fin {σ : State Unit} {t : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (h : x ∈ ((prepareThreadDelete t : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold prepareThreadDelete at h
  obtain ⟨⟨vo, s1⟩, g1, g2⟩ := bind_mem h
  obtain ⟨tc, htc, e⟩ := archThreadGetVcpu_mem g1
  have es : s1 = σ := (Prod.mk.inj e).2
  have eo : vo = tc.tcbArch.tcbVcpu := (Prod.mk.inj e).1
  rw [es, eo] at g2
  cases hv : tc.tcbArch.tcbVcpu with
  | none =>
    rw [hv] at g2
    dsimp only at g2
    exact (fpuRelease_piv hown) σ hp x g2
  | some v =>
    rw [hv] at g2
    dsimp only at g2
    have hvo : aag.objAbs v = aag.subject := by
      have := hp.objs _ _ _ (.hrefTcb t v ⟨tc, by simp [tcbOf, htc], hv⟩)
      rw [hown] at this
      exact (hp.wf.1 _ this).symm
    obtain ⟨⟨u2, s2⟩, g3, g4⟩ := bind_mem g2
    obtain ⟨I1, P1⟩ := dissociateVcpuTcb_fin hp hvo hown g3
    obtain ⟨I2, P2⟩ := (fpuRelease_piv hown) s2 P1 x g4
    exact ⟨Integrity.trans I1 I2, P2⟩

/-! ## `cancelIpc` of a thread blocked on a Reply object (S0 delta 6, `replyDropKeep`) -/

/-- `r.replyTcb := none` of a Reply object linking a thread of the subject (`replyDropKeep`: `replySc` is kept). -/
theorem setReplyTcbNone_own {σ : State Unit} {r t : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (hrt : ∀ rep, σ.kheap r = some (.reply rep) → rep.replyTcb = some t)
    (h : x ∈ ((setReplyObjRef replyTcbUpdate r none : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setReplyObjRef updateSkObjRef at h
  obtain ⟨⟨rep, s1⟩, hz, hs⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getReply_finMem hz
  dsimp only at hk es hs
  subst es
  obtain ⟨_, -, e⟩ := setReply_finMem hs
  rw [e]
  exact ⟨Integrity.of_finObj hk (by simp) (by simp) (fun _ => rfl) (Relation.ReflTransGen.single
      (.replyDropKeep rep t (hrt rep hk) (Or.inl (by simp [hown])))),
    hp.of_shrink hk (new := .reply (replyTcbUpdate (fun _ => none) rep)) (Or.inr rfl)⟩

/-- A successful `replyUnlinkTcb t r` read `r.replyTcb = some t`. -/
theorem replyUnlinkTcb_link {σ : State Unit} {t r : ObjRef} {x : Unit × State Unit}
    (h : x ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) σ).1) :
    ∃ rep, σ.kheap r = some (.reply rep) ∧ rep.replyTcb = some t := by
  unfold replyUnlinkTcb at h
  obtain ⟨⟨rep, s1⟩, hz, h1⟩ := bind_mem h
  obtain ⟨hk, -⟩ := getReply_finMem hz
  obtain ⟨z2, hz2, -⟩ := bind_mem h1
  exact ⟨rep, hk, hz2.1⟩

/-- **`replyUnlinkTcb`** of a thread of the subject (the Reply object may be foreign). -/
theorem replyUnlinkTcb_own_fin {σ : State Unit} {t r : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (h : x ∈ ((replyUnlinkTcb t r : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨rep0, hk0, hrt0⟩ := replyUnlinkTcb_link h
  unfold replyUnlinkTcb at h
  obtain ⟨⟨rep, s1⟩, hz, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getReply_finMem hz
  dsimp only at hk es h1
  rw [es] at h1
  obtain ⟨z2, hz2, h2⟩ := bind_mem h1
  have ez2 : z2 = ((), σ) := hz2.2
  rw [ez2] at h2
  obtain ⟨z3, hz3, h3⟩ := bind_mem h2
  unfold getThreadState at hz3
  obtain ⟨tc3, htc3, ez3⟩ := threadGet_memF hz3
  rw [ez3] at h3
  obtain ⟨z4, hz4, h4⟩ := bind_mem h3
  have ez4 : z4 = ((), σ) := hz4.2
  rw [ez4] at h4
  obtain ⟨⟨u5, s5⟩, hz5, h5⟩ := bind_mem h4
  obtain ⟨I1, P1⟩ := setReplyTcbNone_own hp hown (fun rep' hk' => by rw [hk0] at hk'; cases hk'; exact hrt0) hz5
  dsimp only at h5
  obtain ⟨I2, P2⟩ := setInactive_owned_fin P1 hown h5
  exact ⟨Integrity.trans I1 I2, P2⟩

theorem getReplyObjRef_same {σ : State Unit} {f : Reply → Option ObjRef} {r : ObjRef} {y : Option ObjRef × State Unit}
    (h : y ∈ ((getReplyObjRef f r : SMonad Unit (Option ObjRef)) σ).1) : y.2 = σ := by
  unfold getReplyObjRef getSkObjRef at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e := pure_mem h1
  rw [e]
  exact (getReply_finMem hy1).2

/-- **`replyRemoveTcb`** of a thread of the subject blocked on `r`: the Reply's context stack is popped (the context has
`schedBind` to the subject, by the return closure from the Reply's `replyTcb` edge), the Reply object's links are dropped
(`replySetSc`, `replyDropKeep`), and the thread is left inactive. -/
theorem replyRemoveTcb_own_fin {σ : State Unit} {t r : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (h : x ∈ ((replyRemoveTcb t r : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold replyRemoveTcb at h
  obtain ⟨⟨ts, s1⟩, a1, a2⟩ := bind_mem h
  unfold getThreadState at a1
  obtain ⟨tc, htc, e1⟩ := threadGet_memF a1
  have es1 : s1 = σ := (Prod.mk.inj e1).2
  rw [es1] at a2
  obtain ⟨b1, hb1, a3⟩ := bind_mem a2
  have eb1 : b1 = ((), σ) := hb1.2
  rw [eb1] at a3
  obtain ⟨⟨scOpt, s3⟩, a4, a5⟩ := bind_mem a3
  have a4' : (scOpt, s3) = (scWithReply r σ, σ) := a4
  have es3 : s3 = σ := (Prod.mk.inj a4').2
  rw [es3] at a5
  dsimp only at a5
  cases scOpt with
  | none => exact replyUnlinkTcb_own_fin hp hown a5
  | some sc =>
    have hw : scWithReply r σ = some sc := (Prod.mk.inj a4').1.symm
    obtain ⟨s, n, hsc, hmem⟩ : ∃ s n, σ.kheap sc = some (.schedContext s n) ∧ r ∈ s.scReplies := by
      have := partialInv_spec hw
      exact of_decide_eq_true this
    have hbr : (aag.objAbs sc, Auth.schedBind, aag.objAbs r) ∈ aag.policy :=
      hp.objs _ _ _ (.scReply sc r ⟨s, n, hsc, hmem⟩)
    obtain ⟨⟨replies, s4⟩, c1, c2⟩ := bind_mem a5
    obtain ⟨s', n', hk', e'⟩ := getScReplies_mem c1
    have es4 : s4 = σ := (Prod.mk.inj e').2
    rw [es4] at c2
    obtain ⟨⟨rsc, s5⟩, c3, c4⟩ := bind_mem c2
    have es5 : s5 = σ := getReplyObjRef_same c3
    rw [es5] at c4
    obtain ⟨z6, hz6, c5⟩ := bind_mem c4
    have ez6 : z6 = ((), σ) := hz6.2
    rw [ez6] at c5
    obtain ⟨⟨u7, s7⟩, c6, c7⟩ := bind_mem c5
    obtain ⟨⟨u8, s8⟩, c8, c9⟩ := bind_mem c7
    -- the Reply's thread link, read by the closing `replyUnlinkTcb`, is the same in `σ`
    obtain ⟨rep8, hk8, hrt8⟩ := replyUnlinkTcb_link c9
    obtain ⟨y7, k7, hy7, e7⟩ := updateSchedContext_mem c6
    have es7 : s7 = updHeap σ sc (.schedContext _ k7) := (Prod.mk.inj e7).2
    have c8o := c8
    unfold setReplyObjRef updateSkObjRef at c8
    obtain ⟨⟨rep7, s1'⟩, hz8, hs8⟩ := bind_mem c8
    obtain ⟨hk7, es1'⟩ := getReply_finMem hz8
    dsimp only at hk7 es1' hs8
    obtain ⟨old, -, e8⟩ := setReply_finMem hs8
    have hs8s : s8 = updHeap s7 r (.reply (replyScUpdate (fun _ => none) rep7)) := by
      rw [es1'] at e8
      exact (Prod.mk.inj e8).2
    have hrs : r ≠ sc := by
      rintro rfl
      rw [es7, upd_eq] at hk7
      cases hk7
    have hkσ : σ.kheap r = some (.reply rep7) := by
      rw [es7, upd_ne hrs] at hk7
      exact hk7
    have hrt7 : rep7.replyTcb = some t := by
      rw [hs8s, upd_eq] at hk8
      have := KernelObject.reply.inj (Option.some.inj hk8)
      rw [← this] at hrt8
      exact hrt8
    have hedge : (aag.objAbs r, Auth.reply, aag.objAbs t) ∈ aag.policy :=
      hp.objs _ _ _ (.replyTcb r t ⟨rep7, hkσ, hrt7⟩)
    have hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy := by
      have := hp.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hedge hbr
      rwa [hown] at this
    obtain ⟨I1, P1, -⟩ := updateSc_bound_pik (f := scRepliesUpdate (List.takeWhile fun r' => decide (r' ≠ r))) hbs
      (fun s => ⟨s.scTcb, s.scReplies.takeWhile fun r' => decide (r' ≠ r), s.scYieldFrom, by cases s; rfl, Or.inl rfl⟩)
      (fun s t h => Or.inl h) (fun s q hq => Or.inl ((List.takeWhile_prefix _).subset hq)) σ hp _ c6
    obtain ⟨I2, P2, -⟩ := setReplySc_pik (r' := r) (Or.inr rfl) hbs hbr s7 P1 _ c8o
    obtain ⟨I3, P3⟩ := replyUnlinkTcb_own_fin P2 hown c9
    exact ⟨Integrity.trans I1 (Integrity.trans I2 I3), P3⟩

/-- **`cancelIpc`** of a thread of the subject blocked on a Reply object. -/
theorem cancelIpc_reply_fin {σ : State Unit} {t r : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (hst : tcbStates σ t = some (.blockedOnReply r))
    (h : x ∈ ((cancelIpc t : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold cancelIpc at h
  obtain ⟨⟨st, s1⟩, h1, h2⟩ := bind_mem h
  unfold getThreadState at h1
  obtain ⟨tc, htc, e1⟩ := threadGet_memF h1
  have es : st = tc.tcbState ∧ s1 = σ := ⟨(Prod.mk.inj e1).1, (Prod.mk.inj e1).2⟩
  rw [es.2, es.1] at h2
  have hs : tc.tcbState = .blockedOnReply r := by
    have : tcbStates σ t = some tc.tcbState := by simp [tcbStates, tcbOf, htc]
    rw [hst] at this
    exact (Option.some.inj this).symm
  obtain ⟨⟨u2, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨I1, P1, -⟩ := threadSetOwned_pik (f := fun tcb => { tcb with tcbFault := none }) hown
    (fun x => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) σ hp _ h3
  rw [hs] at h4
  dsimp only at h4
  obtain ⟨I2, P2⟩ := replyRemoveTcb_own_fin P1 hown h4
  exact ⟨Integrity.trans I1 I2, P2⟩

/-- **The final thread-cap arm** at `FinK''`. -/
theorem threadArm_finK'' (hm : aag.mayEditReadyQueues) (t : ObjRef) : FinalArm aag FinK'' (.threadCap t) := by
  intro σ slot hp hk hh hc ho _ x hx
  have K' := finaliseCap_K'' hk hh hc (fun _ e => by cases e) hx
  have hown : aag.objAbs t = aag.subject :=
    hp.cap_ref_owned ho hc (by simp [capAuthConferred]) (o := t) (by simp [objRefsAc, objRefs])
  unfold fl4FinaliseCap at hx
  obtain ⟨⟨u0, s0⟩, h1, g⟩ := bind_mem hx
  unfold NonDet.when at h1
  rw [if_pos rfl] at h1
  have Lh : Links s0 := hk.links.of_KL (KL.threadHook t) h1
  obtain ⟨⟨ua, sa⟩, ha1, ha2⟩ := bind_mem h1
  obtain ⟨Ia, Pa⟩ := fl4CancelRun_fin hp hown ha1
  have Ka : FinK sa := fl4CancelRun_K t σ hk.k _ ha1
  obtain ⟨⟨vo, sb⟩, hb1, hb2⟩ := bind_mem ha2
  obtain ⟨tcb, htcb0, eb⟩ := archThreadGetVcpu_mem hb1
  have htcb : sa.kheap t = some (.tcb tcb) := htcb0
  have esb : sb = sa := (Prod.mk.inj eb).2
  rw [esb, (Prod.mk.inj eb).1] at hb2
  obtain ⟨Ih, Ph⟩ : Integrity aag sa s0 ∧ PasRefined aag s0 := by
    cases hv : tcb.tcbArch.tcbVcpu with
    | none =>
      rw [hv] at hb2
      have e2 : (u0, s0) = ((), sa) := hb2
      rw [(Prod.mk.inj e2).2]; exact ⟨Integrity.refl _ _, Pa⟩
    | some v =>
      rw [hv] at hb2
      have hvo : aag.objAbs v = aag.subject := by
        have := Pa.objs _ _ _ (.hrefTcb t v ⟨tcb, by simp [tcbOf, htcb], hv⟩)
        rw [hown] at this
        exact (Pa.wf.1 _ this).symm
      exact fl4VcpuEndRun_fin hvo Pa Ka.frame hb2
  -- `finaliseCap`
  unfold finaliseCap at g
  obtain ⟨⟨u1, s1⟩, g1, g2⟩ := bind_mem g
  obtain ⟨⟨u2, s2⟩, g3, g4⟩ := bind_mem g2
  obtain ⟨⟨u3, s3⟩, g5, g6⟩ := bind_mem g4
  obtain ⟨⟨u4, s4⟩, g7, g8⟩ := bind_mem g6
  have w1 := when_true_mem g1
  have w2 := when_true_mem g3
  have w3 := when_true_mem g5
  have w4 := when_true_mem g7
  obtain ⟨I1, P1⟩ := unbindNotification_fin Ph hown w1
  have L1 : Links s1 := Lh.of_KL (KL.ofKB (KB.unbindNotification t)) w1
  obtain ⟨I2, P2⟩ := unbindFromSc_own_fin hm P1 hown L1 w2
  have L2 : Links s2 := PL.unbindFromSc schedKeepB t s1 L1 _ w2
  have hci : ∀ y ∈ ((cancelIpc t : SMonad Unit Unit) s2).1, Integrity aag s2 y.2 ∧ PasRefined aag y.2 := by
    by_cases hr : ∃ r, tcbStates s2 t = some (.blockedOnReply r)
    · obtain ⟨r, hr⟩ := hr
      exact fun y hy => cancelIpc_reply_fin P2 hown hr hy
    · exact fun y hy => cancelIpc_own_fin P2 hown (fun r h => hr ⟨r, h⟩) hy
  obtain ⟨I3, P3⟩ := suspend_own_fin hm P2 hown L2 hci w3
  obtain ⟨I4, P4⟩ := prepareThreadDelete_fin P3 hown w4
  have e' : x = ((.zombie t none fl4TcbSlotCount, .nullCap), s4) := by rw [pure_mem g8]; first | rfl | simp
  subst e'
  exact ⟨Integrity.trans Ia (Integrity.trans Ih (Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 I4)))), P4,
    K', Or.inr ⟨_, _, _, rfl⟩, CapPolicyOk.zombie_of_owned P4 ho hown, CleanupOk.null⟩

/-- **The restated `susp` hook**, guarded by the yield link (`Links`): `PIV` of `suspend` for a thread of the subject. Without
the guard it is refutable (a context of another label whose `scYieldFrom` names a third thread, and the subject's thread
`tcbYieldTo` pointing at it). -/
theorem suspend_guarded (hm : aag.mayEditReadyQueues) {t : ObjRef} (hown : aag.objAbs t = aag.subject)
    {σ : State Unit} (hp : PasRefined aag σ) (hl : Links σ) {x : Unit × State Unit}
    (h : x ∈ ((suspend t : SMonad Unit Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  suspend_own_fin hm hp hown hl (fun y hy => by
    by_cases hr : ∃ r, tcbStates σ t = some (.blockedOnReply r)
    · obtain ⟨r, hr⟩ := hr
      exact cancelIpc_reply_fin hp hown hr hy
    · exact cancelIpc_own_fin hp hown (fun r h => hr ⟨r, h⟩) hy) h

/-- **`FinRest aag FinK''`**: every non-arch final arm at the loop invariant `FinK''` . -/
theorem finRest_K'' (hm : aag.mayEditReadyQueues) : FinRest aag FinK'' where
  reply r rr := replyArm_finK'' hm r rr
  endpoint p b r := endpointArm_finK'' hm p b r
  notification p b r := notificationArm_finK'' hm p b r
  thread t := threadArm_finK'' hm t
  schedContext sc n := schedContextArm_finK'' hm sc n
  irqHandler i := irqArm_finK'' hm i
  vcpu v := vcpuArm_finK'' v


/-- `setThreadState t .restart` of a thread of the subject. -/
theorem setRestart_own_fin {σ : State Unit} {t : ObjRef} {x : Unit × State Unit} (hp : PasRefined aag σ)
    (hown : aag.objAbs t = aag.subject) (h : x ∈ ((setThreadState t .restart : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨tc, htc, fr⟩ := setThreadState_out h
  exact ⟨Integrity.trans (Integrity.of_ownedUpd σ t _ hown) (Integrity.of_frame fr),
    (hp.of_shrink htc (new := .tcb { tc with tcbState := .restart })
      ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, fun _ h => by simp [tcbStToAuth] at h,
        fun _ _ _ h => by simp at h⟩).of_frameU fr⟩

/-- **The restated `restart` hook, proved unguarded**: `fl4TcbRestart` of a thread of the subject (`cancelIpc` for every
state, then `restart`, the scheduler steps and `fl4SchedContextResume`). -/
theorem restart_fin (hm : aag.mayEditReadyQueues) {t : ObjRef} (hown : aag.objAbs t = aag.subject) :
    PIV aag (fl4TcbRestart t : SMonad Unit Unit) := by
  intro σ hp x h
  unfold fl4TcbRestart at h
  obtain ⟨⟨st, s1⟩, h1, h2⟩ := bind_mem h
  unfold getThreadState at h1
  obtain ⟨tc, htc, e1⟩ := threadGet_memF h1
  have es : s1 = σ := (Prod.mk.inj e1).2
  rw [es] at h2
  rcases when_mem h2 with w | w
  · obtain ⟨⟨u1, s2⟩, w1, w2⟩ := bind_mem w
    obtain ⟨I1, P1⟩ : Integrity aag σ s2 ∧ PasRefined aag s2 := by
      by_cases hr : ∃ r, tcbStates σ t = some (.blockedOnReply r)
      · obtain ⟨r, hr⟩ := hr
        exact cancelIpc_reply_fin hp hown hr w1
      · exact cancelIpc_own_fin hp hown (fun r h => hr ⟨r, h⟩) w1
    obtain ⟨⟨u2, s3⟩, w3, w4⟩ := bind_mem w2
    obtain ⟨I2, P2⟩ := setRestart_own_fin P1 hown w3
    obtain ⟨⟨sc, s4⟩, w5, w6⟩ := bind_mem w4
    obtain ⟨t5, -, e5⟩ := getTcbObjRef_mem w5
    have es4 : s4 = s3 := (Prod.mk.inj e5).2
    rw [es4] at w6
    obtain ⟨⟨u3, s5⟩, w7, w8⟩ := bind_mem w6
    obtain ⟨I3, P3⟩ := schedLeaf_fin hm P2 w7
    obtain ⟨⟨u4, s6⟩, w9, w10⟩ := bind_mem w8
    obtain ⟨I4, P4⟩ : Integrity aag s5 s6 ∧ PasRefined aag s6 := by
      cases sc with
      | none =>
        have e : (u4, s6) = ((), s5) := w9
        rw [(Prod.mk.inj e).2]; exact ⟨Integrity.refl _ _, P3⟩
      | some p => exact (fl4SchedContextResume_piv hm p) s5 P3 _ w9
    obtain ⟨I5, P5⟩ := schedLeaf_fin hm P4 w10
    exact ⟨Integrity.trans I1 (Integrity.trans I2 (Integrity.trans I3 (Integrity.trans I4 I5))), P5⟩
  · have e : x = ((), σ) := w
    rw [e]; exact ⟨Integrity.refl _ _, hp⟩

end

end Fl4ProofsA64.P4

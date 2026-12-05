/-
P3 (aarch64, A64-P3 Stage 3): **the spec facts of `receive_ipc` from a waiting call (or faulted) sender whose reply
push donates its SC to a passive receiver**: the donating forms of `recvSend_run_{sik, step, qbR, fr, sw, schedValid}A`.
`recvSend_run_cscA` has no hypothesis on the receiver's SC and applies to this case unchanged.

* `recvSendDon_prefixA`: every outcome is a donating `reply_push` from a state `s1` reached without donation.
* `replyPushDonR_fia`: `replyPushDon_fia` without the callee being inactive (the receiver is running).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvSendSwA
import Fl4ProofsA64.P3.Stage3RecvSendCscA
import Fl4ProofsA64.P3.Stage3RecvSendQA
import Fl4ProofsA64.P3.Stage3RecvSendFrA
import Fl4ProofsA64.P3.Stage3SendDonateKeepA
import Fl4ProofsA64.P3.Stage3SendFaultValidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- **The donating reply push** to a callee without SC, in any state, keeps `FIA` and leaves the callee's bound SC
active. -/
theorem replyPushDonR_fia {t d r sc : ObjRef} (htd : d ≠ t) :
    HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ ScIs t (some sc) σ ∧ ScIs d none σ)
      (replyPush (Z := Unit) t d r true) (fun _ σ => FIA σ ∧ BAs [d] σ) := by
  unfold replyPush
  let P : State Unit → Prop := fun σ => FIA σ ∧ RqDomPrio σ ∧ ActTcbA σ t ∧ ScIs t (some sc) σ ∧ ScIs d none σ
  refine HT.bind (Q := fun a σ => P σ ∧ a = some sc) (fun σ h z hz => ?_) fun a => ?_
  · unfold getTcbObjRef at hz
    obtain ⟨x, sc', e, es, -⟩ := h.2.2.1
    have ez := threadGet_valA Tcb.tcbSchedContext e hz
    rw [ez]
    exact ⟨h, h.2.2.2.1 x e⟩
  refine HT.bind (Q := fun b σ => (P σ ∧ a = some sc) ∧ b = none) (fun σ h z hz => ?_) fun b => ?_
  · unfold getTcbObjRef Fl4SpecA64.threadGet at hz
    obtain ⟨y, hy, hz⟩ := mem_bindA.1 hz
    have hy' : y ∈ (NonDet.assertOpt (getTcb (Z := Unit) d σ) σ).1 := hy
    cases hg : getTcb (Z := Unit) d σ with
    | none => rw [hg] at hy'; exact absurd hy' (Set.notMem_empty _)
    | some x =>
      rw [hg] at hy'
      have e1 : y = (x, σ) := hy'
      subst e1
      have e2 : z = (x.tcbSchedContext, σ) := hz
      rw [e2]
      exact ⟨h, h.1.2.2.2.2 x (getTcb_kheapA hg)⟩
  have keep : ∀ σ σ', TKeepA σ σ' → CellsEq σ σ' → P σ → P σ' := fun σ σ' k c h => by
    obtain ⟨h1, h2, ⟨x, sc', e, es, y, n, ey, ea⟩, h4, h5⟩ := h
    obtain ⟨y', ey', ea'⟩ := k.2.2.2.2.2.2.2.1 sc' y n ey
    exact ⟨h1.ofTKeep k, h2.ofCells c, ⟨x, sc', (c.2 _ _).1 e, es, y', n, ey', ea'.trans ea⟩, h4.ofTKeep k,
      h5.ofTKeep k⟩
  have T : ∀ {β : Type} {m : SMonad Unit β}, TPres m → CPres m →
      HT (fun σ => (P σ ∧ a = some sc) ∧ b = none) m (fun _ σ => (P σ ∧ a = some sc) ∧ b = none) :=
    fun h1 h2 σ h z hz => ⟨⟨keep σ _ (h1 σ z hz) (h2 σ z hz) h.1.1, h.1.2⟩, h.2⟩
  refine HT.bind (T (by tpres) (by cpres)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => (FIA σ ∧ RqDomPrio σ ∧ (ScIs d none σ ∧ ScActiveAtA σ sc)) ∧
      a = some sc ∧ b = none) (fun σ h z hz => ?_) fun _ => ?_
  · obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, ha⟩, hb⟩ := h
    have act : ScActiveAtA σ sc := by
      obtain ⟨x, sc', e, es, a⟩ := h3
      rw [h4 x e] at es; cases es; exact a
    have := setThreadStateB t (.blockedOnReply r) (fun σ => ScIs d none σ ∧ ScActiveAtA σ sc)
      (fun σ x hx h => by
        refine ⟨fun y hy => h.1 y (by simpa [Function.update_of_ne htd] using hy), ?_⟩
        obtain ⟨y, n, e, a⟩ := h.2
        have ne : sc ≠ t := fun h => by rw [h, hx] at e; cases e
        exact ⟨y, n, by simpa [Function.update_of_ne ne] using e, a⟩)
      (fun _ _ h => h) σ ⟨h1, h2, h3, h5, act⟩ z hz
    exact ⟨this, ha, hb⟩
  intro σ ⟨h, ha, hb⟩ z hz
  subst ha hb
  unfold NonDet.when at hz
  rw [if_pos (by simp)] at hz
  revert z hz
  refine HT.atA (P := fun s => FIA s ∧ RqDomPrio s ∧ (ScIs d none s ∧ ScActiveAtA s sc))
    (Q := fun s => FIA s ∧ BAs [d] s) ?_ h
  refine HT.bind (Q := fun _ s => FIA s ∧ RqDomPrio s ∧ (ScIs d none s ∧ ScActiveAtA s sc))
    (HT.ofTC' (by unfold bindScReply; tpres) (by unfold bindScReply; cpres) _ fun σ σ' k h =>
      ⟨h.1.ofTKeep k, (scActive_onlyFrameA sc).keep σ σ' k h.2⟩) fun _ => ?_
  intro s h z hz
  have a1 := donateR_fia sc d _ (scActive_onlyFrameA sc) s ⟨h.1, h.2.2.1, Or.inl h.2.1, h.2.2.2⟩ z hz
  have a2 := donate_bindsA sc d s trivial z hz
  have fia : FIA z.2 := by
    refine ⟨⟨a1.1.1.rq, fun e1 e2 => a1.1.1.act e1 e2 id, fun u x sc' e1 e2 e3 => ?_⟩, a1.1.2⟩
    by_cases hu : u = d
    · subst u
      rw [a2 x e1] at e3
      cases e3
      exact a1.2
    · exact a1.1.1.blk u x sc' e1 e2 e3 hu
  refine ⟨fia, fun u hu x sc' e es => ?_⟩
  obtain rfl := List.mem_singleton.1 hu
  rw [a2 x e] at es; cases es
  exact ⟨x, sc, e, a2 x e, a1.2⟩

/-- `reply_push` leaves the caller blocked on the reply, donating or not. -/
theorem replyPush_anyStIsA (t d r : ObjRef) (cd : Bool) :
    HT (fun _ => True) (replyPush (Z := Unit) t d r cd) (fun _ σ => StIs t (.blockedOnReply r) σ) := by
  unfold replyPush
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun a => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ _ => True) (fun _ _ _ _ => trivial) fun _ => ?_
  refine HT.bind (Q := fun _ σ => StIs t (.blockedOnReply r) σ) ?_ fun _ σ h z hz => ?_
  · unfold Fl4SpecA64.setThreadState
    refine HT.bind (Q := fun _ σ => StIs t (.blockedOnReply r) σ) (fun σ _ z hz y hy => ?_) fun _ σ h z hz => ?_
    · obtain ⟨x, -, e⟩ := threadSet_memA _ t hz
      rw [e] at hy
      have : ({ x with tcbState := .blockedOnReply r } : Tcb) = y := by simpa using hy
      rw [← this]
    · rw [setThreadStateAct_eq] at hz
      have e : z = ((), stsAct σ t) := hz
      rw [e]
      exact fun y hy => h y (by rwa [stsAct_kheap] at hy)
  exact h.stk ((show PresR StKA _ from PresR.when (PresR.bind (bindScReply_stkA _ _) fun _ =>
    schedContextDonate_stkA _ _)) σ z hz)

/-- Writing a reply object keeps the clock. -/
theorem setReplyObjRef_tmPushA (f : (Option ObjRef → Option ObjRef) → Reply → Reply) (r : ObjRef) (v : Option ObjRef) :
    TmPresA (setReplyObjRef (Z := Unit) f r v) := by
  intro σ r' hr
  unfold setReplyObjRef updateSkObjRef setSimpleKo at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  have e1 : σ = y.2 := (getSimpleKo_eqPres _ _ : PresR (@Eq (State Unit)) (getSimpleKo KernelObject.reply r)) σ y hy
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  have e2 : y.2 = z.2 := (show PresR (@Eq (State Unit)) (getObject (Z := Unit) r) by
    unfold getObject; exact PresR.getsThe _) y.2 z hz
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have e3 : z.2 = u.2 := (PresR.assert _ : PresR (@Eq (State Unit)) (NonDet.assert _)) z.2 u hu
  obtain ⟨w, hw, hr⟩ := mem_bindA.1 hr
  have e4 : u.2 = w.2 := (PresR.assert _ : PresR (@Eq (State Unit)) (NonDet.assert _)) u.2 w hw
  rw [e1, e2, e3, e4]
  exact setObject_tmA hr

/-- `reply_push` keeps the clock, donating or not. -/
theorem replyPush_anyTmA (a b r : ObjRef) (cd : Bool) : TmPresA (replyPush (Z := Unit) a b r cd) := by
  unfold replyPush
  refine PresR.bind (by tmres) (fun _ => PresR.bind (by tmres) fun _ => ?_)
  refine PresR.bind (setReplyObjRef_tmPushA _ _ _) (fun _ => PresR.bind ?_ fun _ => PresR.when ?_)
  · unfold Fl4SpecA64.setThreadState Fl4SpecA64.setThreadStateAct; tmres
  refine PresR.bind ?_ (fun _ => by unfold schedContextDonate; tmres)
  unfold bindScReply
  refine PresR.bind (by unfold NonDet.liftM; exact PresR.bind (by tmres) fun _ => PresR.pure _) (fun l => ?_)
  cases l with
  | nil => exact PresR.bind (by tmres) fun _ => setReplyObjRef_tmPushA _ _ _
  | cons x l => exact PresR.bind (setReplyObjRef_tmPushA _ _ _) fun _ =>
      PresR.bind (by tmres) fun _ => setReplyObjRef_tmPushA _ _ _

/-- The SC binding of the TCB at `u` stays `v`. -/
def ScKpA (u : ObjRef) (v : Option ObjRef) (a b : State Unit) : Prop := ScIs u v a → ScIs u v b

instance (u : ObjRef) (v : Option ObjRef) : PreO (ScKpA u v) :=
  ⟨fun _ h => h, fun h1 h2 h => h2 (h1 h)⟩

/-- **A donating `reply_push` keeps the SC binding of every other thread.** -/
theorem replyPushDon_scKeepA {σ : State Unit} {t d r sc u : ObjRef} {v : Option ObjRef} {x y : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (hsc : x.tcbSchedContext = some sc) (hkd : σ.kheap d = some (.tcb y))
    (hd0 : y.tcbSchedContext = none) (hth : ∀ z k, σ.kheap sc = some (.schedContext z k) → z.scTcb = some t)
    (hut : u ≠ t) (hud : u ≠ d) : ∀ z ∈ (replyPush (Z := Unit) t d r true σ).1, ScKpA u v σ z.2 := by
  have kh : ∀ {a b : State Unit}, b.kheap = a.kheap → ScKpA u v a b := fun e h z hz => h z (by rwa [e] at hz)
  have upd : ∀ {a b : State Unit} {p : ObjRef} {o : KernelObject}, b.kheap = Function.update a.kheap p (some o) →
      (p ≠ u ∨ ∀ z, o ≠ .tcb z) → ScKpA u v a b := fun {a b p o} e hp h z hz => by
    rw [e] at hz
    by_cases c : u = p
    · subst c
      rw [Function.update_self] at hz
      rcases hp with hp | hp
      · exact absurd rfl hp
      · exact absurd (Option.some.inj hz) (hp z)
    · rw [Function.update_of_ne c] at hz; exact h z hz
  have ro : ∀ (f : (Option ObjRef → Option ObjRef) → Reply → Reply) p w,
      PresR (ScKpA u v) (setReplyObjRef (Z := Unit) f p w) := fun f p w s z hz => by
    unfold setReplyObjRef updateSkObjRef at hz
    obtain ⟨q, hq, hz⟩ := mem_bindA.1 hz
    have eq : s = q.2 := getSimpleKo_eqPres _ p s q hq
    rw [← eq] at hz
    obtain ⟨-, -, e⟩ := setSimpleKo_memA _ _ _ hz
    rw [e]
    exact upd rfl (Or.inr fun _ h => by cases h)
  have sco : ∀ p (f : SchedContext → SchedContext), PresR (ScKpA u v) (updateSchedContext (Z := Unit) p f) :=
    fun p f s z hz => by
      obtain ⟨q, n, -, e⟩ := updateSchedContext_memA p f hz
      rw [e]
      exact upd rfl (Or.inr fun _ h => by cases h)
  have eqp : ∀ {α : Type} {m : SMonad Unit α}, PresR (@Eq (State Unit)) m → PresR (ScKpA u v) m :=
    fun h s z hz => by rw [← h s z hz]; exact PreO.refl s
  have tset : ∀ p (f : Tcb → Tcb), p ≠ u → PresR (ScKpA u v) (threadSet (Z := Unit) f p) := fun p f hp s z hz => by
    obtain ⟨q, -, e⟩ := threadSet_memA _ p hz
    rw [e]
    exact upd rfl (Or.inl hp)
  intro z hz
  unfold replyPush at hz
  rw [nd_bind_one (getTcbObjRef_eq _ hk), nd_bind_one (getTcbObjRef_eq _ hkd), hsc, hd0] at hz
  obtain ⟨u1, h1, hz⟩ := mem_bindA.1 hz
  obtain ⟨u2, h2, hz⟩ := mem_bindA.1 hz
  unfold NonDet.when at hz
  rw [if_pos ⟨Option.some_ne_none _, rfl, rfl⟩] at hz
  obtain ⟨u3, h3, hz⟩ := mem_bindA.1 hz
  have k1 : ScKpA u v σ u1.2 := ro _ _ _ _ _ h1
  have k2 : ScKpA u v u1.2 u2.2 := by
    unfold Fl4SpecA64.setThreadState at h2
    obtain ⟨q, hq, h2⟩ := mem_bindA.1 h2
    refine PreO.trans (tset t _ (Ne.symm hut) _ _ hq) ?_
    rw [setThreadStateAct_eq] at h2
    have e : u2 = ((), stsAct q.2 t) := h2
    rw [e]; exact kh (stsAct_kheap _ _)
  have k3 : ScKpA u v u2.2 u3.2 := by
    refine (?_ : PresR (ScKpA u v) (bindScReply (Z := Unit) (the (some sc)) r)) _ _ h3
    unfold bindScReply
    refine PresR.bind (eqp ?_) (fun l => ?_)
    · show PresR (@Eq (State Unit)) (NonDet.liftM SchedContext.scReplies (getSchedContext (Z := Unit) sc))
      unfold NonDet.liftM
      exact PresR.bind (getSchedContext_eqPres sc) (fun _ => PresR.pure _)
    cases l with
    | nil => exact PresR.bind (sco _ _) fun _ => ro _ _ _
    | cons a l => exact PresR.bind (ro _ _ _) fun _ => PresR.bind (sco _ _) fun _ => ro _ _ _
  have th3 : ∀ w k, u3.2.kheap sc = some (.schedContext w k) → w.scTcb = some t := by
    intro w k e
    obtain ⟨w2, e2, t2⟩ := bindScReply_scThA _ _ _ _ h3 sc w k e
    have s2 : ScThA σ u2.2 := by
      refine PreO.trans (setReplyObjRef_scThA _ _ _ _ _ h1) (fun p w' k' hp => ?_)
      unfold Fl4SpecA64.setThreadState at h2
      obtain ⟨q, hq, h2⟩ := mem_bindA.1 h2
      obtain ⟨q0, -, eq⟩ := threadSet_memA _ t hq
      rw [setThreadStateAct_eq] at h2
      have eu : u2 = ((), stsAct q.2 t) := h2
      rw [eu, stsAct_kheap, eq] at hp
      change Function.update u1.2.kheap t _ p = _ at hp
      by_cases c : p = t
      · rw [c, Function.update_self] at hp; cases hp
      · rw [Function.update_of_ne c] at hp; exact ⟨w', hp, rfl⟩
    obtain ⟨w0, e0, t0⟩ := s2 sc w2 k e2
    rw [t2, t0]; exact hth w0 k e0
  refine PreO.trans k1 (PreO.trans k2 (PreO.trans k3 ?_))
  unfold schedContextDonate at hz
  obtain ⟨⟨f, s4⟩, h4, hz⟩ := mem_bindA.1 hz
  obtain ⟨hs, w, k, hkk, hv⟩ := getScObjRef_mem h4
  simp only at hs hv hz
  subst hs
  have ef : f = some t := hv.trans (th3 w k hkk)
  subst ef
  refine (?_ : PresR (ScKpA u v) _) _ _ hz
  have res : PresR (ScKpA u v) (rescheduleRequired (Z := Unit)) := fun s z hz => by
    obtain ⟨q, -⟩ := rescheduleRequired_memA hz
    exact kh (by rw [q.1])
  refine PresR.bind (PresR.when ?_) fun _ => PresR.bind (sco _ _) fun _ => tset d _ (Ne.symm hud)
  have body : PresR (ScKpA u v) (do
      tcbSchedAction (Z := Unit) tcbSchedDequeue t
      tcbReleaseRemove t
      setTcbObjRef tcbSchedContextUpdate t none
      testReschedule t) := by
    refine PresR.bind (fun s z hz => kh (tcbSchedDeq_khA t s z hz)) fun _ =>
      PresR.bind (fun s z hz => kh (tcbReleaseRemove_khA t s z hz)) fun _ =>
      PresR.bind (tset t _ (Ne.symm hut)) fun _ => ?_
    unfold testReschedule
    refine PresR.bind (PresR.gets _) (fun _ => PresR.bind (PresR.gets _) (fun _ => ?_))
    exact PresR.bind (PresR.pure _) (fun _ => PresR.when res)
  exact PresR.bind_pure t _ body

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- **Every outcome of the donating `SendEP` arm is a donating `reply_push`** from a state reached without
donation (module docstring). -/
theorem recvSendDon_prefixA {i : ObjRef} {M N : ObjRef → Prop} {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (r : ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hcf : dd.senderIsCall = true ∨ xs.tcbFault ≠ none)
    (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (htmo : ¬ (xs.tcbFault.elim false isTimeoutFault = true)) {sc : ObjRef} (hsc : xs.tcbSchedContext = some sc)
    (hMs : M (specPtr sd)) :
    ∀ x ∈ (specRecvSendA (specPtr t) e (some r) (specPtr sd :: q) σ).1, ∃ s1,
      x ∈ (replyPush (Z := Unit) (specPtr sd) (specPtr t) r true s1).1 ∧ SIKA i M N false σ s1 ∧ QKeepA σ s1 ∧
      UFrA (BufBytesA (ipcBufOfA true xt)) σ s1 ∧ LmKA σ s1 ∧
      (FIA σ → RqDomPrio σ → BAs [specPtr sd] σ → FIA s1 ∧ RqDomPrio s1 ∧ BAs [specPtr sd] s1) := by
  intro x hx
  unfold specRecvSendA at hx
  rw [nd_bind_one (assert_true (by simp) σ), nd_pure_bind'] at hx
  rw [show the (specPtr sd :: q).head? = specPtr sd from rfl] at hx
  obtain ⟨u0, h0, hx⟩ := mem_bindA.1 hx
  have tk0 : TcbKeepA σ u0.2 := TKInst.pres σ u0 h0
  have sf0 : SchedFrameA σ u0.2 := SPresInst.pres σ u0 h0
  have k0 : SIKA i M N false σ u0.2 := tcbEpDequeue_sikA _ _ hMs σ u0 h0
  have q0 : QKeepA σ u0.2 := tcbEpDequeue_qA _ _ σ u0 h0
  have l0 : LmKA σ u0.2 := ((show NdTmA (tcbEpDequeue (Z := Unit) (specPtr sd) e) by unfold tcbEpDequeue; tm) σ u0 h0).2.1
  have f0 : FIA σ → RqDomPrio σ → BAs [specPtr sd] σ → FIA u0.2 ∧ RqDomPrio u0.2 ∧ BAs [specPtr sd] u0.2 :=
    fun a b c => (HT.ofTC' (by unfold tcbEpDequeue; tpres) (by unfold tcbEpDequeue; cpres) (BAs [specPtr sd])
      (fun _ _ k h => h.ofTKeep k) : HT _ (tcbEpDequeue (Z := Unit) (specPtr sd) e) _) σ ⟨a, b, c⟩ u0 h0
  obtain ⟨u1, h1, hx⟩ := mem_bindA.1 hx
  have e1 : u1 = (xs.tcbState, u0.2) := by
    unfold getThreadState at h1
    exact threadGet_valA _ (tk0 _ _ hks) h1
  subst e1
  simp only [hst] at hx
  obtain ⟨w, hw, hx⟩ := mem_bindA.1 hx
  have ew : w = (dd, u0.2) := hw
  subst ew
  obtain ⟨u, hu, hx⟩ := mem_bindA.1 hx
  have R0 := hR.specSchedA sf0.1
  have tT := doIpcTransfer_any_tkA hPl sf R0 hV htr (tk0 _ _ hks) (tk0 _ _ hkt) hal _ _ _ hcase u hu
  have kT : SIKA i M N false u0.2 u.2 :=
    doIpcTransfer_any_sikA hPl sf R0 hV htr (tk0 _ _ hks) (tk0 _ _ hkt) hal _ _ _ hcase u0.2 rfl u hu
  have qT : QKeepA u0.2 u.2 :=
    doIpcTransfer_any_qA hPl sf R0 hV htr (tk0 _ _ hks) (tk0 _ _ hkt) hal _ _ _ hcase u0.2 rfl u hu
  have uT : UFrA (BufBytesA (ipcBufOfA true xt)) u0.2 u.2 :=
    doIpcTransfer_any_ufrA hPl sf R0 hV htr (tk0 _ _ hks) (tk0 _ _ hkt) hal _ _ _ hcase u0.2 rfl u hu
  have hSt : ∀ rb, ipcBufOfA true xt = some rb → ∀ x < 128, ∀ v,
      PresR (UTmA (BufBytesA (ipcBufOfA true xt))) (storeWordOffs (Z := Unit) rb x v) := by
    intro rb erb x hx v σ0 r0 hr
    have a : UFrA (BufBytesA (ipcBufOfA true xt)) σ0 r0.2 := by
      rw [erb]; exact storeWordOffs_ufrA rb hx v σ0 r0 hr
    exact ⟨a, (show NdTmA (storeWordOffs (Z := Unit) rb x v) by unfold storeWordOffs; tm) σ0 r0 hr⟩
  have lT : LmKA u0.2 u.2 := by
    rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf⟩
    swap
    · exact doIpcTransfer_fault_lmA (tk0 _ _ hks) (tk0 _ _ hkt) hf _ _ _ u hu
    exact (doIpcTransfer_genA (R := UTmA (BufBytesA (ipcBufOfA true xt))) (fun _ _ h => h.1)
      (fun t f σ0 r0 hr => ⟨PresR.ufrA (asUser_presA t f) σ0 r0 hr, asUser_tmA t f σ0 r0 hr⟩)
      (fun a σ0 r0 hr => ⟨PresR.ufrA (doMachineOp_presA _ (loadWord_keepA a)) σ0 r0 hr,
        doMachineOp_mtmA (loadWord_mtmA a) σ0 r0 hr⟩)
      (rbo := ipcBufOfA true xt) hSt hPl sf R0 hV htr (tk0 _ _ hks) (tk0 _ _ hkt) rfl hf hal _ _ _ hcaps
      u0.2 rfl u hu).2.2.1
  have k1 : SIKA i M N false σ u.2 := k0.trans kT
  obtain ⟨⟨scOpt, s2⟩, h2, hx⟩ := mem_bindA.1 hx
  obtain ⟨ys, hys, eys⟩ := k1.tcbScA hks
  obtain ⟨eo, es⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hys h2)
  subst es
  rw [eys, hsc] at eo
  subst eo
  obtain ⟨u3, h3, hx⟩ := mem_bindA.1 hx
  have k3 : SIKA i M N false σ u3.2 := k1.trans (refillCheckAssert_sikA _ _ _ h3)
  have q3 : QKeepA u.2 u3.2 := (show PresR QKeepA
    (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) (some sc)) by
      unfold ifSporadicCurScAssertRefillUnblockCheck; qpres) _ _ h3
  have uu : UFrA (BufBytesA (ipcBufOfA true xt)) u.2 u3.2 := PresR.ufrA
    (by unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck; spres) _ _ h3
  have l3 : LmKA u.2 u3.2 :=
    ((TmInst.pres : TmPresA (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) (some sc))) _ _ h3).lmt
  have f3 : FIA σ → RqDomPrio σ → BAs [specPtr sd] σ → FIA u3.2 ∧ RqDomPrio u3.2 ∧ BAs [specPtr sd] u3.2 := by
    intro a b c
    obtain ⟨a0, b0, c0⟩ := f0 a b c
    have g := (HT.ofTPres (by unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck; tpres)
      (BAs [specPtr sd]) (fun _ _ k h => h.ofTKeep k) :
      HT _ (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) (some sc)) _) u.2
        ⟨a0.ofTKeep tT.1, c0.ofTKeep tT.1⟩ _ h3
    exact ⟨g.1, (tT.2 b0).ofCells ((show CPres (ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) (some sc)) by
      unfold ifSporadicCurScAssertRefillUnblockCheck ifCondRefillUnblockCheck Fl4Spec.NonDet.maybeM; cpres) _ _ h3),
      g.2⟩
  obtain ⟨⟨fault, s4⟩, h4, hx⟩ := mem_bindA.1 hx
  obtain ⟨yf, hyf, gf⟩ := SIKA.tcbF k3 hks
  obtain ⟨ef, es⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbFault hyf h4)
  subst es
  rw [gf.fault] at ef
  subst ef
  rw [if_pos hcf, if_pos ⟨hg, Option.some_ne_none r⟩] at hx
  obtain ⟨yt, hyt, -⟩ := SIKA.tcbF k3 hks
  rw [nd_bind_one (getTcbObjRef_eq _ hyt), nd_pure_bind'] at hx
  have eyt : yt.tcbSchedContext = some sc := by
    obtain ⟨z, hz, ez⟩ := k3.tcbScA hks
    rw [hyt] at hz; cases hz; exact ez.trans hsc
  have flag : decide (yt.tcbSchedContext ≠ none ∧ ¬ (xs.tcbFault.elim false isTimeoutFault = true)) = true :=
    decide_eq_true ⟨by rw [eyt]; exact Option.some_ne_none _, htmo⟩
  have hp : x ∈ (replyPush (Z := Unit) (specPtr sd) (specPtr t) r true u3.2).1 := by
    rw [← flag]; exact hx
  exact ⟨u3.2, hp, k3, q0.trans (qT.trans q3), PreO.trans (UFrA.of_fr sf0) (PreO.trans uT uu),
    PreO.trans l0 (PreO.trans lT l3), f3⟩

/-- **The donating arm is `SIKA` with donation.** -/
theorem recvSendDon_run_sikA {i : ObjRef} {M N : ObjRef → Prop} {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (r : ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hcf : dd.senderIsCall = true ∨ xs.tcbFault ≠ none)
    (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (htmo : ¬ (xs.tcbFault.elim false isTimeoutFault = true)) {sc : ObjRef} (hsc : xs.tcbSchedContext = some sc)
    (hD : DonA σ (specPtr sd) xs) (hMt : M (specPtr t)) (hMs : M (specPtr sd))
    (hti : specPtr sd ≠ i) (hdi : specPtr t ≠ i) :
    ∀ x ∈ (specRecvSendA (specPtr t) e (some r) (specPtr sd :: q) σ).1, SIKA i M N true σ x.2 := by
  intro x hx
  obtain ⟨s1, hp, k, -⟩ := recvSendDon_prefixA (i := i) (M := M) (N := N) hPl sf hR hV htr hkt hks hal r hst hcase
    hcf hg htmo hsc hMs x hx
  exact (k.upTo).trans (replyPush_sikA (i := i) (M := M) (N := N) hks hD hMs hMt hti hdi true s1 k x hp)

/-- **The donating arm is `QStepA`**: the reply gains a caller, the sender's SC gains the reply. -/
theorem recvSendDon_run_stepA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (r : ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hcf : dd.senderIsCall = true ∨ xs.tcbFault ≠ none)
    (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (htmo : ¬ (xs.tcbFault.elim false isTimeoutFault = true)) {sc : ObjRef} (hsc : xs.tcbSchedContext = some sc) :
    ∀ x ∈ (specRecvSendA (specPtr t) e (some r) (specPtr sd :: q) σ).1, QStepA (some r) (some sc) σ x.2 := by
  intro x hx
  obtain ⟨s1, hp, k, qk, -⟩ := recvSendDon_prefixA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False)
    hPl sf hR hV htr hkt hks hal r hst hcase hcf hg htmo hsc trivial x hx
  have b := replyPush_stepA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False) (d := specPtr t) (r := r)
    hks true s1 k x hp
  rw [if_pos rfl, hsc] at b
  exact PreO.trans qk.toStep b

/-- **The donating arm is `QBlkRA`**: the SC gaining the reply is the sender's, active. -/
theorem recvSendDon_run_qbRA {i : ObjRef} {M N : ObjRef → Prop} {E' N' : Set ObjRef} {th : TypedHeapA} {kb : U64}
    (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (r : ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hcf : dd.senderIsCall = true ∨ xs.tcbFault ≠ none)
    (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (htmo : ¬ (xs.tcbFault.elim false isTimeoutFault = true)) {sc : ObjRef} (hsc : xs.tcbSchedContext = some sc)
    (hAct : ScActiveAtA σ sc) (hD : DonA σ (specPtr sd) xs) (hMt : M (specPtr t)) (hMs : M (specPtr sd))
    (hti : specPtr sd ≠ i) (hdi : specPtr t ≠ i) (hS : IpcSortedA E' N' σ) :
    ∀ x ∈ (specRecvSendA (specPtr t) e (some r) (specPtr sd :: q) σ).1,
      QBlkRA E' N' σ x.2 ∧ QStepA (some r) (some sc) σ x.2 := by
  intro x hx
  have K := recvSendDon_run_sikA (i := i) (M := M) (N := N) hPl sf hR hV htr hkt hks hal r hst hcase hcf hg htmo hsc
    hD hMt hMs hti hdi x hx
  have Q := recvSendDon_run_stepA hPl sf hR hV htr hkt hks hal r hst hcase hcf hg htmo hsc x hx
  refine ⟨⟨hS.of_sub Q.prio Q.ep Q.ntfn, fun A p y' k hp hr => ?_, K.domk⟩, Q⟩
  obtain ⟨y, k0, hy, a⟩ := Q.sc p y' k hp
  obtain ⟨y1, hy1, s⟩ := SIKA.scF K hy
  have rm : y'.scRefillMax = y.scRefillMax := by
    rw [hp] at hy1
    cases hy1
    exact s.rm
  have act : scActive y = true := (a hr).elim (A p y k0 hy) fun h => by
    cases h
    obtain ⟨z, n, hz, az⟩ := hAct
    rw [hy] at hz
    cases hz
    exact az
  unfold scActive at act ⊢
  rw [rm]; exact act

/-- **The frame of the donating arm**: only the receiver's buffer bytes change in user memory, and the sender is
blocked on the reply. -/
theorem recvSendDon_run_frA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (r : ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hcf : dd.senderIsCall = true ∨ xs.tcbFault ≠ none)
    (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (htmo : ¬ (xs.tcbFault.elim false isTimeoutFault = true)) {sc : ObjRef} (hsc : xs.tcbSchedContext = some sc) :
    ∀ x ∈ (specRecvSendA (specPtr t) e (some r) (specPtr sd :: q) σ).1,
      UFrA (BufBytesA (ipcBufOfA true xt)) σ x.2 ∧ StIs (specPtr sd) (.blockedOnReply r) x.2 := by
  intro x hx
  obtain ⟨s1, hp, -, -, u1, -⟩ := recvSendDon_prefixA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False)
    hPl sf hR hV htr hkt hks hal r hst hcase hcf hg htmo hsc trivial x hx
  refine ⟨PreO.trans u1 (PresR.ufrA (by unfold replyPush; spres) s1 x hp), ?_⟩
  exact replyPush_anyStIsA (specPtr sd) (specPtr t) r true s1 trivial x hp

/-- **`SwA` and the last machine time across the donating arm.** -/
theorem recvSendDon_run_swA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (r : ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hcf : dd.senderIsCall = true ∨ xs.tcbFault ≠ none)
    (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (htmo : ¬ (xs.tcbFault.elim false isTimeoutFault = true)) {sc : ObjRef} (hsc : xs.tcbSchedContext = some sc)
    (ht0 : xt.tcbSchedContext = none) (hD : DonA σ (specPtr sd) xs)
    (hti : specPtr sd ≠ σ.idleThread) (hdi : specPtr t ≠ σ.idleThread) (hsw : SwA σ)
    (hpt : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr t ∧ u ≠ specPtr sd) :
    ∀ x ∈ (specRecvSendA (specPtr t) e (some r) (specPtr sd :: q) σ).1,
      SwA x.2 ∧ x.2.machineState.lastMachineTime = σ.machineState.lastMachineTime := by
  intro x hx
  let M : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr sd
  obtain ⟨s1, hp, k, -, -, l1, -⟩ := recvSendDon_prefixA (i := σ.idleThread) (M := M) (N := fun _ => False)
    hPl sf hR hV htr hkt hks hal r hst hcase hcf hg htmo hsc (Or.inr rfl) x hx
  have g := swStepNDA k hsw (fun u e c => by rcases c with c | c; exacts [(hpt u e).1 c, (hpt u e).2 c])
  have K := replyPush_sikA (i := σ.idleThread) (M := M) (N := fun _ => False) hks hD (Or.inr rfl) (Or.inl rfl) hti hdi
    true s1 k x hp
  obtain ⟨ys, hys, es⟩ := k.tcbScA hks
  obtain ⟨yt, hyt, et⟩ := k.tcbScA hkt
  refine ⟨K.swA g.1 (fun u eu c => ?_) (fun _ u eu a b ha hb => ?_) (fun _ c => c.elim),
    ((replyPush_anyTmA _ _ _ _ s1 x hp).lmt).trans l1⟩
  · rcases c with c | c
    exacts [(hpt u (g.2 u eu)).1 c, (hpt u (g.2 u eu)).2 c]
  · have n := hpt u (g.2 u eu)
    have keep := replyPushDon_scKeepA (r := r) (v := a.tcbSchedContext) hys (es.trans hsc) hyt (et.trans ht0)
      (hD.keep hsc k) n.2 n.1 x hp
    exact keep (fun z hz => by rw [ha] at hz; cases hz; rfl) b hb

/-- **`SchedValidA` across the donating arm.** -/
theorem recvSendDon_run_schedValidA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (r : ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hcase : XferCaseA xs dd.senderCanGrant)
    (hcf : dd.senderIsCall = true ∨ xs.tcbFault ≠ none)
    (hg : dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true)
    (htmo : ¬ (xs.tcbFault.elim false isTimeoutFault = true)) {sc : ObjRef} (hsc : xs.tcbSchedContext = some sc)
    (ht0 : xt.tcbSchedContext = none) (hts : specPtr t ≠ specPtr sd)
    (hI : SchedValidA σ) (hDom : RqDomPrio σ) :
    ∀ x ∈ (specRecvSendA (specPtr t) e (some r) (specPtr sd :: q) σ).1, SchedValidA x.2 := by
  intro x hx
  have hFI : FIA σ := SchedValidA.toFIA hI
  have hBA : BAs [specPtr sd] σ := fun u hu y c ey hs' => by
    obtain rfl := List.mem_singleton.1 hu
    have : y = xs := KernelObject.tcb.inj (Option.some.inj (ey.symm.trans hks))
    subst this
    exact ⟨y, c, ey, hs', hFI.1.blk _ y c ey (by rw [hst]; rfl) hs'⟩
  obtain ⟨s1, hp, k, -, -, -, f⟩ := recvSendDon_prefixA (i := σ.idleThread) (M := fun _ => True) (N := fun _ => False)
    hPl sf hR hV htr hkt hks hal r hst hcase hcf hg htmo hsc trivial x hx
  obtain ⟨a, b, c⟩ := f hFI hDom hBA
  obtain ⟨ys, hys, es⟩ := k.tcbScA hks
  obtain ⟨yt, hyt, et⟩ := k.tcbScA hkt
  have act : ActTcbA s1 (specPtr sd) := c _ (List.mem_singleton.2 rfl) ys sc hys (es.trans hsc)
  have g := replyPushDonR_fia (r := r) (sc := sc) (d := specPtr t) (t := specPtr sd) hts s1
    ⟨a, b, act, fun z hz => by rw [hys] at hz; cases hz; exact es.trans hsc,
      fun z hz => by rw [hyt] at hz; cases hz; exact et.trans ht0⟩ x hp
  exact SchedValidB.toA g.1.1 g.1.2

end

end

end Fl4ProofsA64.P3.Sched

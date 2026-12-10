/-
P3 (aarch64, A64 P6 guest-B2, charge guard): **after the exhausted budget charge's timeout send the current thread is
not schedulable** (`fl4EndTimeslice true` taking `fl4HandleTimeout`), so `GuardFailA` holds there too.

Spec-level frame lemmas over `fl4SendIpc`'s branches: the sender's last write is `setThreadState` to a state that is not
runnable (`blockedOnSend` by `sendIpcBlocked`, `blockedOnReply` by `replyPush`, `inactive`), the receiver `dest` is not the
sender (the sender is runnable when `dest` is read `blockedOnReceive`), and everything after it (the receiver's state, the
refill check, `possibleSwitchTo`, `reschedule_required`) keeps the sender's TCB.

* `CtDeadA ct σ`: `ct`'s TCB is not runnable.
* `fl4DoFaultTransfer_keepA`: the fault transfer to a receiver other than the sender keeps the sender's TCB.
* `fl4SendIpc_ctDeadA`, `fl4HandleTimeout_ctDeadA`: the timeout send leaves the sender not runnable.

* `chargeTimeout_guardFailA`, `checkBudget_timeout_guardFailA`: the exhausted charge with the timeout send fails the guard.
* `ChargeGuardPremA`, `kentryChargeGuardA`: the entries' exhausted-charge premise, derived from `kentryChargeIrqA`'s
  plain `hSend` (no guard half) and the non-timeout charge cases.

No named premise (the entries' `hSend` is `kentryChargeIrqA`'s unchanged). New module.
-/
import Fl4ProofsA64.P3.Stage3ChargeGuardA
import Fl4ProofsA64.P3.Stage3BudgetFalseA
import Fl4ProofsA64.P3.ReplyLiveSpecA
import Fl4ProofsA64.P3.SigTcbKeepA
import Fl4ProofsA64.P3.RestartA
import Fl4ProofsA64.P3.SpecFrameIpcA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- The TCB of `ct` is not runnable. -/
def CtDeadA (ct : ObjRef) (σ : State Unit) : Prop :=
  ∃ x, σ.kheap ct = some (.tcb x) ∧ runnable x.tcbState = false

theorem CtDeadA.guardFail {τ : State Unit} (h : CtDeadA τ.curThread τ) : GuardFailA τ := by
  obtain ⟨x, hk, hr⟩ := h
  refine GuardFailA.of_notSchedA ?_
  unfold schedulable
  simp only [decide_eq_false_iff_not, not_and]
  intro h1
  simp [optPred, optMapSome, optMap, tcbsOfKh, tcbOf, hk, hr] at h1

/-! ## Writes at another object keep `ct`'s slot -/

theorem setObject_keepA {q ct : ObjRef} {o : KernelObject} {σ : State Unit} {r : Unit × State Unit} (hq : q ≠ ct)
    (h : r ∈ (setObject (Z := Unit) q o σ).1) : r.2.kheap ct = σ.kheap ct := by
  obtain ⟨-, -, e⟩ := setObject_memA h
  rw [e]
  exact Function.update_of_ne (Ne.symm hq) _ _

theorem threadSet_keepA {q ct : ObjRef} (f : Tcb → Tcb) {σ : State Unit} {r : Unit × State Unit} (hq : q ≠ ct)
    (h : r ∈ (threadSet (Z := Unit) f q σ).1) : r.2.kheap ct = σ.kheap ct := by
  obtain ⟨y1, hy1, h⟩ := h
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) q σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) q σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    exact setObject_keepA hq h

theorem setThreadState_keepA {q ct : ObjRef} (ts : ThreadState) {σ : State Unit} {r : Unit × State Unit}
    (hq : q ≠ ct) (h : r ∈ (setThreadState (Z := Unit) q ts σ).1) : r.2.kheap ct = σ.kheap ct := by
  unfold setThreadState at h
  obtain ⟨y, hy, h2⟩ := mem_bindA.1 h
  have e1 := threadSet_keepA _ hq hy
  rw [Notif.setThreadStateAct_eq] at h2
  have e2 : r = ((), Notif.stsAct y.2 q) := Set.mem_singleton_iff.1 h2
  rw [e2]
  show (Notif.stsAct y.2 q).kheap ct = _
  rw [Notif.stsAct_kheap]
  exact e1

/-- `ct`'s slot of the heap is kept. -/
def CtKP (ct : ObjRef) (σ σ' : State Unit) : Prop := σ'.kheap ct = σ.kheap ct

instance (ct : ObjRef) : PreO (CtKP ct) := ⟨fun _ => rfl, fun h1 h2 => h2.trans h1⟩

theorem setObject_ctkp {q ct : ObjRef} (o : KernelObject) (hq : q ≠ ct) : PresR (CtKP ct) (setObject (Z := Unit) q o) :=
  fun σ r h => setObject_keepA hq h

theorem asUser_keepA {α : Type} {q ct : ObjRef} (f : UserMonad α) {σ : State Unit} {r : α × State Unit}
    (hq : q ≠ ct) (h : r ∈ (asUser (Z := Unit) q f σ).1) : r.2.kheap ct = σ.kheap ct := by
  have : PresR (CtKP ct) (asUser (Z := Unit) q f) := by
    unfold asUser
    refine PresR.bind (PresR.getsThe _) (fun _ => ?_)
    refine PresR.bind_pure _ _ ?_
    refine PresR.bind (PresR.selectF _) (fun _ => ?_)
    refine PresR.bind_pure _ _ ?_
    exact PresR.bind (setObject_ctkp _ hq) (fun _ => PresR.pure _)
  exact this σ r h

theorem mem_pure_bindA {α β : Type} {a : α} {f : α → SMonad Unit β} {σ : State Unit} {r : β × State Unit} :
    r ∈ (((pure a : SMonad Unit α) >>= f) σ).1 ↔ r ∈ (f a σ).1 := by
  constructor
  · intro h
    obtain ⟨y, hy, hr⟩ := mem_bindA.1 h
    obtain rfl := mem_pureA hy
    exact hr
  · intro h
    exact mem_bindA.2 ⟨(a, σ), rfl, h⟩

/-! ## The fault transfer keeps the sender -/

theorem setMrs_keepA {q ct : ObjRef} (buf : Option ObjRef) (msgs : List Message)
    (hl : msgs.length ≤ msg_registers.length) {σ : State Unit} {r : LengthType × State Unit} (hq : q ≠ ct)
    (h : r ∈ (setMrs (Z := Unit) q buf msgs σ).1) : r.2.kheap ct = σ.kheap ct := by
  obtain ⟨y1, hy1, hr⟩ := h
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) q σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) q σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, hr⟩ := hr
    obtain rfl := mem_pureA hy2
    obtain ⟨y3, hy3, hr⟩ := hr
    obtain rfl := mem_pureA hy3
    obtain ⟨y4, hy4, hr⟩ := hr
    have e4 := setObject_keepA hq hy4
    obtain ⟨y5, hy5, hr⟩ := hr
    obtain rfl := mem_pureA hy5
    have hd : msgs.drop msg_registers.length = [] := List.drop_eq_nil_of_le hl
    have hr2 : r.2 = y4.2 := by
      cases buf with
      | none => rw [mem_pureA hr]
      | some pptr =>
        obtain ⟨y6, hy6, hr⟩ := hr
        dsimp only at hy6
        rw [hd, zipWithMx_nil_rightA] at hy6
        obtain rfl := mem_pureA hy6
        rw [mem_pureA hr]
    rw [hr2]; exact e4

theorem updConsumed_scOnlyA (sc : ObjRef) : PresR ScOnlyA (fl4SchedContextUpdateConsumed (Z := Unit) sc) := by
  unfold fl4SchedContextUpdateConsumed schedContextUpdateConsumedWith
  tckpres

/-- The timeout fault message keeps a TCB `x` of the heap and is short. -/
theorem fl4MakeFaultMsg_keepA (b : Data) (t ct : ObjRef) {σ : State Unit} {x : Tcb} (hk : σ.kheap ct = some (.tcb x))
    {r : (Data × List Data) × State Unit} (h : r ∈ (fl4MakeFaultMsg (Z := Unit) (.timeout b) t σ).1) :
    r.2.kheap ct = some (.tcb x) ∧ r.1.2.length ≤ 2 := by
  unfold fl4MakeFaultMsg at h
  dsimp only at h
  obtain ⟨y1, hy1, hx1⟩ := h
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some tcb =>
    rw [hg] at hy1'
    have e1 : y1 = (tcb, σ) := hy1'
    subst e1
    cases hsc : tcb.tcbSchedContext with
    | none =>
      simp only [hsc] at hx1
      have := mem_pureA hx1
      subst this
      exact ⟨hk, by simp⟩
    | some sc =>
      simp only [hsc] at hx1
      obtain ⟨y2, hy2, hx2⟩ := hx1
      have := mem_pureA hx2
      subst this
      exact ⟨(updConsumed_scOnlyA sc σ y2 hy2).1 _ _ hk (fun _ _ e => by cases e), by simp [wordsFromTime]⟩

set_option maxHeartbeats 4000000 in
/-- **The fault transfer of a timeout fault to a receiver other than the sender keeps the sender's TCB.** -/
theorem fl4DoFaultTransfer_keepA {ct d : ObjRef} (badge : Data) (buf : Option ObjRef) (hne : d ≠ ct)
    {σ σ' : State Unit} {x : Tcb} {b : Data} (hk : σ.kheap ct = some (.tcb x)) (hb : x.tcbFault = some (.timeout b))
    (h : ((), σ') ∈ (fl4DoFaultTransfer (Z := Unit) badge ct d buf σ).1) : σ'.kheap ct = some (.tcb x) := by
  unfold fl4DoFaultTransfer at h
  rw [nd_bind_oneSc (threadGet_eqSc _ hk)] at h
  rw [hb] at h
  dsimp only at h
  rw [nd_pure_bindSc] at h
  obtain ⟨⟨lm, σ3⟩, h3, h⟩ := mem_bindA.1 h
  obtain ⟨hk3, hlen⟩ := fl4MakeFaultMsg_keepA b ct ct hk h3
  obtain ⟨label, msg⟩ := lm
  dsimp only at h hlen hk3
  obtain ⟨⟨n, σ4⟩, h4, h⟩ := mem_bindA.1 h
  have e4 := setMrs_keepA buf msg (by rw [msg_registers_length_A]; omega) hne h4
  obtain ⟨⟨u5, σ5⟩, h5, h⟩ := mem_bindA.1 h
  have e5 := asUser_keepA _ hne h5
  have e6 := asUser_keepA _ hne h
  dsimp only at e4 e5 e6 ⊢
  rw [e6, e5, e4]
  exact hk3

/-! ## The send -/

theorem tk_keepA {α : Type} (m : SMonad Unit α) [hm : TKInst m] {σ : State Unit} {r : α × State Unit} {ct : ObjRef}
    {x : Tcb} (hk : σ.kheap ct = some (.tcb x)) (h : r ∈ (m σ).1) : r.2.kheap ct = some (.tcb x) :=
  hm.pres σ r h ct x hk

instance (f : Tcb → Option ObjRef) (r : ObjRef) : TKInst (getTcbObjRef (Z := Unit) f r) :=
  ⟨by unfold getTcbObjRef; tkres⟩

instance (t : ObjRef) (qs : List ObjRef) : TKInst (tcbAppend (Z := Unit) t qs) :=
  ⟨fun σ r h => by
    have e := (orderedInsert_spec _ _ _ _ (by unfold tcbAppend at h; exact h)).1
    rw [e]; exact fun _ _ hh => hh⟩

instance (t e : ObjRef) (b : Bool) : TKInst (tcbEpAppend (Z := Unit) t e b) := ⟨by unfold tcbEpAppend; tkres⟩

instance (f : (Option ObjRef → Option ObjRef) → Reply → Reply) (r : ObjRef) (o : Option ObjRef) :
    TKInst (setReplyObjRef (Z := Unit) f r o) := ⟨by unfold setReplyObjRef updateSkObjRef; tkres⟩

/-- The tail of a receive after the sender's write: the receiver runs, the refill check, `possibleSwitchTo`. -/
theorem recvTail_keepA {ct d : ObjRef} (hne : d ≠ ct) {σ σ' : State Unit} {y : Tcb}
    (hk : σ.kheap ct = some (.tcb y))
    (h : ((), σ') ∈ ((do setThreadState (Z := Unit) d .running
                         let destSc ← getTcbObjRef Tcb.tcbSchedContext d
                         ifSporadicCurScTestRefillUnblockCheck destSc
                         possibleSwitchTo d : SMonad Unit Unit) σ).1) : σ'.kheap ct = some (.tcb y) := by
  obtain ⟨⟨u1, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have e1 : σ1.kheap ct = some (.tcb y) := by rw [setThreadState_keepA _ hne h1]; exact hk
  obtain ⟨⟨sc, σ2⟩, h2, h⟩ := mem_bindA.1 h
  have e2 := tk_keepA _ e1 h2
  obtain ⟨⟨u3, σ3⟩, h3, h⟩ := mem_bindA.1 h
  have e3 : ScOnlyA σ2 σ3 :=
    (inferInstance : TcKInst (ifSporadicCurScTestRefillUnblockCheck (Z := Unit) sc)).pres σ2 _ h3
  have e3' := e3.1 ct _ e2 (fun _ _ e => by cases e)
  have e4 : ScOnlyA σ3 σ' := (inferInstance : TcKInst (possibleSwitchTo (Z := Unit) d)).pres σ3 _ h
  exact e4.1 ct _ e3' (fun _ _ e => by cases e)

theorem replyUnlinkTcb_keepA {ct t r : ObjRef} (hne : t ≠ ct) {σ σ' : State Unit} {x : Tcb}
    (hk : σ.kheap ct = some (.tcb x)) (h : ((), σ') ∈ (replyUnlinkTcb (Z := Unit) t r σ).1) :
    σ'.kheap ct = some (.tcb x) := by
  unfold replyUnlinkTcb at h
  obtain ⟨⟨rp, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have e1 := tk_keepA _ hk h1
  obtain ⟨⟨u2, σ2⟩, h2, h⟩ := mem_bindA.1 h
  have e2 := tk_keepA _ e1 h2
  obtain ⟨⟨ts, σ3⟩, h3, h⟩ := mem_bindA.1 h
  have e3 := tk_keepA _ e2 h3
  obtain ⟨⟨u4, σ4⟩, h4, h⟩ := mem_bindA.1 h
  have e4 := tk_keepA _ e3 h4
  obtain ⟨⟨u5, σ5⟩, h5, h⟩ := mem_bindA.1 h
  have e5 := tk_keepA _ e4 h5
  rw [setThreadState_keepA _ hne h]
  exact e5

set_option maxHeartbeats 4000000 in
/-- **The IPC transfer of a timeout fault keeps the sender's TCB.** -/
theorem fl4DoIpcTransfer_keepA {ct d : ObjRef} (ep : Option ObjRef) (badge : Badge) (grant : Bool) (hne : d ≠ ct)
    {σ σ' : State Unit} {x : Tcb} {b : Data} (hk : σ.kheap ct = some (.tcb x)) (hb : x.tcbFault = some (.timeout b))
    (h : ((), σ') ∈ (fl4DoIpcTransfer (Z := Unit) ct ep badge grant d σ).1) : σ'.kheap ct = some (.tcb x) := by
  unfold fl4DoIpcTransfer at h
  obtain ⟨⟨rb, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have e1 := tk_keepA _ hk h1
  obtain ⟨⟨fault, σ2⟩, h2, h⟩ := mem_bindA.1 h
  have e2 := threadGet_valA _ e1 h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  simp only [hb] at h
  exact fl4DoFaultTransfer_keepA badge rb hne e1 hb h

theorem sendIpcBlocked_deadA {ct ep : ObjRef} (badge : Badge) (cg cgr : Bool) {σ σ' : State Unit}
    (h : ((), σ') ∈ (sendIpcBlocked (Z := Unit) ct ep badge cg cgr false σ).1) : CtDeadA ct σ' := by
  unfold sendIpcBlocked at h
  obtain ⟨⟨u1, σ1⟩, h1, h2⟩ := mem_bindA.1 h
  obtain ⟨y, hy, hs⟩ := setThreadState_memA h1
  exact ⟨y, tk_keepA (tcbEpAppend (Z := Unit) ct ep false) hy h2, by rw [hs]; rfl⟩

theorem replyPush_deadA {ct d r : ObjRef} {σ σp : State Unit} {x : Tcb} (hk : σ.kheap ct = some (.tcb x))
    (h : ((), σp) ∈ (replyPush (Z := Unit) ct d r false σ).1) : CtDeadA ct σp := by
  unfold replyPush at h
  obtain ⟨⟨a1, σa⟩, ha, h⟩ := mem_bindA.1 h
  have ka := tk_keepA _ hk ha
  obtain ⟨⟨a2, σb⟩, hb', h⟩ := mem_bindA.1 h
  have kb := tk_keepA _ ka hb'
  obtain ⟨⟨a3, σc⟩, hc', h⟩ := mem_bindA.1 h
  have kc := tk_keepA _ kb hc'
  obtain ⟨⟨a4, σd⟩, hd', h⟩ := mem_bindA.1 h
  obtain ⟨y, hy, hs⟩ := setThreadState_memA hd'
  dsimp only at h
  unfold NonDet.when at h
  rw [if_neg (by simp)] at h
  have e9 := Prod.mk.inj (mem_pureA h)
  exact ⟨y, by rw [e9.2]; exact hy, by rw [hs]; rfl⟩

set_option maxHeartbeats 8000000 in
/-- **A timeout send leaves the (runnable, timeout-faulted) sender not runnable.** -/
theorem fl4SendIpc_ctDeadA (badge : Badge) (cg cgr : Bool) (ct ep : ObjRef) {σ σ' : State Unit} {x : Tcb} {b : Data}
    (hk : σ.kheap ct = some (.tcb x)) (hr : runnable x.tcbState = true) (hbf : x.tcbFault = some (.timeout b))
    (h : ((), σ') ∈ (fl4SendIpc (Z := Unit) true false badge cg cgr false ct ep σ).1) : CtDeadA ct σ' := by
  unfold fl4SendIpc at h
  obtain ⟨⟨e0, σ1⟩, h1, h⟩ := mem_bindA.1 h
  have k1 := tk_keepA _ hk h1
  dsimp only at h
  cases e0 with
  | idleEP => exact sendIpcBlocked_deadA badge cg cgr h
  | sendEP q => exact sendIpcBlocked_deadA badge cg cgr h
  | recvEP qs =>
    cases qs with
    | nil => exact absurd h (Set.notMem_empty _)
    | cons d q =>
      dsimp only at h
      obtain ⟨⟨u2, σ2⟩, h2, h⟩ := mem_bindA.1 h
      have k2 := tk_keepA _ k1 h2
      obtain ⟨⟨rs, σ3⟩, h3, h⟩ := mem_bindA.1 h
      have k3 := tk_keepA _ k2 h3
      have hrs_of : d = ct → rs = x.tcbState := fun hd => by
        subst hd
        exact (Prod.mk.inj (threadGet_valA _ k2 h3)).1
      dsimp only at h
      cases rs with
      | blockedOnReceive e0' r' dd =>
        have hne : d ≠ ct := fun hd => by
          have := hrs_of hd
          rw [← this] at hr
          simp [runnable] at hr
        dsimp only at h
        simp only [mem_pure_bindA] at h
        obtain ⟨⟨u5, σ5⟩, h5, h⟩ := mem_bindA.1 h
        have k5 := fl4DoIpcTransfer_keepA (some ep) badge cg hne k3 hbf h5
        obtain ⟨⟨u6, σ6⟩, h6, h⟩ := mem_bindA.1 h
        have k6 : σ6.kheap ct = some (.tcb x) := by
          cases r' with
          | none =>
            have := Prod.mk.inj (mem_pureA h6)
            rw [this.2]; exact k5
          | some rr => exact replyUnlinkTcb_keepA hne k5 h6
        obtain ⟨⟨scOpt, σ7⟩, h7, h⟩ := mem_bindA.1 h
        have k7 := tk_keepA _ k6 h7
        obtain ⟨⟨fault, σ8⟩, h8, h⟩ := mem_bindA.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (threadGet_valA _ k7 h8)
        dsimp only at h
        have hcond : (false = true) ∨ x.tcbFault ≠ none := Or.inr (by rw [hbf]; simp)
        rw [if_pos hcond] at h
        by_cases hcg : (cg = true ∨ cgr = true) ∧ r' ≠ none
        · rw [if_pos hcg] at h
          obtain ⟨⟨a, σp⟩, hp, h⟩ := mem_bindA.1 h
          obtain ⟨y, hy, hdead⟩ := replyPush_deadA k7 hp
          exact ⟨y, recvTail_keepA hne hy h, hdead⟩
        · rw [if_neg hcg] at h
          obtain ⟨⟨a, σp⟩, hp, h⟩ := mem_bindA.1 h
          obtain ⟨y, hy, hs⟩ := setThreadState_memA hp
          exact ⟨y, recvTail_keepA hne hy h, by rw [hs]; rfl⟩
      | _ =>
        first
          | exact absurd h (Set.notMem_empty _)
          | (obtain ⟨y, hy, -⟩ := mem_bindA.1 h; exact absurd hy (Set.notMem_empty _))

/-! ## The timeout handler -/

theorem getCap_tcbA {ct : ObjRef} {x : Tcb} {σ : State Unit} (hk : σ.kheap ct = some (.tcb x)) (i : CnodeIndex) :
    getCap (Z := Unit) (ct, i) σ = NonDet.assertOpt (tcbCnodeMap x i) σ := by
  unfold getCap
  dsimp only
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  exact nd_pure_bindSc _ _ σ

theorem isValidTmo_evalA {ct : ObjRef} {x : Tcb} {σ : State Unit} (hk : σ.kheap ct = some (.tcb x)) {c : Cap}
    (hc : tcbCnodeMap x (tcbCnodeIndex 4) = some c) :
    isValidTimeoutHandler (Z := Unit) ct σ = ({(isEpCap c, σ)}, False) := by
  unfold isValidTimeoutHandler
  rw [nd_pure_bindSc]
  rw [nd_bind_oneSc (show getCap (Z := Unit) (getTcbTimeoutHandlerPtr ct) σ = ({(c, σ)}, False) by
    rw [show getTcbTimeoutHandlerPtr ct = (ct, tcbCnodeIndex 4) from rfl, getCap_tcbA hk, hc]; rfl)]
  exact nd_pure_applySc _ _

theorem fl4SendFaultIpc_deadA {ct : ObjRef} (cap : Cap) (hcap : isEpCap cap = true) (b : Data)
    {σ σ' : State Unit} {w : Bool} {x : Tcb} (hk : σ.kheap ct = some (.tcb x)) (hr : runnable x.tcbState = true)
    (h : (w, σ') ∈ (fl4SendFaultIpc (Z := Unit) ct cap (.timeout b) false σ).1) : CtDeadA ct σ' := by
  cases cap with
  | endpointCap r bd rights =>
    unfold fl4SendFaultIpc at h
    dsimp only at h
    obtain ⟨⟨u1, σ1⟩, h1, h⟩ := mem_bindA.1 h
    rw [threadSet_eqSc _ hk] at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h1)
    obtain ⟨⟨u2, σ2⟩, h2, h⟩ := mem_bindA.1 h
    have hd := fl4SendIpc_ctDeadA bd _ _ ct r (x := { x with tcbFault := some (.timeout b) }) (b := b)
      (updKSc_same _ _ _) hr rfl h2
    obtain rfl := (Prod.mk.inj (mem_pureA h)).2
    exact hd
  | _ => simp [isEpCap] at hcap

theorem fl4HandleTimeout_deadA {ct : ObjRef} (b : Data) {σ σ' : State Unit} {x : Tcb}
    (hk : σ.kheap ct = some (.tcb x)) (hr : runnable x.tcbState = true)
    (hv : ∃ c, tcbCnodeMap x (tcbCnodeIndex 4) = some c ∧ isEpCap c = true)
    (h : ((), σ') ∈ (fl4HandleTimeout (Z := Unit) ct (.timeout b) σ).1) : CtDeadA ct σ' := by
  obtain ⟨c, hc, hep⟩ := hv
  unfold fl4HandleTimeout at h
  rw [nd_bind_oneSc (isValidTmo_evalA hk hc)] at h
  rw [nd_bind_oneSc (assert_trueSc hep σ)] at h
  rw [mem_pure_bindA] at h
  obtain ⟨⟨cap, σ3⟩, h3, h5⟩ := mem_bindA.1 h
  clear h
  rw [show getTcbTimeoutHandlerPtr ct = (ct, tcbCnodeIndex 4) from rfl, getCap_tcbA hk, hc] at h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_pureA h3)
  obtain ⟨⟨w, σ4⟩, h4, h6⟩ := mem_bindA.1 h5
  have e4 := (Prod.mk.inj (mem_pureA h6)).2
  rw [e4]
  exact fl4SendFaultIpc_deadA cap hep b hk hr h4

theorem isValidTmo_noneA {ct : ObjRef} {x : Tcb} {σ : State Unit} (hk : σ.kheap ct = some (.tcb x))
    (hc : tcbCnodeMap x (tcbCnodeIndex 4) = none) {r : Bool × State Unit}
    (h : r ∈ (isValidTimeoutHandler (Z := Unit) ct σ).1) : False := by
  unfold isValidTimeoutHandler at h
  rw [nd_pure_bindSc] at h
  obtain ⟨y, hy, -⟩ := mem_bindA.1 h
  rw [show getTcbTimeoutHandlerPtr ct = (ct, tcbCnodeIndex 4) from rfl, getCap_tcbA hk, hc] at hy
  exact absurd hy (Set.notMem_empty _)

set_option maxHeartbeats 4000000 in
/-- **`fl4EndTimeslice true` taking the timeout send leaves the current thread not runnable.** -/
theorem fl4EndTimeslice_deadA {σ σ' : State Unit} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap σ.curThread = some (.tcb x)) (hky : σ.kheap σ.curSc = some (.schedContext y n))
    (hper : y.scPeriod ≠ 0) (hvm : x.tcbState ≠ .ext .runningVM) (hr : runnable x.tcbState = true)
    (hv : ∀ c, tcbCnodeMap x (tcbCnodeIndex 4) = some c → isEpCap c = true)
    (h : ((), σ') ∈ (fl4EndTimeslice (Z := Unit) true σ).1) : CtDeadA σ.curThread σ' := by
  unfold fl4EndTimeslice at h
  rw [nd_gets_bindSc] at h
  dsimp only at h
  have e1 : isRoundRobin (Z := Unit) σ.curSc σ = ({(decide (y.scPeriod = 0), σ)}, False) := by
    unfold isRoundRobin
    rw [nd_bind_oneSc (Sched.getSchedContext_eqA hky)]
    exact nd_pure_applySc _ _
  rw [nd_bind_oneSc e1, nd_gets_bindSc] at h
  have e2 : getThreadState (Z := Unit) σ.curThread σ = ({(x.tcbState, σ)}, False) := threadGet_eqSc _ hk
  rw [nd_bind_oneSc e2] at h
  revert h
  cases hts : x.tcbState <;> (try cases (‹ExtThreadState›)) <;> (try exact fun _ => absurd hts hvm)
  all_goals
    intro h
    try dsimp only at h
    cases hc : tcbCnodeMap x (tcbCnodeIndex 4) with
    | none =>
      obtain ⟨y1, hy1, -⟩ := mem_bindA.1 h
      exact (isValidTmo_noneA hk hc hy1).elim
    | some c =>
      rw [nd_bind_oneSc (isValidTmo_evalA hk hc)] at h
      try dsimp only at h
      rw [if_pos ⟨rfl, by rw [decide_eq_true_eq]; exact hper, hv c hc⟩] at h
      rw [nd_bind_oneSc (Sched.getSchedContext_eqA hky)] at h
      exact fl4HandleTimeout_deadA _ hk hr ⟨c, hc, hv c hc⟩ h

set_option maxHeartbeats 4000000 in
/-- **The exhausted charge with the timeout send fails the guard** (`¬ NoTimeoutA`). -/
theorem chargeTimeout_guardFailA {σ τ : State Unit} {used : Ticks} (hnt : ¬ NoTimeoutA used σ)
    (m : ((), τ) ∈ (fl4ChargeBudget (Z := Unit) used true σ).1) : GuardFailA τ := by
  unfold NoTimeoutA at hnt
  push_neg at hnt
  obtain ⟨σ1, hhead, hsch, x, y, n, hkx, hky, hns⟩ := hnt
  unfold NoSendAtA at hns
  push_neg at hns
  obtain ⟨hper, hvm, hvalid⟩ := hns
  have B1 : BScalA σ σ1 := fl4ChargeHead_bsA _ _ σ _ (by rw [hhead]; exact Set.mem_singleton _)
  unfold fl4ChargeBudget at m
  rw [nd_gets_bindSc, nd_bind_oneSc hhead] at m
  obtain ⟨⟨⟨⟩, σ2⟩, h2, m⟩ := mem_bindA.1 m
  have e2 : σ2 = { σ1 with consumedTime := 0 } :=
    (Prod.mk.inj (show ((), σ2) = ((), { σ1 with consumedTime := 0 }) from h2)).2
  subst e2
  rw [nd_gets_bindSc, nd_gets_bindSc] at m
  dsimp only at m
  have hct1 : σ1.curThread = σ.curThread := B1.ct
  have hcs1 : σ1.curSc = σ.curSc := B1.csc
  have hsch' : schedulable σ1.curThread { σ1 with consumedTime := 0 } = true := by rw [hct1]; exact hsch
  unfold NonDet.when at m
  rw [if_pos hsch'] at m
  obtain ⟨⟨⟨⟩, σ3⟩, h3, m⟩ := mem_bindA.1 m
  obtain ⟨⟨⟨⟩, σ4⟩, h4, h5⟩ := mem_bindA.1 m
  have eτ : τ = { σ4 with reprogramTimer := true } :=
    (Prod.mk.inj (show (((), τ) : Unit × State Unit) = ((), { σ4 with reprogramTimer := true }) from h5)).2
  have B3 : BLA { σ1 with consumedTime := 0 } σ3 := fl4EndTimeslice_blA _ _ h3
  obtain ⟨-, -, x', hx', hrun⟩ := schedulable_actA hsch'
  have hxx : x' = x := by
    have h1 : σ1.kheap σ1.curThread = some (.tcb x') := hx'
    rw [hct1, hkx] at h1
    exact (KernelObject.tcb.inj (Option.some.inj h1)).symm
  subst hxx
  have hk2 : ({ σ1 with consumedTime := 0 } : State Unit).kheap ({ σ1 with consumedTime := 0 } : State Unit).curThread =
      some (.tcb x') := by
    show σ1.kheap σ1.curThread = _
    rw [hct1]; exact hkx
  have hky2 : ({ σ1 with consumedTime := 0 } : State Unit).kheap ({ σ1 with consumedTime := 0 } : State Unit).curSc =
      some (.schedContext y n) := by
    show σ1.kheap σ1.curSc = _
    rw [hcs1]; exact hky
  have hv : ∀ c, tcbCnodeMap x' (tcbCnodeIndex 4) = some c → isEpCap c = true := by
    intro c hc
    by_contra hne
    apply hvalid
    rw [isValidTmo_evalA (σ := { σ1 with consumedTime := 0 }) (x := x') (by rw [← hct1]; exact hk2) hc]
    have : isEpCap c = false := by simpa using hne
    rw [this]
  have hd := fl4EndTimeslice_deadA hk2 hky2 hper hvm hrun hv h3
  obtain ⟨hlow, hkh, hrl, hcur⟩ := rescheduleRequired_lowerA (r := ((), σ4)) h4
  have ect : τ.curThread = σ1.curThread := by rw [eτ]; show σ4.curThread = _; rw [hcur]; exact B3.ct
  obtain ⟨x2, hx2, hr2⟩ := hd
  refine CtDeadA.guardFail ⟨x2, ?_, hr2⟩
  rw [ect, eτ]
  show σ4.kheap σ1.curThread = _
  rw [hkh]
  exact hx2

/-- **The exhausted `fl4CheckBudget` with the timeout send fails the guard**: the insufficient-refill branch is
`fl4ChargeBudget consumed true` followed by `pure false`. -/
theorem checkBudget_timeout_guardFailA {σ τ : State Unit} {b : Bool}
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hnt : ¬ NoTimeoutA σ.consumedTime σ)
    (m : (b, τ) ∈ (fl4CheckBudget (Z := Unit) σ).1) : GuardFailA τ := by
  unfold fl4CheckBudget at m
  rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc hex] at m
  rw [if_neg (by decide)] at m
  rw [nd_gets_bindSc] at m
  obtain ⟨⟨u, τ0⟩, hm, h2⟩ := mem_bindA.1 m
  obtain ⟨-, rfl⟩ := Prod.mk.inj (mem_pureA h2)
  exact chargeTimeout_guardFailA hnt hm


/-! ## The exhausted-charge premise of the entries -/

section charge
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The exhausted-charge premise of the VGIC / vPPI entries** (the `hSend` family): the budget charge's record and
the failed guard. Discharged by `chargeSteps_guardFailA` (`Stage3ChargeGuardA`) on the charges without the timeout
send; the timeout send is the entry tops' `hSend`. -/
def ChargeGuardPremA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (AR' : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) : Prop :=
  ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
    fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
    JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
    ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
    fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
    sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
      fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ GuardFailA τ ⦄


set_option maxHeartbeats 2000000 in
/-- **`ChargeGuardPremA` from the charge's cases** (`kentryChargeIrqA` with the guard): the charges without the timeout
send by `JStage3A.checkBudgetNoSendA` and `chargeSteps_guardFailA`; the timeout send by `checkBudget_timeout_guardFailA`
(`Stage3ChargeTmoA`) from the entry tops' plain `hSend`. -/
theorem kentryChargeGuardA {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (T : ∀ s1 a1 σ1, JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → EntryValidFromA (st := st) Z m κ Clock s1 σ1)
    (hA : P0.ArchTotal ar)
    (hSend : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m →
      ChargeEntryA st Ac s1 → CurInvA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      ¬ NoTimeoutA σ1.consumedTime σ1 →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ := by
  intro s1 a1 σ1 hu e1 J1 En1 V1 CI1 R1 Act1 Cl1 hex
  have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans e1)))).2.symm
  have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
  have ni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [eσ1]; exact hni
  by_cases hns : NoTimeoutA σ1.consumedTime σ1
  · refine WP.spec_mono (J1.checkBudgetNoSendA sw1 CI1 Act1 (J1.curScOnCoreA hCs one) ni1 Cl1 (T s1 a1 σ1 J1) hag
      (hmb a1) (hLimit a1) hex hns hA En1) ?_
    rintro r ⟨τ, h, Q, -, -, CS, -⟩
    refine ⟨τ, h, Q, ?_⟩
    obtain ⟨t, hkt, hB, -⟩ := CI1.tcb
    obtain ⟨z, j, hz, ho⟩ := J1.sr.inv.back _ _ _ hkt hB
    have hsc : ∀ y k, σ1.kheap σ1.curSc = some (.schedContext y k) → y.scTcb = some σ1.curThread := by
      intro y k hy; rw [hy] at hz; cases hz; exact ho
    exact chargeSteps_guardFailA CS hsc CI1.sc hkt
  · refine WP.spec_mono (hSend s1 a1 σ1 hu e1 J1 En1 CI1 Act1 Cl1 hex hns) ?_
    rintro r ⟨τ, h, Q⟩
    refine ⟨τ, h, Q, checkBudget_timeout_guardFailA (b := r.1) hex hns ?_⟩
    rw [h]; exact Set.mem_singleton _

end charge

end

end Fl4ProofsA64.P3

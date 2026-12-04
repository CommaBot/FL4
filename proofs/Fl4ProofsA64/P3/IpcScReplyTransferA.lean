/-
P3 (AArch64): live Reply dispatch and its SC budget test.
The budget decision and timeout payload use MCS's FL4 extension.
[S] A local switch or postpone uses the receiver's affinity and the SC's core.
[P] The concrete minimum budget is the shared FL4 platform value.
-/
import Fl4ProofsA64.P3.IpcScRemoveTopA
import Fl4ProofsA64.P3.ScConsA
import Fl4ProofsA64.P3.ScRefillA
import Fl4ProofsA64.P3.ScSetStateA
import Fl4ProofsA64.P3.DelSpecA
import Fl4SpecA64.Ext.Reply

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Sched Notif Fl4Spec Fl4SpecA64

noncomputable section

theorem fl4ReplyDetachedA {σ : State Unit} {t r : ObjRef} {grant : Bool} {x : Reply}
    (hk : σ.kheap r = some (.reply x)) (h : x.replyTcb = none) :
    fl4DoReplyTransfer (Z := Unit) t r grant σ = ({((), σ)}, False) := by
  unfold fl4DoReplyTransfer
  rw [nd_bind_oneSc (getReplyTcb_eq hk), h]
  rfl

/-- The fault-reply payload and state transition before the SC tail. -/
def replyFaultBodyA (sender receiver : ObjRef) (fault : Fault) : SMonad Unit Unit := do
  let mi ← getMessageInfo sender
  let buf ← lookupIpcBuffer false sender
  let mrs ← getMrs sender buf mi
  let restart ← fl4HandleFaultReply fault receiver mi.miLabel mrs
  threadSet (fun tcb => { tcb with tcbFault := none }) receiver
  setThreadState receiver (if restart then .restart else .inactive)

/-- An ineligible refill either delivers a new timeout or postpones the SC. -/
def replyLateSpecA (receiver : ObjRef) (fault : Option Fault) (sc : SchedContext)
    (scPtr : ObjRef) : SMonad Unit Unit := do
  let tcb ← NonDet.getsThe (getTcb receiver)
  if isEpCap tcb.tcbTimeoutHandler ∧ ¬(fault.elim false isTimeoutFault = true)
  then fl4HandleTimeout receiver (.timeout sc.scBadge)
  else postpone scPtr

/-- The FL4 SC tail uses the receiver's state after the normal or fault reply. -/
def replyTailSpecA (receiver : ObjRef) (fault : Option Fault) : SMonad Unit Unit := do
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext receiver
  let state ← getThreadState receiver
  NonDet.when (scOpt ≠ none ∧ runnable state) <| do
    let scPtr ← NonDet.assertOpt scOpt
    let sc ← getSchedContext scPtr
    let curtime ← NonDet.gets fun s : State Unit => s.curTime
    if refillReady curtime (refillHd sc) ∧ fl4RefillSufficient 0 (refillHd sc)
    then possibleSwitchTo receiver
    else replyLateSpecA receiver fault sc scPtr

/-- **The tail takes the timeout send** at `σ`: `t` is runnable with a bound SC whose head is not ready and
sufficient, its timeout handler is an endpoint cap and its original fault is not a timeout fault. -/
def ReplyTmoCondA (σ : State Unit) (t : ObjRef) (fault : Option Fault) : Prop :=
  ∃ x p y k, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some p ∧ runnable x.tcbState = true ∧
    σ.kheap p = some (.schedContext y k) ∧
    ¬(refillReady σ.curTime (refillHd y) = true ∧ fl4RefillSufficient 0 (refillHd y) = true) ∧
    isEpCap x.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true)

theorem reply_bind_assocA {α β γ : Type} (m : SMonad Unit α)
    (f : α → SMonad Unit β) (g : β → SMonad Unit γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  exact nd_bind_assocSc m f g s

/-- A live FL4 Reply outcome from the exact remove, refill, transfer and
scheduling successors. The original fault selects the late-refill branch. -/
theorem fl4ReplyLive_memA {σ σ1 σ2 σ3 σ4 : State Unit} {sender r t : ObjRef}
    {grant : Bool} {x : Reply} {y y2 : Tcb}
    (hk : σ.kheap r = some (.reply x)) (ht : x.replyTcb = some t)
    (hkt : σ.kheap t = some (.tcb y)) (hs : y.tcbState = .blockedOnReply r)
    (h1 : replyRemove (Z := Unit) t r σ = ({((), σ1)}, False))
    (h2 : (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False))
    (hk2 : σ2.kheap t = some (.tcb y2))
    (h3 : (y2.tcbFault = none ∧ ((), σ3) ∈ ((fl4DoIpcTransfer (Z := Unit)
      sender none 0 grant t >>= fun _ => setThreadState t .running) σ2).1) ∨
      ∃ f, y2.tcbFault = some f ∧ ((), σ3) ∈ (replyFaultBodyA sender t f σ2).1)
    (h4 : ((), σ4) ∈ (replyTailSpecA t y2.tcbFault σ3).1) :
    ((), σ4) ∈ (fl4DoReplyTransfer (Z := Unit) sender r grant σ).1 := by
  unfold fl4DoReplyTransfer
  rw [nd_bind_oneSc (getReplyTcb_eq hk), ht]
  simp only [NonDet.maybeM]
  rw [nd_bind_oneSc (getThreadState_eq hkt), hs]
  dsimp only
  rw [nd_bind_oneSc (assert_trueSc (show r = r from rfl) σ), nd_bind_oneSc h1]
  rw [← nd_bind_assocSc (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t)
    ifSporadicCurScTestRefillUnblockCheck, nd_bind_oneSc h2, nd_bind_oneSc (threadGet_eq _ hk2)]
  rcases h3 with ⟨hf, hm⟩ | ⟨f, hf, hm⟩
  · rw [hf] at h4 ⊢
    have hu := mem_bind_ndD (f := fun _ => replyTailSpecA t none) hm h4
    rw [reply_bind_assocA] at hu
    exact hu
  · rw [hf] at h4 ⊢
    have hu := mem_bind_ndD (f := fun _ => replyTailSpecA t (some f)) hm h4
    simp only [replyFaultBodyA, reply_bind_assocA] at hu
    exact hu

theorem replyTailSpec_skipA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x))
    (h : x.tcbSchedContext = none ∨ runnable x.tcbState = false) (fault : Option Fault) :
    replyTailSpecA t fault σ = ({((), σ)}, False) := by
  unfold replyTailSpecA
  rw [nd_bind_oneSc (getTcbObjRef_eq _ hk), nd_bind_oneSc (getThreadState_eq hk)]
  unfold NonDet.when
  rw [if_neg (by rcases h with h | h <;> simp [h])]
  rfl

theorem replyTailSpec_runA {σ : State Unit} {t sc : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hs : x.tcbSchedContext = some sc)
    (hr : runnable x.tcbState = true) (hc : σ.kheap sc = some (.schedContext y n))
    (fault : Option Fault) :
    replyTailSpecA t fault σ =
      (if refillReady σ.curTime (refillHd y) ∧ fl4RefillSufficient 0 (refillHd y)
      then possibleSwitchTo t else replyLateSpecA t fault y sc) σ := by
  unfold replyTailSpecA
  rw [nd_bind_oneSc (getTcbObjRef_eq _ hk), nd_bind_oneSc (getThreadState_eq hk)]
  unfold NonDet.when
  rw [if_pos (by simp [hs, hr]), hs]
  change (NonDet.pure sc >>= _) σ = _
  rw [nd_bind_oneSc (show (NonDet.pure sc : SMonad Unit ObjRef) σ = ({(sc, σ)}, False) from rfl),
    nd_bind_oneSc (Sched.getSchedContext_eqA hc), nd_gets_bindSc]

/-- On the normal-message arm, use the existing IPC transfer proof with the
FL4 operation. No legacy timer agreement is needed for this selector. -/
theorem fl4ReplyNormalTransferA {σ : State Unit} {sender receiver : ObjRef} {x y : Tcb}
    (hx : σ.kheap sender = some (.tcb x)) (hy : σ.kheap receiver = some (.tcb y))
    (hf : x.tcbFault = none) (grant : Bool) :
    fl4DoIpcTransfer (Z := Unit) sender none 0 grant receiver σ =
      doIpcTransfer (Z := Unit) sender none 0 grant receiver σ := by
  unfold fl4DoIpcTransfer doIpcTransfer
  repeat rw [nd_bind_oneSc (lookupIpcBuffer_eqA hy true)]
  repeat rw [nd_bind_oneSc (threadGet_eq _ hx)]
  rw [hf]

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The detached slot has no backpointer. The concrete and spec transfers
both leave the state unchanged. -/
theorem replyDetached_refinesA {s : S} {a : A} {σ : State Unit} {sender r : U64} {grant : Bool}
    {x : Reply} (hk : σ.kheap (specPtr r) = some (.reply x)) (ha : x.replyTcb = none)
    (hc : obj.Reply.tcb st r s = ok 0#u64) :
    ipc.do_reply_transfer st ar s a sender r grant = ok (s, a) ∧
      fl4DoReplyTransfer (Z := Unit) (specPtr sender) (specPtr r) grant σ = ({((), σ)}, False) := by
  refine ⟨?_, fl4ReplyDetachedA hk ha⟩
  unfold ipc.do_reply_transfer
  rw [hc, bind_ok, eq_of_spec_fd (P1.obj.Tcb.is_null.spec _), bind_ok]
  rfl

/-- The CapFault reply does not copy registers and selects Restart. -/
theorem replyHandleCapFaultA (s : S) (a : A) (sender receiver : U64)
    (h : obj.Tcb.fault_type st receiver s = ok fl4_abi.consts.fault.CapFault) :
    faults.handle_fault_reply st ar s a receiver sender ⦃ out => out = (true, s, a) ⦄ := by
  unfold faults.handle_fault_reply
  refine WP.spec_bind (P0.msg.msg_info.p0 st s sender L.total) ?_
  intro tag _
  simp only [h, bind_ok, if_pos rfl, if_true, WP.spec_ok]

/-- FL4 short-circuits the budget check on a late refill. This exact
read-only branch also supplies an abstract Boolean when it is early. -/
theorem fl4ReplyBudgetTestA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (ha : scActive x = true)
    (hm : Fl4MinBudgetAgreeA ar a) :
    (do
      let ready ← sporadic.ready st s sc
      if ready then sporadic.sufficient st ar s a sc 0#u64 else ok false) ⦃ b =>
        b = (refillReady σ.curTime (refillHd x) && fl4RefillSufficient 0 (refillHd x)) ⦄ := by
  refine WP.spec_bind (ready_refinesA H.scr H.sch.time hc hk ha) ?_
  intro b hb
  rw [getScRefillReady_eqA hk (H.inv.ne hk ha)] at hb
  have he := (nd_one_injA hb).1
  cases b
  · have hready : refillReady σ.curTime (refillHd x) = false := he
    simp only [Bool.false_eq_true, ↓reduceIte, hready, Bool.false_and, WP.spec_ok]
  · have hready : refillReady σ.curTime (refillHd x) = true := he
    simp only [↓reduceIte, hready, Bool.true_and]
    exact WP.spec_mono (fl4_sufficient_refinesA a H.scr hc hk ha 0#u64 hm) fun _ h => h.symm

variable (st ar) in
/-- The concrete late-refill branch of Reply. A timeout is issued only
when the handler is valid and the original fault was not already a timeout. -/
def replyLateProgramA (s : S) (a : A) (t sc ft : U64) : Result (S × A) := do
  let valid ← faults.valid_timeout_handler st s t
  if valid then
    if ft != fl4_abi.consts.fault.Timeout then
      let badge ← obj.Sc.badge st sc s
      faults.handle_timeout st ar s a t (.Timeout badge)
    else
      let s' ← sched.postpone st s sc
      ok (s', a)
  else
    let s' ← sched.postpone st s sc
    ok (s', a)

/-- Resolve the late branch using the actual timeout-handler and original
fault tag. [J] The timeout send consumes the row-12 FL4 transfer operation.
The postpone case carries the local release-queue successor. -/
theorem replyLate_refinesA {s : S} {a : A} {σ : State Unit}
    {t sc ft badge : U64} {q : ObjRef} {x : Tcb} {y : SchedContext} {fault : Option Fault}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hv : faults.valid_timeout_handler st s t = ok (isEpCap x.tcbTimeoutHandler))
    (hf : (ft != fl4_abi.consts.fault.Timeout) = !fault.elim false isTimeoutFault)
    (hb : obj.Sc.badge st sc s = ok badge) (hbadge : badge.bv = y.scBadge)
    {R : S → A → State Unit → Prop}
    (timeout : isEpCap x.tcbTimeoutHandler = true → fault.elim false isTimeoutFault = false →
      faults.handle_timeout st ar s a t (.Timeout badge) ⦃ r =>
        ∃ σ', ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ).1 ∧ R r.1 r.2 σ' ⦄)
    (postponed : ¬(isEpCap x.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true)) →
      sched.postpone st s sc ⦃ s' => ∃ σ', ((), σ') ∈ (postpone (Z := Unit) q σ).1 ∧ R s' a σ' ⦄) :
    replyLateProgramA st ar s a t sc ft ⦃ r =>
      ∃ σ', ((), σ') ∈ (replyLateSpecA (specPtr t) fault y q σ).1 ∧ R r.1 r.2 σ' ⦄ := by
  unfold replyLateProgramA
  rw [hv, bind_ok, hf]
  have hs : replyLateSpecA (specPtr t) fault y q σ =
      (if isEpCap x.tcbTimeoutHandler ∧ ¬(fault.elim false isTimeoutFault = true)
        then fl4HandleTimeout (specPtr t) (.timeout y.scBadge) else postpone q) σ := by
    unfold replyLateSpecA
    rw [nd_bind_oneSc (getTcb_eq hk)]
  by_cases h : isEpCap x.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true)
  · have hfalse : fault.elim false isTimeoutFault = false := Bool.eq_false_of_not_eq_true h.2
    rw [if_pos h.1]
    simp only [hfalse, Bool.not_false, ↓reduceIte, hb, bind_ok]
    refine WP.spec_mono (timeout h.1 hfalse) ?_
    rintro r ⟨σ', hm, hR⟩
    exact ⟨σ', by rw [hs, if_pos h, ← hbadge]; exact hm, hR⟩
  · have hp : (do let s' ← sched.postpone st s sc; ok (s', a)) ⦃ r =>
        ∃ σ', ((), σ') ∈ (replyLateSpecA (specPtr t) fault y q σ).1 ∧ R r.1 r.2 σ' ⦄ := by
      refine WP.spec_bind (postponed h) ?_
      rintro s' ⟨σ', hm, hR⟩
      exact (WP.spec_ok _).2 ⟨σ', by rw [hs, if_neg h]; exact hm, hR⟩
    cases hv' : isEpCap x.tcbTimeoutHandler
    · simpa only [hv', Bool.false_eq_true, ↓reduceIte] using hp
    · have hf' : fault.elim false isTimeoutFault = true := by
        by_contra hne
        exact h ⟨hv', hne⟩
      simpa only [hv', hf', Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hp

variable (st ar) in
/-- The concrete runnable tail. The readiness test short-circuits the
minimum-budget observation. -/
def replyTailProgramA (s : S) (a : A) (t ft : U64) : Result (S × A) := do
  let sc ← obj.Tcb.sc st t s
  let empty ← obj.Sc.is_null sc
  if empty then ok (s, a) else
    let run ← sched.is_runnable st s t
    if run then
      let eligible ← do
        let ready ← sporadic.ready st s sc
        if ready then sporadic.sufficient st ar s a sc 0#u64 else ok false
      if eligible then
        let s' ← sched.possible_switch_to st s t
        ok (s', a)
      else replyLateProgramA st ar s a t sc ft
    else ok (s, a)

private theorem replyRunnableA {s : S} {σ : State Unit} {T : Set U64} {t : U64} {x : Tcb}
    (H : StEqA T (L.mem s) σ) (ht : t ∈ T) (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    sched.is_runnable st s t = ok (runnable x.tcbState) := by
  have hc := H t ht x hk
  have hr := runnable_iffA hc
  have hread := eq_of_spec_fd (P1.obj.Tcb.state.spec (st := st) s t)
  unfold sched.is_runnable
  rw [hread, bind_ok]
  by_cases h : runnable x.tcbState = true
  · obtain h0 | h1 | h2 := hr.2 h
    · simp [h, h0]
    · simp [h, h1]
    · simp [h, h2]
  · have h0 : L.mem s (stA t) ≠ sched.TS_RUNNING := fun e => h (hr.1 (Or.inl e))
    have h1 : L.mem s (stA t) ≠ sched.TS_RESTART := fun e => h (hr.1 (Or.inr (Or.inl e)))
    have h2 : L.mem s (stA t) ≠ sched.TS_RUNNING_VM := fun e => h (hr.1 (Or.inr (Or.inr e)))
    rw [if_neg h0, if_neg h1, decide_eq_false h2, Bool.eq_false_of_not_eq_true h]

/-- The runnable tail takes the real local scheduler switch when the
refill is eligible. [J] The late continuation supplies either the local
postpone successor or the FL4 timeout-send successor. -/
theorem replyTail_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    (hst : StEqA Z.T (L.mem s) σ) {t ft : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (hmb : Fl4MinBudgetAgreeA ar a)
    (fault : Option Fault)
    (active : ∀ sc y n, L.mem s (scA t) = sc → sc ≠ 0#u64 →
      σ.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true)
    {R : S → A → State Unit → Prop}
    (same : R s a σ)
    (afterSwitch : ∀ s' σ' Q', SchedSRA st { Z with Q := Q' } m κ s' σ' →
      σ'.kheap = σ.kheap → WritesIn st s s' (SWrA (st := st) Z s) → R s' a σ')
    (late : ∀ sc y n, L.mem s (scA t) = sc → sc ≠ 0#u64 →
      σ.kheap (scNameA m sc) = some (.schedContext y n) →
      (refillReady σ.curTime (refillHd y) && fl4RefillSufficient 0 (refillHd y)) = false →
      replyLateProgramA st ar s a t sc ft ⦃ out =>
        ∃ σ', ((), σ') ∈ (replyLateSpecA (specPtr t) fault y (scNameA m sc) σ).1 ∧
          R out.1 out.2 σ' ⦄) :
    replyTailProgramA st ar s a t ft ⦃ out =>
      ∃ σ', ((), σ') ∈ (replyTailSpecA (specPtr t) fault σ).1 ∧ R out.1 out.2 σ' ⦄ := by
  obtain ⟨x, hx, hxs⟩ := H.sch.tcb t ht
  let sc := L.mem s (scA t)
  have hread : obj.Tcb.sc st t s = ok sc := eq_of_spec_fd (obj.Tcb.sc.spec (st := st) s t)
  unfold replyTailProgramA
  rw [hread, bind_ok]
  refine WP.spec_bind (P1.obj.Sc.is_null.spec sc) ?_
  rintro _ rfl
  by_cases h0 : sc = 0#u64
  · simp only [h0, decide_true, ↓reduceIte, WP.spec_ok]
    have hs : x.tcbSchedContext = none := by rw [hxs, ← show sc = L.mem s (scA t) from rfl, h0]; rfl
    exact ⟨σ, by rw [replyTailSpec_skipA hx (Or.inl hs)]; rfl, same⟩
  simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
  rw [replyRunnableA hst ht hx, bind_ok]
  cases hr : runnable x.tcbState
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨σ, by rw [replyTailSpec_skipA hx (Or.inr hr)]; rfl, same⟩
  simp only [↓reduceIte]
  have hc : sc ∈ Z.C := H.rest.scMem t ht h0
  obtain ⟨y, n, hy, -⟩ := H.scr.sc sc hc
  have hxs' : x.tcbSchedContext = some (scNameA m sc) := by
    change x.tcbSchedContext = some (scNameA m (L.mem s (scA t)))
    rw [hxs, optScA, if_neg h0]
    rfl
  have hspec := replyTailSpec_runA hx hxs' hr hy fault
  refine WP.spec_bind (fl4ReplyBudgetTestA H hc hy (active sc y n rfl h0 hy) hmb) ?_
  intro eligible he
  cases eligible
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_mono (late sc y n rfl h0 hy he.symm) ?_
    rintro out ⟨σ', hm, hR⟩
    refine ⟨σ', ?_, hR⟩
    have nh : ¬(refillReady σ.curTime (refillHd y) = true ∧ fl4RefillSufficient 0 (refillHd y) = true) := by
      intro h
      apply Bool.false_ne_true
      rw [h.1, h.2] at he
      exact he
    rw [hspec, if_neg nh]
    exact hm
  · simp only [↓reduceIte]
    refine WP.spec_bind (possible_switch_to_refinesA H t ht hon (fun x' hx' => by
      rw [hx] at hx'; cases hx'; exact hr) hst) ?_
    rintro s' ⟨σ', Q', hs, hk, hw, H'⟩
    refine (WP.spec_ok _).2 ⟨σ', ?_, afterSwitch s' σ' Q' H' hk hw⟩
    have hh : refillReady σ.curTime (refillHd y) = true ∧ fl4RefillSufficient 0 (refillHd y) = true :=
      by simpa only [Bool.and_eq_true] using he.symm
    rw [hspec, if_pos hh, hs]
    rfl

variable (st) in
/-- The pre-transfer refill read uses the SC's CPU after reply removal. -/
def replyUnblockProgramA (s : S) (t : U64) : Result S := do
  let sc ← obj.Tcb.sc st t s
  let sporadicSc ← sporadic.sc_sporadic st s sc
  if sporadicSc then
    let cpu ← obj.Sc.cpu st sc s
    let current ← obj.node_get st s cpu layout.node.CUR_SC
    if sc != current then sporadic.unblock_check st s sc else ok s
  else ok s

private theorem replyUnblock_local_eqA (s : S) (t : U64)
    (hon : L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.cpu s) :
    replyUnblockProgramA st s t = notification.unblock_sporadic st s t := by
  unfold replyUnblockProgramA notification.unblock_sporadic
  simp only [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t), bind_ok]
  by_cases h0 : L.mem s (scA t) = 0#u64
  · simp only [sc_sporadic_eq, if_pos h0, bind_ok, Bool.false_eq_true, ↓reduceIte]
  · have hcpu : obj.Sc.cpu st (L.mem s (scA t)) s = ok (L.cpu s) :=
      (eq_of_spec_fd (obj.Sc.cpu.spec (L := L) s _)).trans (congrArg ok (hon h0))
    simp only [hcpu, bind_ok, sc_ne_eqA, sched.cur_sc, L.cur_cpu_eq s, Std.bind_assoc, bne_iff_ne, decide_eq_true_eq]

/-- [S] On the SC's core, the Reply refill test is the existing
nonasserting sporadic-unblock refinement. -/
theorem replyUnblock_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (scA t) ≠ 0#u64 → L.mem s (scCoreA (L.mem s (scA t))) = L.cpu s)
    (hrq : specPtr t ∈ σ.releaseQueue → ∀ y n,
      σ.kheap (scNameA m (L.mem s (scA t))) = some (.schedContext y n) →
      refillReady σ.curTime (refillHd y) = false) :
    replyUnblockProgramA st s t ⦃ s' => ∃ σ',
      (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ UnbFrA (st := st) Z m s s' σ σ' ⦄ := by
  rw [replyUnblock_local_eqA s t hon]
  obtain ⟨x, hx, hs⟩ := H.sch.tcb t ht
  rw [nd_bind_oneSc (getTcbObjRef_eq _ hx), hs]
  exact unblock_sporadic_SRA H ht false hrq

variable (st ar) in
/-- The concrete message or fault reply, before testing the new receiver state. -/
def replyBodyProgramA (s : S) (a : A) (sender receiver ft : U64) (grant : Bool) : Result (S × A) := do
  if ft = fl4_abi.consts.fault.NullFault then
    let s1 ← ipc.do_ipc_transfer st ar s a sender 0#u64 0#u64 grant receiver
    let s2 ← sched.set_thread_state st s1 receiver sched.TS_RUNNING
    ok (s2, a)
  else
    let (restart, s1, a1) ← faults.handle_fault_reply st ar s a receiver sender
    let s2 ← faults.clear_fault st s1 receiver
    if restart then
      let s3 ← sched.set_thread_state st s2 receiver sched.TS_RESTART
      ok (s3, a1)
    else
      let s3 ← sched.set_thread_state st s2 receiver sched.TS_INACTIVE
      ok (s3, a1)

private theorem replyBudgetProgramA (s : S) (a : A) (t sc ft : U64) :
    (do
      let ready ← sporadic.ready st s sc
      if ready then
        let enough ← sporadic.sufficient st ar s a sc 0#u64
        if enough then
          let s' ← sched.possible_switch_to st s t
          ok (s', a)
        else replyLateProgramA st ar s a t sc ft
      else replyLateProgramA st ar s a t sc ft) =
    (do
      let eligible ← do
        let ready ← sporadic.ready st s sc
        if ready then sporadic.sufficient st ar s a sc 0#u64 else ok false
      if eligible then
        let s' ← sched.possible_switch_to st s t
        ok (s', a)
      else replyLateProgramA st ar s a t sc ft) := by
  rw [Std.bind_assoc]
  congr 1
  funext ready
  cases ready <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Split the actual live Rust path at reply removal, refill, transfer and
runnable tail. The fault tag read before transfer reaches the actual tail. -/
theorem replyLiveProgramA {s : S} {a : A} {sender r t : U64} {grant : Bool}
    (ht : obj.Reply.tcb st r s = ok t) (hn : t ≠ 0#u64)
    (hs : obj.Tcb.state st t s = ok sched.TS_BLOCKED_ON_REPLY) :
    ipc.do_reply_transfer st ar s a sender r grant = (do
      let (s1, a1) ← ipc.reply_remove st ar s a r t
      let s2 ← replyUnblockProgramA st s1 t
      let ft ← obj.Tcb.fault_type st t s2
      let (s3, a2) ← replyBodyProgramA st ar s2 a1 sender t ft grant
      replyTailProgramA st ar s3 a2 t ft) := by
  unfold ipc.do_reply_transfer
  rw [ht, bind_ok, eq_of_spec_fd (P1.obj.Tcb.is_null.spec t), bind_ok, hs]
  simp only [decide_eq_false hn, bind_ok, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]
  unfold replyUnblockProgramA replyBodyProgramA replyTailProgramA
  simp only [← replyBudgetProgramA]
  simp only [replyLateProgramA, Std.bind_assoc, Std.bind_tc_eq]

/-- The actual live Reply composition. [J] Each operation carries only its
own intermediate relation. The same original fault is passed to the tail. -/
theorem do_reply_transfer_liveA {s : S} {a : A} {σ : State Unit} {sender r t : U64} {grant : Bool}
    {x : Reply} {y : Tcb} (hkr : σ.kheap (specPtr r) = some (.reply x))
    (hback : x.replyTcb = some (specPtr t)) (hkt : σ.kheap (specPtr t) = some (.tcb y))
    (hst : y.tcbState = .blockedOnReply (specPtr r))
    (ht : obj.Reply.tcb st r s = ok t) (hn : t ≠ 0#u64)
    (hs : obj.Tcb.state st t s = ok sched.TS_BLOCKED_ON_REPLY)
    {M1 M2 R : S → A → State Unit → Prop}
    {M3 : S → A → State Unit → U64 → Option Fault → Prop}
    (remove : ipc.reply_remove st ar s a r t ⦃ out => ∃ σ1,
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧ M1 out.1 out.2 σ1 ⦄)
    (unblock : ∀ s1 a1 σ1, M1 s1 a1 σ1 → replyUnblockProgramA st s1 t ⦃ s2 => ∃ σ2,
      (getTcbObjRef Tcb.tcbSchedContext (specPtr t) >>= ifSporadicCurScTestRefillUnblockCheck) σ1 =
        ({((), σ2)}, False) ∧ M2 s2 a1 σ2 ⦄)
    (transfer : ∀ s2 a1 σ2 ft, M2 s2 a1 σ2 → ft = L.mem s2 (tFaultA t) →
      replyBodyProgramA st ar s2 a1 sender t ft grant ⦃ out => ∃ σ3 y2,
        σ2.kheap (specPtr t) = some (.tcb y2) ∧
        ((y2.tcbFault = none ∧ ((), σ3) ∈ ((fl4DoIpcTransfer (Z := Unit)
            (specPtr sender) none 0 grant (specPtr t) >>= fun _ => setThreadState (specPtr t) .running) σ2).1) ∨
          ∃ f, y2.tcbFault = some f ∧ ((), σ3) ∈ (replyFaultBodyA (specPtr sender) (specPtr t) f σ2).1) ∧
        M3 out.1 out.2 σ3 ft y2.tcbFault ⦄)
    (tail : ∀ s3 a2 σ3 ft fault, M3 s3 a2 σ3 ft fault →
      replyTailProgramA st ar s3 a2 t ft ⦃ out => ∃ σ4,
        ((), σ4) ∈ (replyTailSpecA (specPtr t) fault σ3).1 ∧ R out.1 out.2 σ4 ⦄) :
    ipc.do_reply_transfer st ar s a sender r grant ⦃ out => ∃ σ4,
      ((), σ4) ∈ (fl4DoReplyTransfer (Z := Unit) (specPtr sender) (specPtr r) grant σ).1 ∧
      R out.1 out.2 σ4 ⦄ := by
  rw [replyLiveProgramA ht hn hs]
  refine WP.spec_bind remove ?_
  rintro ⟨s1, a1⟩ ⟨σ1, h1, H1⟩
  refine WP.spec_bind (unblock s1 a1 σ1 H1) ?_
  rintro s2 ⟨σ2, h2, H2⟩
  refine WP.spec_bind (obj.Tcb.fault_type.spec s2 t) ?_
  intro ft hft
  refine WP.spec_bind (transfer s2 a1 σ2 ft H2 hft) ?_
  rintro ⟨s3, a2⟩ ⟨σ3, y2, hk2, h3, H3⟩
  refine WP.spec_mono (tail s3 a2 σ3 ft y2.tcbFault H3) ?_
  rintro out ⟨σ4, h4, H4⟩
  exact ⟨σ4, fl4ReplyLive_memA hkr hback hkt hst h1 h2 hk2 h3 h4, H4⟩

/-- The live timeout payload comes from the actual SC consume/reset,
with the FL4 timer observation and scheduler relation. -/
theorem fl4ReplyTimeoutConsumedA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    {t : U64} (ht : t ∈ Z.T) (hsc : L.mem s (scA t) ≠ 0#u64)
    (htu : Fl4TicksToUsAgreeA ar a) (badge : Badge) :
    schedcontext.update_consumed st ar s a (L.mem s (scA t)) ⦃ r =>
      ∃ σ', fl4MakeFaultMsg (Z := Unit) (.timeout badge) (specPtr t) σ =
        ({((5, badge :: wordsFromTime r.1.bv), σ')}, False) ∧
      SchedSRA st Z m κ r.2 σ' ∧
      ∃ n, WritesIn st s r.2 (ScObjA (L.mem s (scA t)) n) ⦄ := by
  obtain ⟨x, hx, hs⟩ := H.sch.tcb t ht
  have hs' : x.tcbSchedContext = some (scNameA m (L.mem s (scA t))) := by
    rw [hs, optScA, if_neg hsc]
    rfl
  refine WP.spec_mono (fl4_update_consumed_refinesA H a (H.rest.scMem t ht hsc) htu) ?_
  rintro r ⟨y, n, v, hy, hu, _, hw, HS⟩
  refine ⟨_, ?_, HS, n, hw⟩
  simp only [fl4MakeFaultMsg]
  rw [nd_bind_oneSc (getTcb_eq hx), hs']
  change (fl4SchedContextUpdateConsumed (Z := Unit) _ >>= _) σ = _
  rw [nd_bind_oneSc hu]
  rfl

end
end
end Fl4ProofsA64.P3.Endp

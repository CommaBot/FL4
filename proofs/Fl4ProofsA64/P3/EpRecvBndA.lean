/-
P3 (aarch64, A64-P3-IPC gen 14): **`receive_ipc` with a bound notification and with a reply object still linked to
a thread** (closes `P3/EpRecvTopA`'s two scope limits; x86 `P3/XTopJointRecvIpcBound` / `XTopJointRecvIpcAct` and
`P3/EpRecv`'s `take_reply`, without the joint-invariant layer).

* FL4: `receive_ipc` is `take_reply` then **`rcvBodyA`** (the bound-notification check, then `P3/EpRecvTopA`'s
  `rcvDispA`) (`receive_ipc_eqA`, by unfolding). Spec: l4v `receive_ipc` is its reply-cap prefix then
  **`specRecvBodyA`** (l4v `receive_ipc` after `reply` is computed, verbatim; `receiveIpc_bodyA` /
  `receiveIpc_cancelA`), whose endpoint arm is `specDispA` (`specRecvSendA` / `receive_ipc_blocked`).
* `take_reply`: **`take_reply_plainA`** (a null cap, a reply linked to no thread or to the receiver itself: no write)
  and **`take_reply_cancelA`** (a reply linked to another thread `i`: `cancel_ipc i`, IpcCancelA's `cancel_ipc_rel`,
  both IPC relations after; the case selector `CancelOKA`: `i ∈ T`, not `BlockedOnReply` (deferred), `cancel_ipc_rel`'s
  `hE` / `hN` / `RepOKA`).
* The bound notification: none, or not active with `maybe_return_sc` a no-op when blocking (**`BndOKA`**:
  `maybe_return_noopA` / `maybeReturnSc_noopA`, x86 `maybe_return_noop` / `maybeReturnSc_noop`), then the dispatch
  (**`rcv_body_sendA`**, **`rcv_body_waitA`**); or active: `complete_signal` (**`rcv_body_completeA`**, via
  NtfnBlockA's `complete_signal_of_frame`; the endpoint relation across the badge-register and notification-state
  writes by `rsPre_epRelA` and across the scheduler tail by the caller's frame proof).
* **`receive_ipc_relA`**: `take_reply` then any body related at the state after it (no cancel: the entry state;
  cancel: `cancel_ipc`'s single outcome with `NtfnStateRel ∧ EpStateRel ∧ SR`), against l4v `receive_ipc`.

Interfaces (composition, no named premise): `SchedHypsA` / `SchedOpsA` / `SchedOpsEA` for `cancel_ipc_rel`; for
`complete_signal`, a local proof that the scheduler tail preserves the endpoint relation. Case selectors: `CancelOKA`, `BndOKA` (the
`maybe_return_sc` no-op, read on both sides: the TCB's SC word is `SR`'s), the active receive's `hNQ` / `hRun` / `hon`
/ `hdl` (NtfnBlockA's). **Stop-first (not covered):** `maybe_return_sc` that returns the notification's SC (the
receiver's SC is the notification's): `SchedOpsA.returnSc` is stated after a block (`BlockStep`: the thread not
runnable) and does not apply to the running receiver; a contract for it needs a ruling.
-/
import Fl4ProofsA64.P3.EpRecvTopA
import Fl4ProofsA64.P3.IpcCancelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## FL4's body of `receive_ipc` -/

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

variable (st ar) in
/-- `receive_ipc` after `take_reply` (endpoint.rs `receive_ipc`, extraction text): the bound notification, then
`complete_signal` or (`maybe_return_sched_context` and) the endpoint dispatch `rcvDispA`. -/
def rcvBodyA (s : S) (a : A) (t e : U64) (blk : Bool) (rv : U64) : Result (S × A) := do
  let i ← obj.Tcb.bound_ntfn st t s
  if i != 0#u64
  then
    let i1 ← obj.Ntfn.state st i s
    if i1 = obj.NTFN_ACTIVE
    then notification.complete_signal st ar s a i t
    else
      let (s2, a2) ←
        if i != 0#u64
        then
          do
          let t' ←
            if blk
            then notification.maybe_return_sched_context st s i t
            else ok s
          ok (t', a)
        else ok (s, a)
      rcvDispA st ar s2 a2 t e blk rv
  else
    let (s2, a2) ←
      if i != 0#u64
      then
        do
        let t' ←
          if blk
          then notification.maybe_return_sched_context st s i t
          else ok s
        ok (t', a)
      else ok (s, a)
    rcvDispA st ar s2 a2 t e blk rv

theorem receive_ipc_eqA (s : S) (a : A) (t e cb : U64) (c1 c2 c3 c4 blk : Bool) (rc : capability.Cap) :
    endpoint.receive_ipc st ar s a t (.Endpoint e cb c1 c2 c3 c4) blk rc = (do
      let (rv, s1, a1) ← endpoint.take_reply st ar s a t rc
      rcvBodyA st ar s1 a1 t e blk rv) := by
  unfold endpoint.receive_ipc
  simp only [capability.Cap.ptr, bind_tc_ok, bind_ok, Bind.bind]
  rfl

/-- `ok x` then `f`. -/
theorem spec_ok_bindA {α β : Type} {x : α} {f : α → Result β} {P : β → Prop} (h : f x ⦃ P ⦄) :
    (ok x >>= f) ⦃ P ⦄ :=
  WP.spec_bind ((WP.spec_ok _).2 rfl) fun y e => by subst e; exact h

theorem tcb_ne_eqA (a b : obj.Tcb) :
    core.cmp.PartialEq.ne.trait_default obj.Tcb.Insts.CoreCmpPartialEqTcb a b = ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq]
  exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

/-- FL4's `maybe_return_sched_context` when the notification has no SC or another SC than the thread's: nothing
(x86 `Sched.maybe_return_noop`). -/
theorem maybe_return_noopA {s : S} {n t : U64}
    (h : L.mem s (nScA n) = 0#u64 ∨ L.mem s (nScA n) ≠ L.mem s (scA t)) :
    notification.maybe_return_sched_context st s n t ⦃ s' => s' = s ⦄ := by
  unfold notification.maybe_return_sched_context
  step with obj.Ntfn.sc.spec as ⟨i, hi⟩
  step with obj.Sc.is_null.spec as ⟨b, hb⟩
  by_cases h0 : L.mem s (nScA n) = 0#u64
  · simp [hb, hi, h0, WP.spec_ok]
  · rw [if_neg (by simp [hb, hi, h0])]
    step with obj.Tcb.sc.spec as ⟨i1, hi1⟩
    rw [if_neg (by rw [hi, hi1]; exact h.resolve_left h0), WP.spec_ok]

/-- The body without a bound notification: the dispatch. -/
theorem rcv_body_noneA {s : S} {a : A} {t e : U64} {blk : Bool} {rv : U64} (h0 : L.mem s (tBoundA t) = 0#u64)
    {P : S × A → Prop} (h : rcvDispA st ar s a t e blk rv ⦃ P ⦄) : rcvBodyA st ar s a t e blk rv ⦃ P ⦄ := by
  unfold rcvBodyA
  step with obj.Tcb.bound_ntfn.spec as ⟨i, hi⟩
  simp only [hi, h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok, Bind.bind]
  exact h

/-- The body with a bound notification `n` that is not active (`maybe_return_sched_context` a no-op when blocking):
the dispatch. -/
theorem rcv_body_inactA {s : S} {a : A} {t e n : U64} {blk : Bool} {rv : U64} (hn0 : n ≠ 0#u64)
    (hb : L.mem s (tBoundA t) = n) (hst : stOf (L.mem s) n ≠ obj.NTFN_ACTIVE)
    (hwn : blk = true → L.mem s (nScA n) = 0#u64 ∨ L.mem s (nScA n) ≠ L.mem s (scA t))
    {P : S × A → Prop} (h : rcvDispA st ar s a t e blk rv ⦃ P ⦄) : rcvBodyA st ar s a t e blk rv ⦃ P ⦄ := by
  unfold rcvBodyA
  step with obj.Tcb.bound_ntfn.spec as ⟨i, hi⟩
  rw [hi, hb, if_pos (by simpa using hn0)]
  step with obj.Ntfn.state.spec as ⟨i1, hi1⟩
  rw [hi1, epState_eq, if_neg hst]
  simp only [show (n != 0#u64) = true by simpa using hn0, ↓reduceIte]
  cases blk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok, Bind.bind]
    exact h
  | true =>
    have hm : (do
        let t' ← notification.maybe_return_sched_context st s n t
        ok (t', a)) ⦃ r => r = (s, a) ⦄ :=
      WP.spec_bind (maybe_return_noopA (hwn rfl)) fun s' h' => by rw [h']; exact (WP.spec_ok _).2 rfl
    have key : (do
        let (s2, a2) ← (do
          let t' ← notification.maybe_return_sched_context st s n t
          ok (t', a))
        rcvDispA st ar s2 a2 t e true rv) ⦃ P ⦄ := by
      refine WP.spec_bind hm ?_
      rintro ⟨s2, a2⟩ hq
      rw [Prod.mk.injEq] at hq
      rw [hq.1, hq.2]
      exact h
    simpa only [↓reduceIte, bind_tc_ok, bind_ok, Bind.bind] using key

/-- The body with an active bound notification `n`: `complete_signal`. -/
theorem rcv_body_actA {s : S} {a : A} {t e n : U64} {blk : Bool} {rv : U64} (hn0 : n ≠ 0#u64)
    (hb : L.mem s (tBoundA t) = n) (hst : stOf (L.mem s) n = obj.NTFN_ACTIVE)
    {P : S × A → Prop} (h : notification.complete_signal st ar s a n t ⦃ P ⦄) : rcvBodyA st ar s a t e blk rv ⦃ P ⦄ := by
  unfold rcvBodyA
  step with obj.Tcb.bound_ntfn.spec as ⟨i, hi⟩
  rw [hi, hb, if_pos (by simpa using hn0)]
  step with obj.Ntfn.state.spec as ⟨i1, hi1⟩
  rw [hi1, epState_eq, if_pos hst]
  exact h

end

/-! ## The spec's body of `receive_ipc` -/

section Spec
open Fl4SpecA64 Fl4Spec
open Classical

/-- **l4v `receive_ipc` after the reply cap** (`Ipc_A.receive_ipc` from `ep ← get_endpoint epptr`), verbatim but for
the `SendEP` arm, which is EpRecvSendA's verbatim `specRecvSendA`. -/
def specRecvBodyA (thread epptr : ObjRef) (isBlocking : Bool) (reply : Option ObjRef) : SMonad Unit Unit := do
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
    | .sendEP q => specRecvSendA thread epptr reply q
    | _ => receiveIpcBlocked isBlocking thread epptr reply

/-- The endpoint arm of `specRecvBodyA`. -/
def specDispA (thread epptr : ObjRef) (isBlocking : Bool) (reply : Option ObjRef) (x : Endpoint) :
    SMonad Unit Unit :=
  match x with
  | .sendEP q => specRecvSendA thread epptr reply q
  | _ => receiveIpcBlocked isBlocking thread epptr reply

theorem specDisp_waitA {t e : ObjRef} {blk : Bool} {rep : Option ObjRef} {x : Endpoint} (hc : CanBlockA true x) :
    specDispA t e blk rep x = receiveIpcBlocked blk t e rep := by
  cases x with
  | idleEP => rfl
  | recvEP q => rfl
  | sendEP q => simp [CanBlockA] at hc

/-- The spec's reply cap without a cancel: a null cap, or a reply linked to no thread or to the receiver. -/
def SpecReplyPlainA (σ : State Unit) (t : ObjRef) (rc' : Cap) (reply : Option ObjRef) : Prop :=
  (rc' = .nullCap ∧ reply = none) ∨
  (∃ r rr x, rc' = .replyCap r rr ∧ reply = some r ∧ σ.kheap r = some (.reply x) ∧
    (x.replyTcb = none ∨ x.replyTcb = some t))

theorem the_someA (y : ObjRef) : the (some y) = y := rfl

theorem nd_when_true_bindA {σ' β : Type} {P : Prop} [Decidable P] (h : P) (m : NonDet σ' Unit)
    (f : Unit → NonDet σ' β) (s : σ') : (NonDet.when P m >>= f) s = (m >>= f) s := by
  unfold NonDet.when; rw [if_pos h]

/-- **l4v `receive_ipc` without a cancel in the reply prefix** is its body at the same state. -/
theorem receiveIpc_bodyA {σ : State Unit} {t e : ObjRef} (b : Badge) (rights : CapRights) (blk : Bool)
    {rc' : Cap} {reply : Option ObjRef} (hrc : SpecReplyPlainA σ t rc' reply) :
    receiveIpc (Z := Unit) t (.endpointCap e b rights) blk rc' σ = specRecvBodyA t e blk reply σ := by
  unfold receiveIpc
  dsimp only
  rw [nd_pure_bind']
  rcases hrc with ⟨rfl, rfl⟩ | ⟨r, rr, xr, rfl, rfl, hkr, hr | hr⟩
  · dsimp only
    rw [nd_pure_bind']
    rfl
  · dsimp only
    rw [nd_bind_one (getReplyTcb_eq hkr)]
    simp only [hr]
    rw [nd_when_false_bindA (by simp [hr, the_someA]), nd_pure_bind']
    rfl
  · dsimp only
    rw [nd_bind_one (getReplyTcb_eq hkr)]
    simp only [hr]
    rw [nd_when_false_bindA (by simp [hr, the_someA]), nd_pure_bind']
    rfl

/-- **l4v `receive_ipc` with a reply linked to another thread `i`**: `cancel_ipc i` (one outcome `σ1`), then the
body at `σ1`. -/
theorem receiveIpc_cancelA {σ σ1 : State Unit} {t e : ObjRef} (b : Badge) (rights : CapRights) (blk : Bool)
    {r : ObjRef} {rr : CapRights} {xr : Reply} {i : ObjRef} (hkr : σ.kheap r = some (.reply xr))
    (hr : xr.replyTcb = some i) (hit : i ≠ t) (hc : cancelIpc (Z := Unit) i σ = ({((), σ1)}, False)) :
    receiveIpc (Z := Unit) t (.endpointCap e b rights) blk (.replyCap r rr) σ = specRecvBodyA t e blk (some r) σ1 := by
  unfold receiveIpc
  dsimp only
  rw [nd_pure_bind']
  dsimp only
  rw [nd_bind_one (getReplyTcb_eq hkr)]
  simp only [hr]
  rw [nd_when_true_bindA (by simp [hr, hit, the_someA]), show the (some i) = i from rfl, nd_bind_one hc, nd_pure_bind']
  rfl

theorem getNtfnSc_eqA {σ : State Unit} {p : ObjRef} {x : Notification} (hk : σ.kheap p = some (.notification x)) :
    getNtfnObjRef (Z := Unit) Notification.ntfnSc p σ = ({(x.ntfnSc, σ)}, False) := by
  show getSkObjRef KernelObject.notification Notification.ntfnSc p σ = _
  unfold getSkObjRef
  rw [nd_bind_one (getNotification_eq hk)]; rfl

/-- The spec's `maybe_return_sc` when the notification's SC is not the thread's: nothing (x86
`maybeReturnSc_noop`). -/
theorem maybeReturnSc_noopA {σ : State Unit} {n t : ObjRef} {xn : Notification} {xt : Tcb}
    (hkn : σ.kheap n = some (.notification xn)) (hkt : σ.kheap t = some (.tcb xt))
    (h : ¬ (xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none)) :
    maybeReturnSc (Z := Unit) n t σ = ({((), σ)}, False) := by
  unfold maybeReturnSc getTcbObjRef
  rw [nd_bind_one (getNtfnSc_eqA hkn), nd_bind_one (threadGet_eq _ hkt), NonDet.when, if_neg h]
  rfl

/-- The spec's body with no bound notification, or a bound one that is not active (and whose SC is not the thread's
when blocking): the endpoint arm. -/
theorem specBody_dispA {σ : State Unit} {t e : ObjRef} {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt))
    {x : Endpoint} (hk : σ.kheap e = some (.endpoint x)) (blk : Bool) (reply : Option ObjRef)
    (hb : xt.tcbBoundNotification = none ∨ ∃ n xn, xt.tcbBoundNotification = some n ∧
      σ.kheap n = some (.notification xn) ∧ isActive xn = false ∧
      (blk = true → ¬ (xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none))) :
    specRecvBodyA t e blk reply σ = specDispA t e blk reply x σ := by
  unfold specRecvBodyA
  rw [nd_bind_one (getEndpoint_eq hk), nd_bind_one (getTcbObjRef_eq _ hkt)]
  rcases hb with hb | ⟨n, xn, hb, hkn, hna, hnr⟩
  · simp only [hb]
    rw [nd_pure_bind']
    rw [if_neg (by simp : ¬ ((none : Option ObjRef) ≠ none ∧ isActive defaultNotification = true))]
    rw [nd_when_false_bindA (by simp [hb])]
    cases x <;> rfl
  · simp only [hb]
    rw [nd_bind_one (getNotification_eq hkn), if_neg (by simp [hb, hna])]
    cases blk with
    | false =>
      rw [nd_when_false_bindA (by simp)]
      cases x <;> rfl
    | true =>
      rw [nd_when_true_bindA (by simp [hb]), show the (some n) = n from rfl,
        nd_bind_one (maybeReturnSc_noopA hkn hkt (hnr rfl))]
      cases x <;> rfl

/-- The spec's body with an active bound notification: `complete_signal`. -/
theorem specBody_actA {σ : State Unit} {t e : ObjRef} {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt))
    {x : Endpoint} (hk : σ.kheap e = some (.endpoint x)) (blk : Bool) (reply : Option ObjRef)
    {n : ObjRef} {xn : Notification} {b0 : Badge} (hb : xt.tcbBoundNotification = some n)
    (hkn : σ.kheap n = some (.notification xn)) (hact : xn.ntfnObj = .activeNtfn b0) :
    specRecvBodyA t e blk reply σ = completeSignal n t σ := by
  unfold specRecvBodyA
  rw [nd_bind_one (getEndpoint_eq hk), nd_bind_one (getTcbObjRef_eq _ hkt)]
  simp only [hb]
  rw [nd_bind_one (getNotification_eq hkn), if_pos (by simp [hb, isActive, hact])]
  rfl

end Spec

/-! ## Relations -/

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

variable (st) in
/-- The post of a `receive_ipc` step against the spec program `m` from `σ`: the spec does not fail and has a related
outcome. -/
def RcvPostA (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop)
    (m : Fl4SpecA64.SMonad Unit Unit) (σ : Fl4SpecA64.State Unit) (r : S × A) : Prop :=
  ¬ (m σ).2 ∧ ∃ σ', ((), σ') ∈ (m σ).1 ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ'

/-- (case selector) **The bound notification for the dispatch**: none, or `n ∈ N` not active and, when blocking,
with an SC that is not the receiver's, read on both sides (the TCB's SC word is `SR`'s). -/
def BndOKA (N : Set U64) (m : U64 → U64) (σ : Fl4SpecA64.State Unit) (t : U64) (xt : Fl4SpecA64.Tcb)
    (blk : Bool) : Prop :=
  xt.tcbBoundNotification = none ∨ ∃ n ∈ N, xt.tcbBoundNotification = some (specPtr n) ∧
    ∀ xn, σ.kheap (specPtr n) = some (.notification xn) → Fl4SpecA64.isActive xn = false ∧
      (blk = true → ¬ (xn.ntfnSc = xt.tcbSchedContext ∧ xn.ntfnSc ≠ none) ∧
        (m (nScA n) = 0#u64 ∨ m (nScA n) ≠ m (scA t)))

theorem stOf_not_activeA {m : U64 → U64} {n : U64} {o : Fl4SpecA64.Ntfn} (h : NtfnObjRel m T n o)
    (ho : ∀ b, o ≠ .activeNtfn b) : stOf m n ≠ obj.NTFN_ACTIVE := by
  rw [ntfn_consts.2.2]
  cases o with
  | idleNtfn => rw [h.1]; decide
  | waitingNtfn q => rw [h.1]; decide
  | activeNtfn b => exact absurd rfl (ho b)

theorem bound_wordA {m : U64 → U64} {t n : U64} {xt : Fl4SpecA64.Tcb} (hx : TcbRelE R m t xt)
    (hb : xt.tcbBoundNotification = some (specPtr n)) : n ≠ 0#u64 ∧ m (tBoundA t) = n := by
  obtain ⟨h0, hp⟩ := optRef_some (hx.bound.symm.trans hb)
  have e := specPtr_inj hp
  exact ⟨e ▸ h0, e⟩

/-- FL4's body from `BndOKA`: the dispatch. -/
theorem rcv_body_dispFlA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} (hRN : NtfnStateRel N T (L.mem s) σ)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) {e : U64} {blk : Bool} {rv : U64}
    (hbnd : BndOKA N (L.mem s) σ t xt blk) {P : S × A → Prop} (h : rcvDispA st ar s a t e blk rv ⦃ P ⦄) :
    rcvBodyA st ar s a t e blk rv ⦃ P ⦄ := by
  have hxt := hRE.at_tcb ht hkt
  rcases hbnd with hb | ⟨n, hn, hb, hx⟩
  · exact rcv_body_noneA (optRef_none (hxt.bound.symm.trans hb)) h
  · obtain ⟨hn0, hmn⟩ := bound_wordA hxt hb
    obtain ⟨xn, hkn, hxn⟩ := hRN.ntfn n hn
    obtain ⟨hna, hw⟩ := hx xn hkn
    refine rcv_body_inactA hn0 hmn (stOf_not_activeA hxn.obj fun b e => ?_) (fun hb' => (hw hb').2) h
    simp [Fl4SpecA64.isActive, e] at hna

/-- The spec's body from `BndOKA`: the endpoint arm. -/
theorem bndOK_specA {s : S} {σ : Fl4SpecA64.State Unit} {t : U64} {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) {e : U64} {x : Fl4SpecA64.Endpoint}
    (hk : σ.kheap (specPtr e) = some (.endpoint x)) {blk : Bool} (hRN : NtfnStateRel N T (L.mem s) σ)
    (hbnd : BndOKA N (L.mem s) σ t xt blk) (reply : Option Fl4SpecA64.ObjRef) :
    specRecvBodyA (specPtr t) (specPtr e) blk reply σ = specDispA (specPtr t) (specPtr e) blk reply x σ := by
  refine specBody_dispA hkt hk blk reply ?_
  rcases hbnd with hb | ⟨n, hn, hb, hx⟩
  · exact Or.inl hb
  · obtain ⟨xn, hkn, -⟩ := hRN.ntfn n hn
    exact Or.inr ⟨_, xn, hb, hkn, (hx xn hkn).1, fun hb' => ((hx xn hkn).2 hb').1⟩

open Fl4SpecA64 in
/-- **The body on a waiting sender** (`BndOKA`, then `rcv_disp_sendA`). -/
theorem rcv_body_sendA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hRN : NtfnStateRel N T (L.mem s) σ) (hR : EpStateRel T E R Bf (L.mem s) σ)
    (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (blk : Bool) (rv : U64) (hbnd : BndOKA N (L.mem s) σ t xt blk)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f)
    (hbr : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = false ∧ xs.tcbFault = none ∧ L.mem s (affA sd) = L.cpu s) ∨
      ((dd.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧
        ((dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ optRef rv = none))) :
    rcvBodyA st ar s a t e blk rv ⦃ fun r => RcvPostA st T E R Bf SR
      (specRecvBodyA (specPtr t) (specPtr e) blk (optRef rv)) σ r ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  have hsp := bndOK_specA hkt hk hRN hbnd (optRef rv)
  refine WP.spec_mono (rcv_body_dispFlA hRN hR ht hkt hbnd
    (rcv_disp_sendA hO hF hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb he hk hsh hks hu blk rv hcase hbr)) ?_
  rintro r ⟨-, h1, σ', h2, h3, h4, h5⟩
  unfold RcvPostA
  rw [hsp]
  exact ⟨⟨h1, σ', h2, h3, h4⟩, h5⟩

/-- **The body with no waiting sender** (`BndOKA`, then `rcv_disp_waitA`). -/
theorem rcv_body_waitA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hRN : NtfnStateRel N T (L.mem s) σ) (hR : EpStateRel T E R Bf (L.mem s) σ)
    (hSR : SR s σ) {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA true x) (rv : U64) (hrR : optRef rv ≠ none → rv ∈ R) (blk : Bool)
    (hbnd : BndOKA N (L.mem s) σ t xt blk)
    (hblk : blk = true → SndRunA σ (specPtr t) xt ∧
      ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs) :
    rcvBodyA st ar s a t e blk rv ⦃ fun r => RcvPostA st T E R Bf SR
      (specRecvBodyA (specPtr t) (specPtr e) blk (optRef rv)) σ r ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  have hsp := bndOK_specA hkt hk hRN hbnd (optRef rv)
  refine WP.spec_mono (rcv_body_dispFlA hRN hR ht hkt hbnd
    (rcv_disp_waitA hO hF hP s a σ hR hSR ht hkt he hk hc rv hrR blk hblk)) ?_
  rintro r ⟨-, σ', h1, h3, h4, h5⟩
  unfold RcvPostA
  rw [hsp, specDisp_waitA hc, h1]
  exact ⟨⟨fun h => h, σ', Set.mem_singleton _, h3, h4⟩, h5⟩

/-- **The endpoint relation across the active receive's two writes** (the badge register: EpRegsA's
`write_reg_rel`; the notification's state word: `EpStateRel.frameX`, a notification word is in no `EKeep`). -/
theorem rsPre_epRelA (hP : IPlacedA N T E R Bf) {s : S} {σ : Fl4SpecA64.State Unit}
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T)
    {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x))
    {b0 : Fl4SpecA64.Badge} (hact : x.ntfnObj = .activeNtfn b0) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    EpStateRel T E R Bf (L.mem (rsPreA st s t n)) (rsPreσA σ (specPtr t) (specPtr n) xt x b0) := by
  have hb0 : (L.mem s (nBadgeA n)).bv = b0 := by
    have := (hRN.at_ntfn hn hk).obj; rw [hact] at this; exact this.2.2
  obtain ⟨hR1, -, -⟩ := write_reg_rel hP.e s σ hRE ht hkt Fl4SpecA64.badge_register (L.mem s (nBadgeA n))
  rw [← badgeRegA_eq_regA, hb0] at hR1
  have hnt : specPtr n ≠ specPtr t := by intro e; rw [e, hkt] at hk; cases hk
  have hk1 : (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0))).kheap (specPtr n) =
      some (.notification x) := by rw [updK_kheap, Function.update_of_ne hnt, hk]
  have hW := writesIn_wr (st := st) (s := L.wr s (badgeRegA t) (L.mem s (nBadgeA n)))
    (v := (L.mem (L.wr s (badgeRegA t) (L.mem s (nBadgeA n))) (epTSA n) &&& ~~~3#u64) |||
      (obj.NTFN_IDLE &&& 3#u64)) (foot_ts hP.n hn).1
  exact hR1.frameX hP.e (fun b hb hkp => hW.2.2 b hb fun e => (ek_ntfn hP hn (xs := []) (by simp) hkp).2.2 e)
    (ekview_updN hk1 _)

/-- The active bound notification's `complete_signal` with a caller-local endpoint frame. -/
theorem complete_signal_relA (hH : SchedHypsA st N T SR)
    (hO : SchedOpsA st ar N T SR DL)
    (tail : CompleteTailFrameA st ar N T SR DL (fun s σ => EpStateRel T E R Bf (L.mem s) σ))
    (hP : IPlacedA N T E R Bf)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hRN : NtfnStateRel N T (L.mem s) σ)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge}
    (hact : x.ntfnObj = .activeNtfn b0) (hNQ : NotQueued σ (specPtr t))
    (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n) :
    notification.complete_signal st ar s a n t ⦃ RcvPostA st T E R Bf SR
      (Fl4SpecA64.completeSignal (specPtr n) (specPtr t)) σ ⦄ := by
  obtain ⟨xt, hkt, -⟩ := hRN.tcb t ht
  obtain ⟨-, -, -, hW, hS⟩ := recv_active_prefix (st := st) hP.n hRN ht hn hk hact hkt
  have hnt : specPtr n ≠ specPtr t := by intro e; rw [e, hkt] at hk; cases hk
  refine WP.spec_mono (complete_signal_of_frame hO tail hP.n s a σ hRN hSR ht hn hk hact hkt hNQ hRun hon hdl
    (hH.stable _ _ _ _ hSR hW hS (NoBlockE.recvPrefix hkt hnt _ _ _))
    (rsPre_epRelA hP hRN hRE ht hn hk hact hkt)) ?_
  rintro r ⟨h1, σ', h2, -, h3, h4⟩
  exact ⟨h1, σ', h2, h4, h3⟩

/-- **The body with an active bound notification**: `complete_signal` (`complete_signal_relA`). -/
theorem rcv_body_completeA (hH : SchedHypsA st N T SR)
    (hO : SchedOpsA st ar N T SR DL)
    (tail : CompleteTailFrameA st ar N T SR DL (fun s σ => EpStateRel T E R Bf (L.mem s) σ))
    (hP : IPlacedA N T E R Bf)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hRN : NtfnStateRel N T (L.mem s) σ)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) {n : U64} (hn : n ∈ N)
    (hb : xt.tcbBoundNotification = some (specPtr n)) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge}
    (hact : x.ntfnObj = .activeNtfn b0) (hNQ : NotQueued σ (specPtr t))
    (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n) (e : U64) {xe : Fl4SpecA64.Endpoint}
    (hke : σ.kheap (specPtr e) = some (.endpoint xe)) (blk : Bool) (rv : U64) :
    rcvBodyA st ar s a t e blk rv ⦃ RcvPostA st T E R Bf SR (specRecvBodyA (specPtr t) (specPtr e) blk (optRef rv)) σ ⦄ := by
  obtain ⟨hn0, hmn⟩ := bound_wordA (hRE.at_tcb ht hkt) hb
  have hsp := specBody_actA hkt hke blk (optRef rv) hb hk hact
  refine WP.spec_mono (rcv_body_actA hn0 hmn (stOf_active (hRN.at_ntfn hn hk).obj hact)
    (complete_signal_relA hH hO tail hP s a σ hRN hRE hSR ht hn hk hact hNQ hRun hon hdl)) ?_
  intro r hr
  unfold RcvPostA at hr ⊢
  rw [hsp]
  exact hr

/-! ## `take_reply` and `receive_ipc` -/

/-- FL4's reply cap `rc` and the spec's `rc'` name the reply `rv` (0 for none), a reply object in `R` (x86
`ReplyArg` without the unlinked condition). -/
def ReplyCapA (R : Set U64) (rc : capability.Cap) (rc' : Fl4SpecA64.Cap) (rv : U64) : Prop :=
  (rc = .Null ∧ rc' = .nullCap ∧ rv = 0#u64) ∨
  (∃ b r', rc = .Reply rv b ∧ rc' = .replyCap (specPtr rv) r' ∧ rv ∈ R)

/-- (case selector) `cancel_ipc_rel`'s hypotheses on the thread `i` a reply is still linked to: tracked, not
`BlockedOnReply` (deferred), its endpoint / notification holding it, `RepOKA`. -/
def CancelOKA (N T E : Set U64) (m : U64 → U64) (σ : Fl4SpecA64.State Unit) (i : U64) : Prop :=
  i ∈ T ∧ ∃ x, σ.kheap (specPtr i) = some (.tcb x) ∧ (∀ r, x.tcbState ≠ .blockedOnReply r) ∧
    (∀ e', Fl4SpecA64.epBlocked x.tcbState = some e' → m (tBlockA i) ∈ E ∧
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr i ∈ z.epQueue) ∧
    (∀ n', x.tcbState = .blockedOnNotification n' → m (tBlockA i) ∈ N ∧
      ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr i ∈ z.ntfnObj.ntfnQueue) ∧
    RepOKA σ (specPtr i)

/-- `take_reply` without a cancel: a null cap, or a reply linked to no thread or to the receiver. -/
theorem take_reply_plainA {s : S} {a : A} {t : U64} {rc : capability.Cap} {rc' : Fl4SpecA64.Cap} {rv : U64}
    (hrc : ReplyCapA R rc rc' rv) (h : ∀ b, rc = .Reply rv b → L.mem s (rTcbA rv) = 0#u64 ∨ L.mem s (rTcbA rv) = t) :
    endpoint.take_reply st ar s a t rc ⦃ r => r = (rv, s, a) ⦄ := by
  rcases hrc with ⟨rfl, -, rfl⟩ | ⟨b, r', rfl, -, -⟩
  · simp only [endpoint.take_reply]; rw [WP.spec_ok]
  · simp only [endpoint.take_reply]
    step with obj.Reply.tcb.spec as ⟨i, hi⟩
    step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
    subst hi
    by_cases h0 : L.mem s (rTcbA rv) = 0#u64
    · simp only [hbn, h0, decide_true, ↓reduceIte]; rw [WP.spec_ok]
    · have hit : L.mem s (rTcbA rv) = t := (h b rfl).resolve_left h0
      simp only [hbn, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [tcb_ne_eqA]
      apply spec_ok_bindA
      simp only [hit, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [WP.spec_ok]

/-- **`take_reply` of a reply linked to another thread `i`**: `cancel_ipc i` (`cancel_ipc_rel`), both IPC relations
and `SR` after, against the spec's single outcome. -/
theorem take_reply_cancelA (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t rv : U64} {b : Bool}
    (hi0 : L.mem s (rTcbA rv) ≠ 0#u64) (hit : L.mem s (rTcbA rv) ≠ t)
    (hc : CancelOKA N T E (L.mem s) σ (L.mem s (rTcbA rv))) :
    endpoint.take_reply st ar s a t (.Reply rv b) ⦃ r => r.1 = rv ∧ r.2.2 = a ∧ ∃ σ1,
      Fl4SpecA64.cancelIpc (Z := Unit) (specPtr (L.mem s (rTcbA rv))) σ = ({((), σ1)}, False) ∧
      NtfnStateRel N T (L.mem r.2.1) σ1 ∧ EpStateRel T E R Bf (L.mem r.2.1) σ1 ∧ SR r.2.1 σ1 ⦄ := by
  obtain ⟨hiT, x, hki, hnr, hE, hN, hrep⟩ := hc
  simp only [endpoint.take_reply]
  step with obj.Reply.tcb.spec as ⟨i, hi⟩
  step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
  subst hi
  simp only [hbn, hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [tcb_ne_eqA]
  apply spec_ok_bindA
  simp only [hit, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
  refine WP.spec_bind (cancel_ipc_rel hH hO.scheduleTcb hOE hP s a σ hRN hRE hSR hiT hki hnr hE hN hrep) ?_
  rintro ⟨s1, a1⟩ ⟨ha, σ1, h1, h2, h3, h4⟩
  exact (WP.spec_ok _).2 ⟨rfl, ha, σ1, h1, h2, h3, h4⟩

/-- **`receive_ipc` refines l4v `receive_ipc`** for any reply cap (`ReplyCapA`): `take_reply` (no write, or
`cancel_ipc` of the reply's other thread under `CancelOKA`), then a body related at the state after it — `hbody0`
at the entry state when nothing is cancelled, `hbody1` at `cancel_ipc`'s outcome (with both IPC relations and `SR`
there) — as `rcv_body_sendA` / `rcv_body_waitA` / `rcv_body_completeA` give. -/
theorem receive_ipc_relA (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) (e cb : U64) (c1 c2 c3 c4 : Bool) (blk : Bool) {rc : capability.Cap}
    {rc' : Fl4SpecA64.Cap} {rv : U64} (hrc : ReplyCapA R rc rc' rv) (b : Fl4SpecA64.Badge)
    (rights : Fl4SpecA64.CapRights)
    (hbody0 : (rv = 0#u64 ∨ L.mem s (rTcbA rv) = 0#u64 ∨ L.mem s (rTcbA rv) = t) →
      rcvBodyA st ar s a t e blk rv ⦃ RcvPostA st T E R Bf SR
        (specRecvBodyA (specPtr t) (specPtr e) blk (optRef rv)) σ ⦄)
    (hcan : rv ≠ 0#u64 → L.mem s (rTcbA rv) ≠ 0#u64 → L.mem s (rTcbA rv) ≠ t →
      CancelOKA N T E (L.mem s) σ (L.mem s (rTcbA rv)))
    (hbody1 : ∀ s1 a1 σ1, Fl4SpecA64.cancelIpc (Z := Unit) (specPtr (L.mem s (rTcbA rv))) σ = ({((), σ1)}, False) →
      NtfnStateRel N T (L.mem s1) σ1 → EpStateRel T E R Bf (L.mem s1) σ1 → SR s1 σ1 →
      rcvBodyA st ar s1 a1 t e blk rv ⦃ RcvPostA st T E R Bf SR
        (specRecvBodyA (specPtr t) (specPtr e) blk (optRef rv)) σ1 ⦄) :
    endpoint.receive_ipc st ar s a t (.Endpoint e cb c1 c2 c3 c4) blk rc ⦃ RcvPostA st T E R Bf SR
      (Fl4SpecA64.receiveIpc (specPtr t) (.endpointCap (specPtr e) b rights) blk rc') σ ⦄ := by
  have ht0 : t ≠ 0#u64 := fun h => (hP.n.tcb t ht).ne0 (by rw [h]; rfl)
  rw [receive_ipc_eqA]
  rcases hrc with ⟨rfl, rfl, rfl⟩ | ⟨b', r', rfl, rfl, hr⟩
  · have hsp := receiveIpc_bodyA (t := specPtr t) (e := specPtr e) b rights blk
      (σ := σ) (Or.inl ⟨rfl, optRef_zero⟩)
    refine WP.spec_bind (take_reply_plainA (R := R) (rc' := .nullCap) (Or.inl ⟨rfl, rfl, rfl⟩ : ReplyCapA R .Null .nullCap 0#u64) (fun _ h => by cases h)) ?_
    rintro r rfl
    refine WP.spec_mono (hbody0 (Or.inl rfl)) ?_
    intro r hr
    unfold RcvPostA at hr ⊢
    rw [hsp]; exact hr
  · have hrv0 : rv ≠ 0#u64 := fun h => (hP.e.rep rv hr).2.1 (by rw [h]; rfl)
    obtain ⟨xr, hkr, hxr⟩ := hRE.reply rv hr
    by_cases hnc : L.mem s (rTcbA rv) = 0#u64 ∨ L.mem s (rTcbA rv) = t
    · have hsp := receiveIpc_bodyA (t := specPtr t) (e := specPtr e) b rights blk (σ := σ)
        (reply := optRef rv) (Or.inr ⟨specPtr rv, r', xr, rfl, optRef_ne hrv0, hkr, by
          rcases hnc with h | h
          · exact Or.inl (by rw [hxr, h, optRef_zero])
          · exact Or.inr (by rw [hxr, h, optRef_ne ht0])⟩)
      refine WP.spec_bind (take_reply_plainA (Or.inr ⟨b', r', rfl, rfl, hr⟩) (fun _ _ => hnc)) ?_
      rintro r rfl
      refine WP.spec_mono (hbody0 (Or.inr hnc)) ?_
      intro r hr
      unfold RcvPostA at hr ⊢
      rw [hsp]; exact hr
    · have hi0 : L.mem s (rTcbA rv) ≠ 0#u64 := fun h => hnc (Or.inl h)
      have hit : L.mem s (rTcbA rv) ≠ t := fun h => hnc (Or.inr h)
      refine WP.spec_bind (take_reply_cancelA hH hO hOE hP s a σ hRN hRE hSR hi0 hit (hcan hrv0 hi0 hit)) ?_
      rintro ⟨rv', s1, a1⟩ ⟨hrv, -, σ1, hc, h1, h2, h3⟩
      dsimp only at hrv ⊢
      subst hrv
      have hsp := receiveIpc_cancelA (t := specPtr t) (e := specPtr e) (rr := r') b rights blk hkr
        (hxr.trans (optRef_ne hi0)) (fun h => hit (specPtr_inj h)) hc
      refine WP.spec_mono (hbody1 s1 a1 σ1 hc h1 h2 h3) ?_
      intro r hr
      unfold RcvPostA at hr ⊢
      rw [hsp, ← optRef_ne hrv0]; exact hr

end

end

end Fl4ProofsA64.P3.Endp

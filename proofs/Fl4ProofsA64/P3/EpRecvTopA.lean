/-
P3 (aarch64, A64-P3-IPC gen 13): **`receive_ipc` without a bound notification refines l4v `receive_ipc`** (`Z = Unit`;
x86 `P3/EpRecv`'s preamble `receive_ipc_pre` / `receiveIpc_noSend` and `P3/EpRecvSend`'s `receiveIpc_send_eq`): the
reply cap (`take_reply` of a null cap or of a reply object linked to no thread), the bound-notification word (0), then
the endpoint's state word, against the spec's prefix down to `case ep of SendEP q ⇒ … | _ ⇒ receive_ipc_blocked`.

* `ReplyArgA` / `SpecReplyArgA` (x86 `ReplyArg` / `SpecReplyArg`), `replyArg_specA`;
* **`receive_ipc_preA`** (FL4's preamble), **`receiveIpc_epA`** (the spec's: the `SendEP` arm is gen 13's
  `specRecvSendA`), `receiveIpc_sendA` / `receiveIpc_waitA`;
* **`receive_ipc_sendA`** (a waiting sender: `receive_from_senderA`) and **`receive_ipc_waitA`** (no waiting sender:
  `wait_for_sender_blockA` / `wait_for_sender_pollA`).

Case selectors (no named premise): the receiver without a bound notification (`hbn`; the bound-notification prefix,
`complete_signal` / `maybe_return_sc`, is gen 14's), the reply cap as `ReplyArgA` (a reply object still linked to a
thread needs `take_reply`'s `cancel_ipc`, gen 14), and the selectors of the arms.
-/
import Fl4ProofsA64.P3.EpRecvSendA
import Fl4ProofsA64.P3.EpRecvBlkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

/-- FL4's reply cap `rc` and the spec's `rc'` name the reply `rv` (0 for none), a reply object in `R` linked to no
thread (x86 `ReplyArg`). -/
def ReplyArgA (R : Set U64) (m : U64 → U64) (rc : capability.Cap) (rc' : Fl4SpecA64.Cap) (rv : U64) : Prop :=
  (rc = .Null ∧ rc' = .nullCap ∧ rv = 0#u64) ∨
  (∃ b r', rc = .Reply rv b ∧ rc' = .replyCap (specPtr rv) r' ∧ rv ∈ R ∧ m (rTcbA rv) = 0#u64)

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)}

variable (st ar) in
/-- (gen 14) **`receive_ipc`'s endpoint dispatch** (the program after the bound-notification check): the state word,
then `wait_for_sender` or `receive_from_sender`. -/
def rcvDispA (s : S) (a : A) (t e : U64) (blk : Bool) (rv : U64) : Result (S × A) := do
  let st1 ← obj.Ep.state st e s
  if st1 = obj.EP_IDLE then do
    let s3 ← endpoint.wait_for_sender st s t e blk rv
    ok (s3, a)
  else if st1 = obj.EP_RECV then do
    let s3 ← endpoint.wait_for_sender st s t e blk rv
    ok (s3, a)
  else endpoint.receive_from_sender st ar s a t e rv

/-- **What `receive_ipc` does before looking at the endpoint**, without a bound notification and with a reply cap as in
`ReplyArgA` (x86 `receive_ipc_pre`). -/
theorem receive_ipc_preA (s : S) (a : A) (t e cb : U64) (c1 c2 c3 c4 blk : Bool) (rc : capability.Cap)
    (rc' : Fl4SpecA64.Cap) (rv : U64) (hrc : ReplyArgA R (L.mem s) rc rc' rv) (hbound : L.mem s (tBoundA t) = 0#u64)
    {P : S × A → Prop} (h : rcvDispA st ar s a t e blk rv ⦃ P ⦄) :
    endpoint.receive_ipc st ar s a t (.Endpoint e cb c1 c2 c3 c4) blk rc ⦃ P ⦄ := by
  unfold endpoint.receive_ipc
  simp only [capability.Cap.ptr, bind_tc_ok]
  rcases hrc with ⟨rfl, -, rfl⟩ | ⟨b, r', rfl, -, -, h0⟩
  · simp only [endpoint.take_reply, bind_tc_ok]
    step with obj.Tcb.bound_ntfn.spec as ⟨i, hi⟩
    simp only [hi, hbound, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simp only [bind_tc_ok, bind_ok, Bind.bind]
    exact h
  · simp only [endpoint.take_reply]
    step with obj.Reply.tcb.spec as ⟨i, hi⟩
    step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
    simp only [hbn, hi, h0, decide_true, ↓reduceIte, bind_tc_ok]
    step with obj.Tcb.bound_ntfn.spec as ⟨j, hj⟩
    simp only [hj, hbound, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simp only [bind_tc_ok, bind_ok, Bind.bind]
    exact h

end

/-! ## The spec's preamble -/

section Spec
open Fl4SpecA64 Fl4Spec

/-- The spec's reply cap `rc'` names `reply`, a reply object linked to no thread (x86 `SpecReplyArg`). -/
def SpecReplyArgA (σ : State Unit) (rc' : Cap) (reply : Option ObjRef) : Prop :=
  (rc' = .nullCap ∧ reply = none) ∨
  (∃ r rr x, rc' = .replyCap r rr ∧ reply = some r ∧ σ.kheap r = some (.reply x) ∧ x.replyTcb = none)

/-- **The spec's `receive_ipc` without a bound notification**, down to the endpoint's case split (x86
`receiveIpc_noSend` / `receiveIpc_send_eq`'s prefix): the `SendEP` arm is `specRecvSendA`. -/
theorem receiveIpc_epA {σ : State Unit} {t e : ObjRef} (b : Badge) (rights : CapRights) (blk : Bool)
    {rc' : Cap} {reply : Option ObjRef} (hrc : SpecReplyArgA σ rc' reply) {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt)) (hb : xt.tcbBoundNotification = none) {x : Endpoint}
    (hk : σ.kheap e = some (.endpoint x)) :
    receiveIpc (Z := Unit) t (.endpointCap e b rights) blk rc' σ =
      (match x with
        | .sendEP q => specRecvSendA t e reply q
        | _ => receiveIpcBlocked blk t e reply) σ := by
  unfold receiveIpc
  dsimp only
  rw [nd_pure_bind']
  rcases hrc with ⟨rfl, rfl⟩ | ⟨r, rr, xr, rfl, rfl, hkr, hr⟩
  · dsimp only
    rw [nd_pure_bind', nd_bind_one (getEndpoint_eq hk), nd_bind_one (getTcbObjRef_eq _ hkt)]
    simp only [hb]
    rw [nd_pure_bind']
    rw [if_neg (by simp : ¬ ((none : Option ObjRef) ≠ none ∧ isActive defaultNotification = true))]
    rw [nd_when_false_bindA (by simp [hb])]
    cases x <;> rfl
  · dsimp only
    rw [nd_bind_one (getReplyTcb_eq hkr)]
    simp only [hr]
    rw [nd_when_false_bindA (by simp [hr])]
    rw [nd_pure_bind', nd_bind_one (getEndpoint_eq hk), nd_bind_one (getTcbObjRef_eq _ hkt)]
    simp only [hb]
    rw [nd_pure_bind']
    rw [if_neg (by simp : ¬ ((none : Option ObjRef) ≠ none ∧ isActive defaultNotification = true))]
    rw [nd_when_false_bindA (by simp [hb])]
    cases x <;> rfl

theorem receiveIpc_sendA {σ : State Unit} {t e : ObjRef} (b : Badge) (rights : CapRights) (blk : Bool)
    {rc' : Cap} {reply : Option ObjRef} (hrc : SpecReplyArgA σ rc' reply) {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt)) (hb : xt.tcbBoundNotification = none) {q : List ObjRef}
    (hk : σ.kheap e = some (.endpoint (.sendEP q))) :
    receiveIpc (Z := Unit) t (.endpointCap e b rights) blk rc' σ = specRecvSendA t e reply q σ :=
  receiveIpc_epA b rights blk hrc hkt hb hk

theorem receiveIpc_waitA {σ : State Unit} {t e : ObjRef} (b : Badge) (rights : CapRights) (blk : Bool)
    {rc' : Cap} {reply : Option ObjRef} (hrc : SpecReplyArgA σ rc' reply) {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt)) (hb : xt.tcbBoundNotification = none) {x : Endpoint}
    (hk : σ.kheap e = some (.endpoint x)) (hc : CanBlockA true x) :
    receiveIpc (Z := Unit) t (.endpointCap e b rights) blk rc' σ = receiveIpcBlocked blk t e reply σ := by
  rw [receiveIpc_epA b rights blk hrc hkt hb hk]
  cases x with
  | idleEP => rfl
  | recvEP q => rfl
  | sendEP q => simp [CanBlockA] at hc

end Spec

/-! ## `receive_ipc` -/

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- The spec's reply argument from FL4's (x86 `replyArg_spec`), and the reply in `R` if any. -/
theorem replyArg_specA (hP : EPlaced T E R Bf) {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : EpStateRel T E R Bf (L.mem s) σ) {rc : capability.Cap} {rc' : Fl4SpecA64.Cap} {rv : U64}
    (h : ReplyArgA R (L.mem s) rc rc' rv) :
    SpecReplyArgA σ rc' (optRef rv) ∧ (optRef rv ≠ none → rv ∈ R) := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨b, r', -, rfl, hr, h0⟩
  · exact ⟨Or.inl ⟨rfl, optRef_zero⟩, fun h => absurd optRef_zero h⟩
  · have hne : rv ≠ 0#u64 := fun h => (hP.rep rv hr).2.1 (by rw [h]; rfl)
    obtain ⟨x, hk, hx⟩ := hR.reply rv hr
    exact ⟨Or.inr ⟨_, r', x, rfl, optRef_ne hne, hk, by rw [hx, h0, optRef_zero]⟩, fun _ => hr⟩

open Fl4SpecA64 in
/-- (gen 14) **The endpoint dispatch on a waiting sender** (`receive_ipc_sendA`'s tail, at any state after the
reply cap and the bound notification): the state word `EP_SEND`, then `receive_from_senderA`. -/
theorem rcv_disp_sendA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (blk : Bool) (rv : U64)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f)
    (hbr : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = false ∧ xs.tcbFault = none ∧ L.mem s (affA sd) = L.cpu s) ∨
      ((dd.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧
        ((dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ optRef rv = none))) :
    rcvDispA st ar s a t e blk rv ⦃ r => r.2 = a ∧
      ¬ (specRecvSendA (specPtr t) (specPtr e) (optRef rv) (specPtr sd :: q) σ).2 ∧
      ∃ σ', ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr e) (optRef rv) (specPtr sd :: q) σ).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  obtain ⟨hst1, -⟩ := hR.at_ep he hk
  unfold rcvDispA
  step with obj.Ep.state.spec as ⟨st0, hst0⟩
  rw [epState_eq, hst1] at hst0
  subst hst0
  rw [if_neg (by rw [ep_state_vals.1]; decide), if_neg (by rw [ep_state_vals.2.2]; decide)]
  exact receive_from_senderA hO hF hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb he hk hsh hks hu rv rfl hcase hbr

open Fl4SpecA64 in
/-- **`receive_ipc` from a waiting sender** (x86 `receive_ipc_send_gen`): the preamble, then
`receive_from_senderA` (gen 14: by `rcv_disp_sendA`). -/
theorem receive_ipc_sendA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hV : SlotsValidA th (L.mem s)) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4) (hbn : xt.tcbBoundNotification = none)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (cb : U64) (c1 c2 c3 c4 : Bool) {rc : capability.Cap} {rc' : Cap} {rv : U64}
    (hrc : ReplyArgA R (L.mem s) rc rc' rv) (b : Badge) (rights : CapRights) (blk : Bool)
    (hcase : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f)
    (hbr : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = false ∧ xs.tcbFault = none ∧ L.mem s (affA sd) = L.cpu s) ∨
      ((dd.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧
        ((dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ optRef rv = none))) :
    endpoint.receive_ipc st ar s a t (.Endpoint e cb c1 c2 c3 c4) blk rc ⦃ r => r.2 = a ∧
      ¬ (receiveIpc (Z := Unit) (specPtr t) (.endpointCap (specPtr e) b rights) blk rc' σ).2 ∧
      ∃ σ', ((), σ') ∈ (receiveIpc (Z := Unit) (specPtr t) (.endpointCap (specPtr e) b rights) blk rc' σ).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  have hxt := hR.at_tcb ht hkt
  have hbound : L.mem s (tBoundA t) = 0#u64 := optRef_none (hxt.bound.symm.trans hbn)
  obtain ⟨hsr, -⟩ := replyArg_specA hP hR hrc
  rw [receiveIpc_sendA b rights blk hsr hkt hbn hk]
  exact receive_ipc_preA s a t e cb c1 c2 c3 c4 blk rc rc' rv hrc hbound
    (rcv_disp_sendA hO hF hP hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb he hk hsh hks hu blk rv hcase hbr)

/-- (gen 14) **The endpoint dispatch with no waiting sender** (`receive_ipc_waitA`'s tail, at any state after the
reply cap and the bound notification): `wait_for_sender_blockA` or `wait_for_sender_pollA`; one spec outcome. -/
theorem rcv_disp_waitA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA true x) (rv : U64) (hrR : optRef rv ≠ none → rv ∈ R) (blk : Bool)
    (hblk : blk = true → SndRunA σ (specPtr t) xt ∧
      ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs) :
    rcvDispA st ar s a t e blk rv ⦃ r => r.2 = a ∧ ∃ σ',
      Fl4SpecA64.receiveIpcBlocked (Z := Unit) blk (specPtr t) (specPtr e) (optRef rv) σ = ({((), σ')}, False) ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  have hx := hR.at_ep he hk
  have hwait : (do
      let s3 ← endpoint.wait_for_sender st s t e blk rv
      ok (s3, a)) ⦃ r => r.2 = a ∧ ∃ σ',
        Fl4SpecA64.receiveIpcBlocked (Z := Unit) blk (specPtr t) (specPtr e) (optRef rv) σ = ({((), σ')}, False) ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
    cases blk with
    | false =>
      refine WP.spec_bind (wait_for_sender_pollA (Wr := Wr) hO hP s σ hR hSR ht hkt e rv (optRef rv)) ?_
      rintro s3 ⟨σ', h1, h2, h3, h4⟩
      rw [WP.spec_ok]
      exact ⟨rfl, σ', h1, h2, h3, h4⟩
    | true =>
      obtain ⟨hrun, hsort⟩ := hblk rfl
      refine WP.spec_bind (wait_for_sender_blockA hO hF hP s σ hR hSR ht hkt hrun he hk hc hsort rv rfl hrR) ?_
      rintro s3 ⟨σ', h1, h2, h3, h4⟩
      rw [WP.spec_ok]
      exact ⟨rfl, σ', h1, h2, h3, h4⟩
  unfold rcvDispA
  step with obj.Ep.state.spec as ⟨st0, hst0⟩
  rw [epState_eq] at hst0
  cases x with
  | idleEP =>
    rw [hx.1] at hst0
    subst hst0
    rw [if_pos ep_state_vals.1.symm]
    exact hwait
  | recvEP q =>
    rw [hx.1] at hst0
    subst hst0
    rw [if_neg (by rw [ep_state_vals.1]; decide), if_pos ep_state_vals.2.2.symm]
    exact hwait
  | sendEP q => simp [CanBlockA] at hc

/-- **`receive_ipc` with no waiting sender** (x86 `receive_ipc_block` / `receive_ipc_poll`): the preamble, then
`wait_for_sender_blockA` (blocking: the receiver's `SndRunA` and the queue's sortedness) or `wait_for_sender_pollA`;
one spec outcome, related (gen 14: by `rcv_disp_waitA`). -/
theorem receive_ipc_waitA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hbn : xt.tcbBoundNotification = none)
    {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA true x)
    (cb : U64) (c1 c2 c3 c4 : Bool) {rc : capability.Cap} {rc' : Fl4SpecA64.Cap} {rv : U64}
    (hrc : ReplyArgA R (L.mem s) rc rc' rv) (b : Fl4SpecA64.Badge) (rights : Fl4SpecA64.CapRights) (blk : Bool)
    (hblk : blk = true → SndRunA σ (specPtr t) xt ∧
      ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs) :
    endpoint.receive_ipc st ar s a t (.Endpoint e cb c1 c2 c3 c4) blk rc ⦃ r => r.2 = a ∧ ∃ σ',
      Fl4SpecA64.receiveIpc (Z := Unit) (specPtr t) (.endpointCap (specPtr e) b rights) blk rc' σ =
        ({((), σ')}, False) ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  have hxt := hR.at_tcb ht hkt
  have hbound : L.mem s (tBoundA t) = 0#u64 := optRef_none (hxt.bound.symm.trans hbn)
  obtain ⟨hsr, hrR⟩ := replyArg_specA hP hR hrc
  rw [receiveIpc_waitA b rights blk hsr hkt hbn hk hc]
  exact receive_ipc_preA s a t e cb c1 c2 c3 c4 blk rc rc' rv hrc hbound
    (rcv_disp_waitA hO hF hP s a σ hR hSR ht hkt he hk hc rv hrR blk hblk)

end

end

end Fl4ProofsA64.P3.Endp

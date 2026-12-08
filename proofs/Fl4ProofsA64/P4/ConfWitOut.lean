/-
P4 (DESIGN.md §9), confidentiality **the unified witness family: the outcomes** (`P4/ConfWitFam`, `P4/ConfWitVar`). The states
after a Send / Receive of the stitched tops on a state of the family are `WitSt`, hence `PasRefined` (`pasRefined_wit`): the register
transfer keeps the receiver a `WitTcb`, the dequeue writes an endpoint, the thread state changes are `of_blockStep`. Then
the outcome witnesses: both runs of the operation have an outcome, the outcomes are `ReadsEquiv`, and both are `PasRefined`.
Replace the outcome witnesses on the old states `pW` / `qW`. No premises.
-/
import Fl4ProofsA64.P4.ConfWitVar
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfRecvPartner
import Fl4ProofsA64.P4.ConfNtfnComplete
import Fl4ProofsA64.P4.ConfNoGrant
import Fl4ProofsA64.P4.ConfRecvNoGrant

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- `kheap 0` of an outcome: every step of the witnesses writes other addresses. -/
macro "k0tac" : tactic => `(tactic| simp [jS_kheap, jK, fSend, fRecv, fBase, fBound, plainStep, callStep, runStep, xferStep, deqStep,
  unlinkStep, replyPushStep, inactStep, inactRx, rxStep, waitStep, waitReplyStep, bStep, objB1, objB2, blockStep_kheap, updK_kheap,
  Function.update_apply])

/-! ### Threads -/

theorem witTcb_state {x : Tcb} (w : WitTcb x) {st : ThreadState} (hst : ∀ o a, (o, a) ∈ tcbStToAuth st → o ≠ 0)
    (hrr : ∀ ep r pl, st = .blockedOnReceive ep (some r) pl → r ≠ 0) : WitTcb { x with tcbState := st } :=
  ⟨w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.sc, w.vcpu, w.run, w.dom, hst, hrr, w.bn, w.buf⟩

theorem witTcb_run {x : Tcb} (w : WitTcb x) : WitTcb { x with tcbState := .running } :=
  witTcb_state w (stAuth_none (Or.inl rfl)) (fun _ _ _ h => nomatch h)

theorem witTcb_inactive {x : Tcb} (w : WitTcb x) : WitTcb { x with tcbState := .inactive } :=
  witTcb_state w (stAuth_none (Or.inr (Or.inl rfl))) (fun _ _ _ h => nomatch h)

theorem witTcb_reply {x : Tcb} (w : WitTcb x) (r : ObjRef) : WitTcb { x with tcbState := .blockedOnReply r } :=
  witTcb_state w (stAuth_none (Or.inr (Or.inr ⟨r, rfl⟩))) (fun _ _ _ h => nomatch h)

theorem witTcb_setReg {x : Tcb} (w : WitTcb x) (r : Register) (v : Word) : WitTcb (setReg x r v) :=
  ⟨w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.sc, w.vcpu, w.run, w.dom, w.st, w.rr, w.bn, w.buf⟩

theorem witTcb_copy {x : Tcb} (w : WitTcb x) (vals : Register → Word) : ∀ rs : List Register, WitTcb (copyRegsTcbA x vals rs)
  | [] => w
  | r :: rs => witTcb_copy (witTcb_setReg w r (vals r)) vals rs

/-- **The IPC buffer of a witness thread**: a read-write unmapped user frame cap and an aligned buffer address. -/
theorem witTcb_ipc {x : Tcb} (w : WitTcb x) {c : Cap} (hc : WitFrame c) {b : Word} (hb : b.toNat % 2 ^ msgAlignBits = 0) :
    WitTcb { x with tcbIpcframe := c, tcbIpcBuffer := b } :=
  ⟨w.c1, w.c2, hc, w.c4, w.c5, w.c6, w.c7, w.sc, w.vcpu, w.run, w.dom, w.st, w.rr, w.bn, hb⟩

theorem witTcb_xfer {xr : Tcb} (w : WitTcb xr) (xs : Tcb) (badge : Badge) : WitTcb (xferTcb xs xr badge) := by
  unfold xferTcb
  exact witTcb_setReg (witTcb_setReg (witTcb_copy w _ _) _ _) _ _

/-! ### States -/

/-- **Memory contents**: a witness state with any user memory is a witness state (`WitSt` and `WitQ` do not look at the machine state;
the IPC buffer words of E2's transfer witnesses live here). -/
theorem WitSt.setUm {σ : State Unit} (S : WitSt σ) (um : Word → Word8) : WitSt (setUm σ um) :=
  S.of_eq rfl rfl rfl rfl

theorem WitQ.setUm {σ : State Unit} (Q : WitQ σ) (um : Word → Word8) : WitQ (setUm σ um) where
  queue := Q.queue
  capEp := Q.capEp


theorem WitSt.of_runStep {σ : State Unit} (S : WitSt σ) {d : ObjRef} {x : Tcb} (hd : d ≠ 0) (hx : σ.kheap d = some (.tcb x))
    (w : WitTcb x) : WitSt (runStep σ d) := by
  have e : tcbAt σ d = x := by simp only [tcbAt, hx]
  unfold runStep
  rw [e]
  exact S.of_blockStep hd (witTcb_run w)

/-- The dequeue and register transfer of a Send or Receive: the endpoint is rewritten, the receiver gets the message registers. -/
theorem WitSt.of_xfer {σ : State Unit} (S : WitSt σ) {e snd rcv : ObjRef} {q : Endpoint} {xs xr : Tcb}
    (hq : σ.kheap e = some (.endpoint q)) (hs : σ.kheap snd = some (.tcb xs)) (hr : σ.kheap rcv = some (.tcb xr)) (d : ObjRef)
    (badge : Badge) :
    WitSt (updK (deqStep σ e d) rcv (xferObj snd rcv badge (deqStep σ e d))) ∧
      ∃ x, (updK (deqStep σ e d) rcv (xferObj snd rcv badge (deqStep σ e d))).kheap rcv = some (.tcb x) ∧ WitTcb x := by
  have he : e ≠ 0 := by
    rcases S.shape _ _ hq with ⟨y, e', -⟩ | ⟨x, e', -⟩ | ⟨q', e', h⟩ | ⟨y, e', -⟩ | ⟨n, cs, e', -⟩ | ⟨d, sz, e', -⟩ | ⟨c, n, e', -⟩ <;> cases e'
    exact ‹_›
  have ens : e ≠ snd := fun c => by rw [c, hs] at hq; cases hq
  have enr : e ≠ rcv := fun c => by rw [c, hr] at hq; cases hq
  have S1 : WitSt (deqStep σ e d) := S.upd e (ko := .endpoint (epDeq (epAt σ e) d)) (Or.inr (Or.inr (Or.inl ⟨_, rfl, he⟩)))
  have hs' : (deqStep σ e d).kheap snd = some (.tcb xs) := by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne ens.symm]; exact hs
  have hr' : (deqStep σ e d).kheap rcv = some (.tcb xr) := by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne enr.symm]; exact hr
  have xo : xferObj snd rcv badge (deqStep σ e d) = .tcb (xferTcb xs xr badge) := by
    unfold xferObj
    simp only [Fl4ProofsA64.P4.tcbOf, hs', hr', Option.getD_some]
  rw [xo]
  exact ⟨S1.upd rcv (Or.inr (Or.inl ⟨_, rfl, (S.tcb _ _ hr).1, witTcb_xfer (S.tcb _ _ hr).2 xs badge⟩)),
    xferTcb xs xr badge, by rw [updK_kheap, Function.update_self], witTcb_xfer (S.tcb _ _ hr).2 xs badge⟩

/-! ### Outcome witnesses -/

theorem pair_ne : nIdle ≠ nAct := fun h => by
  have := congrArg Notification.ntfnObj h
  simp [nIdle, nAct] at this

/-! ### No thread blocked receiving with a Reply object (for `recvReplyLabel` under a policy that separates labels) -/

/-- No thread of the state is blocked receiving with a Reply object. -/
def NRR (σ : State Unit) : Prop :=
  ∀ t x ep r pl, σ.kheap t = some (.tcb x) → x.tcbState ≠ .blockedOnReceive ep (some r) pl

theorem NRR.upd {σ : State Unit} (h : NRR σ) {p : ObjRef} {ko : KernelObject}
    (hko : ∀ x, ko = .tcb x → ∀ ep r pl, x.tcbState ≠ .blockedOnReceive ep (some r) pl) : NRR (updK σ p ko) := fun t x ep r pl hk => by
  rw [updK_kheap] at hk
  by_cases e : t = p
  · subst e; rw [Function.update_self] at hk; exact hko x (Option.some.inj hk) ep r pl
  · rw [Function.update_of_ne e] at hk; exact h t x ep r pl hk

theorem jS_nrr {f : WFam} (h1 : ∀ ep r pl, f.t1.tcbState ≠ .blockedOnReceive ep (some r) pl)
    (h5 : ∀ ep r pl, f.t5.tcbState ≠ .blockedOnReceive ep (some r) pl) : NRR (jS f) := fun t x ep r pl hk => by
  rw [jS_kheap] at hk
  unfold jK at hk
  split_ifs at hk <;> first | (cases hk; done) | skip
  · cases hk; exact h1 ep r pl
  · cases hk; exact h5 ep r pl


/-! ### What a policy with two labels needs of the states -/

theorem copyRegs_bound (vals : Register → Word) : ∀ (rs : List Register) (x : Tcb),
    (copyRegsTcbA x vals rs).tcbBoundNotification = x.tcbBoundNotification
  | [], _ => rfl
  | r :: rs, x => copyRegs_bound vals rs (setReg x r (vals r))

theorem copyRegs_ctable (vals : Register → Word) : ∀ (rs : List Register) (x : Tcb),
    (copyRegsTcbA x vals rs).tcbCtable = x.tcbCtable
  | [], _ => rfl
  | r :: rs, x => copyRegs_ctable vals rs (setReg x r (vals r))

theorem xferTcb_ctable (xs xr : Tcb) (badge : Badge) : (xferTcb xs xr badge).tcbCtable = xr.tcbCtable :=
  copyRegs_ctable _ _ xr

theorem xferTcb_bound (xs xr : Tcb) (badge : Badge) : (xferTcb xs xr badge).tcbBoundNotification = xr.tcbBoundNotification :=
  copyRegs_bound _ _ xr

variable {Q : Auth → Prop}

/-- The thread `t` confers no `grant`; the partner `5` waits on the endpoint `2` only, with authorities in `Q`, and is bound to nothing. -/
abbrev TI (Q : Auth → Prop) (t : ObjRef) (x : Tcb) : Prop :=
  (∀ o a, (o, a) ∈ tcbStToAuth x.tcbState → a ≠ .grant ∧ (t = 5 → (o = 2 ∧ Q a) ∨ a = .reply)) ∧ (t = 5 → x.tcbBoundNotification = none) ∧
    x.tcbCtable = .nullCap

theorem TI.state {t : ObjRef} {x : Tcb} (h : TI Q t x) {ts : ThreadState} (hts : ∀ o a, (o, a) ∉ tcbStToAuth ts) :
    TI Q t { x with tcbState := ts } := ⟨fun o a m => absurd m (hts o a), h.2⟩

/-- What the two-label policy needs of a state: `NRR`, the threads are `TI`, the endpoint `2` and the partner `5` are what they
are, and no endpoint cap carries `grant`. Closed under the steps of the outcomes. -/
structure Good (Q : Auth → Prop) (σ : State Unit) : Prop where
  nrr : NRR σ
  tcb : ∀ t x, σ.kheap t = some (.tcb x) → TI Q t x
  q2 : ∃ q, σ.kheap 2 = some (.endpoint q)
  t5 : ∃ x, σ.kheap 5 = some (.tcb x)
  cn : ∀ p n cs l e b R, σ.kheap p = some (.cnode n cs) → cs l = some (.endpointCap e b R) → Rights.allowGrant ∉ R

theorem Good.congr {σ σ' : State Unit} (h : Good Q σ) (e : σ'.kheap = σ.kheap) : Good Q σ' where
  nrr := fun t x ep r pl hk => h.nrr t x ep r pl (by rw [← e]; exact hk)
  tcb := fun t x hk => h.tcb t x (by rw [← e]; exact hk)
  q2 := by rw [e]; exact h.q2
  t5 := by rw [e]; exact h.t5
  cn := fun p n cs l e' b R hk => h.cn p n cs l e' b R (by rw [← e]; exact hk)

theorem Good.upd {σ : State Unit} (h : Good Q σ) {p : ObjRef} {ko : KernelObject}
    (hn : ∀ x, ko = .tcb x → ∀ ep r pl, x.tcbState ≠ .blockedOnReceive ep (some r) pl)
    (ht : ∀ x, ko = .tcb x → TI Q p x) (h2 : p = 2 → ∃ q, ko = .endpoint q) (h5 : p = 5 → ∃ x, ko = .tcb x)
    (hc : ∀ n cs, ko ≠ .cnode n cs) : Good Q (updK σ p ko) where
  nrr := h.nrr.upd hn
  tcb := fun t x hk => by
    rw [updK_kheap] at hk
    by_cases e : t = p
    · subst e; rw [Function.update_self] at hk; exact ht x (Option.some.inj hk)
    · rw [Function.update_of_ne e] at hk; exact h.tcb t x hk
  q2 := by
    by_cases e : p = 2
    · obtain ⟨q, hq⟩ := h2 e
      subst e
      exact ⟨q, by rw [updK_kheap, Function.update_self, hq]⟩
    · obtain ⟨q, hq⟩ := h.q2
      exact ⟨q, by rw [updK_kheap, Function.update_of_ne (Ne.symm e)]; exact hq⟩
  t5 := by
    by_cases e : p = 5
    · obtain ⟨x, hx⟩ := h5 e
      subst e
      exact ⟨x, by rw [updK_kheap, Function.update_self, hx]⟩
    · obtain ⟨x, hx⟩ := h.t5
      exact ⟨x, by rw [updK_kheap, Function.update_of_ne (Ne.symm e)]; exact hx⟩
  cn := fun q n cs l e b R hk hc' => by
    rw [updK_kheap] at hk
    by_cases e' : q = p
    · subst e'; rw [Function.update_self] at hk; exact absurd (Option.some.inj hk) (hc n cs)
    · rw [Function.update_of_ne e'] at hk; exact h.cn q n cs l e b R hk hc'

theorem Good.of_blockStep {σ : State Unit} (h : Good Q σ) {t : ObjRef} {x : Tcb} {ts : ThreadState} (hx : σ.kheap t = some (.tcb x))
    (hts : ∀ ep r pl, ts ≠ .blockedOnReceive ep (some r) pl) (hti : TI Q t { x with tcbState := ts }) :
    Good Q (blockStep σ t x ts) :=
  (h.upd (p := t) (ko := .tcb { x with tcbState := ts }) (fun y hy ep r pl => by cases hy; exact hts ep r pl)
    (fun y hy => by cases hy; exact hti)
    (fun e => by subst e; obtain ⟨q, hq⟩ := h.q2; rw [hx] at hq; cases hq) (fun _ => ⟨_, rfl⟩) (fun _ _ => nofun)).congr
    (by rw [blockStep_kheap, updK_kheap])

theorem Good.of_runStep {σ : State Unit} (h : Good Q σ) {d : ObjRef} {x : Tcb} (hx : σ.kheap d = some (.tcb x)) : Good Q (runStep σ d) := by
  have e : tcbAt σ d = x := by simp only [tcbAt, hx]
  unfold runStep
  rw [e]
  exact h.of_blockStep hx (fun _ _ _ h => nomatch h) ((h.tcb d x hx).state (fun o a m => by simp [tcbStToAuth] at m))

theorem Good.of_push {σ : State Unit} (h : Good Q σ) {c r : ObjRef} {x : Tcb} {y : Reply} (hx : σ.kheap c = some (.tcb x))
    (hy : σ.kheap r = some (.reply y)) (hcr : c ≠ r) : Good Q (replyPushStep σ c r) := by
  have ex : tcbAt σ c = x := by simp only [tcbAt, hx]
  have ey : replyAt σ r = y := by simp only [replyAt, hy]
  have hx' : (updK σ r (.reply { y with replyTcb := some c })).kheap c = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hcr]; exact hx
  unfold replyPushStep
  rw [ex, ey]
  exact (h.upd (p := r) (ko := .reply { y with replyTcb := some c }) (fun _ hx => by cases hx) (fun _ hx => by cases hx)
    (fun e => by subst e; obtain ⟨q, hq⟩ := h.q2; rw [hy] at hq; cases hq)
    (fun e => by subst e; obtain ⟨z, hz⟩ := h.t5; rw [hy] at hz; cases hz) (fun _ _ => nofun)).of_blockStep hx'
    (fun _ _ _ h => nomatch h) ((h.tcb c x hx).state (fun o a m => by simp [tcbStToAuth] at m))

theorem Good.of_xfer {σ : State Unit} (h : Good Q σ) {e snd rcv : ObjRef} {q : Endpoint} {xs xr : Tcb}
    (hq : σ.kheap e = some (.endpoint q)) (hs : σ.kheap snd = some (.tcb xs)) (hr : σ.kheap rcv = some (.tcb xr)) (d : ObjRef)
    (badge : Badge) : Good Q (updK (deqStep σ e d) rcv (xferObj snd rcv badge (deqStep σ e d))) := by
  have ens : e ≠ snd := fun c => by rw [c, hs] at hq; cases hq
  have enr : e ≠ rcv := fun c => by rw [c, hr] at hq; cases hq
  have hs' : (deqStep σ e d).kheap snd = some (.tcb xs) := by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne ens.symm]; exact hs
  have hr' : (deqStep σ e d).kheap rcv = some (.tcb xr) := by
    unfold deqStep; rw [updK_kheap, Function.update_of_ne enr.symm]; exact hr
  have xo : xferObj snd rcv badge (deqStep σ e d) = .tcb (xferTcb xs xr badge) := by
    unfold xferObj
    simp only [Fl4ProofsA64.P4.tcbOf, hs', hr', Option.getD_some]
  have h1 : Good Q (deqStep σ e d) := h.upd (p := e) (ko := .endpoint (epDeq (epAt σ e) d)) (fun x hx => by cases hx)
    (fun x hx => by cases hx) (fun _ => ⟨_, rfl⟩)
    (fun e5 => by subst e5; obtain ⟨x, hx⟩ := h.t5; rw [hx] at hq; cases hq) (fun _ _ => nofun)
  rw [xo]
  have t := h.tcb rcv xr hr
  refine h1.upd (p := rcv) (ko := .tcb (xferTcb xs xr badge)) (fun x hx ep r' pl => ?_) (fun x hx => ?_)
    (fun e2 => by subst e2; obtain ⟨q', hq'⟩ := h.q2; rw [hr] at hq'; cases hq') (fun _ => ⟨_, rfl⟩) (fun _ _ => nofun)
  · cases hx; rw [(xferTcb_keep xs xr badge).1]; exact h.nrr _ xr ep r' pl hr
  · cases hx
    exact ⟨by rw [(xferTcb_keep xs xr badge).1]; exact t.1, fun e5 => by rw [xferTcb_bound]; exact t.2.1 e5, by rw [xferTcb_ctable]; exact t.2.2⟩

theorem jS_good {f : WFam} (h1 : ∀ ep r pl, f.t1.tcbState ≠ .blockedOnReceive ep (some r) pl)
    (h5 : ∀ ep r pl, f.t5.tcbState ≠ .blockedOnReceive ep (some r) pl) (t1 : TI Q 1 f.t1) (t5 : TI Q 5 f.t5) : Good Q (jS f) where
  nrr := jS_nrr h1 h5
  tcb := fun t x hk => by
    rw [jS_kheap] at hk
    unfold jK at hk
    split_ifs at hk with h0 h1' h2 h3 h4 h5' h6
    · cases hk
    · cases hk; rw [h1']; exact t1
    · cases hk
    · cases hk
    · cases hk
    · cases hk; rw [h5']; exact t5
    · cases hk
  q2 := ⟨f.ep, k2_of f⟩
  t5 := ⟨f.t5, k5_of f⟩
  cn := fun p n cs l e b R hk hc => by
    rw [jS_kheap] at hk
    unfold jK at hk
    split_ifs at hk with h0 h1 h2 h3 h4 <;> try (cases hk; done)
    cases hk
    unfold csF at hc
    split_ifs at hc
    · cases hc; simp [rwF]
    · cases hc

theorem tiF_run (t : ObjRef) : TI Q t (tcbF .running none) := ⟨fun o a m => by simp [tcbF, tcbStToAuth] at m, fun _ => rfl, rfl⟩

theorem tiF_rcv (r : Option ObjRef) (hq : Q .receive) : TI Q 5 (tcbF (rcvSt r) none) := ⟨fun o a m => by
  simp [tcbF, rcvSt, tcbStToAuth] at m
  obtain ⟨rfl, rfl⟩ := m
  exact ⟨by decide, fun _ => Or.inl ⟨rfl, hq⟩⟩, fun _ => rfl, rfl⟩

theorem tiF_snd (pl : SenderPayload) (hg : pl.senderCanGrant = false) (hs : Q .syncSend)
    (hc : pl.senderCanGrantReply = true → Q .call) : TI Q 5 (tcbF (.blockedOnSend 2 pl) none) := ⟨fun o a m => by
  simp [tcbF, tcbStToAuth, hg] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨hr, rfl, rfl⟩
  · exact ⟨by decide, fun _ => Or.inl ⟨rfl, hs⟩⟩
  · exact ⟨by decide, fun _ => Or.inl ⟨rfl, hc hr⟩⟩, fun _ => rfl, rfl⟩

theorem tiF_reply : TI Q 5 (tcbF (.blockedOnReply 3) none) := ⟨fun o a m => by
  simp [tcbF, tcbStToAuth] at m
  obtain ⟨rfl, rfl⟩ := m
  exact ⟨by decide, fun _ => Or.inr rfl⟩, fun _ => rfl, rfl⟩

/-! ### The policy the witnesses are generic over -/

/-- What the outcome witnesses use of a policy `aag` with subject `l`: the notification `0` is hidden, the objects of a state of the
family are `PasRefined` (given no thread is blocked receiving with a Reply object), the CNode `4` is the subject thread's label, and
the subject's thread `1` and the partner `5` are readable. -/
structure WitAag {L : Type} (aag : PASA L) (l : L) (Q : Auth → Prop) : Prop where
  lsub : l = aag.subject
  refined : ∀ σ, WitSt σ → Good Q σ → PasRefined aag σ
  hidden : ¬ aag.canRead 0
  cap4 : aag.objAbs 4 = aag.objAbs 1
  rd1 : aag.canRead 1
  rd5 : aag.canRead 5

/-- The one-label policy. -/
theorem A1 : WitAag (wAag gF ExL.lo) ExL.lo (fun _ => True) :=
  ⟨rfl, fun _ S _ => wit_refined S, gF_hidden, by simp [wAag], gF_canRead (by decide), gF_canRead (by decide)⟩

/-- **A plain Send to a waiting receiver**: both runs have an outcome, the outcomes are `ReadsEquiv` and `PasRefined`. -/
theorem sendIpc_plain_core_gen {L : Type} {aag : PASA L} {l : L} (A : WitAag aag l Q) (hq : Q .receive) :
    ∃ s' t' : State Unit,
      ((), s') ∈ (sendIpc (Z := Unit) true false 7 false false false 1 2 (jS (fSend none nIdle))).1 ∧
      ((), t') ∈ (sendIpc (Z := Unit) true false 7 false false false 1 2 (jS (fSend none nAct))).1 ∧
      ReadsEquiv aag s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined aag s' ∧ PasRefined aag t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (plainStep (jS (fSend none o)) 1 2 5 7) ∧ Good Q (plainStep (jS (fSend none o)) 1 2 5 7) := fun o ho => by
    have S := jS_witSt (fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho))
    have N : Good Q (jS (fSend none o)) := jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => by cases h) (tiF_run 1) (tiF_rcv none hq)
    obtain ⟨S', x, hx, w⟩ := S.of_xfer (e := 2) (snd := 1) (rcv := 5) (k2_of _) (k1_of _) (k5_of _) 5 7
    exact ⟨S'.of_runStep (d := 5) (by decide) hx w,
      (N.of_xfer (e := 2) (snd := 1) (rcv := 5) (k2_of _) (k1_of _) (k5_of _) 5 7).of_runStep hx⟩
  have P := jS_pair_gen aag l A.lsub A.hidden (fSend none nIdle) pair_ne
  have ms : ((), plainStep (jS (fSend none nIdle)) 1 2 5 7) ∈
      (sendIpc (Z := Unit) true false 7 false false false 1 2 (jS (fSend none nIdle))).1 := by
    rw [sendIpc_plain_out (fSend_head none nIdle)]; rfl
  have mt : ((), plainStep (jS (fSend none nAct)) 1 2 5 7) ∈
      (sendIpc (Z := Unit) true false 7 false false false 1 2 (jS (fSend none nAct))).1 := by
    rw [sendIpc_plain_out (fSend_head none nAct)]; rfl
  exact ⟨_, _, ms, mt, (sendIpc_plain_reads_respects _ l 1 2 5 A.rd1 true 7 false false _ _
    P.1 P.2.1 (fSend_head none _) (fSend_head none _) _ ms _ mt).2.1,
    by k0tac, by k0tac, A.refined _ (ok _ (Or.inl rfl)).1 (ok _ (Or.inl rfl)).2, A.refined _ (ok _ (Or.inr rfl)).1 (ok _ (Or.inr rfl)).2⟩


/-! ### Heap facts of the steps -/

theorem blockStep_other {σ : State Unit} {t z : ObjRef} {x : Tcb} {ts : ThreadState} (h : z ≠ t) :
    (blockStep σ t x ts).kheap z = σ.kheap z := by
  rw [blockStep_kheap, Function.update_of_ne h]

theorem blockStep_self {σ : State Unit} {t : ObjRef} {x : Tcb} {ts : ThreadState} :
    (blockStep σ t x ts).kheap t = some (.tcb { x with tcbState := ts }) := by
  rw [blockStep_kheap, Function.update_self]

theorem updK_other {σ : State Unit} {r z : ObjRef} {ko : KernelObject} (h : z ≠ r) : (updK σ r ko).kheap z = σ.kheap z := by
  rw [updK_kheap, Function.update_of_ne h]

theorem updK_self {σ : State Unit} {r : ObjRef} {ko : KernelObject} : (updK σ r ko).kheap r = some ko := by
  rw [updK_kheap, Function.update_self]

/-- `reply_unlink_tcb d r`: the Reply object forgets its thread, the thread goes inactive. -/
theorem WitSt.of_unlink {σ : State Unit} (S : WitSt σ) {d r : ObjRef} {x : Tcb} {y : Reply} (hx : σ.kheap d = some (.tcb x))
    (hy : σ.kheap r = some (.reply y)) (hdr : d ≠ r) :
    WitSt (unlinkStep σ d r) ∧ (∀ z, z ≠ d → z ≠ r → (unlinkStep σ d r).kheap z = σ.kheap z) ∧
      (unlinkStep σ d r).kheap r = some (.reply { y with replyTcb := none }) ∧
      (unlinkStep σ d r).kheap d = some (.tcb { x with tcbState := .inactive }) := by
  have ex : tcbAt σ d = x := by simp only [tcbAt, hx]
  have ey : replyAt σ r = y := by simp only [replyAt, hy]
  obtain ⟨hr0, hsc, -⟩ := S.rep _ _ hy
  have R := S.upd r (ko := .reply { replyAt σ r with replyTcb := none })
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, by rw [ey]; exact hsc, fun t h => nomatch h⟩))))
  unfold unlinkStep
  rw [ex, ey] at *
  refine ⟨R.of_blockStep (S.tcb _ _ hx).1 (witTcb_inactive (S.tcb _ _ hx).2), fun z h1 h2 => ?_, ?_, blockStep_self⟩
  · rw [blockStep_other h1, updK_other h2]
  · rw [blockStep_other hdr.symm, updK_self]

/-- `reply_push c _ r false`: the Reply object links `c`, which blocks on it. -/
theorem WitSt.of_push {σ : State Unit} (S : WitSt σ) {c r : ObjRef} {x : Tcb} {y : Reply} (hx : σ.kheap c = some (.tcb x))
    (hy : σ.kheap r = some (.reply y)) (hcr : c ≠ r) :
    WitSt (replyPushStep σ c r) ∧ (∀ z, z ≠ c → z ≠ r → (replyPushStep σ c r).kheap z = σ.kheap z) ∧
      (replyPushStep σ c r).kheap c = some (.tcb { x with tcbState := .blockedOnReply r }) := by
  have ex : tcbAt σ c = x := by simp only [tcbAt, hx]
  have ey : replyAt σ r = y := by simp only [replyAt, hy]
  obtain ⟨hr0, hsc, -⟩ := S.rep _ _ hy
  have hc0 := (S.tcb _ _ hx).1
  have R := S.upd r (ko := .reply { replyAt σ r with replyTcb := some c })
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, by rw [ey]; exact hsc, fun t h => by
      simp only [Option.some.injEq] at h; subst h; exact hc0⟩))))
  unfold replyPushStep
  rw [ex, ey] at *
  refine ⟨R.of_blockStep hc0 (witTcb_reply (S.tcb _ _ hx).2 r), fun z h1 h2 => ?_, blockStep_self⟩
  rw [blockStep_other h1, updK_other h2]

/-- **A Call with GrantReply to a waiting receiver**: both runs have an outcome, `ReadsEquiv` and `PasRefined`. -/
theorem sendIpc_call_core :
    ∃ s' t' : State Unit,
      ((), s') ∈ (sendIpc (Z := Unit) true true 7 false true false 1 2 (jS (fSend (some 3) nIdle))).1 ∧
      ((), t') ∈ (sendIpc (Z := Unit) true true 7 false true false 1 2 (jS (fSend (some 3) nAct))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (callStep (jS (fSend (some 3) o)) 1 2 5 3 7) := fun o ho => by
    have S := jS_witSt (fSend_ok (some 3) (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o (ntfn_ok ho))
    have hrest := (prefix_facts (fSend_call o).toRecvHead 7).2.2.2.2.rest
    obtain ⟨S1, x5, hx5, w5⟩ := S.of_xfer (e := 2) (snd := 1) (rcv := 5) (k2_of _) (k1_of _) (k5_of _) 5 7
    have h1 : (xferStep (jS (fSend (some 3) o)) 1 2 5 7).kheap 1 = some (.tcb (fSend (some 3) o).t1) := by
      rw [hrest 1 (by decide) (by decide)]; exact k1_of _
    have h3 : (xferStep (jS (fSend (some 3) o)) 1 2 5 7).kheap 3 = some (.reply (fSend (some 3) o).rp) := by
      rw [hrest 3 (by decide) (by decide)]; exact k3_of _
    obtain ⟨S2, hU, hUr, hUd⟩ := S1.of_unlink hx5 h3 (by decide)
    obtain ⟨S3, hP, hPc⟩ := S2.of_push (c := 1) (r := 3) (by rw [hU 1 (by decide) (by decide)]; exact h1) hUr (by decide)
    exact S3.of_runStep (d := 5) (by decide) (by rw [hP 5 (by decide) (by decide)]; exact hUd) (witTcb_inactive w5)
  have P := jS_pair (fSend (some 3) nIdle) pair_ne
  have ms : ((), callStep (jS (fSend (some 3) nIdle)) 1 2 5 3 7) ∈
      (sendIpc (Z := Unit) true true 7 false true false 1 2 (jS (fSend (some 3) nIdle))).1 := by
    rw [sendIpc_call_out (fSend_call nIdle) (Or.inr rfl)]; rfl
  have mt : ((), callStep (jS (fSend (some 3) nAct)) 1 2 5 3 7) ∈
      (sendIpc (Z := Unit) true true 7 false true false 1 2 (jS (fSend (some 3) nAct))).1 := by
    rw [sendIpc_call_out (fSend_call nAct) (Or.inr rfl)]; rfl
  exact ⟨_, _, ms, mt, (sendIpc_call_reads_respects _ ExL.lo 1 2 5 3 (gF_canRead (by decide)) true 7 false true (Or.inr rfl)
    _ _ P.1 P.2.1 (fSend_call _) (fSend_call _) _ ms _ mt).2.1,
    by k0tac, by k0tac, wit_refined (ok _ (Or.inl rfl)), wit_refined (ok _ (Or.inr rfl))⟩

/-- **Receiving a plain Send**. -/
theorem receiveIpc_plain_core_gen {L : Type} {aag : PASA L} {l : L} (A : WitAag aag l Q) (hs : Q .syncSend) :
    ∃ s' t' : State Unit,
      ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fRecv plP nIdle))).1 ∧
      ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fRecv plP nAct))).1 ∧
      ReadsEquiv aag s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined aag s' ∧ PasRefined aag t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (runStep (rxStep (jS (fRecv plP o)) 1 2 5 plP.senderBadge) 5) ∧
      Good Q (runStep (rxStep (jS (fRecv plP o)) 1 2 5 plP.senderBadge) 5) := fun o ho => by
    have S := jS_witSt (fRecv_ok plP o (ntfn_ok ho))
    have N : Good Q (jS (fRecv plP o)) := jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (tiF_run 1) (tiF_snd plP rfl hs (fun h => by cases h))
    have hrest := (recv_facts (fRecv_head plP rfl o)).rest
    obtain ⟨S1, x1, hx1, w1⟩ := S.of_xfer (e := 2) (snd := 5) (rcv := 1) (k2_of _) (k5_of _) (k1_of _) 5 plP.senderBadge
    exact ⟨S1.of_runStep (d := 5) (by decide) ((hrest 5 (by decide) (by decide)).trans (k5_of _)) (S.tcb _ _ (k5_of _)).2,
      (N.of_xfer (e := 2) (snd := 5) (rcv := 1) (k2_of _) (k5_of _) (k1_of _) 5 plP.senderBadge).of_runStep
        ((hrest 5 (by decide) (by decide)).trans (k5_of _))⟩
  have P := jS_pair_gen aag l A.lsub A.hidden (fRecv plP nIdle) pair_ne
  have ms := receiveIpc_plain_out (fRecv_head plP rfl nIdle) rfl 0 rwF true
  have mt := receiveIpc_plain_out (fRecv_head plP rfl nAct) rfl 0 rwF true
  have ms' : ((), runStep (rxStep (jS (fRecv plP nIdle)) 1 2 5 plP.senderBadge) 5) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fRecv plP nIdle))).1 := by rw [ms]; rfl
  have mt' : ((), runStep (rxStep (jS (fRecv plP nAct)) 1 2 5 plP.senderBadge) 5) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fRecv plP nAct))).1 := by rw [mt]; rfl
  exact ⟨_, _, ms', mt', (receiveIpc_plain_reads_respects _ l 1 2 5 plP A.rd5 rfl 0 rwF true _ _
    P.1 P.2.1 (fRecv_head plP rfl _) (fRecv_head plP rfl _) _ ms' _ mt').2.1,
    by k0tac, by k0tac, A.refined _ (ok _ (Or.inl rfl)).1 (ok _ (Or.inl rfl)).2, A.refined _ (ok _ (Or.inr rfl)).1 (ok _ (Or.inr rfl)).2⟩


/-- **Receiving a Call with GrantReply, with a Reply cap**. -/
theorem receiveIpc_call_core_gen {L : Type} {aag : PASA L} {l : L} (A : WitAag aag l Q) (hs : Q .syncSend) (hc : Q .call) :
    ∃ s' t' : State Unit,
      ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (jS (fRecv clP nIdle))).1 ∧
      ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (jS (fRecv clP nAct))).1 ∧
      ReadsEquiv aag s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined aag s' ∧ PasRefined aag t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (replyPushStep (rxStep (jS (fRecv clP o)) 1 2 5 clP.senderBadge) 5 3) ∧
      Good Q (replyPushStep (rxStep (jS (fRecv clP o)) 1 2 5 clP.senderBadge) 5 3) := fun o ho => by
    have S := jS_witSt (fRecv_ok clP o (ntfn_ok ho))
    have N : Good Q (jS (fRecv clP o)) := jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (tiF_run 1) (tiF_snd clP rfl hs (fun _ => hc))
    have hrest := (recv_facts (fRecv_call clP rfl o).toSendHeadG).rest
    obtain ⟨S1, x1, hx1, w1⟩ := S.of_xfer (e := 2) (snd := 5) (rcv := 1) (k2_of _) (k5_of _) (k1_of _) 5 clP.senderBadge
    exact ⟨(S1.of_push (c := 5) (r := 3) ((hrest 5 (by decide) (by decide)).trans (k5_of _))
      ((hrest 3 (by decide) (by decide)).trans (k3_of _)) (by decide)).1,
      (N.of_xfer (e := 2) (snd := 5) (rcv := 1) (k2_of _) (k5_of _) (k1_of _) 5 clP.senderBadge).of_push
        ((hrest 5 (by decide) (by decide)).trans (k5_of _)) ((hrest 3 (by decide) (by decide)).trans (k3_of _)) (by decide)⟩
  have P := jS_pair_gen aag l A.lsub A.hidden (fRecv clP nIdle) pair_ne
  have ms := receiveIpc_call_out (fRecv_call clP rfl nIdle) rfl (Or.inr rfl) 0 rwF {} true
  have mt := receiveIpc_call_out (fRecv_call clP rfl nAct) rfl (Or.inr rfl) 0 rwF {} true
  have ms' : ((), replyPushStep (rxStep (jS (fRecv clP nIdle)) 1 2 5 clP.senderBadge) 5 3) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (jS (fRecv clP nIdle))).1 := by rw [ms]; rfl
  have mt' : ((), replyPushStep (rxStep (jS (fRecv clP nAct)) 1 2 5 clP.senderBadge) 5 3) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (jS (fRecv clP nAct))).1 := by rw [mt]; rfl
  exact ⟨_, _, ms', mt', (receiveIpc_call_reads_respects _ l 1 2 5 3 clP A.rd5 rfl (Or.inr rfl)
    0 rwF {} true _ _ P.1 P.2.1 (fRecv_call clP rfl _) (fRecv_call clP rfl _) _ ms' _ mt').2.1,
    by k0tac, by k0tac, A.refined _ (ok _ (Or.inl rfl)).1 (ok _ (Or.inl rfl)).2, A.refined _ (ok _ (Or.inr rfl)).1 (ok _ (Or.inr rfl)).2⟩


/-- **A thread receiving its active bound notification**. -/
theorem receiveIpc_bound_core :
    ∃ s' t' : State Unit,
      ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fBound nIdle))).1 ∧
      ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fBound nAct))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (bStep 1 6 (jS (fBound o))) := fun o ho => by
    have S := jS_witSt (fBound_ok o (ntfn_ok ho))
    have hx : (jS (fBound o)).kheap 1 = some (.tcb (tcbF .running (some 6))) := k1_of _
    have w := (S.tcb _ _ hx).2
    have S1 := S.upd 1 (ko := objB1 1 6 (jS (fBound o))) (Or.inr (Or.inl ⟨_, rfl, (S.tcb _ _ hx).1, witTcb_setReg w _ _⟩))
    unfold bStep
    exact S1.upd 6 (Or.inl ⟨_, rfl, by
      show (ntfnOf _ 6).ntfnSc = none
      simp only [ntfnOf, updK_other (show (6 : ObjRef) ≠ 1 by decide), k6_of]
      rfl⟩)
  have P := jS_pair (fBound nIdle) pair_ne
  have ms := receiveIpc_bound_out (fBound_active nIdle) 0 rwF true
  have mt := receiveIpc_bound_out (fBound_active nAct) 0 rwF true
  obtain ⟨x, nt, b, hx, hn, ha, hs⟩ := ms
  obtain ⟨x', nt', b', hx', hn', ha', ht⟩ := mt
  have ms' : ((), bStep 1 6 (jS (fBound nIdle))) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fBound nIdle))).1 := by
    rw [hs, csStep_eq hx hn ha]; rfl
  have mt' : ((), bStep 1 6 (jS (fBound nAct))) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fBound nAct))).1 := by
    rw [ht, csStep_eq hx' hn' ha']; rfl
  exact ⟨_, _, ms', mt', (receiveIpc_bound_reads_respects _ ExL.lo 1 2 6 (gF_canRead (by decide)) 0 rwF true _ _
    P.1 P.2.1 (fBound_active _) (fBound_active _) _ ms' _ mt').2.1,
    by k0tac, by k0tac, wit_refined (ok _ (Or.inl rfl)), wit_refined (ok _ (Or.inr rfl))⟩

/-! ### The remaining branches: Call without Grant, blocking without a partner -/

theorem WitSt.of_inact {σ : State Unit} (S : WitSt σ) {t : ObjRef} {x : Tcb} (hx : σ.kheap t = some (.tcb x)) :
    WitSt (blockStep σ t (tcbAt σ t) .inactive) := by
  have e : tcbAt σ t = x := by simp only [tcbAt, hx]
  rw [e]
  exact S.of_blockStep (S.tcb _ _ hx).1 (witTcb_inactive (S.tcb _ _ hx).2)

/-- A Call without Grant to a receiver with no Reply object. -/
theorem sendIpc_nogrant_plain_core :
    ∃ s' t' : State Unit,
      ((), s') ∈ (sendIpc (Z := Unit) true true 7 false false false 1 2 (jS (fSend none nIdle))).1 ∧
      ((), t') ∈ (sendIpc (Z := Unit) true true 7 false false false 1 2 (jS (fSend none nAct))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (inactStep (xferStep (jS (fSend none o)) 1 2 5 7) 1 5) := fun o ho => by
    have S := jS_witSt (fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho))
    have hrest := (prefix_facts (fSend_head none o) 7).2.2.2.2.rest
    obtain ⟨S1, x5, hx5, w5⟩ := S.of_xfer (e := 2) (snd := 1) (rcv := 5) (k2_of _) (k1_of _) (k5_of _) 5 7
    have h1 := (hrest 1 (by decide) (by decide)).trans (k1_of _)
    unfold inactStep
    have S2 := S1.of_inact h1
    exact S2.of_runStep (d := 5) (by decide) (by rw [blockStep_other (by decide)]; exact hx5) w5
  have P := jS_pair (fSend none nIdle) pair_ne
  have ms : ((), inactStep (xferStep (jS (fSend none nIdle)) 1 2 5 7) 1 5) ∈
      (sendIpc (Z := Unit) true true 7 false false false 1 2 (jS (fSend none nIdle))).1 := by
    rw [sendIpc_nogrant_plain_out (fSend_head none nIdle)]; rfl
  have mt : ((), inactStep (xferStep (jS (fSend none nAct)) 1 2 5 7) 1 5) ∈
      (sendIpc (Z := Unit) true true 7 false false false 1 2 (jS (fSend none nAct))).1 := by
    rw [sendIpc_nogrant_plain_out (fSend_head none nAct)]; rfl
  exact ⟨_, _, ms, mt, (sendIpc_nogrant_plain_reads_respects _ ExL.lo 1 2 5 (gF_canRead (by decide)) true 7
    _ _ P.1 P.2.1 (fSend_head none _) (fSend_head none _) _ ms _ mt).2.1,
    by k0tac, by k0tac, wit_refined (ok _ (Or.inl rfl)), wit_refined (ok _ (Or.inr rfl))⟩

/-- A Call without Grant to a receiver linked to its Reply object. -/
theorem sendIpc_nogrant_linked_core :
    ∃ s' t' : State Unit,
      ((), s') ∈ (sendIpc (Z := Unit) true true 7 false false false 1 2 (jS (fSend (some 3) nIdle))).1 ∧
      ((), t') ∈ (sendIpc (Z := Unit) true true 7 false false false 1 2 (jS (fSend (some 3) nAct))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) →
      WitSt (inactStep (unlinkStep (xferStep (jS (fSend (some 3) o)) 1 2 5 7) 5 3) 1 5) := fun o ho => by
    have S := jS_witSt (fSend_ok (some 3) (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o (ntfn_ok ho))
    have hrest := (prefix_facts (fSend_call o).toRecvHead 7).2.2.2.2.rest
    obtain ⟨S1, x5, hx5, w5⟩ := S.of_xfer (e := 2) (snd := 1) (rcv := 5) (k2_of _) (k1_of _) (k5_of _) 5 7
    have h1 := (hrest 1 (by decide) (by decide)).trans (k1_of _)
    have h3 := (hrest 3 (by decide) (by decide)).trans (k3_of _)
    obtain ⟨S2, hU, hUr, hUd⟩ := S1.of_unlink hx5 h3 (by decide)
    unfold inactStep
    have S3 := S2.of_inact (t := 1) (by rw [hU 1 (by decide) (by decide)]; exact h1)
    exact S3.of_runStep (d := 5) (by decide) (by rw [blockStep_other (by decide)]; exact hUd) (witTcb_inactive w5)
  have P := jS_pair (fSend (some 3) nIdle) pair_ne
  have ms : ((), inactStep (unlinkStep (xferStep (jS (fSend (some 3) nIdle)) 1 2 5 7) 5 3) 1 5) ∈
      (sendIpc (Z := Unit) true true 7 false false false 1 2 (jS (fSend (some 3) nIdle))).1 := by
    rw [sendIpc_nogrant_linked_out (fSend_call nIdle)]; rfl
  have mt : ((), inactStep (unlinkStep (xferStep (jS (fSend (some 3) nAct)) 1 2 5 7) 5 3) 1 5) ∈
      (sendIpc (Z := Unit) true true 7 false false false 1 2 (jS (fSend (some 3) nAct))).1 := by
    rw [sendIpc_nogrant_linked_out (fSend_call nAct)]; rfl
  exact ⟨_, _, ms, mt, (sendIpc_nogrant_linked_reads_respects _ ExL.lo 1 2 5 3 (gF_canRead (by decide)) true 7
    _ _ P.1 P.2.1 (fSend_call _) (fSend_call _) _ ms _ mt).2.1,
    by k0tac, by k0tac, wit_refined (ok _ (Or.inl rfl)), wit_refined (ok _ (Or.inr rfl))⟩

/-- Receiving a Call with no Reply cap passed: the sender goes inactive. -/
theorem receiveIpc_call_null_core :
    ∃ s' t' : State Unit,
      ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fRecv clP nIdle))).1 ∧
      ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fRecv clP nAct))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (inactRx (rxStep (jS (fRecv clP o)) 1 2 5 clP.senderBadge) 5) := fun o ho => by
    have S := jS_witSt (fRecv_ok clP o (ntfn_ok ho))
    have hrest := (recv_facts (fRecv_head clP rfl o)).rest
    obtain ⟨S1, x1, hx1, w1⟩ := S.of_xfer (e := 2) (snd := 5) (rcv := 1) (k2_of _) (k5_of _) (k1_of _) 5 clP.senderBadge
    unfold inactRx
    exact S1.of_inact ((hrest 5 (by decide) (by decide)).trans (k5_of _))
  have P := jS_pair (fRecv clP nIdle) pair_ne
  have ms := receiveIpc_call_null_out (fRecv_head clP rfl nIdle) rfl 0 rwF true
  have mt := receiveIpc_call_null_out (fRecv_head clP rfl nAct) rfl 0 rwF true
  have ms' : ((), inactRx (rxStep (jS (fRecv clP nIdle)) 1 2 5 clP.senderBadge) 5) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fRecv clP nIdle))).1 := by rw [ms]; rfl
  have mt' : ((), inactRx (rxStep (jS (fRecv clP nAct)) 1 2 5 clP.senderBadge) 5) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap (jS (fRecv clP nAct))).1 := by rw [mt]; rfl
  exact ⟨_, _, ms', mt', (receiveIpc_call_null_reads_respects _ ExL.lo 1 2 5 clP (gF_canRead (by decide)) rfl 0 rwF true _ _
    P.1 P.2.1 (fRecv_head clP rfl _) (fRecv_head clP rfl _) _ ms' _ mt').2.1,
    by k0tac, by k0tac, wit_refined (ok _ (Or.inl rfl)), wit_refined (ok _ (Or.inr rfl))⟩

/-- Receiving a Call without Grant with a Reply cap: the sender goes inactive. -/
theorem receiveIpc_call_nogrant_core :
    ∃ s' t' : State Unit,
      ((), s') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (jS (fRecv cnP nIdle))).1 ∧
      ((), t') ∈ (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (jS (fRecv cnP nAct))).1 ∧
      ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t' := by
  have ok : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (inactRx (rxStep (jS (fRecv cnP o)) 1 2 5 cnP.senderBadge) 5) := fun o ho => by
    have S := jS_witSt (fRecv_ok cnP o (ntfn_ok ho))
    have hrest := (recv_facts (fRecv_head cnP rfl o)).rest
    obtain ⟨S1, x1, hx1, w1⟩ := S.of_xfer (e := 2) (snd := 5) (rcv := 1) (k2_of _) (k5_of _) (k1_of _) 5 cnP.senderBadge
    unfold inactRx
    exact S1.of_inact ((hrest 5 (by decide) (by decide)).trans (k5_of _))
  have P := jS_pair (fRecv cnP nIdle) pair_ne
  have ms := receiveIpc_call_nogrant_out (fRecv_call cnP rfl nIdle) rfl ⟨rfl, rfl⟩ 0 rwF {} true
  have mt := receiveIpc_call_nogrant_out (fRecv_call cnP rfl nAct) rfl ⟨rfl, rfl⟩ 0 rwF {} true
  have ms' : ((), inactRx (rxStep (jS (fRecv cnP nIdle)) 1 2 5 cnP.senderBadge) 5) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (jS (fRecv cnP nIdle))).1 := by rw [ms]; rfl
  have mt' : ((), inactRx (rxStep (jS (fRecv cnP nAct)) 1 2 5 cnP.senderBadge) 5) ∈
      (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {}) (jS (fRecv cnP nAct))).1 := by rw [mt]; rfl
  exact ⟨_, _, ms', mt', (receiveIpc_call_nogrant_reads_respects _ ExL.lo 1 2 5 3 cnP (gF_canRead (by decide)) rfl ⟨rfl, rfl⟩
    0 rwF {} true _ _ P.1 P.2.1 (fRecv_call cnP rfl _) (fRecv_call cnP rfl _) _ ms' _ mt').2.1,
    by k0tac, by k0tac, wit_refined (ok _ (Or.inl rfl)), wit_refined (ok _ (Or.inr rfl))⟩

/-! ### Blocking without a partner -/

theorem WitSt.of_wait {σ : State Unit} (S : WitSt σ) {p e : ObjRef} {x : Tcb} {q : Endpoint} (hx : σ.kheap p = some (.tcb x))
    (hq : σ.kheap e = some (.endpoint q)) {ts : ThreadState} (hst : ∀ o a, (o, a) ∈ tcbStToAuth ts → o ≠ 0)
    (hrr : ∀ ep r pl, ts = .blockedOnReceive ep (some r) pl → r ≠ 0) (isRecv : Bool) : WitSt (waitStep σ p e ts isRecv) := by
  have he : e ≠ 0 := by
    rcases S.shape _ _ hq with ⟨y, e', -⟩ | ⟨x, e', -⟩ | ⟨q', e', h⟩ | ⟨y, e', -⟩ | ⟨n, cs, e', -⟩ | ⟨d, sz, e', -⟩ | ⟨c, n, e', -⟩ <;> cases e'
    exact ‹_›
  have ex : tcbAt σ p = x := by simp only [tcbAt, hx]
  unfold waitStep
  rw [ex]
  exact (S.of_blockStep (S.tcb _ _ hx).1 (witTcb_state (S.tcb _ _ hx).2 hst hrr)).upd e
    (Or.inr (Or.inr (Or.inl ⟨_, rfl, he⟩)))

theorem WitSt.of_waitReply {σ : State Unit} (S : WitSt σ) {p e r : ObjRef} {x : Tcb} {q : Endpoint} {y : Reply}
    (hx : σ.kheap p = some (.tcb x)) (hq : σ.kheap e = some (.endpoint q)) (hy : σ.kheap r = some (.reply y)) :
    WitSt (waitReplyStep σ p e r) := by
  have he : e ≠ 0 := by
    rcases S.shape _ _ hq with ⟨y, e', -⟩ | ⟨x, e', -⟩ | ⟨q', e', h⟩ | ⟨y, e', -⟩ | ⟨n, cs, e', -⟩ | ⟨d, sz, e', -⟩ | ⟨c, n, e', -⟩ <;> cases e'
    exact ‹_›
  have ex : tcbAt σ p = x := by simp only [tcbAt, hx]
  have ey : replyAt σ r = y := by simp only [replyAt, hy]
  obtain ⟨hr0, hsc, -⟩ := S.rep _ _ hy
  have hp0 := (S.tcb _ _ hx).1
  have hrp : r ≠ p := fun c => by rw [c, hx] at hy; cases hy
  have S1 := S.of_blockStep (t := p) (x := x) (ts := .blockedOnReceive e (some r) { receiverCanGrant := false }) hp0
    (witTcb_state (S.tcb _ _ hx).2 (stAuth_recv he _ _) (fun ep r' pl h => by
      simp only [ThreadState.blockedOnReceive.injEq] at h
      obtain ⟨-, h2, -⟩ := h
      have h3 := Option.some.inj h2
      subst h3; exact hr0))
  have S2 := S1.upd r (ko := .reply { replyAt σ r with replyTcb := some p })
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hr0, by rw [ey]; exact hsc, fun t h => by
      simp only [Option.some.injEq] at h; subst h; exact hp0⟩))))
  unfold waitReplyStep
  rw [ex]
  exact S2.upd e (Or.inr (Or.inr (Or.inl ⟨_, rfl, he⟩)))

/-- Both runs of `f` on the base states have an outcome, the outcomes are `ReadsEquiv`, and both are `PasRefined`. -/
def BlockedOutcome (f : SMonad Unit Unit) : Prop :=
  ∃ s' t' : State Unit, ((), s') ∈ (f (jS (fBase nIdle))).1 ∧ ((), t') ∈ (f (jS (fBase nAct))).1 ∧
    ReadsEquiv (wAag gF ExL.lo) s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
    PasRefined (wAag gF ExL.lo) s' ∧ PasRefined (wAag gF ExL.lo) t'

theorem blocked_outcome {f : SMonad Unit Unit} {P : State Unit → Prop} (rr : ReadsRespects (wAag gF ExL.lo) ExL.lo P f)
    (hP : ∀ o, P (jS (fBase o))) (step : State Unit → State Unit)
    (hout : ∀ o, (f (jS (fBase o))).1 = {((), step (jS (fBase o)))})
    (hk0 : ∀ o, (step (jS (fBase o))).kheap 0 = some (.notification o))
    (hS : ∀ o, (o = nIdle ∨ o = nAct) → WitSt (step (jS (fBase o)))) : BlockedOutcome f := by
  have P' := jS_pair (fBase nIdle) pair_ne
  have ms : ((), step (jS (fBase nIdle))) ∈ (f (jS (fBase nIdle))).1 := by rw [hout]; rfl
  have mt : ((), step (jS (fBase nAct))) ∈ (f (jS (fBase nAct))).1 := by rw [hout]; rfl
  exact ⟨_, _, ms, mt, (rr _ _ P'.1 P'.2.1 (hP _) (hP _) _ ms _ mt).2.1, hk0 _, hk0 _, wit_refined (hS _ (Or.inl rfl)),
    wit_refined (hS _ (Or.inr rfl))⟩

theorem fBase_sendWit (o : Notification) (ho : o = nIdle ∨ o = nAct) :
    WitSt (jS (fBase o)) := jS_witSt (fBase_ok o (ntfn_ok ho))

theorem sendIpcBlocked_core : BlockedOutcome (sendIpcBlocked 1 2 7 false false true) :=
  blocked_outcome (sendIpcBlocked_reads_respects _ _ 1 2 7 false false true) fBase_wait
    (fun σ => waitStep σ 1 2 (.blockedOnSend 2
      { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := false, senderIsCall := true }) false)
    (fun o => congrArg Prod.fst (wait_out (fBase_wait o) rfl false)) (fun o => by k0tac)
    (fun o ho => (fBase_sendWit o ho).of_wait (k1_of _) (k2_of _) (stAuth_send (by decide) _) (fun _ _ _ h => nomatch h) false)

theorem receiveIpcBlocked_core : BlockedOutcome (receiveIpcBlocked true 1 2 none) :=
  blocked_outcome (receiveIpcBlocked_reads_respects _ _ 1 2) fBase_wait
    (fun σ => waitStep σ 1 2 (.blockedOnReceive 2 none { receiverCanGrant := false }) true)
    (fun o => by
      rw [receiveIpcBlocked_none_eq]
      exact congrArg Prod.fst (wait_out (ts := .blockedOnReceive 2 none { receiverCanGrant := false }) (fBase_wait o) rfl true))
    (fun o => by k0tac) (fun o ho => (fBase_sendWit o ho).of_wait (k1_of _) (k2_of _) (stAuth_recv (by decide) _ _) (fun _ _ _ h => by
      simp only [ThreadState.blockedOnReceive.injEq] at h; obtain ⟨-, h, -⟩ := h; cases h) true)

theorem receiveIpcBlocked_reply_core : BlockedOutcome (receiveIpcBlocked true 1 2 (some 3)) :=
  blocked_outcome (receiveIpcBlocked_reply_reads_respects _ _ 1 2 3) fBase_reply_wait (fun σ => waitReplyStep σ 1 2 3)
    (fun o => congrArg Prod.fst (waitReply_out (fBase_reply_wait o))) (fun o => by k0tac)
    (fun o ho => (fBase_sendWit o ho).of_waitReply (k1_of _) (k2_of _) (k3_of _))

theorem receiveIpcBlocked_nb_core : BlockedOutcome (receiveIpcBlocked false 1 2 none) := by
  have h : ∀ o, ∃ x, (jS (fBase o)).kheap 1 = some (.tcb x) := fun o => ⟨_, k1_of _⟩
  refine blocked_outcome (receiveIpcBlocked_nb_reads_respects _ _ 1 2 none) h
    (fun σ => updK σ 1 (.tcb (setReg (tcbAt σ 1) badge_register 0))) (fun o => ?_) (fun o => by k0tac) (fun o ho => ?_)
  · obtain ⟨x, hx⟩ := h o
    have et : tcbAt (jS (fBase o)) 1 = x := by simp only [tcbAt, hx]
    unfold receiveIpcBlocked doNbrecvFailedTransfer
    rw [if_neg (by decide), nd_bind_one (asUser_setRegister_eq badge_register 0 hx), et]
    rfl
  · have S := fBase_sendWit o ho
    obtain ⟨x, hx⟩ := h o
    have et : tcbAt (jS (fBase o)) 1 = x := by simp only [tcbAt, hx]
    show WitSt (updK _ 1 _)
    rw [et]
    exact S.upd 1 (Or.inr (Or.inl ⟨_, rfl, (S.tcb _ _ hx).1, witTcb_setReg (S.tcb _ _ hx).2 _ _⟩))

/-! ### The assembled statements -/

/-- One operation on the family, in full, under a policy `aag` (subject `l`): every pre-state is `PasRefined`, has `AcInvQcapA`
and `EpCapPre`; the two members of the pair are `ReadsEquiv` and differ; both runs have an outcome, the outcomes are `ReadsEquiv`,
they differ at the notification `0` (so they are different states), and both are `PasRefined`. -/
def FullOutcome {L : Type} (aag : PASA L) (l : L) (run : SMonad Unit Unit) (g : Notification → WFam) : Prop :=
  (∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (jS (g o)) ∧ AcInvQcapA (jS (g o)) ∧ EpCapPre aag 1 2 rwF (jS (g o))) ∧
  ReadsEquiv aag (jS (g nIdle)) (jS (g nAct)) ∧ jS (g nIdle) ≠ jS (g nAct) ∧
  ∃ s' t' : State Unit, ((), s') ∈ (run (jS (g nIdle))).1 ∧ ((), t') ∈ (run (jS (g nAct))).1 ∧
    ReadsEquiv aag s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
    PasRefined aag s' ∧ PasRefined aag t'

theorem FullOutcome.of_core {L : Type} {aag : PASA L} {l : L} (A : WitAag aag l Q) {run : SMonad Unit Unit} {g : Notification → WFam}
    (hok : ∀ o, (o = nIdle ∨ o = nAct) → FamOk (g o)) (hq : ∀ o, FamQ (g o)) (hfam : ∀ o, g o = { g nIdle with n0 := o })
    (hpre : ∀ o, (o = nIdle ∨ o = nAct) → PasRefined aag (jS (g o)))
    (core : ∃ s' t' : State Unit, ((), s') ∈ (run (jS (g nIdle))).1 ∧ ((), t') ∈ (run (jS (g nAct))).1 ∧
      ReadsEquiv aag s' t' ∧ s'.kheap 0 = some (.notification nIdle) ∧ t'.kheap 0 = some (.notification nAct) ∧
      PasRefined aag s' ∧ PasRefined aag t') : FullOutcome aag l run g := by
  have P := jS_pair_gen aag l A.lsub A.hidden (g nIdle) pair_ne
  rw [← hfam nIdle, ← hfam nAct] at P
  exact ⟨fun o ho => ⟨hpre o ho, (jS_witSt (hok o ho)).invQ (jS_witQ (hq o)), jS_epCapPre_gen (hpre o ho) A.cap4 (hok o ho) (hq o)⟩,
    P.1, P.2.2, core⟩

theorem sendIpc_plain_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (sendIpc (Z := Unit) true false 7 false false false 1 2) (fSend none) :=
  FullOutcome.of_core A1 (fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)) (fSend_q none) (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)) o ho)) (sendIpc_plain_core_gen A1 trivial)

theorem sendIpc_call_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (sendIpc (Z := Unit) true true 7 false true false 1 2) (fSend (some 3)) :=
  FullOutcome.of_core A1 (fun o ho => fSend_ok (some 3) (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o (ntfn_ok ho)) (fSend_q (some 3)) (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fSend_ok (some 3) (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o (ntfn_ok ho)) o ho)) sendIpc_call_core

theorem sendIpc_nogrant_plain_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (sendIpc (Z := Unit) true true 7 false false false 1 2) (fSend none) :=
  FullOutcome.of_core A1 (fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)) (fSend_q none) (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)) o ho)) sendIpc_nogrant_plain_core

theorem sendIpc_nogrant_linked_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (sendIpc (Z := Unit) true true 7 false false false 1 2) (fSend (some 3)) :=
  FullOutcome.of_core A1 (fun o ho => fSend_ok (some 3) (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o (ntfn_ok ho)) (fSend_q (some 3)) (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fSend_ok (some 3) (fun _ h => by simp only [Option.some.injEq] at h; subst h; decide) o (ntfn_ok ho)) o ho)) sendIpc_nogrant_linked_core

theorem receiveIpc_plain_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap) (fRecv plP) :=
  FullOutcome.of_core A1 (fun o ho => fRecv_ok plP o (ntfn_ok ho)) (fRecv_q plP) (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fRecv_ok plP o (ntfn_ok ho)) o ho)) (receiveIpc_plain_core_gen A1 trivial)

theorem receiveIpc_call_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {})) (fRecv clP) :=
  FullOutcome.of_core A1 (fun o ho => fRecv_ok clP o (ntfn_ok ho)) (fRecv_q clP) (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fRecv_ok clP o (ntfn_ok ho)) o ho)) (receiveIpc_call_core_gen A1 trivial trivial)

theorem receiveIpc_call_null_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap) (fRecv clP) :=
  FullOutcome.of_core A1 (fun o ho => fRecv_ok clP o (ntfn_ok ho)) (fRecv_q clP) (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fRecv_ok clP o (ntfn_ok ho)) o ho)) receiveIpc_call_null_core

theorem receiveIpc_call_nogrant_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {})) (fRecv cnP) :=
  FullOutcome.of_core A1 (fun o ho => fRecv_ok cnP o (ntfn_ok ho)) (fRecv_q cnP) (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fRecv_ok cnP o (ntfn_ok ho)) o ho)) receiveIpc_call_nogrant_core

theorem receiveIpc_bound_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap) fBound :=
  FullOutcome.of_core A1 (fun o ho => fBound_ok o (ntfn_ok ho)) fBound_q (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fBound_ok o (ntfn_ok ho)) o ho)) receiveIpc_bound_core

theorem sendIpcBlocked_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (sendIpcBlocked 1 2 7 false false true) fBase :=
  FullOutcome.of_core A1 (fun o ho => fBase_ok o (ntfn_ok ho)) fBase_q (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fBase_ok o (ntfn_ok ho)) o ho)) sendIpcBlocked_core

theorem receiveIpcBlocked_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (receiveIpcBlocked true 1 2 none) fBase :=
  FullOutcome.of_core A1 (fun o ho => fBase_ok o (ntfn_ok ho)) fBase_q (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fBase_ok o (ntfn_ok ho)) o ho)) receiveIpcBlocked_core

theorem receiveIpcBlocked_reply_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (receiveIpcBlocked true 1 2 (some 3)) fBase :=
  FullOutcome.of_core A1 (fun o ho => fBase_ok o (ntfn_ok ho)) fBase_q (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fBase_ok o (ntfn_ok ho)) o ho)) receiveIpcBlocked_reply_core

theorem receiveIpcBlocked_nb_outcome : FullOutcome (wAag gF ExL.lo) ExL.lo (receiveIpcBlocked false 1 2 none) fBase :=
  FullOutcome.of_core A1 (fun o ho => fBase_ok o (ntfn_ok ho)) fBase_q (fun _ => rfl) (fun o ho => jS_refined ((fun o ho => fBase_ok o (ntfn_ok ho)) o ho)) receiveIpcBlocked_nb_core

end

end Fl4ProofsA64.P4

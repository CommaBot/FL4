/-
P3 (aarch64, A64-P3 Stage 3, line recvglue): **the receive scope and the standalone receive bodies** (Recv, NBRecv,
Wait, NBWait), the analogue of `DispScopeA` / `sendBodyScopeA` for `handle_recv`.

* **`RecvScopeA st OS N E Rp T s σ blocking canReply`**: per `handle_recv` call, one constructor per existing arm family
  (the audit's §2 coverage table), each carrying the arm's [S] selectors as data. It is indexed only by the
  `handle_recv` pre-state `(s, σ)` (so a combined syscall can instantiate it at `(s3, σ3)` after a first half) and by
  `(blocking, canReply)`. A state that no constructor describes is outside the scope: that is the declared scope limit.
* **`recvDispatchA`**: from `RecvPreA` and a `RecvScopeA` member, `handle_recv ⦃ StepPostA (A64RelS3 ∧ BodyOKA) (handleRecv ..) ⦄`.
  Every arm exports `HRecvPostA` for the *whole* `handle_recv` (FL4 outcome, spec outcome, record, `BodyOKA`), so the
  dispatch is the arm followed by `HRecvPostA → StepPostA`; `handle_recv_refinesA`'s `RecvBranchesA` leaves are
  `receive_ipc` / `receive_signal` level and no arm exports one, so that theorem is not needed for these members.
* **`recvBody_of_scopeA`**: `dispatch_syscall` for `call` ∈ {Recv, NBRecv, Wait, NBWait}: `DispatchBranchesA.recv`
  filled from a per-`(blocking, canReply)` receive body, `inv` / `done` / `preempt` / `combined` / `yield` absurd.
  `JSyscallA.recvBodyScopeA` is it with `recvDispatchA` and `JSyscallA.toRecvPreA`.
* `recvSettle_eqA`: `fl4SettleDispatch pending (fl4DispatchSyscall _ call)` is the front's `NonDetE.catch (fl4HandleSyscall ..)`.

**Declared [S] scope limits** (states with no constructor, or excluded by one selector of a constructor):
- E1 `canReply = true` with an active bound notification: `boundActive` / `boundActiveDon` are `canReply = false`
  (the constructor index).
- E2 [S] `hbn` of `pushDon`: a blocking receive whose bound notification has the receiver's own SC (`BndUnbA`)
  against a waiting sender that donates its SC has no arm; with a reply object and a call / faulted sender it is
  `pushUnb` (`recvPushUnbA`), without a reply push it is `sendUnb` (`recvSendUnbA`).
- E3 [S] `hsnd` of `send` / `push` / `pushDon`: the sender transfers no extra caps.
- E4 [S] `hV` of `pushDon`: the sender has no bound VCPU.
- E5 [S] `hrep` (`RepSelA`) of `RecvRepSelA` (used by `blockRAny`, `push`, `pushDon`): the reply object is unlinked or
  linked to another receive-blocked thread. **Declared limit (e5b): a reply linked to a `BlockedOnReply` thread (its
  cancel) has no arm.** `pushUnb` also needs the reply object unlinked (`hunl`).
- E6 / N2: a found cap that is not a receivable endpoint / notification, an endpoint without the receive right, a
  notification without it or with a bound TCB other than the receiver, a failing REPLY lookup: no constructor.
- N1 [S] `hnsc` of `waitBlock` / `hsn` of `waitBlockSc`: a blocking wait on a notification with an SC that is not
  the waiter's has no constructor.
- cap-fault handler endpoint: [S] `hnull` of `capFaultNull` (the handler slot is `Null`).
- `ntfnSc = curSc` gap: [S] `hne` of `boundActiveDon` / `waitActiveDon`.

Named premises: [P] `ArchTotal`, `ArchPlat`, `hCs`, `hmb`, `hmax`, `htu`; [S] `numNodes = 1` (`h1`), the selectors above.
No new named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPassiveDonA
import Fl4ProofsA64.P3.Stage3RecvCapFaultA
import Fl4ProofsA64.P3.Stage3RecvBlockAnyA
import Fl4ProofsA64.P3.Stage3RecvBlockRUnbA
import Fl4ProofsA64.P3.Stage3RecvPushDonA
import Fl4ProofsA64.P3.Stage3RecvWaitScA
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3RecvActiveA
import Fl4ProofsA64.P3.Stage3RecvSendA
import Fl4ProofsA64.P3.Stage3RecvPushA
import Fl4ProofsA64.P3.Stage3RecvUnbArmA
import Fl4ProofsA64.P3.Stage3RecvWaitA
import Fl4ProofsA64.P3.Stage3ScopeA
import Fl4ProofsA64.P3.Stage3RecvPushCancelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- [S] **The endpoint cap selected by `handle_recv`**: the lookup result, its slot and the spec endpoint. -/
structure RecvEpSelA (OS E : Set U64) (s : S) (σ : State Unit) (p badge slot : U64) (send grant grantReply : Bool)
    (x : Endpoint) : Prop where
  hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
    ok (.Ok (.Endpoint p badge send true grant grantReply))
  hslot : slot ∈ OS
  hcov : SlotCov st OS s slot
  hsc : capA st s slot = .Endpoint p badge send true grant grantReply
  hp : p ∈ E
  hk : σ.kheap (specPtr p) = some (.endpoint x)

/-- [S] **The notification cap selected by `handle_recv`**. -/
structure RecvNtfSelA (OS N : Set U64) (s : S) (σ : State Unit) (p badge slot : U64) (send : Bool)
    (x : Notification) : Prop where
  hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
    ok (.Ok (.Notification p badge send true))
  hslot : slot ∈ OS
  hcov : SlotCov st OS s slot
  hsc : capA st s slot = .Notification p badge send true
  hp : p ∈ N
  hk : σ.kheap (specPtr p) = some (.notification x)

/-- [S] **The REPLY cap selected by `handle_recv`** (`can_reply`): a Reply cap whose object is unlinked, or linked to
another receive-blocked thread (`RepSelA`, the E5 selector: the `BlockedOnReply` cancel has no arm yet). -/
structure RecvRepSelA (T OS Rp : Set U64) (s : S) (σ : State Unit) (rr rslot : U64) (rg : Bool) : Prop where
  hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg))
  hrslot : rslot ∈ OS
  hrsc : capA st s rslot = .Reply rr rg
  hrr : rr ∈ Rp
  hrep : RepSelA st T s σ (L.curW s) rr

/-- **The `handle_recv` scope**, per call (module docstring): one constructor per arm family. -/
inductive RecvScopeA (OS N E Rp T : Set U64) (s : S) (σ : State Unit) : Bool → Bool → Prop where
  /-- Blocking receive without a reply object on an endpoint with no sender: the bound notification is absent or
  inactive (with or without the receiver's own SC: `recvBlockAnyA`, over `recvBlockA` / `recvBlockUnbA`). -/
  | blockAny {p badge slot : U64} {send grant grantReply : Bool} {x : Endpoint}
      (e : RecvEpSelA st OS E s σ p badge slot send grant grantReply x) (hcb : CanBlockA true x)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
      RecvScopeA OS N E Rp T s σ true false
  /-- The same with a reply object (`recvBlockRAnyA`). -/
  | blockRAny {p badge slot rr rslot : U64} {send grant grantReply rg : Bool} {x : Endpoint}
      (e : RecvEpSelA st OS E s σ p badge slot send grant grantReply x) (r : RecvRepSelA st T OS Rp s σ rr rslot rg)
      (hcb : CanBlockA true x)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
      RecvScopeA OS N E Rp T s σ true true
  /-- Non-blocking receive on an endpoint with no sender (`nbRecvIdleA`). -/
  | nbRecvIdle {canReply : Bool} {p badge : U64} {send grant grantReply : Bool} {rc : capability.Cap} {x : Endpoint}
      (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
        ok (.Ok (.Endpoint p badge send true grant grantReply)))
      (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc) (hp : p ∈ E)
      (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
      RecvScopeA OS N E Rp T s σ false canReply
  /-- Non-blocking wait on a notification that is not active (`nbWaitIdleA`). -/
  | nbWaitIdle {canReply : Bool} {p badge : U64} {send : Bool} {x : Notification}
      (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
        ok (.Ok (.Notification p badge send true)))
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
      (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none) :
      RecvScopeA OS N E Rp T s σ false canReply
  /-- Endpoint receive with an active bound notification and `can_reply = false`, the receiver has an SC
  (`recvBoundActiveA`). E1 is the index `canReply = false`. -/
  | boundActive {blk : Bool} {pe badge slot p : U64} {send grant grantReply : Bool} {xe : Endpoint} {x : Notification}
      {b0 : Badge} (e : RecvEpSelA st OS E s σ pe badge slot send grant grantReply xe) (hp : p ∈ N)
      (hk : σ.kheap (specPtr p) = some (.notification x)) (hact : x.ntfnObj = .activeNtfn b0)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbBoundNotification = some (specPtr p))
      (hown : (∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc) ∨
        (x.ntfnSc = none ∧ ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)) :
      RecvScopeA OS N E Rp T s σ blk false
  /-- The same for a passive receiver (`recvBoundActiveDon_oneNodeA`). [S] `hne`: the `ntfnSc = curSc` gap. -/
  | boundActiveDon {blk : Bool} {pe badge slot p : U64} {send grant grantReply : Bool} {xe : Endpoint}
      {x : Notification} {b0 : Badge} (e : RecvEpSelA st OS E s σ pe badge slot send grant grantReply xe)
      (hp : p ∈ N) (hk : σ.kheap (specPtr p) = some (.notification x)) (hact : x.ntfnObj = .activeNtfn b0)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbBoundNotification = some (specPtr p))
      (hpas : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)
      (hne : x.ntfnSc ≠ some σ.curSc) :
      RecvScopeA OS N E Rp T s σ blk false
  /-- A waiting sender, no reply push (`recvSendA`). [S] `hsnd` (E3), `hbn` (E2). -/
  | send {blk canReply : Bool} {p badge slot rv : U64} {send grant grantReply : Bool} {rc : capability.Cap}
      {sd : U64} {q : List ObjRef}
      (e : RecvEpSelA st OS E s σ p badge slot send grant grantReply (.sendEP (specPtr sd :: q)))
      (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc)
      (hrv : (rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g)
      (hrcap : ∀ r g, rc = .Reply r g → ∃ rslot ∈ OS, capA st s rslot = .Reply r g)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
      (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
        (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
          ipcBufOfA false y = none ∨
          unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
        ∃ f, y.tcbFault = some f ∧ ((∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f))
      (hng : rv ≠ 0#u64 → ∀ y, σ.kheap (specPtr sd) = some (.tcb y) → ∀ e' dd, y.tcbState = .blockedOnSend e' dd →
        (dd.senderIsCall = true ∨ y.tcbFault ≠ none) → dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) :
      RecvScopeA OS N E Rp T s σ blk canReply
  /-- A waiting sender, no reply push, the receiver's bound notification holds its own SC (`BndUnbA`):
  `maybe_return_sc`, then the send arm (`recvSendUnbA`). [S] `hsnd` (E3). -/
  | sendUnb {canReply : Bool} {p badge slot rv : U64} {send grant grantReply : Bool} {rc : capability.Cap}
      {sd : U64} {q : List ObjRef}
      (e : RecvEpSelA st OS E s σ p badge slot send grant grantReply (.sendEP (specPtr sd :: q)))
      (hrp : RecvReplyPinA (st := st) s (L.curW s) Rp canReply rc)
      (hrv : (rc = .Null ∧ rv = 0#u64) ∨ ∃ g, rc = .Reply rv g)
      (hrcap : ∀ r g, rc = .Reply r g → ∃ rslot ∈ OS, capA st s rslot = .Reply r g)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y)
      (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
        (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
          ipcBufOfA false y = none ∨
          unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
        ∃ f, y.tcbFault = some f ∧ ((∀ b, f ≠ .timeout b) → Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f))
      (hng : rv ≠ 0#u64 → ∀ y, σ.kheap (specPtr sd) = some (.tcb y) → ∀ e' dd, y.tcbState = .blockedOnSend e' dd →
        (dd.senderIsCall = true ∨ y.tcbFault ≠ none) → dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) :
      RecvScopeA OS N E Rp T s σ true canReply
  /-- A waiting call / faulted sender with a reply object, the receiver has its own SC (`recvPushA`). -/
  | push {blk : Bool} {p badge slot rr rslot : U64} {send grant grantReply rg : Bool} {sd : U64} {q : List ObjRef}
      (e : RecvEpSelA st OS E s σ p badge slot send grant grantReply (.sendEP (specPtr sd :: q)))
      (r : RecvRepSelA st T OS Rp s σ rr rslot rg)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
      (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
        y.tcbSchedContext ≠ none ∧ ∀ e' dd,
        y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
          (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
      (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
        (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
          ipcBufOfA false y = none ∨
          unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
        (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f) ∨
        ∃ b, y.tcbFault = some (.timeout b))
      (htsc0 : ∀ x y, σ.kheap σ.curThread = some (.tcb x) → σ.kheap (specPtr sd) = some (.tcb y) →
        ¬ (y.tcbFault.elim false isTimeoutFault = true) → x.tcbSchedContext ≠ none) :
      RecvScopeA OS N E Rp T s σ blk true
  /-- The same for a passive receiver whose sender has an SC (`recvPushDonA`). [S] `hV` (E4). -/
  | pushDon {blk : Bool} {p badge slot rr rslot : U64} {send grant grantReply rg : Bool} {sd : U64} {q : List ObjRef}
      (e : RecvEpSelA st OS E s σ p badge slot send grant grantReply (.sendEP (specPtr sd :: q)))
      (r : RecvRepSelA st T OS Rp s σ rr rslot rg)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
      (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
        y.tcbSchedContext ≠ none ∧ ∀ e' dd,
        y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
          (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
      (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
        (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
          ipcBufOfA false y = none ∨
          unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
        ∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f)
      (hpas : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)
      (hV : L.mem s (core.num.U64.wrapping_add sd 3664#u64) = 0#u64) :
      RecvScopeA OS N E Rp T s σ blk true
  /-- A waiting call / faulted sender with a reply object, the receiver's bound notification holds its own SC
  (`BndUnbA`): `maybe_return_sc`, then the timeout push or the donating push (`recvPushUnbA`). [S] `hV` (E4); [S] `hunl` (E5): this arm needs
  the reply object unlinked. -/
  | pushUnb {p badge slot rr rslot : U64} {send grant grantReply rg : Bool} {sd : U64} {q : List ObjRef}
      (e : RecvEpSelA st OS E s σ p badge slot send grant grantReply (.sendEP (specPtr sd :: q)))
      (r : RecvRepSelA st T OS Rp s σ rr rslot rg)
      (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndUnbA N σ y)
      (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
        y.tcbSchedContext ≠ none ∧ ∀ e' dd,
        y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
          (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
      (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
        (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
          ipcBufOfA false y = none ∨
          unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
        (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f) ∨
        ∃ b, y.tcbFault = some (.timeout b))
      (hV : L.mem s (core.num.U64.wrapping_add sd 3664#u64) = 0#u64)
      (hunl : L.mem s (Endp.rTcbA rr) = 0#u64) :
      RecvScopeA OS N E Rp T s σ true true
  /-- A failed CSpace walk of the cap register, delivered to a Null fault handler (`recvCapFaultNullA`).
  [S] `hnull`: the cap-fault handler endpoint case has no arm. -/
  | capFaultNull {blocking canReply : Bool} {lf : error.LookupFault}
      (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
        ok (.Err (.Lookup lf)))
      (hnull : capA st s (slotIdx (L.curW s) layout.tcb.SLOT_FAULT_HANDLER) = .Null)
      (hgc : getCap (Z := Unit) (getTcbFaultHandlerPtr σ.curThread) σ = ({(.nullCap, σ)}, False)) :
      RecvScopeA OS N E Rp T s σ blocking canReply
  /-- Blocking wait on a notification that is not active and has no SC (`waitBlockA`). [S] `hnsc` (N1). -/
  | waitBlock {canReply : Bool} {p badge slot : U64} {send : Bool} {x : Notification}
      (e : RecvNtfSelA st OS N s σ p badge slot send x) (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
      (hnsc : x.ntfnSc = none) (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none) :
      RecvScopeA OS N E Rp T s σ true canReply
  /-- Blocking wait on a notification whose SC is the waiter's (`waitBlockScA`). -/
  | waitBlockSc {canReply : Bool} {p badge slot : U64} {send : Bool} {x : Notification} {sc : ObjRef}
      (e : RecvNtfSelA st OS N s σ p badge slot send x) (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
      (hsn : x.ntfnSc = some sc) (hsct : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = some sc)
      (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none) :
      RecvScopeA OS N E Rp T s σ true canReply
  /-- An active notification, the receiver has an SC (`waitActiveA`). -/
  | waitActive {blk canReply : Bool} {p badge slot : U64} {send : Bool} {x : Notification} {b0 : Badge}
      (e : RecvNtfSelA st OS N s σ p badge slot send x) (hact : x.ntfnObj = .activeNtfn b0)
      (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none)
      (hown : (∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc) ∨
        (x.ntfnSc = none ∧ ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)) :
      RecvScopeA OS N E Rp T s σ blk canReply
  /-- The same for a passive receiver (`waitActiveDon_oneNodeA`). [S] `hne`: the `ntfnSc = curSc` gap. -/
  | waitActiveDon {blk canReply : Bool} {p badge slot : U64} {send : Bool} {x : Notification} {b0 : Badge}
      (e : RecvNtfSelA st OS N s σ p badge slot send x) (hact : x.ntfnObj = .activeNtfn b0)
      (hbt : x.ntfnBoundTcb = some σ.curThread ∨ x.ntfnBoundTcb = none)
      (hpas : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)
      (hne : x.ntfnSc ≠ some σ.curSc) :
      RecvScopeA OS N E Rp T s σ blk canReply

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **`handle_recv` over the scope** (module docstring), at any `RecvPreA` state. -/
theorem recvDispatchA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {blocking canReply : Bool} (Sc : RecvScopeA st OS N E Rp Z.T s σ blocking canReply) :
    syscall.handle_recv st ar s a blocking canReply ⦃ r =>
      StepPostA (fun s' a' τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' τ m ∧ BodyOKA τ m)
        (handleRecv blocking canReply) σ r ⦄ := by
  have fin : ∀ Out, HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blocking canReply σ Out →
      syscall.handle_recv st ar s a blocking canReply ⦃ r =>
        StepPostA (fun s' a' τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' τ m ∧ BodyOKA τ m)
          (handleRecv blocking canReply) σ r ⦄ := by
    rintro Out ⟨s', a', σ', eq, mem, -, R, -, body⟩
    rw [eq, WP.spec_ok]
    exact ⟨σ', mem, R, body⟩
  cases Sc with
  | blockAny e hcb hbn =>
    exact fin _ (RecvPreA.recvBlockAnyA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc e.hp e.hk hcb hbn)
  | blockRAny e r hcb hbn =>
    exact fin _ (RecvPreA.recvBlockRAnyA_repA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc r.hcapR r.hrslot
      r.hrsc r.hrr r.hrep e.hp e.hk hcb hbn)
  | nbRecvIdle hcap hrp hp hk hcb hbn =>
    exact fin _ (RecvPreA.nbRecvIdleA hA hPl J hCs hmb hmax htu hcap hrp hp hk hcb hbn)
  | nbWaitIdle hcap hp hk hna hbt =>
    exact fin _ (RecvPreA.nbWaitIdleA hA hPl J hCs hmb hmax htu hcap hp hk hna hbt)
  | boundActive e hp hk hact hbn hown =>
    exact fin _ (RecvPreA.recvBoundActiveA hA hPl J hCs hmb hmax htu e.hcap e.hslot e.hcov e.hsc e.hp e.hk hp hk hact
      hbn hown)
  | boundActiveDon e hp hk hact hbn hpas hne =>
    exact fin _ (RecvPreA.recvBoundActiveDon_oneNodeA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc e.hp
      e.hk hp hk hact hbn hpas hne)
  | send e hrp hrv hrcap hbn hsnd hng =>
    exact fin _ (RecvPreA.recvSendA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc hrp hrv hrcap e.hp e.hk
      hbn hsnd hng)
  | push e r hbn hsnd hsndF htsc0 =>
    exact fin _ (RecvPreA.recvPushA_repA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc r.hcapR r.hrslot r.hrsc
      r.hrr r.hrep e.hp e.hk hbn hsnd hsndF htsc0)
  | pushDon e r hbn hsnd hsndF hpas hV =>
    exact fin _ (RecvPreA.recvPushDonA_repA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc r.hcapR r.hrslot
      r.hrsc r.hrr r.hrep e.hp e.hk hbn hsnd hsndF hpas hV)
  | pushUnb e r hbn hsnd hsndF hV hunl =>
    exact fin _ (RecvPreA.recvPushUnbA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc r.hcapR r.hrslot
      r.hrsc r.hrr hunl e.hp e.hk hbn hsnd hsndF hV)
  | sendUnb e hrp hrv hrcap hbn hsnd hng =>
    exact fin _ (RecvPreA.recvSendUnbA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc hrp hrv hrcap e.hp
      e.hk hbn hsnd hng)
  | capFaultNull hcap hnull hgc =>
    exact fin _ (RecvPreA.recvCapFaultNullA hA hPl J hCs h1 hcap hnull hgc)
  | waitBlock e hna hnsc hbt =>
    exact fin _ (RecvPreA.waitBlockA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc e.hp e.hk hna hnsc hbt)
  | waitBlockSc e hna hsn hsct hbt =>
    exact fin _ (RecvPreA.waitBlockScA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc e.hp e.hk hna hsn hsct
      hbt)
  | waitActive e hact hbt hown =>
    exact fin _ (RecvPreA.waitActiveA hA hPl J hCs hmb hmax htu e.hcap e.hslot e.hcov e.hsc e.hp e.hk hact hbt hown)
  | waitActiveDon e hact hbt hpas hne =>
    exact fin _ (RecvPreA.waitActiveDon_oneNodeA hA hPl J hCs h1 hmb hmax htu e.hcap e.hslot e.hcov e.hsc e.hp e.hk
      hact hbt hpas hne)

end

/-- **The four standalone receive syscalls' `dispatch_syscall`** (module docstring): `DispatchBranchesA.recv` from a
per-`(blocking, canReply)` receive body, every other field absurd (`DispatchInvokeAtA` / `call = .sysYield` mention
other syscalls). -/
theorem recvBody_of_scopeA {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}
    {s : S} {a : A} {σ : State Unit} {invoke : Bool → Bool → Bool → Bool → CapRef → PMonad Unit Unit}
    {pending : SMonad Unit Unit} {Rel : S → A → State Unit → Prop} (call : Syscall)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait) {t : U64} {x : Tcb}
    (hct : sched.cur_thread st s = ok t) (hcur : σ.curThread = specPtr t)
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (cap : x.tcbArch.tcbContext.userRegs cap_register = (L.mem s (regWA t layout.reg.CAP)).bv)
    (reply : x.tcbArch.tcbContext.userRegs replyRegister = (L.mem s (regWA t layout.reg.REPLY)).bv)
    (dest : x.tcbArch.tcbContext.userRegs nbsendRecvDest = (L.mem s (regWA t layout.reg.NBSEND_RECV_DEST)).bv)
    (recv : ∀ blocking canReply, DispatchRecvAtA call blocking canReply →
      syscall.handle_recv st ar s a blocking canReply ⦃ r => StepPostA Rel (handleRecv blocking canReply) σ r ⦄) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA Rel (fl4SettleDispatch pending (fl4DispatchSyscall invoke call)) σ r ⦄ := by
  refine dispatchSyscall_refinesA (InvRel := fun _ _ _ _ => False) (invoke := invoke) (pending := pending) call hct ?_
    hcur hk cap reply dest
  refine { inv := ?_, done := ?_, preempt := ?_, combined := ?_, recv := ?_, yield := ?_ }
  · intro calling blocking donate first cptr h
    rcases hc with rfl | rfl | rfl | rfl <;> cases h
  · intro calling blocking donate first cptr s' a' τ h
    rcases hc with rfl | rfl | rfl | rfl <;> cases h
  · intro calling blocking donate first cptr s' a' τ h
    rcases hc with rfl | rfl | rfl | rfl <;> cases h
  · intro cptr rr s' a' τ h
    rcases hc with rfl | rfl | rfl | rfl <;> cases h
  · exact recv
  · intro h
    rcases hc with rfl | rfl | rfl | rfl <;> cases h

/-- The settle wrapper of the dispatcher is the front's `catch` for the receive syscalls, given the preemption-path
agreement ([P], the one `syscallSend_refinesA` uses). -/
theorem recvSettle_eqA {invoke : Bool → Bool → Bool → Bool → CapRef → PMonad Unit Unit} {pending : SMonad Unit Unit}
    (hpend : fl4PreemptionPath (Z := Unit) pending = fl4PreemptionPathIrq) (rep : Bool) (call : Syscall)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait) :
    fl4SettleDispatch pending (fl4DispatchSyscall invoke call) =
      NonDetE.catch (fl4HandleSyscall (Z := Unit) rep call) (fun _ => fl4PreemptionPathIrq) := by
  rw [← hpend]
  unfold fl4SettleDispatch
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [fl4DispatchSyscall, fl4HandleSyscall, fl4HandleSyscallWith]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **Recv, NBRecv, Wait and NBWait from the syscall-entry record** (module docstring): `dispatch_syscall` over the
receive scope at each of the call's `(blocking, canReply)`. -/
theorem JSyscallA.recvBodyScopeA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {invoke : Bool → Bool → Bool → Bool → CapRef → PMonad Unit Unit} {pending : SMonad Unit Unit} (call : Syscall)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait)
    (Sc : ∀ blocking canReply, DispatchRecvAtA call blocking canReply →
      RecvScopeA st OS N E Rp Z.T s σ blocking canReply) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s' a' τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' τ m ∧ BodyOKA τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall invoke call)) σ r ⦄ := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  have regs := (J.ep.at_tcb htZ hk).regs
  have reg : ∀ (r : Fl4SpecA64.Register) (o : U64), Endp.regA (L.curW s) (regIdxA r) = regWA (L.curW s) o →
      x.tcbArch.tcbContext.userRegs r = (L.mem s (regWA (L.curW s) o)).bv := fun r o e => by
    rw [← e]; exact (regs r).symm
  have off : ∀ (r : Fl4SpecA64.Register) (o : U64), (regIdxA r).val = o.val →
      Endp.regA (L.curW s) (regIdxA r) = regWA (L.curW s) o := fun r o e => by
    unfold Endp.regA regWA
    rw [UScalar.eq_of_val_eq e]
  refine recvBody_of_scopeA (st := st) (ar := ar) (a := a) (invoke := invoke) (pending := pending) call hc
    (cur_thread_ok s) J.j.1.sch.curThread hk
    (reg cap_register layout.reg.CAP (off _ _ (by simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])))
    (reg replyRegister layout.reg.REPLY (off _ _ (by simp [replyRegister, regIdxA, layout.reg.REPLY, layout.reg.X6])))
    (reg nbsendRecvDest layout.reg.NBSEND_RECV_DEST
      (off _ _ (by simp [nbsendRecvDest, regIdxA, layout.reg.NBSEND_RECV_DEST, layout.reg.X8])))
    (fun blocking canReply h => ?_)
  exact recvDispatchA hA hPl J.toRecvPreA hCs h1 hmb hmax htu (Sc blocking canReply h)

end

end

end Fl4ProofsA64.P3

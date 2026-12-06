/-
P4 (DESIGN.md §9), S2-0b, AArch64: **`AcInvQA`, the spec-only queue / link invariant** the finalise, IPC and
scheduling-context integrity proofs (S2f, S3) read, beside `AcInvA` (`P4/AcInvA`, unchanged). Every field is
derived from `JStage3EntryA` by `P4/AcInvQBridgeA` with no new premise. It is l4v's `sym_refs (state_refs_of)`
restricted to the links the MCS access-control argument uses, in the **forms the entry record supports**:

| field | statement | scope | l4v |
|---|---|---|---|
| `blkEp` | a TCB blocked on an endpoint is in that endpoint's queue (the endpoint exists) | every TCB | `st_tcb_at … blocked_on` / `ep_queued` |
| `blkNtfn` | a TCB blocked on a notification is in its waiting queue | every TCB | `ntfn_queued` |
| `tcbBound` | a TCB's bound notification exists and names it back | every TCB | `bound_tcb_at` / `ntfn_bound_tcb` |
| `tcbSc` | a TCB's scheduling context exists and names it back | every TCB | `sym_refs`, `tcb_sched_context` / `sc_tcb` |
| `scTcb` | an SC's TCB exists and names the SC back | every SC | `sym_refs`, `sc_tcb` / `tcb_sched_context` |
| `scNtfn` | an SC's notification exists and names the SC back | every SC but `idle_sc_ptr` | `sym_refs`, `sc_ntfn` / `ntfn_sc` |
| `tcbReply` | a TCB blocked on a Reply object (`blockedOnReply r`, or `blockedOnReceive … (some r) …`) is that object's `replyTcb` | every TCB | `reply_tcb` / `st_tcb` |

**Scope.** "Every TCB / SC" is exact: the entry record covers every spec TCB (`FinCovA.tcb`) and every spec SC
(`ScCovA`). It does **not** cover endpoint, notification or Reply objects (no `σ.kheap q = some (.endpoint _) →
q ∈ E`), so the object-side fields (an endpoint's queue members are blocked on it; a notification's bound TCB names it
back; `ntfnSc`; `replyTcb`; `replySc`) are not stated here: they need the endpoint / notification / Reply objects
named by a cap (`capsOfState`) and a slot-typing fact the record does not carry (`∀ y, IsSlotA Z.th y → y ∈ OS`, a
hypothesis of every S3 consumer). They are added as cap-reachable fields once that fact is ruled on.

No premises. New module; `AcInvA` and the S0 / S1 files are untouched.
-/
import Fl4ProofsA64.P4.AcInvA

namespace Fl4ProofsA64.P4

open Fl4SpecA64

noncomputable section

/-- **The spec-only queue / link invariant of the S2 integrity proofs** (module docstring). -/
structure AcInvQA (σ : State Unit) : Prop where
  /-- Every TCB blocked on an endpoint `e` is in `e`'s queue (and `e` is an endpoint). -/
  blkEp : ∀ t x e, σ.kheap t = some (.tcb x) → epBlocked x.tcbState = some e →
    ∃ y, σ.kheap e = some (.endpoint y) ∧ t ∈ y.epQueue
  /-- Every TCB blocked on a notification `n` is in `n`'s waiting queue (and `n` is a notification). -/
  blkNtfn : ∀ t x n, σ.kheap t = some (.tcb x) → x.tcbState = .blockedOnNotification n →
    ∃ y q, σ.kheap n = some (.notification y) ∧ y.ntfnObj = .waitingNtfn q ∧ t ∈ q
  /-- A TCB's bound notification is a notification whose bound TCB is that TCB. -/
  tcbBound : ∀ t x n, σ.kheap t = some (.tcb x) → x.tcbBoundNotification = some n →
    ∃ y, σ.kheap n = some (.notification y) ∧ y.ntfnBoundTcb = some t
  /-- A TCB's scheduling context is an SC whose TCB is that TCB. -/
  tcbSc : ∀ t x sc, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some sc →
    ∃ y k, σ.kheap sc = some (.schedContext y k) ∧ y.scTcb = some t
  /-- An SC's TCB is a TCB whose scheduling context is that SC. -/
  scTcb : ∀ sc y k t, σ.kheap sc = some (.schedContext y k) → y.scTcb = some t →
    ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some sc
  /-- An SC's notification is a notification whose SC is that SC. Off `idle_sc_ptr`: the relation names a notification's
  SC by its FL4 address (`NtfnRel1.sc`), the current core's idle SC is renamed to `idle_sc_ptr`, and the record does not say the
  idle SC has no notification. -/
  scNtfn : ∀ sc y k n, σ.kheap sc = some (.schedContext y k) → sc ≠ idleScPtr → y.scNtfn = some n →
    ∃ z, σ.kheap n = some (.notification z) ∧ z.ntfnSc = some sc
  /-- A TCB blocked on a Reply object `r` (waiting for the reply, or receiving with `r` reserved) is `r`'s TCB. -/
  tcbReply : ∀ t x r, σ.kheap t = some (.tcb x) →
    (x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) →
    ∃ z, σ.kheap r = some (.reply z) ∧ z.replyTcb = some t

/-- The thread state of a TCB queued on the endpoint `p` of shape `y`: blocked sending (a send queue) or receiving (a
receive queue) on `p`. -/
def EpQueuedSt : Endpoint → ObjRef → ThreadState → Prop
  | .idleEP, _, _ => False
  | .sendEP _, p, st => ∃ d, st = .blockedOnSend p d
  | .recvEP _, p, st => ∃ r d, st = .blockedOnReceive p r d

/-- **The cap-reachable queue / link invariant**: the object-side facts for endpoints, notifications and Reply objects
**named by a cap in a slot** (`capsOfState`, of a TCB or well-formed CNode: `HolderOkA`, as `AcInvA`). The reachability
condition of each field is its hypothesis `capsOfState σ sl = some (.xCap …)`.
Derived by `AcInvQcapA.ofEntry` from `JStage3EntryA` and the slot-typing fact `∀ y, IsSlotA Z.th y → y ∈ OS`
(`hsub`, the hypothesis of every S3 consumer, **not** a field of the entry record). Omitted: a notification's `ntfnSc`
(the relation names it by its FL4 address, the current core's idle SC is renamed; the record does not say the idle SC has no
notification) and a Reply object's `replySc`. -/
structure AcInvQcapA (σ : State Unit) : Prop where
  /-- **Reachability: an endpoint cap** `capsOfState σ sl = some (.endpointCap p _ _)`. The endpoint exists, and each
  thread in its queue is blocked on it, sending if it is a send queue, receiving if a receive queue. -/
  epCap : ∀ sl p b r, HolderOkA σ sl.1 → capsOfState σ sl = some (.endpointCap p b r) →
    ∃ y, σ.kheap p = some (.endpoint y) ∧
      ∀ u ∈ y.epQueue, ∃ x, σ.kheap u = some (.tcb x) ∧ EpQueuedSt y p x.tcbState
  /-- **Reachability: a notification cap** `capsOfState σ sl = some (.notificationCap p _ _)`. The notification exists,
  its waiting threads are blocked on it, and its bound TCB (if any) is bound to it. -/
  ntfnCap : ∀ sl p b r, HolderOkA σ sl.1 → capsOfState σ sl = some (.notificationCap p b r) →
    ∃ y, σ.kheap p = some (.notification y) ∧
      (∀ q, y.ntfnObj = .waitingNtfn q → ∀ u ∈ q, ∃ x, σ.kheap u = some (.tcb x) ∧
        x.tcbState = .blockedOnNotification p) ∧
      (∀ t, y.ntfnBoundTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbBoundNotification = some p)
  /-- **Reachability: a reply cap** `capsOfState σ sl = some (.replyCap r _)`. The Reply object exists and its TCB (if
  any) is blocked on it. -/
  replyCap : ∀ sl r rr, HolderOkA σ sl.1 → capsOfState σ sl = some (.replyCap r rr) →
    ∃ z, σ.kheap r = some (.reply z) ∧
      ∀ t, z.replyTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧
        (x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d)

end

end Fl4ProofsA64.P4

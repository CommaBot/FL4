/-
P3 (aarch64, A64-P3 Stage 3, record edit #8): **the spec invariants of the IPC queues and of the reply stacks**.

* `IpcSortedA E N σ` (l4v `sorted_ipc_queues`, over the endpoints in `E` and the notifications in `N`): the queue is
  sorted by descending TCB priority (the order `tcb_ep_append` / `tcb_ntfn_append` maintain). The record takes `E` /
  `N` to be its tracked IPC objects (it knows nothing of the queues of other spec objects, so Retype could not keep an
  unrestricted form).
* `ActRepA σ` (l4v `active_reply_scs`): an SC with a non-empty reply stack is active.
* `IpcSortedA.of_sub`: a step that keeps every TCB's priority and shrinks every queue to a sublist keeps sortedness.
* `ActRepA.of_keep`: a step that keeps every SC's refill maximum and does not grow its reply stack keeps `ActRepA`.

No named premise. New module.
-/
import Fl4SpecA64

namespace Fl4ProofsA64.P3
open Fl4SpecA64

/-- A queue sorted by descending priority of its (TCB) members. -/
def PrioSortedA (σ : State Unit) (q : List ObjRef) : Prop :=
  q.Pairwise fun a b => ∀ x y, σ.kheap a = some (.tcb x) → σ.kheap b = some (.tcb y) →
    y.tcbPriority.toNat ≤ x.tcbPriority.toNat

/-- **l4v `sorted_ipc_queues`**: the queues of the endpoints in `E` and the wait queues of the notifications in `N`
are priority sorted. -/
def IpcSortedA (E N : Set ObjRef) (σ : State Unit) : Prop :=
  (∀ p ∈ E, ∀ x, σ.kheap p = some (.endpoint x) → PrioSortedA σ x.epQueue) ∧
  (∀ p ∈ N, ∀ x, σ.kheap p = some (.notification x) → PrioSortedA σ x.ntfnObj.ntfnQueue)

/-- **l4v `active_reply_scs`**: an SC with replies is active. -/
def ActRepA (σ : State Unit) : Prop :=
  ∀ p y k, σ.kheap p = some (.schedContext y k) → y.scReplies ≠ [] → scActive y = true

/-- A step keeping the priorities and shrinking the queues to sublists keeps `IpcSortedA`. -/
theorem IpcSortedA.of_sub {E N : Set ObjRef} {σ σ' : State Unit} (h : IpcSortedA E N σ)
    (ht : ∀ t y, σ'.kheap t = some (.tcb y) → ∃ x, σ.kheap t = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority)
    (he : ∀ p x', σ'.kheap p = some (.endpoint x') →
      ∃ x, σ.kheap p = some (.endpoint x) ∧ x'.epQueue.Sublist x.epQueue)
    (hn : ∀ p x', σ'.kheap p = some (.notification x') →
      ∃ x, σ.kheap p = some (.notification x) ∧ x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue) :
    IpcSortedA E N σ' := by
  have mono : ∀ q : List ObjRef, PrioSortedA σ q → PrioSortedA σ' q := fun q hq =>
    hq.imp fun {a b} hab x' y' hx' hy' => by
      obtain ⟨x, hx, ex⟩ := ht a x' hx'
      obtain ⟨y, hy, ey⟩ := ht b y' hy'
      rw [ex, ey]
      exact hab x y hx hy
  refine ⟨fun p hE x' hp => ?_, fun p hN x' hp => ?_⟩
  · obtain ⟨x, hx, hs⟩ := he p x' hp
    exact mono _ ((List.Pairwise.sublist hs (h.1 p hE x hx)))
  · obtain ⟨x, hx, hs⟩ := hn p x' hp
    exact mono _ ((List.Pairwise.sublist hs (h.2 p hN x hx)))

/-- A step keeping every SC's refill maximum and not growing its reply stack keeps `ActRepA`. -/
theorem ActRepA.of_keep {σ σ' : State Unit} (h : ActRepA σ)
    (hs : ∀ p y' k, σ'.kheap p = some (.schedContext y' k) →
      ∃ y k0, σ.kheap p = some (.schedContext y k0) ∧
        (y'.scReplies ≠ [] → y.scReplies ≠ [] ∧ (scActive y = true → scActive y' = true))) :
    ActRepA σ' := fun p y' k hp hr => by
  obtain ⟨y, k0, hy, h1⟩ := hs p y' k hp
  exact (h1 hr).2 (h p y k0 hy (h1 hr).1)

/-- The spec's domain-schedule position and table are kept (with `SchedFrameA`, what the `domain` premises of the
selector may assume of the state they are asked at). (Record edit #8b-B1: moved here from `P3/ScDomainA` so that
`QKeepA` can carry it.) -/
structure DomKeepA (σ σ' : State Unit) : Prop where
  index : σ'.domainIndex = σ.domainIndex
  start : σ'.domainStartIndex = σ.domainStartIndex
  table : σ'.domainList = σ.domainList
  /-- (record edit F4, `NdOKA.kroot`) The global user VSpace root is kept: no spec step assigns `armUsGlobalVspace`. -/
  gvs : σ'.archState.armUsGlobalVspace = σ.archState.armUsGlobalVspace

/-- **The key of `DomKeepA`**: the kept components as one tuple. Adding a kept component means editing this tuple,
`DomKeepA.ofKey` and `DomKeepA.key` (and the structure) here, and nothing at the construction sites
(record-extension convention, `AGENTS.md`, "Proof records"). An `abbrev` on purpose: the kernel then unfolds it at once
instead of first comparing the (large) state arguments of two `DomKeyA` applications. -/
abbrev DomKeyA (σ : State Unit) :=
  (σ.domainIndex, σ.domainStartIndex, σ.domainList, σ.archState.armUsGlobalVspace)

/-- The one constructor of `DomKeepA` to use at call sites: `ofKey rfl`, `ofKey (by rw [e])`, `ofKey (congrArg DomKeyA e)`. -/
theorem DomKeepA.ofKey {σ σ' : State Unit} (h : DomKeyA σ' = DomKeyA σ) : DomKeepA σ σ' := by
  simp only [DomKeyA, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem DomKeepA.key {σ σ' : State Unit} (h : DomKeepA σ σ') : DomKeyA σ' = DomKeyA σ := by
  unfold DomKeyA
  rw [h.index, h.start, h.table, h.gvs]

theorem DomKeepA.refl (σ : State Unit) : DomKeepA σ σ := DomKeepA.ofKey rfl

theorem DomKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : DomKeepA σ1 σ2) (h2 : DomKeepA σ2 σ3) : DomKeepA σ1 σ3 :=
  DomKeepA.ofKey (h2.key.trans h1.key)

/-- **What a step must show for the record's two queue invariants** (`IpcSortedA`, `ActRepA`): TCB priorities kept,
endpoint and notification queues shrunk to sublists, SC reply stacks not grown and SC activity kept; for
`DeadExtA.replyTcb`, a reply object with no caller gets none; and (record edit #8b-B1, `domOK`) the domain-schedule
position and table kept. -/
structure QKeepA (σ σ' : State Unit) : Prop where
  prio : ∀ t y, σ'.kheap t = some (.tcb y) → ∃ x, σ.kheap t = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority
  ep : ∀ p x', σ'.kheap p = some (.endpoint x') →
    ∃ x, σ.kheap p = some (.endpoint x) ∧ x'.epQueue.Sublist x.epQueue
  ntfn : ∀ p x', σ'.kheap p = some (.notification x') →
    ∃ x, σ.kheap p = some (.notification x) ∧ x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue
  sc : ∀ p y' k, σ'.kheap p = some (.schedContext y' k) →
    ∃ y k0, σ.kheap p = some (.schedContext y k0) ∧
      (y'.scReplies ≠ [] → y.scReplies ≠ [] ∧ (scActive y = true → scActive y' = true))
  rt : ∀ p y, σ'.kheap p = some (.reply y) → ∃ x, σ.kheap p = some (.reply x) ∧ (x.replyTcb = none → y.replyTcb = none)
  dom : DomKeepA σ σ'

theorem QKeepA.refl (σ : State Unit) : QKeepA σ σ :=
  ⟨fun _ x h => ⟨x, h, rfl⟩, fun _ x h => ⟨x, h, List.Sublist.refl _⟩, fun _ x h => ⟨x, h, List.Sublist.refl _⟩,
    fun _ y k h => ⟨y, k, h, fun r => ⟨r, id⟩⟩, fun _ y h => ⟨y, h, id⟩, DomKeepA.refl σ⟩

theorem QKeepA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) (D : DomKeepA σ σ') : QKeepA σ σ' := by
  refine ⟨fun t x hx => ⟨x, by rw [← h]; exact hx, rfl⟩, fun p x hx => ⟨x, by rw [← h]; exact hx, List.Sublist.refl _⟩,
    fun p x hx => ⟨x, by rw [← h]; exact hx, List.Sublist.refl _⟩, fun p y k hy => ⟨y, k, by rw [← h]; exact hy, fun r => ⟨r, id⟩⟩,
    fun p y hy => ⟨y, by rw [← h]; exact hy, id⟩, D⟩

theorem QKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : QKeepA σ1 σ2) (h2 : QKeepA σ2 σ3) : QKeepA σ1 σ3 := by
  refine ⟨fun t x hx => ?_, fun p x hx => ?_, fun p x hx => ?_, fun p y k hy => ?_, fun p y hy => ?_, h1.dom.trans h2.dom⟩
  · obtain ⟨y, hy, ey⟩ := h2.prio t x hx
    obtain ⟨z, hz, ez⟩ := h1.prio t y hy
    exact ⟨z, hz, ey.trans ez⟩
  · obtain ⟨y, hy, sy⟩ := h2.ep p x hx
    obtain ⟨z, hz, sz⟩ := h1.ep p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y, hy, sy⟩ := h2.ntfn p x hx
    obtain ⟨z, hz, sz⟩ := h1.ntfn p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y2, k2, hy2, a2⟩ := h2.sc p y k hy
    obtain ⟨y1, k1, hy1, a1⟩ := h1.sc p y2 k2 hy2
    exact ⟨y1, k1, hy1, fun h => ⟨(a1 (a2 h).1).1, fun e => (a2 h).2 ((a1 (a2 h).1).2 e)⟩⟩
  · obtain ⟨y2, hy2, a2⟩ := h2.rt p y hy
    obtain ⟨y1, hy1, a1⟩ := h1.rt p y2 hy2
    exact ⟨y1, hy1, fun h => a2 (a1 h)⟩

/-- `QKeepA` without the domain-schedule field: what the schedule tail (`next_domain` included) keeps. -/
structure QKeepN (σ σ' : State Unit) : Prop where
  prio : ∀ t y, σ'.kheap t = some (.tcb y) → ∃ x, σ.kheap t = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority
  ep : ∀ p x', σ'.kheap p = some (.endpoint x') →
    ∃ x, σ.kheap p = some (.endpoint x) ∧ x'.epQueue.Sublist x.epQueue
  ntfn : ∀ p x', σ'.kheap p = some (.notification x') →
    ∃ x, σ.kheap p = some (.notification x) ∧ x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue
  sc : ∀ p y' k, σ'.kheap p = some (.schedContext y' k) →
    ∃ y k0, σ.kheap p = some (.schedContext y k0) ∧
      (y'.scReplies ≠ [] → y.scReplies ≠ [] ∧ (scActive y = true → scActive y' = true))
  rt : ∀ p y, σ'.kheap p = some (.reply y) → ∃ x, σ.kheap p = some (.reply x) ∧ (x.replyTcb = none → y.replyTcb = none)

theorem QKeepA.toN {σ σ' : State Unit} (Q : QKeepA σ σ') : QKeepN σ σ' := ⟨Q.prio, Q.ep, Q.ntfn, Q.sc, Q.rt⟩

theorem QKeepN.toA {σ σ' : State Unit} (Q : QKeepN σ σ') (D : DomKeepA σ σ') : QKeepA σ σ' :=
  ⟨Q.prio, Q.ep, Q.ntfn, Q.sc, Q.rt, D⟩

theorem QKeepN.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : QKeepN σ σ' :=
  ⟨fun t x hx => ⟨x, by rw [← h]; exact hx, rfl⟩, fun p x hx => ⟨x, by rw [← h]; exact hx, List.Sublist.refl _⟩,
    fun p x hx => ⟨x, by rw [← h]; exact hx, List.Sublist.refl _⟩,
    fun p y k hy => ⟨y, k, by rw [← h]; exact hy, fun r => ⟨r, id⟩⟩,
    fun p y hy => ⟨y, by rw [← h]; exact hy, id⟩⟩

theorem QKeepN.refl (σ : State Unit) : QKeepN σ σ := QKeepN.of_kheap rfl

theorem QKeepN.trans {σ1 σ2 σ3 : State Unit} (h1 : QKeepN σ1 σ2) (h2 : QKeepN σ2 σ3) : QKeepN σ1 σ3 := by
  refine ⟨fun t x hx => ?_, fun p x hx => ?_, fun p x hx => ?_, fun p y k hy => ?_, fun p y hy => ?_⟩
  · obtain ⟨y, hy, ey⟩ := h2.prio t x hx
    obtain ⟨z, hz, ez⟩ := h1.prio t y hy
    exact ⟨z, hz, ey.trans ez⟩
  · obtain ⟨y, hy, sy⟩ := h2.ep p x hx
    obtain ⟨z, hz, sz⟩ := h1.ep p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y, hy, sy⟩ := h2.ntfn p x hx
    obtain ⟨z, hz, sz⟩ := h1.ntfn p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y2, k2, hy2, a2⟩ := h2.sc p y k hy
    obtain ⟨y1, k1, hy1, a1⟩ := h1.sc p y2 k2 hy2
    exact ⟨y1, k1, hy1, fun h => ⟨(a1 (a2 h).1).1, fun e => (a2 h).2 ((a1 (a2 h).1).2 e)⟩⟩
  · obtain ⟨y2, hy2, a2⟩ := h2.rt p y hy
    obtain ⟨y1, hy1, a1⟩ := h1.rt p y2 hy2
    exact ⟨y1, hy1, fun h => a2 (a1 h)⟩

/-- A step all of whose objects were there (a detype). -/
theorem QKeepA.of_back {σ σ' : State Unit} (h : ∀ p o, σ'.kheap p = some o → σ.kheap p = some o)
    (D : DomKeepA σ σ') : QKeepA σ σ' :=
  ⟨fun _ y e => ⟨y, h _ _ e, rfl⟩, fun _ x e => ⟨x, h _ _ e, List.Sublist.refl _⟩,
    fun _ x e => ⟨x, h _ _ e, List.Sublist.refl _⟩, fun _ y k e => ⟨y, k, h _ _ e, fun r => ⟨r, id⟩⟩,
    fun _ y e => ⟨y, h _ _ e, id⟩, D⟩

theorem IpcSortedA.mono {E E' N N' : Set ObjRef} {σ : State Unit} (h : IpcSortedA E N σ) (e : E' ⊆ E) (n : N' ⊆ N) :
    IpcSortedA E' N' σ :=
  ⟨fun p hp => h.1 p (e hp), fun p hp => h.2 p (n hp)⟩

theorem IpcSortedA.of_q {E N : Set ObjRef} {σ σ' : State Unit} (h : IpcSortedA E N σ) (Q : QKeepA σ σ') :
    IpcSortedA E N σ' :=
  h.of_sub Q.prio Q.ep Q.ntfn

theorem ActRepA.of_q {σ σ' : State Unit} (h : ActRepA σ) (Q : QKeepA σ σ') : ActRepA σ' :=
  h.of_keep Q.sc

/-- What replacing the object `o` by `o'` must show for `QKeepA`. -/
structure QObjA (o o' : KernelObject) : Prop where
  prio : ∀ y, o' = .tcb y → ∃ x, o = .tcb x ∧ y.tcbPriority = x.tcbPriority
  ep : ∀ x', o' = .endpoint x' → ∃ x, o = .endpoint x ∧ x'.epQueue.Sublist x.epQueue
  ntfn : ∀ x', o' = .notification x' → ∃ x, o = .notification x ∧ x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue
  sc : ∀ y' k, o' = .schedContext y' k → ∃ y k0, o = .schedContext y k0 ∧
    (y'.scReplies ≠ [] → y.scReplies ≠ [] ∧ (scActive y = true → scActive y' = true))
  rt : ∀ y, o' = .reply y → ∃ x, o = .reply x ∧ (x.replyTcb = none → y.replyTcb = none)

theorem QObjA.ofTcb {x y : Tcb} (h : y.tcbPriority = x.tcbPriority) : QObjA (.tcb x) (.tcb y) :=
  ⟨fun _ e => by cases e; exact ⟨x, rfl, h⟩, (fun _ e => by cases e), (fun _ e => by cases e),
    (fun _ _ e => by cases e), (fun _ e => by cases e)⟩

theorem QObjA.ofEp {x y : Endpoint} (h : y.epQueue.Sublist x.epQueue) : QObjA (.endpoint x) (.endpoint y) :=
  ⟨(fun _ e => by cases e), fun _ e => by cases e; exact ⟨x, rfl, h⟩, (fun _ e => by cases e),
    (fun _ _ e => by cases e), (fun _ e => by cases e)⟩

theorem QObjA.ofNtfn {x y : Notification} (h : y.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue) :
    QObjA (.notification x) (.notification y) :=
  ⟨(fun _ e => by cases e), (fun _ e => by cases e), fun _ e => by cases e; exact ⟨x, rfl, h⟩,
    (fun _ _ e => by cases e), (fun _ e => by cases e)⟩

theorem QObjA.ofSc {x y : SchedContext} {k : Nat}
    (h : y.scReplies ≠ [] → x.scReplies ≠ [] ∧ (scActive x = true → scActive y = true)) :
    QObjA (.schedContext x k) (.schedContext y k) :=
  ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e),
    fun _ _ e => by cases e; exact ⟨x, k, rfl, h⟩, (fun _ e => by cases e)⟩

theorem QObjA.ofReply {x y : Reply} (h : x.replyTcb = none → y.replyTcb = none) : QObjA (.reply x) (.reply y) :=
  ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e), (fun _ _ e => by cases e),
    fun _ e => by cases e; exact ⟨x, rfl, h⟩⟩

/-- Replacing one heap object. -/
theorem QKeepA.upd {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (h : σ.kheap p = some o) (R : QObjA o o') :
    QKeepA σ { σ with kheap := Function.update σ.kheap p (some o') } := by
  have key : ∀ q w, Function.update σ.kheap p (some o') q = some w →
      (q = p ∧ w = o') ∨ (q ≠ p ∧ σ.kheap q = some w) := fun q w e => by
    by_cases hq : q = p
    · subst hq; rw [Function.update_self] at e; exact Or.inl ⟨rfl, (Option.some.inj e).symm⟩
    · rw [Function.update_of_ne hq] at e; exact Or.inr ⟨hq, e⟩
  refine ⟨fun q y e => ?_, fun q y e => ?_, fun q y e => ?_, fun q y k e => ?_, fun q y e => ?_, DomKeepA.ofKey rfl⟩
  · rcases key q _ e with ⟨rfl, ho⟩ | ⟨-, e'⟩
    · obtain ⟨x, hx, k⟩ := R.prio y ho.symm; exact ⟨x, by rw [h, hx], k⟩
    · exact ⟨y, e', rfl⟩
  · rcases key q _ e with ⟨rfl, ho⟩ | ⟨-, e'⟩
    · obtain ⟨x, hx, k⟩ := R.ep y ho.symm; exact ⟨x, by rw [h, hx], k⟩
    · exact ⟨y, e', List.Sublist.refl _⟩
  · rcases key q _ e with ⟨rfl, ho⟩ | ⟨-, e'⟩
    · obtain ⟨x, hx, k⟩ := R.ntfn y ho.symm; exact ⟨x, by rw [h, hx], k⟩
    · exact ⟨y, e', List.Sublist.refl _⟩
  · rcases key q _ e with ⟨rfl, ho⟩ | ⟨-, e'⟩
    · obtain ⟨x, k0, hx, k1⟩ := R.sc y k ho.symm; exact ⟨x, k0, by rw [h, hx], k1⟩
    · exact ⟨y, k, e', fun r => ⟨r, id⟩⟩
  · rcases key q _ e with ⟨rfl, ho⟩ | ⟨-, e'⟩
    · obtain ⟨x, hx, k⟩ := R.rt y ho.symm; exact ⟨x, by rw [h, hx], k⟩
    · exact ⟨y, e', id⟩

/-- What the IPC glue needs of a step for `ipcSorted`, `activeReplyScs` and `DeadExtA.replyTcb`: `QKeepA` with the
SC clause replaced by "`ActRepA` is kept" (a donating reply push grows the stack of an active SC). -/
structure QSendA (σ σ' : State Unit) : Prop where
  prio : ∀ t y, σ'.kheap t = some (.tcb y) → ∃ x, σ.kheap t = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority
  ep : ∀ p x', σ'.kheap p = some (.endpoint x') →
    ∃ x, σ.kheap p = some (.endpoint x) ∧ x'.epQueue.Sublist x.epQueue
  ntfn : ∀ p x', σ'.kheap p = some (.notification x') →
    ∃ x, σ.kheap p = some (.notification x) ∧ x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue
  act : ActRepA σ → ActRepA σ'
  rt : ∀ p y, σ'.kheap p = some (.reply y) → ∃ x, σ.kheap p = some (.reply x) ∧ (x.replyTcb = none → y.replyTcb = none)
  dom : DomKeepA σ σ'

theorem QKeepA.toSend {σ σ' : State Unit} (Q : QKeepA σ σ') : QSendA σ σ' :=
  ⟨Q.prio, Q.ep, Q.ntfn, fun h => h.of_q Q, Q.rt, Q.dom⟩

theorem IpcSortedA.of_qs {E N : Set ObjRef} {σ σ' : State Unit} (h : IpcSortedA E N σ) (Q : QSendA σ σ') :
    IpcSortedA E N σ' :=
  h.of_sub Q.prio Q.ep Q.ntfn

theorem QSendA.trans {σ1 σ2 σ3 : State Unit} (h1 : QSendA σ1 σ2) (h2 : QSendA σ2 σ3) : QSendA σ1 σ3 := by
  refine ⟨fun t x hx => ?_, fun p x hx => ?_, fun p x hx => ?_, fun a => h2.act (h1.act a), fun p y hy => ?_, h1.dom.trans h2.dom⟩
  · obtain ⟨y, hy, ey⟩ := h2.prio t x hx
    obtain ⟨z, hz, ez⟩ := h1.prio t y hy
    exact ⟨z, hz, ey.trans ez⟩
  · obtain ⟨y, hy, sy⟩ := h2.ep p x hx
    obtain ⟨z, hz, sz⟩ := h1.ep p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y, hy, sy⟩ := h2.ntfn p x hx
    obtain ⟨z, hz, sz⟩ := h1.ntfn p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y2, hy2, a2⟩ := h2.rt p y hy
    obtain ⟨y1, hy1, a1⟩ := h1.rt p y2 hy2
    exact ⟨y1, hy1, fun h => a2 (a1 h)⟩

end Fl4ProofsA64.P3

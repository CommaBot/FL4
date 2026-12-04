/-
P3 (aarch64, A64-P3 Stage 3, record edit #8): **the spec invariants of the IPC queues and of the reply stacks**.

* `IpcSortedA σ` (l4v `sorted_ipc_queues`): every endpoint's queue and every notification's wait queue is sorted by
  descending TCB priority (the order `tcb_ep_append` / `tcb_ntfn_append` maintain).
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

/-- **l4v `sorted_ipc_queues`**: endpoint queues and notification wait queues are priority sorted. -/
def IpcSortedA (σ : State Unit) : Prop :=
  (∀ p x, σ.kheap p = some (.endpoint x) → PrioSortedA σ x.epQueue) ∧
  (∀ p x, σ.kheap p = some (.notification x) → PrioSortedA σ x.ntfnObj.ntfnQueue)

/-- **l4v `active_reply_scs`**: an SC with replies is active. -/
def ActRepA (σ : State Unit) : Prop :=
  ∀ p y k, σ.kheap p = some (.schedContext y k) → y.scReplies ≠ [] → scActive y = true

/-- A step keeping the priorities and shrinking the queues to sublists keeps `IpcSortedA`. -/
theorem IpcSortedA.of_sub {σ σ' : State Unit} (h : IpcSortedA σ)
    (ht : ∀ t y, σ'.kheap t = some (.tcb y) → ∃ x, σ.kheap t = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority)
    (he : ∀ p x', σ'.kheap p = some (.endpoint x') →
      ∃ x, σ.kheap p = some (.endpoint x) ∧ x'.epQueue.Sublist x.epQueue)
    (hn : ∀ p x', σ'.kheap p = some (.notification x') →
      ∃ x, σ.kheap p = some (.notification x) ∧ x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue) :
    IpcSortedA σ' := by
  have mono : ∀ q : List ObjRef, PrioSortedA σ q → PrioSortedA σ' q := fun q hq =>
    hq.imp fun {a b} hab x' y' hx' hy' => by
      obtain ⟨x, hx, ex⟩ := ht a x' hx'
      obtain ⟨y, hy, ey⟩ := ht b y' hy'
      rw [ex, ey]
      exact hab x y hx hy
  refine ⟨fun p x' hp => ?_, fun p x' hp => ?_⟩
  · obtain ⟨x, hx, hs⟩ := he p x' hp
    exact mono _ ((List.Pairwise.sublist hs (h.1 p x hx)))
  · obtain ⟨x, hx, hs⟩ := hn p x' hp
    exact mono _ ((List.Pairwise.sublist hs (h.2 p x hx)))

/-- A step keeping every SC's refill maximum and not growing its reply stack keeps `ActRepA`. -/
theorem ActRepA.of_keep {σ σ' : State Unit} (h : ActRepA σ)
    (hs : ∀ p y' k, σ'.kheap p = some (.schedContext y' k) →
      ∃ y k0, σ.kheap p = some (.schedContext y k0) ∧ (y'.scReplies ≠ [] → y.scReplies ≠ []) ∧
        (scActive y = true → scActive y' = true)) : ActRepA σ' := fun p y' k hp hr => by
  obtain ⟨y, k0, hy, h1, h2⟩ := hs p y' k hp
  exact h2 (h p y k0 hy (h1 hr))

/-- **What a step must show for the record's two queue invariants** (`IpcSortedA`, `ActRepA`): TCB priorities kept,
endpoint and notification queues shrunk to sublists, SC reply stacks not grown and SC activity kept. -/
structure QKeepA (σ σ' : State Unit) : Prop where
  prio : ∀ t y, σ'.kheap t = some (.tcb y) → ∃ x, σ.kheap t = some (.tcb x) ∧ y.tcbPriority = x.tcbPriority
  ep : ∀ p x', σ'.kheap p = some (.endpoint x') →
    ∃ x, σ.kheap p = some (.endpoint x) ∧ x'.epQueue.Sublist x.epQueue
  ntfn : ∀ p x', σ'.kheap p = some (.notification x') →
    ∃ x, σ.kheap p = some (.notification x) ∧ x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue
  sc : ∀ p y' k, σ'.kheap p = some (.schedContext y' k) →
    ∃ y k0, σ.kheap p = some (.schedContext y k0) ∧ (y'.scReplies ≠ [] → y.scReplies ≠ []) ∧
      (scActive y = true → scActive y' = true)

theorem QKeepA.refl (σ : State Unit) : QKeepA σ σ :=
  ⟨fun _ x h => ⟨x, h, rfl⟩, fun _ x h => ⟨x, h, List.Sublist.refl _⟩, fun _ x h => ⟨x, h, List.Sublist.refl _⟩,
    fun _ y k h => ⟨y, k, h, id, id⟩⟩

theorem QKeepA.of_kheap {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : QKeepA σ σ' := by
  refine ⟨fun t x hx => ⟨x, by rw [← h]; exact hx, rfl⟩, fun p x hx => ⟨x, by rw [← h]; exact hx, List.Sublist.refl _⟩,
    fun p x hx => ⟨x, by rw [← h]; exact hx, List.Sublist.refl _⟩, fun p y k hy => ⟨y, k, by rw [← h]; exact hy, id, id⟩⟩

theorem QKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : QKeepA σ1 σ2) (h2 : QKeepA σ2 σ3) : QKeepA σ1 σ3 := by
  refine ⟨fun t x hx => ?_, fun p x hx => ?_, fun p x hx => ?_, fun p y k hy => ?_⟩
  · obtain ⟨y, hy, ey⟩ := h2.prio t x hx
    obtain ⟨z, hz, ez⟩ := h1.prio t y hy
    exact ⟨z, hz, ey.trans ez⟩
  · obtain ⟨y, hy, sy⟩ := h2.ep p x hx
    obtain ⟨z, hz, sz⟩ := h1.ep p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y, hy, sy⟩ := h2.ntfn p x hx
    obtain ⟨z, hz, sz⟩ := h1.ntfn p y hy
    exact ⟨z, hz, sy.trans sz⟩
  · obtain ⟨y2, k2, hy2, a2, b2⟩ := h2.sc p y k hy
    obtain ⟨y1, k1, hy1, a1, b1⟩ := h1.sc p y2 k2 hy2
    exact ⟨y1, k1, hy1, fun h => a1 (a2 h), fun h => b2 (b1 h)⟩

theorem IpcSortedA.of_q {σ σ' : State Unit} (h : IpcSortedA σ) (Q : QKeepA σ σ') : IpcSortedA σ' :=
  h.of_sub Q.prio Q.ep Q.ntfn

theorem ActRepA.of_q {σ σ' : State Unit} (h : ActRepA σ) (Q : QKeepA σ σ') : ActRepA σ' :=
  h.of_keep Q.sc

end Fl4ProofsA64.P3

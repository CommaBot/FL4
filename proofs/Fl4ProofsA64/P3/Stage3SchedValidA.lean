/-
P3 (aarch64, record edit #5, F8): **`SchedValidA`**, l4v's `valid_ready_qs` / `ct_not_in_release_q` and the active SC of
blocked threads, on the current core's view; its transport across spec steps that keep the scheduler's data.
-/
import Fl4ProofsA64.P3.FrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4SpecA64

/-- Blocked on a notification, a send, a receive or a reply. -/
def BlockedTsA : Fl4SpecA64.ThreadState → Bool
  | .blockedOnReceive .. => true
  | .blockedOnSend .. => true
  | .blockedOnReply _ => true
  | .blockedOnNotification _ => true
  | _ => false

/-- The SC at `p` exists and is active. -/
def ScActiveAtA (σ : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) : Prop :=
  ∃ y k, σ.kheap p = some (.schedContext y k) ∧ Fl4SpecA64.scActive y = true

/-- [J] (record edit #5, F8) The scheduler's validity facts. -/
structure SchedValidA (σ : Fl4SpecA64.State Unit) : Prop where
  /-- Ready-queue threads have an active SC and are not in the release queue (`valid_ready_qs`). -/
  rq : ∀ d p t, t ∈ σ.readyQueues d p →
    (∃ x sc, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some sc ∧ ScActiveAtA σ sc) ∧ t ∉ σ.releaseQueue
  /-- When resuming a non-idle current thread, the current SC is active and the thread is not in the release queue
  (`ct_not_in_release_q`). -/
  act : σ.schedulerAction = .resumeCurThread → σ.curThread ≠ σ.idleThread →
    (∃ x sc, σ.kheap σ.curThread = some (.tcb x) ∧ x.tcbSchedContext = some sc ∧ ScActiveAtA σ sc) ∧
      σ.curThread ∉ σ.releaseQueue
  /-- A blocked thread's bound SC is active. -/
  blk : ∀ t x sc, σ.kheap t = some (.tcb x) → BlockedTsA x.tcbState = true → x.tcbSchedContext = some sc →
    ScActiveAtA σ sc
  /-- (record edit #6, F8(d)) Release-queue threads have an active SC (`valid_release_q`). -/
  rls : ∀ t ∈ σ.releaseQueue, ∃ x sc, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some sc ∧ ScActiveAtA σ sc

/-- `SchedValidA` across a step keeping the scheduler globals, the SC objects, and every TCB's state and SC. -/
theorem SchedValidA.congr {σ σ' : Fl4SpecA64.State Unit} (h : SchedValidA σ)
    (hq : σ'.readyQueues = σ.readyQueues) (hr : σ'.releaseQueue = σ.releaseQueue)
    (ha : σ'.schedulerAction = σ.schedulerAction) (hc : σ'.curThread = σ.curThread)
    (hi : σ'.idleThread = σ.idleThread) (hs : σ'.curSc = σ.curSc)
    (hsc : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k))
    (hf : ∀ t x, σ.kheap t = some (.tcb x) → ∃ x', σ'.kheap t = some (.tcb x') ∧
      x'.tcbSchedContext = x.tcbSchedContext)
    (ht : ∀ t x', σ'.kheap t = some (.tcb x') → ∃ x, σ.kheap t = some (.tcb x) ∧ x'.tcbState = x.tcbState ∧
      x'.tcbSchedContext = x.tcbSchedContext) :
    SchedValidA σ' := by
  have act : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, e, a⟩ => ⟨y, k, hsc p y k e, a⟩
  refine ⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t x' sc e1 e2 e3 => ?_, fun t ht => ?_⟩
  · rw [hq] at hm
    obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.rq d p t hm
    obtain ⟨x', e', es'⟩ := hf t x e
    exact ⟨⟨x', sc, e', es'.trans es, act _ a⟩, by rw [hr]; exact n⟩
  · rw [ha] at e1
    rw [hc, hi] at e2
    obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.act e1 e2
    obtain ⟨x', e', es'⟩ := hf _ x e
    rw [hc, hr]
    exact ⟨⟨x', sc, e', es'.trans es, act _ a⟩, n⟩
  · obtain ⟨x, e, es, ec⟩ := ht t x' e1
    exact act _ (h.blk t x sc e (es ▸ e2) (ec ▸ e3))
  · rw [hr] at ht
    obtain ⟨x, sc, e, es, a⟩ := h.rls t ht
    obtain ⟨x', e', es'⟩ := hf t x e
    exact ⟨x', sc, e', es'.trans es, act _ a⟩

theorem SchedValidA.ofSlot {σ σ' : Fl4SpecA64.State Unit} (h : SchedValidA σ) (HS : SpecSlotA σ σ') :
    SchedValidA σ' := by
  refine h.congr HS.rq HS.rls HS.act HS.cur HS.idle HS.csc (fun p y k e => ?_) (fun t x e => ?_) (fun t x' e => ?_)
  · rcases HS.kh p with e1 | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -⟩
    · rw [e1]; exact e
    · rw [e] at e1; cases e1
    · rw [e] at e1; cases e1
  · rcases HS.kh t with e1 | ⟨r, cs, cs', e1, -⟩ | ⟨y, y', e1, e2, g⟩
    · exact ⟨x, by rw [e1]; exact e, rfl⟩
    · rw [e] at e1; cases e1
    · rw [e] at e1; cases e1; exact ⟨y', e2, (tcbNcA_eq g).2.1⟩
  · rcases HS.kh t with e1 | ⟨r, cs, cs', -, e2⟩ | ⟨y, y', e1, e2, g⟩
    · exact ⟨x', by rw [← e1]; exact e, rfl, rfl⟩
    · rw [e] at e2; cases e2
    · rw [e] at e2; cases e2; exact ⟨y, e1, (tcbNcA_eq g).1, (tcbNcA_eq g).2.1⟩

end Fl4ProofsA64.P3

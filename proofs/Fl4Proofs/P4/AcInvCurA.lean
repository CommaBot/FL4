/-
P4 (DESIGN.md §9), X2 W5, x86: **the current thread has a scheduling context and is in no IPC queue** (`AcInvCurA`): the definition and
its two consequences for the IPC tops (a donating send has a context to donate; the current thread is not queued). The A64
`ofEntry` / `w1_acInvCur` (from `JStage3EntryA.curInv`) are the x86 bridge obligation (W8: from `JAtZ`/`SchedValid`), not here.
-/
import Fl4Proofs.P4.AcInvQA

namespace Fl4Proofs.P4

open Fl4Spec
open Classical

/-- The current thread: bound to a context, and not blocked in an IPC queue. -/
structure AcInvCurA {Z : Type} (σ : State Z) : Prop where
  cur : ∃ t sc, σ.kheap σ.curThread = some (.tcb t) ∧ t.tcbSchedContext = some sc ∧
    ipcQueuedThreadState t.tcbState = false

theorem AcInvCurA.hasSc {Z : Type} {σ : State Z} (h : AcInvCurA σ) {t : Tcb}
    (hk : σ.kheap σ.curThread = some (.tcb t)) : t.tcbSchedContext ≠ none := by
  obtain ⟨t', sc, hk', hsc, _⟩ := h.cur
  rw [hk] at hk'
  cases hk'
  rw [hsc]
  simp

/-- The current thread is not a thread in an IPC-queued state. -/
theorem AcInvCurA.ne_queued {Z : Type} {σ : State Z} (h : AcInvCurA σ) {u : ObjRef} {x : Tcb}
    (hk : σ.kheap u = some (.tcb x)) (hq : ipcQueuedThreadState x.tcbState = true) : σ.curThread ≠ u := by
  intro e
  obtain ⟨t', _, hk', _, hnq⟩ := h.cur
  rw [e, hk] at hk'
  cases hk'
  rw [hq] at hnq
  cases hnq

end Fl4Proofs.P4

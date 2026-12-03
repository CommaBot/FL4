/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b slice 2): **`running` at the exit of `activate_thread`**.

* **`YieldQueueRelA.runnable_cur`**: in a related state whose current TCB is `running` or `runningVM`, the current
  thread's state word is `Runnable` (`StEqA` with the current thread on its core).
* **`YieldQueueRelA.runnable_activated`**: after `activate_thread` (`P3/Stage3SchedActA`'s `activate_thread_stepA`
  exports the TCB state `activatedStateA ts`), the current thread's state word is `Runnable` unless the thread was the
  idle thread (`ts ≠ idleThreadState`).

The non-idle premise is the entry's: a syscall is made by a user thread, never by the idle thread. It is supplied at
the syscall entry (not by the schedule), so the producer of `JSyscallA.running` takes it as a hypothesis.

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3SchedActA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A running current TCB gives a `Runnable` state word.** -/
theorem YieldQueueRelA.runnable_cur {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) {y : Tcb} (hk : σ.kheap σ.curThread = some (.tcb y))
    (hr : y.tcbState = .running ∨ y.tcbState = .ext .runningVM) :
    Runnable (L.mem s (stA (L.curW s))) := by
  have ht := H.sched.curT
  have hc := H.sched.sch.curThread
  rw [hc] at hk
  have e := H.states (L.curW s) ht y hk
  rcases hr with hr | hr
  · rw [hr] at e
    left
    exact UScalar.eq_of_val_eq (by rw [e]; simp [tsCodeA])
  · rw [hr] at e
    right; right
    exact UScalar.eq_of_val_eq (by rw [e]; simp [tsCodeA])

/-- **After activation the current thread is `Runnable`** unless it was the idle thread. -/
theorem YieldQueueRelA.runnable_activated {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) {y : Tcb} {ts : ThreadState}
    (hk : σ.kheap σ.curThread = some (.tcb y)) (hy : y.tcbState = activatedStateA ts)
    (legal : ActivateStateOKA ts) (hn : ts ≠ .idleThreadState) :
    Runnable (L.mem s (stA (L.curW s))) := by
  refine H.runnable_cur hk ?_
  rcases legal with rfl | rfl | rfl | rfl
  · exact Or.inl hy
  · exact Or.inl (by rw [hy]; rfl)
  · exact absurd rfl hn
  · exact Or.inr hy

end

end Fl4ProofsA64.P3.Sched

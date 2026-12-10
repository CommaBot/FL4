/-
FL4 difference (Fl4SpecA64/PORTING.md, "Ext boundary"): **FL4's TCB timers**
(l4h 0003, `seL4_TCB_SetTimer`), as on x86 (`Fl4Spec/Ext/Timer`): per-core
one-shot TCB deadlines that, when they expire at a kernel exit, signal the
thread's bound notification with the timer's badge. l4v has no such timers.
FL4's `timer::fire` / `sched::awaken` are architecture-independent
(`crates/fl4-core/src/timer.rs`), so the step is the x86 port's.

* `Fl4TcbTimer`: an armed timer, its deadline and badge (the timer tree is not
  modelled; which core's tree holds it is the thread's affinity,
  `Ext/MultiCore`).
* `fl4TimerSignal σ σ'`: one notification signal, l4v's `send_signal` with one
  outcome, **to the bound notification of some thread**; the definition does not
  name the firing thread. The Rust `fire` signals the firing thread's, which is a
  special case.
* `fl4TimerFire σ σ'`: one fired timer: `σ` or a signal of it, then
  `reprogram_timer := true` (FL4 sets its reprogram flag after every fired
  timer).
* `fl4TimerFires`: any finite sequence of fired timers (none included).
* `fl4Awaken`: the nondeterministic step with every `fl4TimerFires`
  outcome; it does not fail. `Ext/SchedTail`'s `fl4Schedule` (which
  `Ext/Entry`'s `fl4CallKernel` runs) starts with it, before l4v's
  release-queue `awaken`.

The ported modules are not changed.
-/
import Fl4SpecA64.Ipc
import Mathlib.Logic.Relation

namespace Fl4SpecA64

open Fl4Spec
open Classical

/-- FL4: an armed TCB timer, its deadline and badge. -/
structure Fl4TcbTimer where
  deadline : Time
  badge : Data
deriving DecidableEq, Repr, Inhabited

noncomputable section

section
variable {Z : Type} [StateExt Z]

/-- One notification signal of a fired TCB timer: l4v's `send_signal` on the **bound notification of some thread**
(B1, Wave 4), with the one outcome `σ'`. The definition does not name the firing thread; the Rust `fire`
(`timer.rs:375-387`, `send_signal(t.bound_ntfn(s), badge)`) signals the firing thread's, which is a special case. -/
def fl4TimerSignal (σ σ' : State Z) : Prop :=
  ∃ t tc n b, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n ∧ sendSignal n b σ = ({((), σ')}, False)

/-- One fired TCB timer (FL4's `timer::fire` loop body): its thread's bound
notification signalled if it has one (`fl4TimerSignal`), then the timer
reprogram requested. -/
def fl4TimerFire (σ σ' : State Z) : Prop :=
  ∃ σ1, (σ1 = σ ∨ fl4TimerSignal σ σ1) ∧ σ' = { σ1 with reprogramTimer := true }

/-- Any finite sequence of fired TCB timers. -/
def fl4TimerFires : State Z → State Z → Prop := Relation.ReflTransGen fl4TimerFire

/-- **FL4's TCB timer step** (the module docstring): any `fl4TimerFires`
outcome; it does not fail. -/
def fl4Awaken : SMonad Z Unit := fun σ => ({p | fl4TimerFires σ p.2}, False)

theorem mem_fl4Awaken {σ σ' : State Z} : ((), σ') ∈ (fl4Awaken σ).1 ↔ fl4TimerFires σ σ' := Iff.rfl

end

end

end Fl4SpecA64

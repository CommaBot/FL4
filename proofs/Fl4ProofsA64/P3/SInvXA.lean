/-
P3 (aarch64, A64-P3 S3 gen 1): **`SInvXA`, the core spec-side invariant of the A64 refinement** — the shape of
x86's `SInvX σ := SInvW σ ∧ RPos σ` (P3/XTopJointKEntry35), with only the core clauses this gen, each l4v's
(`Invariants_AI` / `DetSchedInvs_AI`, MCS) or its multi-core form, over the view `σ` and `m : McState` of `n` cores.

| field | l4v / x86 | statement |
|---|---|---|
| `mc` | `Ext/MultiCore` `McState.WF` | `m` is a multi-core state of `n` cores |
| `view` | `Ext/MultiCore` `McView` | `σ.idle_thread` is core `m.curCore`'s idle thread |
| `curTcb` | `cur_tcb` | the current thread is a TCB |
| `idleTcb` | `valid_idle` (state part) | the idle thread is a TCB in `IdleThreadState` |
| `onlyIdle` | **`only_idle`, multi-core** (x86 `OnlyIdle`) | a TCB in `IdleThreadState` is **some** core's idle thread |
| `idleSc` | `valid_idle` (SC part) | the idle thread's SC is `idle_sc_ptr`, an SC bound to it |
| `curSc` | `cur_sc_tcb` (existence) | the current SC is an SC |
| `ctQ` | `ct_not_in_q` (x86 `SInvX.ctQ`) | the current thread is in no ready queue |
| `idleQ` | `valid_idle` / `idle_thread_not_queued`, multi-core | no core's idle thread is in a ready queue |
| `rq` | `valid_ready_qs` (core) | ready-queue members are runnable TCBs |
| `rls` | `valid_release_q` (core) | release-queue members are TCBs |
| `rpos` | `valid_refills` (x86 `RPos`'s non-empty part) | every SC has a refill |

**Why `onlyIdle` is multi-core.** x86's `OnlyIdle` (`t` in `IdleThreadState` ⇒ `t = σ.idleThread`) is false at
FL4's boot layout with two cores (jboot gen 6, `idle2_not_sinvX`: both idle TCBs are typed, each view sees the other
idle TCB). `onlyIdle` here asks only that such a TCB be one of the `n` cores' idle threads (`m.idleThreadOf c`,
`c < n`), which holds at every core count.

No named premise. New definitions only; preservation is S4+.
-/
import Fl4SpecA64

namespace Fl4ProofsA64.P3

noncomputable section

/-- **The core spec invariant of the A64 refinement** (module docstring). -/
structure SInvXA (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) (n : Nat) : Prop where
  mc : m.WF n
  view : Fl4SpecA64.McView σ m
  curTcb : ∃ x, σ.kheap σ.curThread = some (.tcb x)
  idleTcb : ∃ x, σ.kheap σ.idleThread = some (.tcb x) ∧ x.tcbState = .idleThreadState
  onlyIdle : ∀ t x, σ.kheap t = some (.tcb x) → x.tcbState = .idleThreadState → ∃ c < n, t = m.idleThreadOf c
  idleSc : ∃ x y k, σ.kheap σ.idleThread = some (.tcb x) ∧ x.tcbSchedContext = some Fl4SpecA64.idleScPtr ∧
    σ.kheap Fl4SpecA64.idleScPtr = some (.schedContext y k) ∧ y.scTcb = some σ.idleThread
  curSc : ∃ y k, σ.kheap σ.curSc = some (.schedContext y k)
  ctQ : ∀ d p, σ.curThread ∉ σ.readyQueues d p
  idleQ : ∀ d p, ∀ c < n, m.idleThreadOf c ∉ σ.readyQueues d p
  rq : ∀ d p t, t ∈ σ.readyQueues d p → ∃ x, σ.kheap t = some (.tcb x) ∧ Fl4SpecA64.runnable x.tcbState = true
  rls : ∀ t ∈ σ.releaseQueue, ∃ x, σ.kheap t = some (.tcb x)
  rpos : ∀ p y k, σ.kheap p = some (.schedContext y k) → y.scRefills ≠ []

end

end Fl4ProofsA64.P3

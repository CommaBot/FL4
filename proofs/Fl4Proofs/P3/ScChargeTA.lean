/-
P3 (DESIGN.md §9), scheduling contexts: **the current thread's own
timeout-fault send inside `charge_budget` with a reschedule pending**
(KENTRY-PLAN kp15 (A)): ScChargeT's `JTH.tmoBlockJ`,
`JTH.endTimesliceTmoJ`, `JHole.chargeBudgetTmoJ` and XTopJointBudgetT's
`JHole.checkBudgetT` with `hres : action = ResumeCurThread ∨ action =
ChooseNewThread` (copies, suffix `A`). The send's `set_thread_state` keeps a
pending `ChooseNewThread` on both sides (`sendIpcBlock_eq`'s action
disjunction), P1's `CanBlock` asks only "no switch to the thread"; so the
blocking send is the same as under `ResumeCurThread` (l4v
`handle_timeout` → `send_fault_ipc` → `send_ipc`'s block, with
`set_thread_state_act` a no-op when no `resume_cur_thread`).

(mmuAD gen 42b70) The four copies are gone: their generalised proofs (`hres` the disjunction) replaced the originals
in place, `JTH.tmoBlockJA`, `JTH.endTimesliceTmoJA`, `JHole.chargeBudgetTmoJA` in P3/ScChargeT and
`JHole.checkBudgetTA` in P3/XTopJointBudgetT (over `JAtZB` with `NatFoot` from the base, the Architect's ruling (c1)
part 2), the unsuffixed names their `ResumeCurThread` corollaries. This module keeps the import for its users.
-/
import Fl4Proofs.P3.XTopJointBudgetT

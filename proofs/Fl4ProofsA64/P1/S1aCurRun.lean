import Fl4ProofsA64.P1.S1aDecRestX

/-!
P1 (aarch64, A64-P1 Wave-25 slot 1): **`CurRun`**, the exit-side shape of the current-thread facts that `DecRest'`
(`S1aDecRestX`) asks of the thread entering the kernel.

`CurRun st s` states, when the idle thread is not the current thread: the action is resume (`act`), the current
thread is runnable (`run`), not blocked (`nb`), not blocked on a reply (`nrp`), in neither the ready nor the release
queue (`nq`, `nr`), and `hcsc`. These are the `DecRest'` fields that need no per-state premise beyond the thread's
being current; `ni` (the idle guard is the hypothesis), `nvm` and `rv` ([J] `RunVcpuInv`) are not part of it.

No premise is introduced; nothing here is derived from a scheduler step: `CurRun.ofDecRest'` and
`CurRun.toDecRest'` only repackage fields.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The current thread's run state at a kernel boundary** (module docstring). -/
def CurRun (s : S) : Prop :=
  L.idleW s ≠ L.curW s →
    L.actionW s = 0#u64 ∧
    Runnable (L.mem s (stA (L.curW s))) ∧
    ¬ Blocked (L.mem s (stA (L.curW s))) ∧
    L.mem s (stA (L.curW s)) ≠ sched.TS_BLOCKED_ON_REPLY ∧
    (L.mem s (inqA (L.curW s)) &&& sched.Q_QUEUED) = 0#u64 ∧
    (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧
    (L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))

/-- **`DecRest'` gives `CurRun`**. -/
theorem CurRun.ofDecRest' {T Ac : Set U64} {s : S} (d : DecRest' st T Ac s) : CurRun st s :=
  fun _ => ⟨d.act, d.run, d.nb, d.nrp, d.nq, d.nr, d.hcsc⟩

/-- **`CurRun` with the idle guard, the `DecRest'` fields** (`ni`, `nvm`, `rv` supplied). -/
theorem CurRun.toDecRest' {T Ac : Set U64} {s : S} (c : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (rv : RunVcpuInv st T s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) : DecRest' st T Ac s :=
  let h := c ni
  { run := h.2.1, act := h.1, hcsc := h.2.2.2.2.2.2, nb := h.2.2.1, nrp := h.2.2.2.1, nq := h.2.2.2.2.1,
    nr := h.2.2.2.2.2.1, ni := ni, rv := rv, nvm := nvm }

/-- **`CurRun` at a non-idle current thread: the action is resume**. -/
theorem CurRun.act {s : S} (c : CurRun st s) (ni : L.idleW s ≠ L.curW s) : L.actionW s = 0#u64 := (c ni).1

/-- **`CurRun` at a non-idle current thread: runnable**. -/
theorem CurRun.run {s : S} (c : CurRun st s) (ni : L.idleW s ≠ L.curW s) :
    Runnable (L.mem s (stA (L.curW s))) := (c ni).2.1

end Fl4ProofsA64.P1.W7.R.ST

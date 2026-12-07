# P4 named hooks still open (one line each; `owner` is who closes it)

- `InstKeeps t` — `AcArmRestSched.lean`. Statement: `∀ σ1 slot n o y, y ∈ (fl4InstallTcbCap t slot n o : PMonad Unit Unit) σ1 →
  TcbScLink t σ1 → ∀ a, y.1 = .ok a → TcbScLink t y.2`, with `TcbScLink t s := ∀ x sc, s.kheap t = some (.tcb x) →
  x.tcbSchedContext = some sc → ∃ y k, s.kheap sc = some (.schedContext y k) ∧ y.scTcb = some t`. Used by `schedHook`
  (→ `TcbHooks.sched`, the `scOwn` restatement). owner: S2f-follow (should come from S2f's `FinK''` `Links`: SC binding
  bidirectional consistency, through `fl4CapDelete`).
- `SuspBuf` — consumed by `TcbHooks.rr` (readRegisters keeps the current thread and its buffer facts; not yet written).
  Statement: `∀ τ t y, y ∈ (suspend t : SMonad Unit Unit) τ → y.2.curThread = τ.curThread ∧ ∀ q tc, τ.kheap q = some (.tcb tc) →
  ∃ tc', y.2.kheap q = some (.tcb tc') ∧ tc'.tcbIpcBuffer = tc.tcbIpcBuffer ∧ tc'.tcbIpcframe = tc.tcbIpcframe`.
  owner: S2f-follow (the rest of `rr` is `asUser`, already `IsCT`).

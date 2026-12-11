import Fl4ProofsA64.P3.FrontEndExtraA
import Fl4ProofsA64.P1.QueueSchedCtl

/-!
P3 (aarch64, W36 slot 4): **`RunCtx`, the per-step context of a closed run** (the template of the chain-of-steps witnesses), and **`ClockStill`**.

A step's closed theorem has the shape `RunCtx … s ∧ Pre_k s ∧ (message words) ∧ ClockStill ar a s ⇒ one `S1aStepAny` step` and ends in `RunCtx … s' ∧ Post_k s'`; `Post_k ⇒ Pre_{k+1}` only moves the step's own increment.
No literal witness state occurs: every field is an equation on words of the state `s` (`L.mem`, `capA`, the ring accessors), so it travels along a write frame by the usual `WritesIn`/`Outside` arguments.

* **`RunCtx st T c sc cn ib s`**: `c` is the *current thread* (the root thread at the first steps, another thread after a `Yield`), `sc` its SchedContext, `cn` the root of its CSpace (a CNode cap of 13 radix bits behind a 51-bit zero guard in its slot 0).
  Placement: `c ∈ T` and `TcbAddr c`. Words: `curW = c`, `c` not idle, `STATE = TS_RUNNING`, `FLAGS = 0`, yield word `0`, `SC` field `= sc`, `IN_QUEUES = 0`; slot 0 `= .CNode cn 13 51 0`; the TCB's IPC-buffer word (a user VA `iv`, page-aligned: `iv &&& 4095 = 0`, no parameter) and slot 2 (`.Frame ib Small 3 …`, `ib` the frame's base: `lookup_ipc_buffer` is `ib` then);
  the core's node (`NodePlaced`, `CUR_SC = sc`, `CUR_THREAD`'s `SCHED_ACTION = 0`, `REPROGRAM = TIMER_MIN = RELEASE_HEAD = 0`).
  **It names no ready-queue content and no SchedContext ring**: the queues and the chain's invariants stay in the chain (`S1aChainD`, `SchedQueuesInv … Q R`, with the explicit `Q` a parameter *there*), a step that needs another thread's words (e.g. `t` in `Q cpu 255` for a `Yield`) carries them in its own `Pre_k`.
* `RunCtx` names **no saved register** (a `Yield`'s new thread has `NEXT_IP := FAULT_IP`; a user step rewrites registers): the prefix's `FAULT_IP` write and a user step are carried by `RunCtx.wrFip` / `RunCtx.userRegs` (S1aRunStab).
* **`RRSc st s sc now`** (a round-robin SchedContext with a ready head at time `now`): `rperiod = 0`, `rmax ≠ 0`, `rhead ≠ rtail`, `head.time ≤ now`. Used for `sc` of a `RunCtx` and for any other SC a step reads (`Pre_k` carries the second one).
* **`ClockStill ar a s`**: the arch clock reads exactly the core's `CUR_TIME` word (`ar.now a = ok (CUR_TIME word, a1)`). **This is the entry point of the witness-world's "time does not advance" restriction**: each step's closed theorem takes it as an explicit hypothesis, so relaxing the restriction later changes this one definition (and the steps that use `update_timestamp`'s identity case).

Premises: none (definitions). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The per-step context without the IPC buffer** (module docstring): everything `RunCtx` says except the buffer's two fields. The thread that becomes current after a `Yield` has no IPC buffer, so the end of the run is a `RunCtx0`. -/
structure RunCtx0 (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (c sc cn : U64) (s : S) : Prop where
  inT : c ∈ T
  taddr : TcbAddr c
  cur : L.curW s = c
  nidle : L.idleW s ≠ c
  run : L.mem s (stA c) = sched.TS_RUNNING
  flags : L.mem s (core.num.U64.wrapping_add c 3456#u64) = 0#u64
  yld : L.mem s (yieldA c) = 0#u64
  scw : L.mem s (scA c) = sc
  inq : L.mem s (inqA c) = 0#u64
  cnode : capA st s (slotIdx c 0#u64) = .CNode cn 13#u64 51#u64 0#u64
  placed : NodePlaced st T s (L.cpu s)
  csc : L.cscW s = sc
  act : L.actionW s = 0#u64
  repr : L.mem s (L.nodeA s layout.node.REPROGRAM) = 0#u64
  tmin : L.mem s (L.nodeA s layout.node.TIMER_MIN) = 0#u64
  rhd : L.mem s (L.nodeA s layout.node.RELEASE_HEAD) = 0#u64

/-- **The per-step context** (module docstring): the fields of `RunCtx0` and the IPC buffer (the TCB's buffer word and slot 2). Kept a flat structure (same fields, same order, so every record literal and anonymous constructor stays valid);
`RunCtx.toRunCtx0` forgets the buffer, `RunCtx.mk0` adds it.
**To add a field to `RunCtx0`, edit this file only**: the field list of `RunCtx0`, of `RunCtx`, and the two records in `RunCtx.toRunCtx0` and `RunCtx.mk0` (the 16 shared fields are listed twice by design: a flat `RunCtx` keeps every record literal and goal order of the users unchanged). -/
structure RunCtx (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (c sc cn ib : U64) (s : S) : Prop where
  inT : c ∈ T
  taddr : TcbAddr c
  cur : L.curW s = c
  nidle : L.idleW s ≠ c
  run : L.mem s (stA c) = sched.TS_RUNNING
  flags : L.mem s (core.num.U64.wrapping_add c 3456#u64) = 0#u64
  yld : L.mem s (yieldA c) = 0#u64
  scw : L.mem s (scA c) = sc
  inq : L.mem s (inqA c) = 0#u64
  cnode : capA st s (slotIdx c 0#u64) = .CNode cn 13#u64 51#u64 0#u64
  ibv : ∃ iv : U64, L.mem s (core.num.U64.wrapping_add c 3512#u64) = iv ∧ iv &&& 4095#u64 = 0#u64
  ibcap : capA st s (slotIdx c 2#u64) = .Frame ib .Small 3#u64 false false false 0#u64 0#u64
  placed : NodePlaced st T s (L.cpu s)
  csc : L.cscW s = sc
  act : L.actionW s = 0#u64
  repr : L.mem s (L.nodeA s layout.node.REPROGRAM) = 0#u64
  tmin : L.mem s (L.nodeA s layout.node.TIMER_MIN) = 0#u64
  rhd : L.mem s (L.nodeA s layout.node.RELEASE_HEAD) = 0#u64

/-- **`RunCtx` forgets the IPC buffer.** -/
theorem RunCtx.toRunCtx0 {T : Set U64} {c sc cn ib : U64} {s : S} (R : RunCtx st T c sc cn ib s) : RunCtx0 st T c sc cn s :=
  { inT := R.inT, taddr := R.taddr, cur := R.cur, nidle := R.nidle, run := R.run, flags := R.flags, yld := R.yld, scw := R.scw,
    inq := R.inq, cnode := R.cnode, placed := R.placed, csc := R.csc, act := R.act, repr := R.repr, tmin := R.tmin, rhd := R.rhd }

/-- **`RunCtx0` and the IPC buffer make a `RunCtx`.** -/
theorem RunCtx.mk0 {T : Set U64} {c sc cn ib : U64} {s : S} (R : RunCtx0 st T c sc cn s)
    (hv : ∃ iv : U64, L.mem s (core.num.U64.wrapping_add c 3512#u64) = iv ∧ iv &&& 4095#u64 = 0#u64)
    (hc : capA st s (slotIdx c 2#u64) = .Frame ib .Small 3#u64 false false false 0#u64 0#u64) : RunCtx st T c sc cn ib s :=
  { inT := R.inT, taddr := R.taddr, cur := R.cur, nidle := R.nidle, run := R.run, flags := R.flags, yld := R.yld, scw := R.scw,
    inq := R.inq, cnode := R.cnode, ibv := hv, ibcap := hc, placed := R.placed, csc := R.csc, act := R.act, repr := R.repr,
    tmin := R.tmin, rhd := R.rhd }

/-- **A round-robin SchedContext with a ready head** (module docstring). -/
structure RRSc (st : machine.Store S) [L : LawfulStore st] (s : S) (sc now : U64) : Prop where
  per : L.rperiod s sc = 0#u64
  act : L.rmax s sc ≠ 0#u64
  ht : L.rhead s sc ≠ L.rtail s sc
  rdy : (L.refill s sc (L.rhead s sc)).time ≤ now

/-- **The arch clock reads the core's `CUR_TIME` word** (module docstring). -/
def ClockStill {A : Type _} (ar : machine.Arch A) (a : A) (s : S) : Prop :=
  ∃ a1, ar.now a = ok (L.mem s (L.nodeA s layout.node.CUR_TIME), a1)

end

end Fl4ProofsA64.P3

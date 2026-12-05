/-
P3 (aarch64, A64-P3-IPC gen 3): **the scheduler interface of the notification (and later endpoint) wake / block
paths**, `SchedOpsA` / `SchedHypsA` (x86 `P3/NtfnSched`'s `SchedHyps` and `P3/NtfnRecv`'s `RecvHyps`, ported and
split; the FL4 tails are the x86 text, extraction diffed).

This is a **subsystem-composition interface**, not a premise of the refinement and not a permanent `[J]`: the
notification proofs (`P3/NtfnWakeA`, `P3/NtfnBlockA`) are parametric in the relation `SR` of the other subsystems
(scheduler queues and action, scheduling contexts, endpoints, ...) and in the contracts below; the A64 scheduler
track proves them once (for `SR` := `JAtZA`'s `SchedRelA` / `SchedRestA` part) and discharges them for the
Notification, Endpoint, Reply and Timer leaves alike.

* `SchedHypsA st N T SR`: the laws of `SR` the notification code relies on:
  - `stable`: `SR` ignores what the notification code changes itself (FL4 words of `NWrite`; the spec's `ntfn_obj`
    and TCB state / user context, `NtfnStep`), when no thread is blocked (`Endp.NoBlockE`);
  - `notQueued`: a thread that is not runnable is in no ready queue and not in the release queue (l4v
    `valid_ready_qs`, `valid_release_q`);
  - `block`: blocking a thread in no queue, not the switch target and not idle keeps `SR` (only its state changes;
    gen 11, Architect 01:09Z: every other TCB keeps its state and reflects `inClassR` back, MCS `SchedSRA.block`).
* `SchedOpsA st ar N T SR`: each scheduler operation the paths call, with its relational contract and frame (FL4
  keeps `NtfnStateRel`'s footprint, `FootEq`; the spec keeps `KView`; `SR` after):
  - `scheduleTcb`: `sched::schedule_tcb t` against `set_thread_state_act t` (`stsAct`);
  - `wakeTail`: `rustWakeTail` (`maybe_donate_sched_context`, `is_schedulable` / `possible_switch_to`,
    `unblock_sporadic`) against `specWakeTail`;
  - `recvTail` / `completeTail`: the SC tails of `receive_signal` / `complete_signal` on an active notification;
  - `returnSc`: `maybe_return_sched_context` against `maybe_return_sc` after a block (`BlockStep`, `ActReady`);
  - (gen 5) `restartTail`: `notification::unblock_sporadic t` then `possible_switch_to t` (`rustRestartTailN`)
    against the spec's sporadic check then `possible_switch_to t` (`Endp.specRestartTail`), for a restarted TCB in no
    notification queue (`cancel_all_signals`);
  - (gen 5) `reschedule`: `reschedule_required` against `reschedule_required`.

* `SchedOpsEA st T E R Bf SR` (namespace `Endp`): the same for the endpoint paths, over `EpStateRel` (x86
  `P3/EpSched`'s `EpHyps`, plus the scheduler steps of `restart_thread_if_no_fault` / `cancel_badged_sends`):
  - `stable`: `SR` ignores the endpoint code's own writes (`EWrite`) and spec steps (`EpStep`) that block no thread
    (gen 5, `NoBlockE`; x86 `EpHyps.stable` with `ScInv.Inv.stable`'s side condition);
  - `scheduleTcb`: `schedule_tcb t` against `set_thread_state_act t`, keeping `EpStateRel`'s footprint;
  - `restartTail`: `endpoint::unblock_sporadic t` then `possible_switch_to t` against the spec's sporadic check
    then `possible_switch_to t`, for a restarted TCB in no endpoint queue (`rustRestartTail` / `specRestartTail`)
    on the current core (gen 7); (gen 12, ruling Q1) also for a TCB set `Running` (`Running ∨ Restart`);
  - `reschedule`: `reschedule_required` against `reschedule_required`;
  - (gen 6, ruling (a)) `rd`: a thread whose state and fault are in `inClassR` has `RelIfBound` (l4v
    `released_ipc_queues`; x86 `ScInv.Inv.rd`) — a law of `SR`, not a premise; the MCS line discharges it from
    `SchedSRA`. Used for the `Inactive → Restart` of a receiver after `reply_unlink` (`P3/EpCancelAllA`).
  - (gen 9) `notQueued`; (gen 12, ruling Q2) `block`: `SchedHypsA.block`'s shape on `EWrite` / `EpStep` (the sender
    of a call or faulted send set `Inactive`).
  - (gen 13, ruling Q1, Architect 02:21Z) `unblockSporadic`: `endpoint::unblock_sporadic t` of a TCB that is not
    runnable and in no scheduler queue against `if_sporadic_cur_sc_assert_refill_unblock_check` of its SC (one
    outcome; `receive_ipc`'s dequeued sender, still blocked on send); `switchTo`: `possible_switch_to t` of a TCB set
    `Running`, in no queue, on the current core, against `possible_switch_to` (`receive_ipc`'s non-call sender).
(gen 12, Architect 01:39Z) `SchedOpsA.recvTail` / `.completeTail` take `wakeTail`'s local-core preconditions
(`L.mem s (affA t) = L.cpu s`, `donLocal s n`).

Objects are named by `specPtr` (`P3/PtrA`). Also the spec-side lemmas of the wake / block paths
(`setThreadState_eq`, `tcbNtfnDequeue_eq`, `removeAll_map`). No named premise.

(gen 7, Architect 23:24Z) The unused `NoBlock` (and its helpers) is deleted (every step goes through `NoBlockE`).
**Local-core alignment with A64-P3-MCS** (ruling item 3; `Fl4SpecA64/Ext/MultiCore.lean` `McState.onCore`):
`SchedOpsA.restartTail`, `Endp.SchedOpsEA.restartTail` and `SchedOpsA.wakeTail` take `L.mem s (affA t) = L.cpu s`.
(gen 8, Architect ruling Q1) **The donation clause is a law pair**: `SchedOpsA` takes the predicate `donLocal : S →
U64 → Prop` (a structure parameter: a `Prop` structure cannot have a data field; MCS instantiates it as `fun s n => ∀
sc, L.mem s (ntfnScA n) = sc → sc ≠ 0#u64 → L.mem s (scCoreA sc) = L.cpu s`), `wakeTail` takes `donLocal s n`, and the
law `donLocalKeep` carries it between related states agreeing on the notification's SC word. `P3/NtfnWakeA` takes it
at entry and applies `donLocalKeep` once before `wakeTail` (the SC word kept: `NtfnStateRel.sc` at both ends and the
spec's `ntfnSc` kept on the way, `NScK`). No SC offset, SC placement or frame on `scheduleTcb` / `cancelIpc`.
(gen 7, superseded) **Stop-first (not added): `wakeTail`'s donation clause** (`t.sc = 0 → n.sc ≠ 0 → sc.cpu = L.cpu s`, so `donate`'s
`migrate_tcb` takes its no-op branch, smp.rs 14–15): the wake paths (`P3/NtfnWakeA`) reach `wakeTail` after
`scheduleTcb` (and, for a bound receiver, `cancelIpc`), whose contracts say nothing of the SC's `CORE` word or the
TCB's `SC` word, and no IPC placement keeps the SC's `CORE` word off the notification / TCB words written on the way;
`SR` does not determine the `CORE` word (no spec counterpart, `ScRelA`), so no law can carry it. Threading it needs
a frame on those contracts (for `scheduleTcb`, MCS's `schedule_tcb_refinesA` already gives `WritesIn` of the action
word) and an SC placement hypothesis: a ruling. The endpoint / notification writes never touch an `AFFINITY` word, but the scheduler steps between the
restarts of a queue (`scheduleTcb`, `restartTail`, `reschedule`) are contracts that say nothing of it; both interfaces
therefore gain the law **`coreKeep`** (`CoreKeep`: two states related by `SR` have the same current core and the same
affinity words; for the MCS line's `SR` = `∃ Q', SchedSRA st {Z with Q := Q'} m`, with `m` fixed, this is
`SchedRelNoStA.core` / `.aff`), which carries the queue-wide local-core facts of the cancel lemmas across them.
-/
import Fl4ProofsA64.P3.NtfnRecvA
import Fl4ProofsA64.P3.EpQueueA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-! ## The tails -/

section Defs
variable {S A : Type} (st : machine.Store S) (ar : machine.Arch A)

/-- FL4's scheduler tail of a wake-up (notification.rs `send_signal`, after
the badge is written). -/
def rustWakeTail (s : S) (a : A) (t : obj.Tcb) (n : U64) : Result (S × A) := do
  let (s4, a2) ← notification.maybe_donate_sched_context st ar s a t n
  let b1 ← sched.is_schedulable st s4 t
  let s5 ← if b1 then sched.possible_switch_to st s4 t else ok s4
  let s6 ← notification.unblock_sporadic st s5 t
  ok (s6, a2)

/-- FL4's wake-up of `t` by `n` with `badge`, after the dequeue / cancel. -/
def rustWake (s : S) (a : A) (t : obj.Tcb) (n badge : U64) : Result (S × A) := do
  let s2 ← sched.set_thread_state st s t sched.TS_RUNNING
  let s3 ← obj.Tcb.set_reg st t s2 layout.reg.BADGE badge
  rustWakeTail st ar s3 a t n

end Defs

section SpecDefs
open Fl4SpecA64 Fl4Spec

/-- The spec's scheduler tail of a wake-up (Ipc_A `send_signal`,
`update_waiting_ntfn`, after `as_user … setRegister`). -/
def specWakeTail (t n : ObjRef) : SMonad Unit Unit := do
  maybeDonateSc t n
  let sched ← NonDet.gets (schedulable t)
  NonDet.when sched <| possibleSwitchTo t
  let scopt ← getTcbObjRef Tcb.tcbSchedContext t
  ifSporadicCurScTestRefillUnblockCheck scopt

/-- The spec's wake-up of `t` by `n` with `badge`. -/
def specWake (t n : ObjRef) (badge : Badge) : SMonad Unit Unit := do
  setThreadState t .running
  asUser t <| setRegister badge_register badge
  specWakeTail t n

/-- A scheduling context whose head refill is ready and sufficient (l4v
`released_sc`). -/
def released (σ : State Unit) (y : SchedContext) : Prop :=
  refillReady σ.curTime (refillHd y) = true ∧ refillSufficient 0 (refillHd y) = true

/-- The thread states whose bound SC is kept released (l4v `valid_ready_qs`,
`valid_sched_action`, `released_ipc_queues`: the notification- and
endpoint-blocked states). -/
def inClass (ts : ThreadState) : Prop := runnable ts = true ∨ (∃ n, ts = .blockedOnNotification n) ∨
  (∃ e d, ts = .blockedOnSend e d) ∨ (∃ e r d, ts = .blockedOnReceive e r d)

/-- **The states and faults whose bound SC is kept released**: `inClass`
but for a sender with a timeout fault (l4v `released_ipc_queues`: a thread
blocked on send needs `valid_sender_sc_tcb_at`, a released SC if bound, or a
timeout fault and an active SC; the active SC of a blocked thread is
`BlockedScActive`). A thread that `handle_timeout` blocks on its timeout
handler's endpoint is such a sender: its SC was not released. -/
def inClassR (ts : ThreadState) (f : Option Fault) : Prop :=
  runnable ts = true ∨ (∃ n, ts = .blockedOnNotification n) ∨
    (∃ e d, ts = .blockedOnSend e d ∧ ∀ b, f ≠ some (.timeout b)) ∨ (∃ e r d, ts = .blockedOnReceive e r d)

theorem inClassR.cls {ts : ThreadState} {f : Option Fault} (h : inClassR ts f) : inClass ts := by
  rcases h with h | h | ⟨e, d, h, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨e, d, h⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `inClassR` from `inClass` and no timeout fault when blocked on send. -/
theorem inClassR_of {ts : ThreadState} {f : Option Fault} (h : inClass ts)
    (hs : ∀ e d, ts = .blockedOnSend e d → ∀ b, f ≠ some (.timeout b)) : inClassR ts f := by
  rcases h with h | h | ⟨e, d, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨e, d, h, hs e d h⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `inClassR` of a state of `inClass` not blocked on send. -/
theorem inClassR_ns {ts : ThreadState} {f : Option Fault} (h : inClass ts) (hs : ∀ e d, ts ≠ .blockedOnSend e d) :
    inClassR ts f :=
  inClassR_of h fun e d e' => absurd e' (hs e d)

/-- `inClassR` of a state of `inClass` without a timeout fault. -/
theorem inClassR_nf {ts : ThreadState} {f : Option Fault} (h : inClass ts) (hf : ∀ b, f ≠ some (.timeout b)) :
    inClassR ts f :=
  inClassR_of h fun _ _ _ => hf

/-- **Not a sender with a timeout fault** (the exemption of `inClassR`;
l4v `valid_sender_sc_tcb_at`'s `is_timeout_fault`). -/
def NotTmoS (x : Tcb) : Prop := ∀ e d b, x.tcbState = .blockedOnSend e d → x.tcbFault ≠ some (.timeout b)

theorem inClassR_of_not {x : Tcb} (h : inClass x.tcbState) (hn : NotTmoS x) : inClassR x.tcbState x.tcbFault :=
  inClassR_of h fun e d hs b => hn e d b hs

theorem inClassR.notTmoS {x : Tcb} (h : inClassR x.tcbState x.tcbFault) : NotTmoS x := by
  intro e d b hs hf
  rcases h with h | ⟨n, h⟩ | ⟨e', d', h, h'⟩ | ⟨e', r, d', h⟩ <;> rw [hs] at h
  · cases h
  · cases h
  · exact h' b hf
  · cases h

theorem NotTmoS.of_fault {x : Tcb} (h : x.tcbFault = none) : NotTmoS x := fun _ _ _ _ e => by rw [h] at e; cases e

theorem NotTmoS.of_ns {x : Tcb} (h : ∀ e d, x.tcbState ≠ .blockedOnSend e d) : NotTmoS x :=
  fun e d _ hs => absurd hs (h e d)

/-- `inClassR` only reads the state, and the fault of a sender. -/
theorem inClassR.congr {ts ts' : ThreadState} {f f' : Option Fault} (h : inClassR ts f) (hs : ts' = ts)
    (hf : (∃ e d, ts = .blockedOnSend e d) → f' = f) : inClassR ts' f' := by
  subst hs
  rcases h with h | h | ⟨e, d, h, h'⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨e, d, h, by rw [hf ⟨e, d, h⟩]; exact h'⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Blocked on no notification and no endpoint (the blocked states of
`inClass`). -/
def NotIpcBlk (ts : ThreadState) : Prop :=
  (∀ q, ts ≠ .blockedOnNotification q) ∧ (∀ e d, ts ≠ .blockedOnSend e d) ∧ (∀ e r d, ts ≠ .blockedOnReceive e r d)

/-- A state of `inClass` blocked on nothing is runnable. -/
theorem inClass_runnable {ts : ThreadState} (h : inClass ts) (hn : NotIpcBlk ts) : runnable ts = true := by
  rcases h with h | ⟨q, rfl⟩ | ⟨e, d, rfl⟩ | ⟨e, r, d, rfl⟩
  · exact h
  · exact absurd rfl (hn.1 q)
  · exact absurd rfl (hn.2.1 e d)
  · exact absurd rfl (hn.2.2 e r d)

/-- The idle state is blocked on nothing. -/
theorem NotIpcBlk.idle : NotIpcBlk .idleThreadState := by
  refine ⟨fun q e => ?_, fun e d h => ?_, fun e r d h => ?_⟩
  · cases e
  · cases h
  · cases h

/-- A runnable state is blocked on nothing. -/
theorem NotIpcBlk.of_runnable {ts : ThreadState} (h : runnable ts = true) : NotIpcBlk ts :=
  ⟨fun q e => (by rw [e] at h; cases h), fun e d h' => (by rw [h'] at h; cases h),
    fun e r d h' => (by rw [h'] at h; cases h)⟩

/-- The TCB at `p` has a released SC if bound to an active one and not in
the release queue. -/
def RelIfBound (σ : State Unit) (p : ObjRef) : Prop :=
  ∀ x scp y n, σ.kheap p = some (.tcb x) → x.tcbSchedContext = some scp →
    σ.kheap scp = some (.schedContext y n) → scActive y = true → p ∉ σ.releaseQueue → released σ y

/-- (gen 5, Architect ruling Q1) **An endpoint step that blocks no thread**: each TCB keeps its state (and stays out
of `inClassR` if it was out), or becomes runnable from a non-idle state of `inClassR` or with a released SC, or
becomes `Inactive` from a non-runnable non-idle state (`restart_thread_if_no_fault` of a faulted thread,
`reply_unlink_tcb`, `blocked_cancel_ipc`, `cancel_signal`, `reply_remove_tcb`); mirrors x86 `ScInv.Inv.stable`. (gen 6, ruling (b): defined here, before `SchedHypsA`, whose `stable` takes it too.) -/
def _root_.Fl4ProofsA64.P3.Endp.NoBlockE (σ σ' : State Unit) : Prop :=
  ∀ p x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) →
    (y.tcbState = x.tcbState ∧ (inClassR y.tcbState y.tcbFault → inClassR x.tcbState x.tcbFault)) ∨
    (runnable y.tcbState = true ∧ x.tcbState ≠ .idleThreadState ∧
      (inClassR x.tcbState x.tcbFault ∨ RelIfBound σ p)) ∨
    (y.tcbState = .inactive ∧ runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState)

/-- The thread is in no ready queue and not in the release queue (l4v
`not_queued`, `not_in_release_q`). -/
def NotQueued (σ : State Unit) (t : ObjRef) : Prop :=
  (∀ d p, t ∉ σ.readyQueues d p) ∧ t ∉ σ.releaseQueue

end SpecDefs

section Defs
variable {S A : Type} (st : machine.Store S) (ar : machine.Arch A)

/-- FL4's tail of a receive on an active notification (after the
notification is made idle). -/
def rustRecvTail (s : S) (a : A) (t : obj.Tcb) (n : U64) : Result (S × A) := do
  let (s3, a1) ← notification.maybe_donate_sched_context st ar s a t n
  let i ← obj.Tcb.sc st t s3
  let s4 ← sched.cur_sc st s3
  let b1 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc i s4
  if b1
  then
    let b2 ← sporadic.sc_sporadic st s3 i
    if b2
    then
      let s5 ← sporadic.unblock_check st s3 i
      ok (s5, a1)
    else ok (s3, a1)
  else ok (s3, a1)

/-- (gen 5) FL4's restart tail of a notification waiter (notification.rs `cancel_all_signals`' loop, after the state
word): the sporadic unblock, then the switch. -/
def rustRestartTailN (s : S) (t : obj.Tcb) : Result S := do
  let s2 ← notification.unblock_sporadic st s t
  sched.possible_switch_to st s2 t

/-- FL4's tail of `complete_signal`. -/
def rustCompleteTail (s : S) (a : A) (t : obj.Tcb) (n : U64) : Result (S × A) := do
  let (s3, a1) ← notification.maybe_donate_sched_context st ar s a t n
  let i1 ← obj.Tcb.sc st t s3
  let b2 ← sporadic.sc_sporadic st s3 i1
  if b2
  then
    let i2 ← obj.Ntfn.sc st n s3
    if i1 = i2
    then
      let s4 ← sched.cur_sc st s3
      let b3 ← core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc i1 s4
      if b3
      then
        let s5 ← sporadic.unblock_check st s3 i1
        ok (s5, a1)
      else ok (s3, a1)
    else ok (s3, a1)
  else ok (s3, a1)

end Defs

section SpecDefs
open Fl4SpecA64 Fl4Spec

/-- The spec's restart after `set_thread_state t Restart` (IpcCancel_A `restart_thread_if_no_fault`,
`remove_and_restart_ntfn_queued_thread`; gen 5: defined here, used by `SchedOpsA.restartTail` too). -/
def _root_.Fl4ProofsA64.P3.Endp.specRestartTail (t : ObjRef) : SMonad Unit Unit := do
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext t
  ifSporadicCurScAssertRefillUnblockCheck scOpt
  possibleSwitchTo t

/-- The spec's tail of `complete_signal`. -/
def specCompleteTail (tptr ntfnptr : ObjRef) : SMonad Unit Unit := do
  maybeDonateSc tptr ntfnptr
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext tptr
  NonDet.maybeM (fun scp => do
      let sc ← getSchedContext scp
      NonDet.when sc.scSporadic <| do
        let ntfnScp ← getNtfnObjRef Notification.ntfnSc ntfnptr
        let curScPtr ← NonDet.gets fun s : State Unit => s.curSc
        NonDet.when (scOpt = ntfnScp ∧ scp ≠ curScPtr) <| refillUnblockCheck scp)
    scOpt

/-- Hypothesis (l4v `valid_sched_action`, refill part): a schedulable
switch-to candidate has an SC whose head refill is sufficient and ready. -/
def ActReady (σ : State Unit) : Prop :=
  ∀ t, σ.schedulerAction = .switchThread t → schedulable t σ = true →
    ∃ x scp, σ.kheap t = some (.tcb x) ∧ x.tcbSchedContext = some scp ∧
      getScRefillSufficient (Z := Unit) scp 0 σ = ({(true, σ)}, False) ∧
      getScRefillReady (Z := Unit) scp σ = ({(true, σ)}, False)

/-- What blocking thread `t` on notification `n` changes (NtfnBlock.lean): the
TCB's state (to one that is not runnable), the notification, possibly the
scheduler action (to choose-new). -/
def BlockStep (σ σ' : State Unit) (t n : ObjRef) : Prop :=
  (σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread) ∧
  σ'.curTime = σ.curTime ∧ σ'.releaseQueue = σ.releaseQueue ∧
  (∀ p, p ≠ t → p ≠ n → σ'.kheap p = σ.kheap p) ∧
  (∃ x y, σ.kheap n = some (.notification x) ∧ σ'.kheap n = some (.notification y)) ∧
  (∃ x y, σ.kheap t = some (.tcb x) ∧ σ'.kheap t = some (.tcb y) ∧
    y.tcbSchedContext = x.tcbSchedContext ∧ runnable y.tcbState = false)

end SpecDefs

/-! ## The interface -/

section Hyps
variable {S A : Type} (st : machine.Store S) (ar : machine.Arch A) [L : LawfulStore st]

/-- (gen 7) **`SR`-related states agree on the current core and the threads' affinity words** (the law `coreKeep`
of `SchedOpsA` / `Endp.SchedOpsEA`; MCS: `SchedRelNoStA.core` / `.aff` at a fixed `McState`). -/
def CoreKeep (T : Set U64) (s s' : S) : Prop :=
  L.cpu s' = L.cpu s ∧ ∀ u ∈ T, L.mem s' (affA u) = L.mem s (affA u)

variable {st} in
/-- (gen 7) A thread on the current core stays there across `CoreKeep`. -/
theorem CoreKeep.onCore {T : Set U64} {s s' : S} (h : CoreKeep st T s s') {t : U64} (ht : t ∈ T)
    (hon : L.mem s (affA t) = L.cpu s) : L.mem s' (affA t) = L.cpu s' := by
  rw [h.2 t ht, h.1, hon]

/-- `c` (FL4, from `s`) refines `m` (spec, from `σ`): the spec does not fail, FL4's outcome is matched by one of
the spec's, FL4 keeps the footprint, the spec keeps `KView`, and `SR` holds after (x86 `TailRef`). -/
def TailRef (N T : Set U64) (SR : S → Fl4SpecA64.State Unit → Prop) {α : Type} (fst : α → S) (s : S)
    (σ : Fl4SpecA64.State Unit) (c : Result α) (m : Fl4SpecA64.SMonad Unit Unit) : Prop :=
  c ⦃ r => ¬ (m σ).2 ∧ ∃ σ', ((), σ') ∈ (m σ).1 ∧ FootEq N T (L.mem s) (L.mem (fst r)) ∧ KView σ σ' ∧
    SR (fst r) σ' ⦄

/-- **The laws of the other subsystems' relation `SR`** that the notification paths rely on (x86 `SchedHyps`'
`stable` / `notQueued` / `block`; subsystem-composition interface, see the module docstring). -/
structure SchedHypsA (N T : Set U64) (SR : S → Fl4SpecA64.State Unit → Prop) : Prop where
  /-- `SR` ignores the notification code's own writes and spec steps that block no thread (gen 6, ruling (b): the
  three-branch `NoBlockE`, as `Endp.SchedOpsEA.stable`). -/
  stable : ∀ s s' σ σ', SR s σ → WritesIn st s s' (NWrite N T) → NtfnStep σ σ' → Endp.NoBlockE σ σ' → SR s' σ'
  /-- A thread that is not runnable is in no queue (l4v `valid_ready_qs`, `valid_release_q`). -/
  notQueued : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), SR s σ → σ.kheap (specPtr t) = some (.tcb x) →
    Fl4SpecA64.runnable x.tcbState = false → NotQueued σ (specPtr t)
  /-- Blocking a thread in no queue, not the switch target and not idle: only its TCB's state changes. (gen 11,
  Architect 01:09Z, MCS `SchedSRA.block`) Every other TCB keeps its state and reflects `inClassR` back (its fault
  word may change only without entering `inClassR`). -/
  block : ∀ s s' σ σ' (t : U64), SR s σ → NotQueued σ (specPtr t) → RelIfBound σ (specPtr t) →
    (∀ u, σ.schedulerAction = .switchThread u → u ≠ (specPtr t)) → (specPtr t) ≠ σ.idleThread →
    WritesIn st s s' (NWrite N T) → NtfnStep σ σ' →
    (∀ p x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) → p ≠ (specPtr t) →
      y.tcbState = x.tcbState ∧ (inClassR y.tcbState y.tcbFault → inClassR x.tcbState x.tcbFault)) →
    SR s' σ'

/-- **The scheduler operations of the notification wake / block paths, each with its relational contract and
frame** (x86 `SchedHyps`' `scheduleTcb` / `wakeTail` and `RecvHyps`; subsystem-composition
interface, see the module docstring). -/
structure SchedOpsA (N T : Set U64) (SR : S → Fl4SpecA64.State Unit → Prop) (donLocal : S → U64 → Prop) : Prop where
  /-- `sched::schedule_tcb t` refines `set_thread_state_act t`. -/
  scheduleTcb : ∀ s σ (t : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
    sched.schedule_tcb st s t ⦃ s' => FootEq N T (L.mem s) (L.mem s') ∧ SR s' (stsAct σ (specPtr t)) ⦄
  /-- The scheduler tail of a wake-up (`maybe_donate_sched_context`, `possible_switch_to`, the sporadic unblock).
  (gen 7, ruling item 3) For a thread on the current core; (gen 8, ruling Q1) with the notification's donation
  clause `donLocal s n` (MCS: its SC, if any, on the current core). -/
  wakeTail : ∀ s (a : A) σ (t n : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
    n ∈ N → σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running → NotQueued σ (specPtr t) →
    L.mem s (affA t) = L.cpu s → donLocal s n →
    TailRef st N T SR Prod.fst s σ (rustWakeTail st ar s a t n) (specWakeTail (specPtr t) (specPtr n))
  /-- The SC tail of `receive_signal` on an active notification. (gen 12, Architect 01:39Z) With `wakeTail`'s
  local-core preconditions: the thread on the current core and the donation clause `donLocal s n`. -/
  recvTail : ∀ s (a : A) σ (t n : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T → n ∈ N →
    NotQueued σ (specPtr t) → (∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) →
    L.mem s (affA t) = L.cpu s → donLocal s n →
    TailRef st N T SR Prod.fst s σ (rustRecvTail st ar s a t n) (specRecvTail (specPtr t) (specPtr n))
  /-- The SC tail of `complete_signal` on an active notification. (gen 12, Architect 01:39Z) With `wakeTail`'s
  local-core preconditions, as `recvTail`. -/
  completeTail : ∀ s (a : A) σ (t n : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T → n ∈ N →
    NotQueued σ (specPtr t) → (∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) →
    L.mem s (affA t) = L.cpu s → donLocal s n →
    TailRef st N T SR Prod.fst s σ (rustCompleteTail st ar s a t n) (specCompleteTail (specPtr t) (specPtr n))
  /-- `maybe_return_sched_context` after blocking `t` on `n`. -/
  returnSc : ∀ s σ0 σ (t n : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T → n ∈ N →
    ActReady σ0 → BlockStep σ0 σ (specPtr t) (specPtr n) → (specPtr t) ≠ σ.idleThread →
    TailRef st N T SR id s σ (notification.maybe_return_sched_context st s n t)
      (Fl4SpecA64.maybeReturnSc (specPtr n) (specPtr t))
  /-- (gen 5, ruling Q4a) The sporadic unblock and the switch of a TCB restarted out of a notification queue
  (`cancel_all_signals`' per-waiter tail; the twin of `Endp.SchedOpsEA.restartTail`). `KView` keeps every TCB's
  state, so the other TCBs' states (`KeepO`) too. -/
  restartTail : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .restart →
    (∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → specPtr t ∉ z.ntfnObj.ntfnQueue) →
    L.mem s (affA t) = L.cpu s → NotQueued σ (specPtr t) →
    TailRef st N T SR id s σ (rustRestartTailN st s t) (Endp.specRestartTail (specPtr t))
  /-- (gen 5, ruling Q4a) `sched::reschedule_required` refines `reschedule_required`. -/
  reschedule : ∀ s σ, NtfnStateRel N T (L.mem s) σ → SR s σ →
    TailRef st N T SR id s σ (sched.reschedule_required st s) Fl4SpecA64.rescheduleRequired
  /-- (gen 7) `SR`-related states agree on the current core and the affinity words (`CoreKeep`). -/
  coreKeep : ∀ s s' σ σ', SR s σ → SR s' σ' → CoreKeep st T s s'
  /-- (gen 8, ruling Q1) The donation clause is kept between related states that agree on the notification's SC
  word (`nScA n`, the P1 `ntfnScA n` by `rfl`); MCS: `donLocal s n := ∀ sc, L.mem s (ntfnScA n) = sc → sc ≠ 0#u64 →
  L.mem s (scCoreA sc) = L.cpu s`, kept by `SR` (the SC's `CORE` word and the current core). -/
  donLocalKeep : ∀ s s' σ σ' (n : U64), n ∈ N → NtfnStateRel N T (L.mem s) σ → NtfnStateRel N T (L.mem s') σ' →
    SR s σ → SR s' σ' → L.mem s' (nScA n) = L.mem s (nScA n) → donLocal s n → donLocal s' n

end Hyps

/-! ## The spec side -/

/-! ## The spec side -/

section Spec
open Fl4SpecA64 Fl4Spec
variable {Z : Type}

theorem assert_true {P : Prop} (h : P) (σ : State Z) : NonDet.assert P σ = ({((), σ)}, False) := by
  simp [NonDet.assert, h]

theorem stsAct_kheap (σ : State Z) (t : ObjRef) : (stsAct σ t).kheap = σ.kheap := by
  unfold stsAct; split_ifs <;> rfl

theorem stsAct_readyQueues (σ : State Z) (t : ObjRef) : (stsAct σ t).readyQueues = σ.readyQueues := by
  unfold stsAct; split_ifs <;> rfl

theorem stsAct_releaseQueue (σ : State Z) (t : ObjRef) : (stsAct σ t).releaseQueue = σ.releaseQueue := by
  unfold stsAct; split_ifs <;> rfl

theorem stsAct_curTime (σ : State Z) (t : ObjRef) : (stsAct σ t).curTime = σ.curTime := by
  unfold stsAct; split_ifs <;> rfl

/-- (gen 9) `NotQueued` across `set_thread_state` (`stsAct` of a TCB write keeps both queues). -/
theorem NotQueued.sts {σ : State Unit} {t : ObjRef} (h : NotQueued σ t) (p : ObjRef) (o : KernelObject) (u : ObjRef) :
    NotQueued (stsAct (updK σ p o) u) t := by
  unfold NotQueued
  rw [stsAct_readyQueues, stsAct_releaseQueue]
  exact h

theorem stsAct_idleThread (σ : State Z) (t : ObjRef) : (stsAct σ t).idleThread = σ.idleThread := by
  unfold stsAct; split_ifs <;> rfl

theorem stsAct_sa (σ : State Z) (t : ObjRef) :
    (stsAct σ t).schedulerAction = σ.schedulerAction ∨ (stsAct σ t).schedulerAction = .chooseNewThread := by
  unfold stsAct; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem KView.stsAct (σ : State Z) (t : ObjRef) : KView σ (stsAct σ t) := by
  refine ⟨fun p x h => ?_, fun p x h => ⟨x, ?_, rfl, rfl, rfl⟩⟩ <;> rw [stsAct_kheap] <;> exact h

theorem setThreadState_eq {σ : State Z} {p : ObjRef} {x : Tcb} (ts : ThreadState)
    (hk : σ.kheap p = some (.tcb x)) :
    setThreadState (Z := Z) p ts σ = ({((), stsAct (updK σ p (.tcb { x with tcbState := ts })) p)}, False) := by
  unfold setThreadState
  rw [nd_bind_one (threadSet_eq _ hk)]
  exact setThreadStateAct_eq _ _

/-- `removeAll` through an injective naming (stated for any `f`, so the kernel never unfolds `specPtr`). -/
theorem removeAll_map_inj {f : U64 → ObjRef} (hf : ∀ a b, f a = f b → a = b) {xs : List U64} (h : xs.Nodup)
    (d : U64) : removeAll (f d) (xs.map f) = (xs.erase d).map f := by
  unfold removeAll
  rw [h.erase_eq_filter, List.filter_map]
  congr 1
  apply List.filter_congr
  intro y _
  simp only [Function.comp, ne_eq, decide_not]
  by_cases e : y = d
  · subst e; simp
  · have hne : f d ≠ f y := fun h' => e (hf _ _ h').symm
    simp [e, hne]

theorem removeAll_map {xs : List U64} (h : xs.Nodup) (d : U64) :
    removeAll (specPtr d) (xs.map specPtr) = (xs.erase d).map specPtr :=
  removeAll_map_inj (fun _ _ e => specPtr_inj e) h d

/-- `tcb_ntfn_dequeue` of a member. -/
theorem tcbNtfnDequeue_eq {σ : State Z} {p t : ObjRef} {x : Notification}
    (hk : σ.kheap p = some (.notification x)) (ht : t ∈ ntfnQueueOf x) :
    tcbNtfnDequeue (Z := Z) t p σ = ({((), updK σ p (.notification (ntfnObjUpdate (fun _ =>
      match removeAll t (ntfnQueueOf x) with
      | [] => Ntfn.idleNtfn
      | _ => Ntfn.waitingNtfn (removeAll t (ntfnQueueOf x))) x)))}, False) := by
  unfold tcbNtfnDequeue
  rw [nd_bind_one (getNotification_eq hk), nd_pure_bind', nd_bind_one (assert_true ht σ), nd_pure_bind',
    nd_pure_bind']
  exact setNotification_eq _ hk

/-! `updK` forms of the step / no-block facts: at a state `σ` that is itself an `updK` / `stsAct` term, these keep
the kernel's defeq check syntactic (the record-update forms make it unfold `stsAct`'s condition, which names
`specPtr`, and recurse). -/

theorem NtfnStep.tcbK {σ : State Unit} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (y : Tcb)
    (hy : y = { x with tcbState := y.tcbState, tcbArch := y.tcbArch }) : NtfnStep σ (updK σ p (.tcb y)) := by
  have h := NtfnStep.tcb hk y.tcbState y.tcbArch
  rw [← hy] at h
  exact h

theorem NtfnStep.ntfnK {σ : State Unit} {p : ObjRef} {x y : Notification} (hk : σ.kheap p = some (.notification x))
    (h1 : y.ntfnBoundTcb = x.ntfnBoundTcb) (h2 : y.ntfnSc = x.ntfnSc) : NtfnStep σ (updK σ p (.notification y)) :=
  NtfnStep.ntfn hk h1 h2

theorem tsCode_six' {ts : ThreadState} (h : tsCode ts = 6) : ∃ m, ts = .blockedOnNotification m := by
  rcases ts with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [tsCode] at h ⊢

end Spec


end

end Fl4ProofsA64.P3.Notif

/-! ## The endpoint side -/

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section Defs
variable {S : Type} (st : machine.Store S)

/-- FL4's restart after the state word (endpoint.rs `restart_thread_if_no_fault`, no fault): the sporadic unblock,
then the switch. -/
def rustRestartTail (s : S) (t : obj.Tcb) : Result S := do
  let s2 ← endpoint.unblock_sporadic st s t
  sched.possible_switch_to st s2 t

end Defs

section SpecDefs
open Fl4SpecA64 Fl4Spec

/-- `NoBlockE` of a step that keeps every TCB's state and fault. -/
theorem NoBlockE.of {σ σ' : State Unit}
    (h : ∀ p x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) →
      y.tcbState = x.tcbState ∧ y.tcbFault = x.tcbFault) : NoBlockE σ σ' := fun p x y h1 h2 =>
  Or.inl ⟨(h p x y h1 h2).1, fun hc => hc.congr (h p x y h1 h2).1.symm fun _ => (h p x y h1 h2).2.symm⟩

/-- `NoBlockE` of a step that changes the TCB at `p` only (among TCBs), by one of the three branches. -/
theorem NoBlockE.only {σ σ' : State Unit} {p : ObjRef} {x y : Tcb} (hk : σ.kheap p = some (.tcb x))
    (hk' : σ'.kheap p = some (.tcb y))
    (ho : ∀ q, q ≠ p → ∀ x' y', σ.kheap q = some (.tcb x') → σ'.kheap q = some (.tcb y') → y' = x')
    (h : (y.tcbState = x.tcbState ∧ (inClassR y.tcbState y.tcbFault → inClassR x.tcbState x.tcbFault)) ∨
      (runnable y.tcbState = true ∧ x.tcbState ≠ .idleThreadState ∧
        (inClassR x.tcbState x.tcbFault ∨ RelIfBound σ p)) ∨
      (y.tcbState = .inactive ∧ runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState)) :
    NoBlockE σ σ' := by
  intro q x' y' h1 h2
  by_cases e : q = p
  · subst e
    rw [hk] at h1; rw [hk'] at h2
    injection h1 with h1; injection h1 with h1
    injection h2 with h2; injection h2 with h2
    subst h1; subst h2; exact h
  · have := ho q e x' y' h1 h2
    subst this
    exact Or.inl ⟨rfl, id⟩

/-- `NoBlockE` of writing the TCB at `p`. -/
theorem NoBlockE.updT {σ : State Unit} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (y : Tcb)
    (h : (y.tcbState = x.tcbState ∧ (inClassR y.tcbState y.tcbFault → inClassR x.tcbState x.tcbFault)) ∨
      (runnable y.tcbState = true ∧ x.tcbState ≠ .idleThreadState ∧
        (inClassR x.tcbState x.tcbFault ∨ RelIfBound σ p)) ∨
      (y.tcbState = .inactive ∧ runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState)) :
    NoBlockE σ (updK σ p (.tcb y)) := by
  refine NoBlockE.only hk (by rw [updK_kheap, Function.update_self]) (fun q hq x' y' h1 h2 => ?_) h
  rw [updK_kheap, Function.update_of_ne hq, h1] at h2
  injection h2 with h2; injection h2 with h2
  exact h2.symm

/-- `NoBlockE` of writing a non-TCB object. -/
theorem NoBlockE.updO (σ : State Unit) (p : ObjRef) {o' : KernelObject} (ho' : ∀ x, o' ≠ .tcb x) :
    NoBlockE σ (updK σ p o') := by
  refine NoBlockE.of fun q x y h1 h2 => ?_
  by_cases e : q = p
  · subst e; rw [updK_kheap, Function.update_self] at h2
    injection h2 with h2; exact absurd h2 (ho' y)
  · rw [updK_kheap, Function.update_of_ne e, h1] at h2
    injection h2 with h2; injection h2 with h2
    subst h2; exact ⟨rfl, rfl⟩

/-- (gen 6) `NoBlockE` of writing a notification. -/
theorem NoBlockE.ntfnK (σ : State Unit) (p : ObjRef) (y : Notification) : NoBlockE σ (updK σ p (.notification y)) :=
  NoBlockE.updO σ p fun _ h => by cases h

/-- (gen 6) `NoBlockE` of writing a TCB's user context only (state and fault kept). -/
theorem NoBlockE.tcbK {σ : State Unit} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (y : Tcb)
    (hy : y = { x with tcbState := y.tcbState, tcbArch := y.tcbArch }) (h : y.tcbState = x.tcbState) :
    NoBlockE σ (updK σ p (.tcb y)) :=
  NoBlockE.updT hk y (Or.inl ⟨h, fun hc => hc.congr h.symm fun _ => by rw [hy]⟩)

/-- (gen 6) `NoBlockE` of `receive_signal`'s prefix (the badge register, then the notification). -/
theorem NoBlockE.recvPrefix {σ : State Unit} {t n : ObjRef} {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt))
    (hnt : n ≠ t) (r : Register) (v : Word) (y : Notification) :
    NoBlockE σ (updK (updK σ t (.tcb (setReg xt r v))) n (.notification y)) := by
  refine NoBlockE.of fun q x z h1 h2 => ?_
  simp only [updK_kheap, Function.update_apply] at h2
  by_cases e : q = n
  · simp [e] at h2
  · by_cases e2 : q = t
    · subst e2; rw [hkt] at h1; cases h1; simp only [e, ↓reduceIte] at h2; cases h2; exact ⟨rfl, rfl⟩
    · simp only [e, e2, ↓reduceIte] at h2; rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩

/-- A state of `inClass` that is not runnable is not idle. -/
theorem _root_.Fl4ProofsA64.P3.Notif.inClass.ne_idle {ts : ThreadState} (h : inClass ts) (hr : runnable ts = false) : ts ≠ .idleThreadState := by
  rintro rfl
  rcases h with h | ⟨n, h⟩ | ⟨e, d, h⟩ | ⟨e, r, d, h⟩
  · simp [runnable] at h
  all_goals cases h

end SpecDefs

section Hyps
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- `c` (FL4, from `s`) refines `m` (spec, from `σ`) on the endpoint side: the spec does not fail, FL4's outcome is
matched by one of the spec's, FL4 keeps `EpStateRel`'s footprint, the spec keeps its `KView`, and `SR` holds. -/
def TailRefE (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop) (s : S)
    (σ : Fl4SpecA64.State Unit) (c : Result S) (m : Fl4SpecA64.SMonad Unit Unit) : Prop :=
  c ⦃ s' => ¬ (m σ).2 ∧ ∃ σ', ((), σ') ∈ (m σ).1 ∧ FootEq T E R Bf (L.mem s) (L.mem s') ∧ KView σ σ' ∧ SR s' σ' ⦄

/-- **The scheduler interface of the endpoint paths** (subsystem-composition interface, see the module docstring;
x86 `EpHyps` plus the restart / reschedule steps). -/
structure SchedOpsEA (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop) :
    Prop where
  /-- `SR` ignores the endpoint code's own writes and spec steps that block no thread (gen 5: `NoBlockE`). -/
  stable : ∀ s s' σ σ', SR s σ → WritesIn st s s' (EWrite T E R Bf) → EpStep σ σ' → NoBlockE σ σ' → SR s' σ'
  /-- `sched::schedule_tcb t` refines `set_thread_state_act t`. -/
  scheduleTcb : ∀ s σ (t : U64), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    sched.schedule_tcb st s t ⦃ s' => FootEq T E R Bf (L.mem s) (L.mem s') ∧ SR s' (stsAct σ (specPtr t)) ⦄
  /-- The sporadic unblock and the switch of a restarted TCB in no endpoint queue. (gen 12, ruling Q1) Also of a
  TCB set running (`send_ipc` / `receive_ipc`'s woken partner): neither tail reads the thread state. -/
  restartTail : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → (x.tcbState = .running ∨ x.tcbState = .restart) →
    (∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) →
    L.mem s (affA t) = L.cpu s → NotQueued σ (specPtr t) →
    TailRefE st T E R Bf SR s σ (rustRestartTail st s t) (specRestartTail (specPtr t))
  /-- `sched::reschedule_required` refines `reschedule_required`. -/
  reschedule : ∀ s σ, EpStateRel T E R Bf (L.mem s) σ → SR s σ →
    TailRefE st T E R Bf SR s σ (sched.reschedule_required st s) Fl4SpecA64.rescheduleRequired
  /-- (gen 6, ruling (a)) A thread whose state and fault are in `inClassR` has a released SC if it is bound to an
  active one outside the release queue (l4v `released_ipc_queues` / `valid_sched`; x86 `ScInv.Inv.rd`). -/
  rd : ∀ s σ u (x : Fl4SpecA64.Tcb), SR s σ → σ.kheap u = some (.tcb x) → inClassR x.tcbState x.tcbFault →
    RelIfBound σ u
  /-- (gen 7) `SR`-related states agree on the current core and the affinity words (`Notif.CoreKeep`). -/
  coreKeep : ∀ s s' σ σ', SR s σ → SR s' σ' → CoreKeep st T s s'
  /-- (gen 9, Architect 00:22Z) A thread that is not runnable is in no queue (l4v `valid_ready_qs`,
  `valid_release_q`; `SchedHypsA.notQueued`'s twin; MCS: `SchedSRA.notQueued`). -/
  notQueued : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), SR s σ → σ.kheap (specPtr t) = some (.tcb x) →
    Fl4SpecA64.runnable x.tcbState = false → NotQueued σ (specPtr t)
  /-- (gen 12, ruling Q2) Blocking a thread in no queue, not the switch target and not idle keeps `SR` (the endpoint
  twin of `Notif.SchedHypsA.block`, same shape: every other TCB keeps its state and reflects `inClassR` back; MCS
  `SchedSRA.block`). Used for the sender of a call / faulted send set `Inactive`. -/
  block : ∀ s s' σ σ' (t : U64), SR s σ → NotQueued σ (specPtr t) → RelIfBound σ (specPtr t) →
    (∀ u, σ.schedulerAction = .switchThread u → u ≠ (specPtr t)) → (specPtr t) ≠ σ.idleThread →
    WritesIn st s s' (EWrite T E R Bf) → EpStep σ σ' →
    (∀ p x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) → p ≠ (specPtr t) →
      y.tcbState = x.tcbState ∧ (inClassR y.tcbState y.tcbFault → inClassR x.tcbState x.tcbFault)) →
    SR s' σ'
  /-- (gen 13, ruling Q1) The sporadic unblock of a TCB that is not runnable and in no scheduler queue (`receive_ipc`'s
  dequeued sender, before its state changes): FL4's `unblock_sporadic t` against l4v's
  `if_sporadic_cur_sc_assert_refill_unblock_check` of its SC, one outcome (x86 `EpTailHyps.sporadicAssert`; MCS:
  `unblock_sporadic_SRA`, `UnbFrA`). -/
  unblockSporadic : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = false → NotQueued σ (specPtr t) →
    endpoint.unblock_sporadic st s t ⦃ s' => ∃ σ',
      Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ = ({((), σ')}, False) ∧
      FootEq T E R Bf (L.mem s) (L.mem s') ∧ KView σ σ' ∧ SR s' σ' ⦄
  /-- (gen 13, ruling Q1) `possible_switch_to` of a TCB set `Running`, in no endpoint or scheduler queue, on the
  current core (`receive_ipc`'s non-call sender; x86 `EpTailHyps.switchTo`; MCS: `possible_switch_to_refinesA`,
  `MFrA`). -/
  switchTo : ∀ s σ (t : U64) (x : Fl4SpecA64.Tcb), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    σ.kheap (specPtr t) = some (.tcb x) → x.tcbState = .running →
    (∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) →
    L.mem s (affA t) = L.cpu s → NotQueued σ (specPtr t) →
    TailRefE st T E R Bf SR s σ (sched.possible_switch_to st s t) (Fl4SpecA64.possibleSwitchTo (specPtr t))

/-- (Lift 2b) **The part of `SchedOpsEA` the message transfer and the receiver's reply unlink use**: `stable`,
`scheduleTcb` and `rd` at threads blocked on receive. It also holds for a relation excepting a running thread from
`rd` (the timeout fault sender of an exhausted SC, `SchedSRB`). -/
structure SchedOpsE0A (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop) :
    Prop where
  stable : ∀ s s' σ σ', SR s σ → WritesIn st s s' (EWrite T E R Bf) → EpStep σ σ' → NoBlockE σ σ' → SR s' σ'
  scheduleTcb : ∀ s σ (t : U64), EpStateRel T E R Bf (L.mem s) σ → SR s σ → t ∈ T →
    sched.schedule_tcb st s t ⦃ s' => FootEq T E R Bf (L.mem s) (L.mem s') ∧ SR s' (stsAct σ (specPtr t)) ⦄
  rdRecv : ∀ s σ u (x : Fl4SpecA64.Tcb) e r d, SR s σ → σ.kheap u = some (.tcb x) →
    x.tcbState = .blockedOnReceive e r d → RelIfBound σ u

variable {st} in
theorem SchedOpsEA.to0 {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
    (h : SchedOpsEA st T E R Bf SR) : SchedOpsE0A st T E R Bf SR :=
  ⟨h.stable, h.scheduleTcb, fun s σ u x e r d hS hk hst =>
    h.rd s σ u x hS hk (Or.inr (Or.inr (Or.inr ⟨e, r, d, hst⟩)))⟩

end Hyps

end

end Fl4ProofsA64.P3.Endp

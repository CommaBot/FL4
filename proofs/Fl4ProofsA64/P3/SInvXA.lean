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
| `rpos` | `valid_refills` (x86 `RPos`'s non-empty part; Stage-3: active only, `ScInvA.ne`) | every active SC has a refill |
| `zc`, `rlsRun`, `curScReady` | (record edit #8b-C2, item 11) l4v `cur_sc_in_release_q_imp_zero_consumed`, `valid_release_q` (runnable) | `ZeroConsA`, `RlsRunA`, `CurRdyA` below |
| `irqN` | (gen 4) `Ext/IrqNode` `IrqNodeFl4` + x86 `SpecGlob` / `SpecIrqNode` | `SpecIrqA` below |

**Why `onlyIdle` is multi-core.** x86's `OnlyIdle` (`t` in `IdleThreadState` ⇒ `t = σ.idleThread`) is false at
FL4's boot layout with two cores (jboot gen 6, `idle2_not_sinvX`: both idle TCBs are typed, each view sees the other
idle TCB). `onlyIdle` here asks only that such a TCB be one of the `n` cores' idle threads (`m.idleThreadOf c`,
`c < n`), which holds at every core count.

**`SpecIrqA σ`** (gen 4, ruling 10:33Z item 5; x86 `SpecGlob`'s `irq` / `ref` with IntInv's `SpecIrqNode`): the
spec's IRQ node in FL4's configuration, pure spec: `node` (`Fl4SpecA64.IrqNodeFl4`: a one-slot CNode for each of FL4's
5376 IRQs, injective there, and no CNode for the IRQs above), `slot` (the IRQ-node CNodes' slots hold null or
notification caps, x86 `SpecIrqNode`), `ref` (no cap of any object is a CNode cap naming an IRQ-node CNode of FL4's
IRQs, x86 `SpecGlob.ref` restricted to CNode caps). Preservation: `P3/SpecFrA` (`NdIrq`).

No named premise. New definitions only; preservation is S4+.
-/
import Fl4SpecA64

namespace Fl4ProofsA64.P3

noncomputable section

/-- (gen 4) A cap an IRQ-node slot may hold: null or a notification cap (x86 `SpecIrqNode`). -/
def IrqCapA (a : Fl4SpecA64.Cap) : Prop := a = .nullCap ∨ ∃ r b rs, a = .notificationCap r b rs

/-- (gen 4) A CNode cap naming the IRQ-node CNode of one of FL4's IRQs, at the IRQ node `nd` (x86 `NodeFree`'s
negation, CNode caps only). -/
def NodeCapA (nd : Fl4SpecA64.Irq → Fl4SpecA64.ObjRef) (a : Fl4SpecA64.Cap) : Prop :=
  ∃ irq : Fl4SpecA64.Irq, irq.toNat < Fl4SpecA64.fl4IrqCount ∧ ∃ n g, a = .cnodeCap (nd irq) n g

/-- (gen 4) **The spec's IRQ node in FL4's configuration** (module docstring). -/
structure SpecIrqA (σ : Fl4SpecA64.State Unit) : Prop where
  node : Fl4SpecA64.IrqNodeFl4 σ
  slot : ∀ irq : Fl4SpecA64.Irq, irq.toNat < Fl4SpecA64.fl4IrqCount → ∀ o b a,
    σ.kheap (σ.interruptIrqNode irq) = some o → Fl4SpecA64.capOf o b = some a → IrqCapA a
  ref : ∀ p o b a, σ.kheap p = some o → Fl4SpecA64.capOf o b = some a → ¬ NodeCapA σ.interruptIrqNode a

/-- (record edit #8b-C2, item 11) l4v `cur_sc_in_release_q_imp_zero_consumed`: a thread bound to the current SC that is in
the release queue means no time is consumed yet. -/
def ZeroConsA (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t x, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some σ.curSc → t ∈ σ.releaseQueue → σ.consumedTime = 0

/-- (item 11) Every release-queue member is a runnable TCB (l4v `valid_release_q`'s runnable part). -/
def RlsRunA (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t ∈ σ.releaseQueue, ∃ x, σ.kheap t = some (.tcb x) ∧ Fl4SpecA64.runnable x.tcbState = true

/-- (item 11, Architect ruling (C)) With time consumed, the current SC's head refill is ready (`refillReady` only:
`mergeRefill` keeps the head's `rTime`, so the finaliser's refill checks keep it). -/
def CurRdyA (σ : Fl4SpecA64.State Unit) : Prop :=
  σ.consumedTime ≠ 0 → ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → Fl4SpecA64.scActive y = true →
    Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y) = true

theorem refillReady_monoA {t t' : Fl4SpecA64.Time} {r : Fl4SpecA64.Refill}
    (h : Fl4SpecA64.refillReady t r = true) (hm : t ≤ t') : Fl4SpecA64.refillReady t' r = true := by
  simp only [Fl4SpecA64.refillReady, Fl4SpecA64.refillReady', decide_eq_true_eq] at h ⊢
  exact BitVec.le_trans h hm

/-- `ZeroConsA` across a step that keeps the consumed time and the current SC, only shrinks the release queue, and
whose every TCB was a TCB with the same SC binding. -/
theorem ZeroConsA.back {σ σ' : Fl4SpecA64.State Unit} (h : ZeroConsA σ)
    (hq : ∀ t, t ∈ σ'.releaseQueue → t ∈ σ.releaseQueue) (hc : σ'.consumedTime = σ.consumedTime)
    (hs : σ'.curSc = σ.curSc)
    (hb : ∀ t x', σ'.kheap t = some (.tcb x') → ∃ x, σ.kheap t = some (.tcb x) ∧
      x.tcbSchedContext = x'.tcbSchedContext) : ZeroConsA σ' := fun t x' hx e hr => by
  obtain ⟨x, hx0, es⟩ := hb t x' hx
  rw [hc]
  exact h t x hx0 (by rw [es, e, hs]) (hq t hr)

/-- `RlsRunA` across a step that only shrinks the release queue and keeps every queued runnable TCB runnable. -/
theorem RlsRunA.back {σ σ' : Fl4SpecA64.State Unit} (h : RlsRunA σ)
    (hq : ∀ t, t ∈ σ'.releaseQueue → t ∈ σ.releaseQueue)
    (hf : ∀ t x, σ.kheap t = some (.tcb x) → t ∈ σ'.releaseQueue → ∃ x', σ'.kheap t = some (.tcb x') ∧
      (Fl4SpecA64.runnable x.tcbState = true → Fl4SpecA64.runnable x'.tcbState = true)) : RlsRunA σ' := fun t ht' => by
  obtain ⟨x, hx, hr⟩ := h t (hq t ht')
  obtain ⟨x', hx', f⟩ := hf t x hx ht'
  exact ⟨x', hx', f hr⟩

/-- **The three item-11 facts across a step** that keeps the consumed time, the current SC and the time, only
shrinks the release queue, and keeps every TCB's SC binding, every queued runnable TCB runnable, and the current
SC's activity / readiness. -/
theorem CurFactsA.back {σ σ' : Fl4SpecA64.State Unit} (h : ZeroConsA σ ∧ RlsRunA σ ∧ CurRdyA σ)
    (hq : ∀ t, t ∈ σ'.releaseQueue → t ∈ σ.releaseQueue) (hc : σ'.consumedTime = σ.consumedTime)
    (hs : σ'.curSc = σ.curSc) (ht : σ'.curTime = σ.curTime)
    (hb : ∀ t x', σ'.kheap t = some (.tcb x') → ∃ x, σ.kheap t = some (.tcb x) ∧
      x.tcbSchedContext = x'.tcbSchedContext)
    (hf : ∀ t x, σ.kheap t = some (.tcb x) → t ∈ σ'.releaseQueue → ∃ x', σ'.kheap t = some (.tcb x') ∧
      (Fl4SpecA64.runnable x.tcbState = true → Fl4SpecA64.runnable x'.tcbState = true))
    (hsc : ∀ y k, σ'.kheap σ.curSc = some (.schedContext y k) → ∃ y0, σ.kheap σ.curSc = some (.schedContext y0 k) ∧
      (Fl4SpecA64.scActive y = true → Fl4SpecA64.scActive y0 = true ∧
        (Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y0) = true →
          Fl4SpecA64.refillReady σ.curTime (Fl4SpecA64.refillHd y) = true))) :
    ZeroConsA σ' ∧ RlsRunA σ' ∧ CurRdyA σ' :=
  ⟨h.1.back hq hc hs hb, h.2.1.back hq hf, fun hne y k hy a => by
    rw [hc] at hne
    rw [hs] at hy
    obtain ⟨y0, hy0, fx⟩ := hsc y k hy
    obtain ⟨fa, fr⟩ := fx a
    rw [ht]
    exact fr (h.2.2 hne y0 k hy0 fa)⟩

/-- (record edit #8b-D (b), ruling 13:24Z) **The thread states a faulted thread can be in**: blocked on its fault
send, blocked on the reply to it, or inactive (`set_fault` goes straight to `send_ipc`; `cancel_ipc` and
`do_reply_transfer` clear the fault before a thread runs again; no fault flag on `BlockedOnSend`). -/
def FaultStA (ts : Fl4SpecA64.ThreadState) : Prop :=
  (∃ e d, ts = .blockedOnSend e d) ∨ (∃ r, ts = .blockedOnReply r) ∨ ts = .inactive

/-- (record edit #8b-D (b)) Every faulted TCB is in a `FaultStA` state. -/
def FaultStOkA (σ : Fl4SpecA64.State Unit) : Prop :=
  ∀ t x, σ.kheap t = some (.tcb x) → x.tcbFault ≠ none → FaultStA x.tcbState

theorem FaultStA.notRun {ts : Fl4SpecA64.ThreadState} (h : FaultStA ts) : Fl4SpecA64.runnable ts = false := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> rfl

/-- **`faultNotRun`**: a faulted TCB is not runnable. -/
theorem FaultStOkA.faultNotRun {σ : Fl4SpecA64.State Unit} (h : FaultStOkA σ) :
    ∀ t x, σ.kheap t = some (.tcb x) → x.tcbFault ≠ none → Fl4SpecA64.runnable x.tcbState = false :=
  fun t x hx hf => (h t x hx hf).notRun

/-- A TCB in a state outside `FaultStA` has no fault. -/
theorem FaultStOkA.none {σ : Fl4SpecA64.State Unit} (h : FaultStOkA σ) {t : Fl4SpecA64.ObjRef}
    {x : Fl4SpecA64.Tcb} (hx : σ.kheap t = some (.tcb x)) (hs : ¬ FaultStA x.tcbState) : x.tcbFault = none :=
  Classical.byContradiction fun hf => hs (h t x hx hf)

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
  /-- (record edit #8) Weakened: only while the scheduler action is `resume_cur_thread`. -/
  ctQ : σ.schedulerAction = .resumeCurThread → ∀ d p, σ.curThread ∉ σ.readyQueues d p
  idleQ : ∀ d p, ∀ c < n, m.idleThreadOf c ∉ σ.readyQueues d p
  rq : ∀ d p t, t ∈ σ.readyQueues d p → ∃ x, σ.kheap t = some (.tcb x) ∧ Fl4SpecA64.runnable x.tcbState = true
  rls : ∀ t ∈ σ.releaseQueue, ∃ x, σ.kheap t = some (.tcb x)
  rpos : ∀ p y k, σ.kheap p = some (.schedContext y k) → Fl4SpecA64.scActive y = true → y.scRefills ≠ []
  /-- (gen 4) The IRQ node (`SpecIrqA`). -/
  irqN : SpecIrqA σ
  /-- (record edit #8b-C2, item 11) `cur_sc_in_release_q_imp_zero_consumed` (`ZeroConsA`). -/
  zc : ZeroConsA σ
  /-- (item 11) Release-queue members are runnable (`RlsRunA`). -/
  rlsRun : RlsRunA σ
  /-- (item 11, ruling (C)) With time consumed the current SC's head is ready (`CurRdyA`). -/
  curScReady : CurRdyA σ
  /-- (record edit #8b-D (b)) A faulted TCB is blocked on send / reply or inactive (`FaultStOkA`). -/
  faultSt : FaultStOkA σ

end

end Fl4ProofsA64.P3

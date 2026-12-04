/-
P3 (aarch64, A64-P3 line RecvPreA): **the precondition of the `Recv` / `Wait` arms**, `RecvPreA`.

`handle_recv` runs either at a syscall entry (`SysRecv`, `SysWait`, ...) or after the first half of `ReplyRecv`,
`NBSendRecv` or `NBSendWait` inside the same kernel-entry body. `RecvPreA` is what both give: the unified Stage-3
record, the body-end facts `BodyOKA`, and the current thread running or restarting (not in a VM), in no ready queue,
outside the release queue, with an optional scheduling context (active when bound) and not itself the pending switch
target. A switch to another thread may be pending.

* `RecvPreA`, **`JSyscallA.toRecvPreA`**.
* `SIKA.swKeep`, `SIKA.swA`: `schedulable` / `SwA` across a `SIKA` step.
* **`SIKA.sinvSw`**: `SIKA.sinv` with a pending switch allowed.
* **`BodyOKA.stepOwn`** / **`BodyOKA.step`**: the body-end facts across a step that keeps what they read (`stepOwn`
  takes the owner clause at the end state).

Named premises: none (the fields are [J] facts the first half proves). New module.
-/
import Fl4ProofsA64.P3.Stage3SendQA
import Fl4ProofsA64.P3.Stage3SendNarrowA
import Fl4ProofsA64.P3.Stage3SendRecvFactsA
import Fl4ProofsA64.P3.Stage3RecvBufA
import Fl4ProofsA64.P3.Stage3RqDomPrioA
import Fl4ProofsA64.P3.Stage3SchedOpsTA
import Fl4ProofsA64.P3.Stage3SignalFootA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P3.Stage3IpcKeepSA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3SchedHoareA
import Fl4ProofsA64.P3.Stage3SysPlaceA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

section
variable {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} {σ σ' : State Unit}

/-- **A non-moving schedulable thread stays schedulable** across a `SIKA` step that keeps its bound SC. -/
theorem SIKA.swKeep (R : SIKA i M N don σ σ') {u : ObjRef} (hs : schedulable u σ = true) (hM : ¬ M u)
    (hsc : don = true → ∀ x y, σ.kheap u = some (.tcb x) → σ'.kheap u = some (.tcb y) →
      y.tcbSchedContext = x.tcbSchedContext) : schedulable u σ' = true := by
  obtain ⟨⟨x, sc, hx, hxs, k, n, hk, act⟩, hrel, z, hz, hr⟩ := schedulable_actA hs
  rw [hx] at hz
  cases hz
  obtain ⟨y, hy, g⟩ := R.tcbF hx
  obtain ⟨k', hk', gs⟩ := R.scF hk
  have es : y.tcbSchedContext = some sc := by
    rw [← hxs]
    cases hd : don with
    | false =>
      rcases g.sc with e | e
      · exact e
      · rw [hd] at e; cases e.1
    | true => exact hsc hd x y hx hy
  refine schedulable_ofA hy (by rw [g.st.resolve_right fun a => hM a.1]; exact hr) es hk' ?_
    (fun h => hrel (R.rls u h))
  rw [gs.rm]
  simpa [scActive, activeSc] using act

/-- **`SwA`** across a `SIKA` step: a kept pending target does not move; a new one is `schedulable` at the end. -/
theorem SIKA.swA (R : SIKA i M N don σ σ') (hsw : SwA σ)
    (hM : ∀ u, σ.schedulerAction = .switchThread u → ¬ M u)
    (hsc : don = true → ∀ u, σ.schedulerAction = .switchThread u → ∀ x y, σ.kheap u = some (.tcb x) →
      σ'.kheap u = some (.tcb y) → y.tcbSchedContext = x.tcbSchedContext)
    (hN : ∀ y, N y → σ'.schedulerAction = .switchThread y → schedulable y σ' = true) : SwA σ' := by
  intro t ht
  rcases R.act with e | e | ⟨y, hy, e⟩
  · rw [e] at ht
    exact R.swKeep (hsw t ht) (hM t ht) (fun d => hsc d t ht)
  · rw [e] at ht; cases ht
  · rw [e] at ht
    cases ht
    exact hN _ hy e

/-- **`SInvXA` across a `SIKA` step with a switch to another thread possibly pending** (`SIKA.sinv` without
`noSwitch`): the pending target is `schedulable`, is not the current thread and does not move. -/
theorem SIKA.sinvSw {m : McState} {n : Nat} (R : SIKA σ.idleThread M N don σ σ')
    (h : SInvXA σ m n) (hI : SIdleA σ m n) (hsw : SwA σ)
    (hns : σ.schedulerAction ≠ .switchThread σ.curThread)
    (hMsw : ∀ u, σ.schedulerAction = .switchThread u → ¬ M u)
    (hMi : ∀ c < n, ¬ M (m.idleThreadOf c)) (hMI : ¬ M σ.idleThread)
    (hMq : ∀ y, M y → ∀ d p, y ∉ σ.readyQueues d p)
    (hN : ∀ y, N y → y ≠ σ.curThread ∧ y ≠ σ.idleThread ∧ (∀ c < n, m.idleThreadOf c ≠ y) ∧
      ∀ z, σ'.kheap y = some (.tcb z) → runnable z.tcbState = true)
    (hN' : ∀ y, N y → ∃ z, σ.kheap y = some (.tcb z))
    (hMrls : ∀ y, M y → y ∉ σ.releaseQueue)
    (hRdy : RdyA σ)
    (hMf : ∀ p, M p → ∀ x y, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb y) → y.tcbFault ≠ none →
      FaultStA y.tcbState) : SInvXA σ' m n := by
  by_cases hp : ∃ u, σ.schedulerAction = .switchThread u
  swap
  · exact R.sinv h hMi hMI hMq hN hN' (fun u e => hp ⟨u, e⟩) hMrls hRdy hMf
  obtain ⟨u, hu⟩ := hp
  obtain ⟨-, -, x, hx, hr⟩ := schedulable_actA (hsw u hu)
  let σ0 : State Unit := { σ with schedulerAction := .chooseNewThread }
  have h0 : SInvXA σ0 m n :=
    { mc := h.mc, view := h.view, curTcb := h.curTcb, idleTcb := h.idleTcb, onlyIdle := h.onlyIdle,
      idleSc := h.idleSc, curSc := h.curSc, ctQ := (fun e => by cases e), idleQ := h.idleQ, rq := h.rq,
      rls := h.rls, rpos := h.rpos, irqN := SpecIrqA.of_eq h.irqN rfl rfl, zc := h.zc, rlsRun := h.rlsRun, curScReady := h.curScReady,
      faultSt := h.faultSt }
  have R0 : SIKA σ0.idleThread M (fun y => N y ∨ y = u) don σ0 σ' := by
    refine ⟨R.frame, R.obj, fun d p y hy => ?_, R.rls, ?_, fun g => R.rdy ?_⟩
    · rcases R.rq d p y hy with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl (Or.inl a))
      · rw [hu] at a; cases a
        exact Or.inr (Or.inl (Or.inr rfl))
    · rcases R.act with e | e | ⟨y, hy, e⟩
      · exact Or.inr (Or.inr ⟨u, Or.inr rfl, e.trans hu⟩)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨y, Or.inl hy, e⟩)
    · exact RdyA.ofFrameA rfl rfl rfl rfl g
  have hui : u ≠ σ.idleThread := fun e => by
    obtain ⟨z, hz, hs⟩ := h.idleTcb
    rw [← e, hx] at hz
    cases hz
    rw [hs] at hr
    cases hr
  have huc : ∀ c < n, m.idleThreadOf c ≠ u := fun c hc e => by
    obtain ⟨z, hz, hs⟩ := hI.f3 c hc
    rw [e, hx] at hz
    cases hz
    rw [hs] at hr
    cases hr
  refine R0.sinv h0 hMi hMI hMq (fun y hy => ?_) (fun y hy => ?_) (fun v e => by cases e) hMrls
    (RdyA.ofFrameA rfl rfl rfl rfl hRdy) hMf
  · rcases hy with hy | rfl
    · exact hN y hy
    refine ⟨fun e => hns (e ▸ hu), hui, huc, fun z hz => ?_⟩
    obtain ⟨y1, hy1, g⟩ := R.tcbF hx
    rw [hz] at hy1
    cases hy1
    rw [g.st.resolve_right fun a => hMsw _ hu a.1]
    exact hr
  · rcases hy with hy | rfl
    exacts [hN' y hy, ⟨x, hx⟩]

end

/-- **The body-end facts across a step**, with the owner clause given at the end: the clock, the current thread and
SC, the consumed time and the current SC's refills and bound are kept; `SwA` holds at the end, and when resuming the
current thread is running or restarting. -/
theorem BodyOKA.stepOwn {σ σ' : State Unit} {m : McState} (B : BodyOKA σ m) (hsw : SwA σ')
    (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hthr : σ'.curThread = σ.curThread) (hsc : σ'.curSc = σ.curSc) (hcon : σ'.consumedTime = σ.consumedTime)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax)
    (hown : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → scActive y' = true → σ.curSc ≠ idleScPtr →
      σ.consumedTime ≠ 0 → ∀ o, y'.scTcb = some o → o ∉ σ'.releaseQueue)
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart)
    (hres : σ'.schedulerAction = .resumeCurThread → σ.schedulerAction = .resumeCurThread := by
      first
      | exact fun h => h
      | (intro h; first | assumption | (rcases (‹SIKA _ _ _ _ _ _›).act with e | e | ⟨y, -, e⟩ <;> simp_all))
      | (intro h; simp_all)) :
    BodyOKA σ' m := by
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  refine ⟨⟨?_, fun y' k hk hc hg => ?_, fun h x hx => ?_⟩, hsw, fun h => ?_, fun y' k hk act hni hpos o ho => ?_⟩
  · have := B.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [htime, hlast]; exact this
  · rw [hsc] at hk
    obtain ⟨y, hy, e1, e2⟩ := hobj y' k hk
    have b := B.budget y k hy (by rw [hsc, ha _ _ e2] at hc; exact hc) (by
      rcases hg with h | h
      · exact Or.inl (by rw [hcon] at h; exact h)
      · exact Or.inr (hres h))
    constructor
    · intro z j hz
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      exact b.1 y k hy
    · intro hp z j hz hactive
      rw [hsc, hk] at hz
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
      rw [hd _ _ e1, hcon, htime]
      rw [hcon] at hp
      refine b.2 hp y k hy fun h => ?_
      rw [← ha _ _ e2]; exact hactive (hsc ▸ h)
  · rcases hrun h x (hthr ▸ hx) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [hsc] at h ⊢; exact B.scNotIdle h
  · rw [hsc] at hk hni
    rw [hcon] at hpos
    exact hown y' k hk act hni hpos o ho

/-- **The body-end facts across a step that keeps what they read**: the clock, the current thread and SC, the
consumed time and the current SC's refills and bound; the current SC's thread does not enter the release queue,
the current SC may lose its bound thread, `SwA` holds at the end, and when resuming the current thread is running or restarting. -/
theorem BodyOKA.step {σ σ' : State Unit} {m : McState} (B : BodyOKA σ m) (hsw : SwA σ')
    (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hthr : σ'.curThread = σ.curThread) (hsc : σ'.curSc = σ.curSc) (hcon : σ'.consumedTime = σ.consumedTime)
    (hrel : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → ∀ o, y.scTcb = some o → o ∈ σ'.releaseQueue →
      o ∈ σ.releaseQueue)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ (y'.scTcb = y.scTcb ∨ y'.scTcb = none))
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart)
    (hres : σ'.schedulerAction = .resumeCurThread → σ.schedulerAction = .resumeCurThread := by
      first
      | exact fun h => h
      | (intro h; first | assumption | (rcases (‹SIKA _ _ _ _ _ _›).act with e | e | ⟨y, -, e⟩ <;> simp_all))
      | (intro h; simp_all)) :
    BodyOKA σ' m := by
  refine B.stepOwn hsw htime hlast hthr hsc hcon (fun y' k h => ?_) (fun y' k hk act hni hpos o ho => ?_) hrun hres
  · obtain ⟨y, a, b, c, -⟩ := hobj y' k h
    exact ⟨y, a, b, c⟩
  · obtain ⟨y, hy, -, e2, e3⟩ := hobj y' k hk
    rcases e3 with e3 | e3
    · rw [e3] at ho
      have : scActive y = true := by
        rw [show scActive y = scActive y' by unfold scActive; rw [e2]]; exact act
      exact fun hm => B.owner y k hy this hni hpos o ho (hrel y k hy o ho hm)
    · rw [e3] at ho; cases ho

end

/-- `BodyOKA.step` with the release queue and the current SC's bound thread kept. -/
theorem BodyOKA.stepEq {σ σ' : State Unit} {m : McState} (B : BodyOKA σ m) (hsw : SwA σ')
    (htime : σ'.curTime = σ.curTime)
    (hlast : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hthr : σ'.curThread = σ.curThread) (hsc : σ'.curSc = σ.curSc) (hcon : σ'.consumedTime = σ.consumedTime)
    (hrel : σ'.releaseQueue = σ.releaseQueue)
    (hobj : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
      y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb)
    (hrun : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
      x.tcbState = .running ∨ x.tcbState = .restart)
    (hres : σ'.schedulerAction = .resumeCurThread → σ.schedulerAction = .resumeCurThread := by
      first
      | exact fun h => h
      | (intro h; first | assumption | (rcases (‹SIKA _ _ _ _ _ _›).act with e | e | ⟨y, -, e⟩ <;> simp_all))
      | (intro h; simp_all)) :
    BodyOKA σ' m :=
  B.step hsw htime hlast hthr hsc hcon (fun _ _ _ _ _ h => hrel ▸ h)
    (fun y' k h => let ⟨y, a, b, c, d⟩ := hobj y' k h; ⟨y, a, b, c, Or.inl d⟩) hrun hres

/-- `SwA` across a write of an object that is neither a TCB nor an SC. -/
theorem SwA.updOther {σ : State Unit} (h : SwA σ) {p : ObjRef} {o0 o : KernelObject} (hk : σ.kheap p = some o0)
    (h1 : ∀ x, o0 ≠ .tcb x) (h2 : ∀ y k, o0 ≠ .schedContext y k) : SwA (updK σ p o) := by
  intro t ht
  obtain ⟨⟨x, sc, hx, hxs, y, k, hy, act⟩, hrel, z, hz, hr⟩ := schedulable_actA (h t ht)
  rw [hx] at hz
  cases hz
  have n1 : t ≠ p := fun e => by
    rw [e, hk] at hx
    exact h1 _ (Option.some.inj hx)
  have n2 : sc ≠ p := fun e => by
    rw [e, hk] at hy
    exact h2 _ _ (Option.some.inj hy)
  refine schedulable_ofA (x := x) (by rw [updK_kheap, Function.update_of_ne n1]; exact hx) hr hxs
    (y := y) (n := k) (by rw [updK_kheap, Function.update_of_ne n2]; exact hy) ?_ hrel
  simpa [scActive, activeSc] using act

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The precondition of the `Recv` / `Wait` arms** (module docstring). -/
structure RecvPreA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (n : Nat) (J5 J7 : JSlotA S) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) : Prop
    extends JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m where
  /-- [J] The body-end facts. -/
  body : Sched.BodyOKA σ m
  /-- [J] The current thread is running or restarting (not in a VM). -/
  running : L.mem s (stA (L.curW s)) = sched.TS_RUNNING ∨ L.mem s (stA (L.curW s)) = sched.TS_RESTART
  /-- [J] The current thread is in no ready queue. -/
  noQ : ∀ d p, σ.curThread ∉ σ.readyQueues d p
  /-- [J] The current thread is not in the release queue. -/
  notRel : σ.curThread ∉ σ.releaseQueue
  /-- [J] The current thread's SC is optional; a bound one is active. -/
  scAct : ∀ x sc, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some sc → ScActiveAtA σ sc
  /-- [J] A pending switch is to another thread. -/
  noSelf : σ.schedulerAction ≠ .switchThread σ.curThread

variable {st} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem RecvPreA.runW (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    Runnable (L.mem s (stA (L.curW s))) :=
  J.running.imp_right Or.inl

theorem RecvPreA.nvm (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := by
  rcases J.running with e | e <;> rw [e] <;>
    simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM]

/-- The current thread's spec state. -/
theorem RecvPreA.state (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) :
    x.tcbState = .running ∨ x.tcbState = .restart := by
  have h1 := (J.ep.at_tcb J.sr.curT hk).st
  rcases J.running with e | e <;> rw [e] at h1 <;>
    (rcases hs : x.tcbState with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> rw [hs] at h1 <;>
      simp [tsCode, sched.TS_RUNNING, sched.TS_RESTART] at h1 ⊢)

theorem RecvPreA.notIdle (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    specPtr (L.curW s) ≠ σ.idleThread := by
  intro h
  obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
  rw [← h] at hy
  rcases J.state hy with e | e <;> rw [e] at hs <;> cases hs

/-- The current thread is no core's idle thread. -/
theorem RecvPreA.notCoreIdle (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {c : Nat} (hc : c < n) : specPtr (L.curW s) ≠ m.idleThreadOf c := by
  intro h
  obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc
  rw [← h] at hy
  rcases J.state hy with e | e <;> rw [e] at hs <;> cases hs

/-- The current thread as a sender / receiver: runnable, queued nowhere, not the pending target, not idle. -/
theorem RecvPreA.sndRun (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap (specPtr (L.curW s)) = some (.tcb x)) : SndRunA σ (specPtr (L.curW s)) x := by
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  refine ⟨?_, ⟨fun d p => ct ▸ J.noQ d p, ct ▸ J.notRel⟩, fun u hu e => ?_, J.notIdle⟩
  · rcases J.state hk with e | e <;> rw [e] <;> rfl
  · exact J.noSelf (by rw [hu, e, ct])

theorem RecvPreA.boundActive (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    Sched.BoundActive (specPtr (L.curW s)) σ := by
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  exact fun x sc hx hs => ⟨x, sc, hx, hs, J.scAct x sc (ct ▸ hx) hs⟩

/-- The pending switch target is runnable, and is not the current thread. -/
theorem RecvPreA.pending (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {u : ObjRef} (hu : σ.schedulerAction = .switchThread u) :
    u ≠ specPtr (L.curW s) ∧ u ∉ σ.releaseQueue ∧
      ∃ x, σ.kheap u = some (.tcb x) ∧ Fl4SpecA64.runnable x.tcbState = true := by
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  obtain ⟨-, h1, h2⟩ := Sched.schedulable_actA (J.body.sw u hu)
  exact ⟨fun e => J.noSelf (by rw [hu, e, ct]), h1, h2⟩

/-- **`CanBlock` of the current thread**: queued nowhere, not the switch-to candidate, its SC (if any) active. -/
theorem RecvPreA.canBlock (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    CanBlock st H.tcbs Ac s (L.curW s) where
  mem := J.sq.curT
  nb := fun hb => by
    rcases J.running with h | h <;> rcases hb with h' | h' | h' <;> rw [h] at h' <;>
      exact absurd (congrArg UScalar.val h') (by
        first
        | (simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV,
            sched.TS_BLOCKED_ON_NTFN]; done)
        | decide)
  nrp := fun h' => by
    rcases J.running with h | h <;> rw [h] at h' <;>
      exact absurd (congrArg UScalar.val h') (by
        first
        | (simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_BLOCKED_ON_REPLY]; done)
        | decide)
  nq := by
    by_contra hq
    have hc : L.curW s ∈ H.tcbs := J.sq.curT
    have mem := (J.sq.queued (L.curW s) hc).1 hq
    rw [J.sr.curOn] at mem
    have hp : (L.mem s (prioA (L.curW s))).val < 256 := J.sq.prio _ hc
    have hr := J.sr.rest.rq _ hp
    have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
    refine J.noQ 0 (BitVec.ofNat 8 (L.mem s (prioA (L.curW s))).val) ?_
    rw [hr, ct]
    exact List.mem_map_of_mem mem
  nr := by
    by_contra hb
    have h := (J.sr.core.released (L.curW s) J.sr.curT).1 hb
    rw [J.sr.curOn] at h
    refine J.notRel ?_
    rw [J.sr.rest.rel, J.sr.sch.curThread]
    exact List.mem_map.2 ⟨_, h, rfl⟩
  na := fun e => by
    have h0 : L.curW s ≠ 0#u64 := J.toJStage3A.tcb_ne0 J.sq.curT
    have h1 : L.curW s ≠ 1#u64 := fun c => by
      have hH : H (L.curW s) = some .tcb := J.sq.curT
      have w := (J.heapWin _ _ hH).1
      rw [c] at w
      simp [layout.PPTR_BASE] at w
    refine J.noSelf ?_
    rw [J.sr.sch.act, e, J.sr.sch.curThread]
    unfold actOfA
    rw [if_neg h0, if_neg h1]
  ni := J.toJStage3A.cur_ne_idle J.runW
  ac := fun h0 => by
    have ht := J.sr.curT
    obtain ⟨x, hx, ex⟩ := J.sr.sch.tcb (L.curW s) ht
    have hs : x.tcbSchedContext = some (scRenA m (L.mem s (scA (L.curW s)))) := by
      rw [ex, optScA, if_neg h0]
    obtain ⟨y, k, hy, act⟩ := J.scAct x _ (by rw [J.sr.sch.curThread]; exact hx) hs
    have p : Fl4Spec.optPred (fun sc => Fl4SpecA64.scActive sc = true)
        (Fl4Spec.optMap (Fl4Spec.optMap (Fl4SpecA64.tcbsOf σ) Tcb.tcbSchedContext) (Fl4SpecA64.scsOf σ))
        (specPtr (L.curW s)) := by
      simpa [Fl4Spec.optPred, Fl4Spec.optMap, tcbsOfKh, tcbOf, scsOfKh, scOf, hx, hs, hy] using act
    have r := (J.sr.toSchedSRN.scPart ht).1 p
    have hc : L.mem s (scA (L.curW s)) ∈ H.scs := J.scs.symm ▸ J.sr.rest.scMem _ ht h0
    refine (J.sys.ent.bxi.2.2.2.2.act _ hc).2 fun c => ?_
    have := r.2
    rw [c] at this
    exact absurd this (by simp)

/-- The walk's blocking precondition (`DecPre.cb`). -/
structure RecvCbA (st : machine.Store S) [L : LawfulStore st] (T Ac : Set U64) (s : S) : Prop where
  cb : CanBlock st T Ac s (L.curW s)

theorem RecvPreA.decPreA (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : U64} (_ : x ∈ OS) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (_ : ∀ y ∈ extra.val, y ≠ 0#u64 → y ∈ OS) : RecvCbA st H.tcbs Ac s :=
  ⟨J.canBlock⟩

/-- A pending switch target is not the current thread. -/
theorem RecvPreA.swCur (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (u : ObjRef) (hu : σ.schedulerAction = .switchThread u) : ¬ u = specPtr (L.curW s) :=
  (J.pending hu).1

/-- A pending switch target is not a thread whose state is not runnable. -/
theorem RecvPreA.swBlocked (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hb : Fl4SpecA64.runnable x.tcbState = false)
    (u : ObjRef) (hu : σ.schedulerAction = .switchThread u) : ¬ u = t := fun e => by
  obtain ⟨-, -, z, hz, hr⟩ := J.pending hu
  rw [e, hk] at hz
  cases hz
  rw [hb] at hr
  cases hr

/-- **The current SC's words** when the current thread holds the current SC. -/
theorem RecvPreA.ownWords (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hown : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbSchedContext = some σ.curSc) :
    L.mem s (scA (L.curW s)) ≠ 0#u64 ∧ L.cscW s = L.mem s (scA (L.curW s)) := by
  have ht := J.sr.curT
  have hcur := J.sr.sch.curThread
  obtain ⟨x, kx, ex⟩ := J.sr.sch.tcb (L.curW s) ht
  have hx := hown x (by rw [hcur]; exact kx)
  rw [ex] at hx
  have nz : L.mem s (scA (L.curW s)) ≠ 0#u64 := by
    intro e; rw [optScA, if_pos e] at hx; cases hx
  have hs : σ.curSc = scRenA m (L.mem s (scA (L.curW s))) := by
    rw [optScA, if_neg nz] at hx; exact (Option.some.inj hx).symm
  have wC : L.mem s (scA (L.curW s)) ∈ Z.C := J.sr.rest.scMem _ ht nz
  have hcs : σ.curSc = scRenA m (L.cscW s) := by
    have := J.sr.sch
    rw [← this.csc, this.core]; exact this.curScOfW _ this.cpuCs
  exact ⟨nz, J.sr.scp.inj _ J.sr.cscC _ wC (hcs.symm.trans hs)⟩

/-- **From the syscall-entry record.** -/
theorem JSyscallA.toRecvPreA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m := by
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  have nvm := J.toJStage3EntryA.curNotVmA
  have run : L.mem s (stA (L.curW s)) = sched.TS_RUNNING ∨ L.mem s (stA (L.curW s)) = sched.TS_RESTART := by
    rcases J.running with e | e | e
    exacts [Or.inl e, Or.inr e, absurd e nvm]
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb (L.curW s) J.sr.curT
  have hs : xt.tcbState = .running ∨ xt.tcbState = .restart := by
    have h1 := r.st
    rcases run with e | e <;> rw [e] at h1 <;>
      (rcases hs : xt.tcbState with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> rw [hs] at h1 <;>
        simp [tsCode, sched.TS_RUNNING, sched.TS_RESTART] at h1 ⊢)
  have hidle : σ.curThread ≠ σ.idleThread := by
    intro h
    obtain ⟨y, hy, hy'⟩ := J.sinv.idleTcb
    rw [← h, ct, hkt] at hy
    cases hy
    rcases hs with e | e <;> rw [e] at hy' <;> cases hy'
  refine
    { toJStage3A := J.toJStage3A
      body := ?_
      running := run
      noQ := fun d p => J.sinv.ctQ J.act d p
      notRel := J.curInv.notRel
      scAct := fun x sc hx hxs => ?_
      noSelf := J.noSwitch _ }
  · refine Sched.BodyOKA.ofEntry J (Or.inl rfl) rfl rfl rfl rfl rfl rfl
      (fun y k h => ⟨y, h, rfl, rfl, rfl⟩) (fun _ x hx => ?_)
    rw [ct, hkt] at hx
    cases hx
    exact hs
  · obtain ⟨y, c, ey, ec, a⟩ := (J.schedValid.act J.act hidle).1
    rw [hx] at ey
    cases ey
    rw [hxs] at ec
    cases ec
    exact a

end

end

end Fl4ProofsA64.P3

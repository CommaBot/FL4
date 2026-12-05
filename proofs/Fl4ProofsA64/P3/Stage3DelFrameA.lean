/-
P3 (AArch64, A64-P3 DelBodyA, Step 0 freeze): **the body-end frame of the deletion loop** (statements only).

Every dispatch arm must end in `BodyEndA`; after a generic `cdt::delete` nothing provided it. The loop carries a
state invariant beside its record (as `DelXSV` carries `SchedValidA`):

* `DelBodyInvA ct m σ`: `BodyOKA σ m`, the current thread is still `ct`, no switch is pending (the loop's
  steps end in `reschedule_required` or leave the action; `SwA` is then trivial), and `DelBudA σ` (integration:
  the unguarded head facts, `BodyExitA.budget` before the restore line's guard, which the preemption tick needs).
* `BodyPreA σ m`: `BodyOKA` less `OffOKA`. The preemption point's `Preempted` exit may leave the head insufficient
  (the spec throws exactly then), so only `OffReadyA` can be promised there; the exit's `check_budget` /
  `charge_budget` (`check_budget_entry_refinesA`) need `CurInvA` and `OffReadyA`, not `OffOKA`.
* `DelOwnA σ`: the unguarded owner clause, carried by `DelWBodyA` (kept by `DelStepA` and by the clock tick).
* `DelWBodyA W ct m` / `DelWBodyPA W ct m`: a loop invariant `W` with the body facts (the hooks' `W` / `Wx` /
  `Wp` become `DelWBodyA (DelWTopA ..)` / `DelWBodyA (DelWxTopA ..)` / `DelWBodyPA (DelWTopA ..)`).
* `DelBodyEndA σ σ' m r`: the exit clause by result (`BodyEndA` on `Ok`, `BodyPreA` on `Preempted`).
* `CnodeDelBodyOutA`: `CnodeDelOutA` with that clause at the final state (and `BodyEndA σ σ m` on a decode error).

No named premise. New module (definitions only).
-/
import Fl4ProofsA64.P3.Stage3DelTopA
import Fl4ProofsA64.P3.Stage3TcbBodyA
import Fl4ProofsA64.P3.Stage3ChKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- **`BodyOKA` without `OffOKA`**: what a `Preempted` exit still gives. -/
structure BodyPreA (σ : State Unit) (m : McState) : Prop where
  validTime : ValidMachineTimeA σ
  ready : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → (σ.curSc = idleScPtr ∨ scActive y = true) →
    OffReadyA σ
  ctAct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
    ActivateStateOKA x.tcbState
  sw : SwA σ
  scNotIdle : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc
  owner : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → scActive y = true → σ.curSc ≠ idleScPtr →
    σ.consumedTime ≠ 0 → ∀ o, y.scTcb = some o → o ∉ σ.releaseQueue

/-- (integration) The current SC's head facts without `BodyExitA.budget`'s guard (the restore line's
`consumedTime ≠ 0 ∨ resumeCurThread`): the deletion loop keeps them from the entry record. -/
def DelBudA (σ : State Unit) : Prop :=
  ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → (σ.curSc = idleScPtr ∨ scActive y = true) →
    OffReadyA σ ∧ OffOKA σ

theorem BodyOKA.toPre {σ : State Unit} {m : McState} (h : BodyOKA σ m) (hb : DelBudA σ) : BodyPreA σ m :=
  ⟨h.validTime, fun y n hk ha => (hb y n hk ha).1, h.ctAct, h.sw, h.scNotIdle, h.owner⟩

/-- The thread `ct` is in no ready queue and is not the target of a pending switch. -/
def CtOffA (ct : ObjRef) (σ : State Unit) : Prop :=
  (∀ d p, ct ∉ σ.readyQueues d p) ∧ ∀ t, σ.schedulerAction = .switchThread t → t ≠ ct

/-- `ct`'s TCB, if still one, was one before and keeps its scheduling context or has none. -/
def CtScKA (ct : ObjRef) (σ σ' : State Unit) : Prop :=
  ∀ x', σ'.kheap ct = some (.tcb x') → ∃ x, σ.kheap ct = some (.tcb x) ∧
    (x'.tcbSchedContext = x.tcbSchedContext ∨ x'.tcbSchedContext = none)

theorem CtScKA.refl (ct : ObjRef) (σ : State Unit) : CtScKA ct σ σ := fun x h => ⟨x, h, Or.inl rfl⟩

theorem CtScKA.trans {ct : ObjRef} {a b c : State Unit} (h1 : CtScKA ct a b) (h2 : CtScKA ct b c) : CtScKA ct a c := by
  intro x hx
  obtain ⟨y, hy, e⟩ := h2 x hx
  obtain ⟨z, hz, f⟩ := h1 y hy
  refine ⟨z, hz, ?_⟩
  rcases e with e | e
  · rcases f with f | f
    · exact Or.inl (e.trans f)
    · exact Or.inr (e.trans f)
  · exact Or.inr e

theorem CtScKA.ofEq {ct : ObjRef} {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : CtScKA ct σ σ' :=
  fun x hx => ⟨x, h ▸ hx, Or.inl rfl⟩

/-- One object replaced: a new TCB at `ct` comes from a TCB with the same scheduling context, or has none. -/
theorem CtScKA.ofUpd {ct p : ObjRef} {σ σ' : State Unit} {o' : KernelObject}
    (hk : σ'.kheap = Function.update σ.kheap p (some o'))
    (h : ∀ x', o' = .tcb x' → ct = p → ∃ x, σ.kheap p = some (.tcb x) ∧
      (x'.tcbSchedContext = x.tcbSchedContext ∨ x'.tcbSchedContext = none)) : CtScKA ct σ σ' := by
  intro x' hx'
  rw [hk] at hx'
  by_cases e : ct = p
  · rw [e, Function.update_self] at hx'
    obtain ⟨x, hx, hs⟩ := h x' (Option.some.inj hx') e
    exact ⟨x, e ▸ hx, hs⟩
  · rw [Function.update_of_ne e] at hx'
    exact ⟨x', hx', Or.inl rfl⟩

theorem CtOffA.keep {ct : ObjRef} {σ σ' : State Unit} (hr : σ'.readyQueues = σ.readyQueues)
    (ha : σ'.schedulerAction = σ.schedulerAction ∨ ∀ t, σ'.schedulerAction ≠ .switchThread t)
    (h : CtOffA ct σ) : CtOffA ct σ' := by
  refine ⟨by rw [hr]; exact h.1, fun t e => ?_⟩
  rcases ha with ha | ha
  · exact h.2 t (ha ▸ e)
  · exact absurd e (ha t)

theorem CtOffA.trans {a b c : State Unit} (e : b.curThread = a.curThread)
    (h1 : CtOffA a.curThread a → CtOffA a.curThread b) (h2 : CtOffA b.curThread b → CtOffA b.curThread c) :
    CtOffA a.curThread a → CtOffA a.curThread c := fun h => by
  rw [e] at h2; exact h2 (h1 h)

/-- No member of the endpoint queue at `p` is the current thread. -/
def EpQNeA (p : ObjRef) (σ : State Unit) : Prop :=
  ∀ z, σ.kheap p = some (.endpoint z) → σ.curThread ∉ z.epQueue

/-- No thread waiting on the notification at `p` is the current thread. -/
def NtfnQNeA (p : ObjRef) (σ : State Unit) : Prop :=
  ∀ y q, σ.kheap p = some (.notification y) → y.ntfnObj = .waitingNtfn q → σ.curThread ∉ q

/-- **The per-step frame the hooks prove** (internals not frozen; see `BodyOKA.stepA`): current thread, time fields,
consumed time and current SC kept; the release queue only shrinks; the current SC object keeps refills / max / thread
or (for a non-idle current SC) is deactivated, or keeps refills / max and names only a thread outside the release
queue (a reply's SC donation); the action is kept or `chooseNewThread` (never a switch); a resuming
current thread keeps its state. Time moves only at the preemption point, which has its own step. -/
structure DelStepA (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : ∀ t ∈ σ'.releaseQueue, t ∈ σ.releaseQueue
  sc : ∀ y' k, σ'.kheap σ.curSc = some (.schedContext y' k) → ∃ y, σ.kheap σ.curSc = some (.schedContext y k) ∧
    ((y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb) ∨
      (σ.curSc ≠ idleScPtr ∧ scActive y' = false) ∨
      (y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ ∀ o, y'.scTcb = some o → o ∉ σ'.releaseQueue))
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  ctSt : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
    ∃ x0, σ.kheap σ.curThread = some (.tcb x0) ∧ x.tcbState = x0.tcbState
  off : CtOffA σ.curThread σ → CtOffA σ.curThread σ'
  ctSc : CtScKA σ.curThread σ σ'

/-- (chg) **`DelStepA` that also keeps the current SC chargeable** (`ChKA`): what the deletion loop's hooks carry to the
preempted exit. The TCB invocations' body steps (priority, MCP, timeout) end in `Ok`, so they need only `DelStepA`. -/
structure DelStepCA (σ σ' : State Unit) : Prop extends DelStepA σ σ' where
  ch : ChKA σ σ'

instance {σ σ' : State Unit} : CoeOut (DelStepCA σ σ') (DelStepA σ σ') := ⟨DelStepCA.toDelStepA⟩

/-- **What the preemption point's charge needs of the current thread** (G2): `ct` is in no ready queue, its
TCB (if any) has no scheduling context or the current one, it is outside the release queue, and while the action is
still `resume_cur_thread` it is runnable. With `CurInvA`'s bound split off, this gives
`CurInvA ∨ ¬schedulable` at the preempted exit; the idle thread's facts (`ActIdleA`'s second half) come from the
record (`sr.run`, `sinv`), the switch half from `noSwitch`. -/
def DelPreSchedA (ct : ObjRef) (σ : State Unit) : Prop :=
  (∀ d p, ct ∉ σ.readyQueues d p) ∧
    (∀ x, σ.kheap ct = some (.tcb x) → x.tcbSchedContext = none ∨ x.tcbSchedContext = some σ.curSc) ∧
    ct ∉ σ.releaseQueue ∧
    (σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap ct = some (.tcb x) → runnable x.tcbState = true)

/-- `DelPreSchedA` across a hook step, given the body's no-switch fact. -/
theorem DelPreSchedA.stepA {ct : ObjRef} {σ σ' : State Unit} (h : DelPreSchedA ct σ) (hct : σ.curThread = ct)
    (hns : ∀ t, σ.schedulerAction ≠ .switchThread t) (k : DelStepA σ σ') : DelPreSchedA ct σ' := by
  subst hct
  refine ⟨(k.off ⟨h.1, fun t e => absurd e (hns t)⟩).1, fun x' hx' => ?_, fun hm => h.2.2.1 (k.rel _ hm),
    fun hr x' hx' => ?_⟩
  swap
  · have hr0 : σ.schedulerAction = .resumeCurThread := by
      rcases k.act with e | e
      · exact e ▸ hr
      · rw [e] at hr; cases hr
    obtain ⟨x0, hx0, hs⟩ := k.ctSt hr x' hx'
    rw [hs]; exact h.2.2.2 hr0 x0 hx0
  obtain ⟨x, hx, e⟩ := k.ctSc x' hx'
  rw [k.csc]
  rcases h.2.1 x hx with e0 | e0
  · rcases e with e | e
    · exact Or.inl (e.trans e0)
    · exact Or.inl e
  · rcases e with e | e
    · exact Or.inr (e.trans e0)
    · exact Or.inl e

/-- **The loop's body invariant** (module docstring). -/
def DelBodyInvA (ct : ObjRef) (m : McState) (σ : State Unit) : Prop :=
  BodyOKA σ m ∧ σ.curThread = ct ∧ (∀ t, σ.schedulerAction ≠ .switchThread t) ∧ DelBudA σ ∧ DelPreSchedA ct σ

/-- The thread bound to an active non-idle current SC is outside the release queue (`BodyOKA.owner` without its
`consumedTime` guard: the preemption point's clock tick can make the guard true, and no recorded invariant links
`scTcb` back to the thread's SC pointer). -/
def DelOwn0A (σ : State Unit) : Prop :=
  ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → scActive y = true → σ.curSc ≠ idleScPtr →
    ∀ o, y.scTcb = some o → o ∉ σ.releaseQueue

/-- (chg) `DelOwn0A` with the current SC chargeable (`CurScChargeableA`), carried by the deletion loop to the
preempted exit, where `afterPreemptA`'s `chargeable` premise comes from it. -/
def DelOwnA (σ : State Unit) : Prop := DelOwn0A σ ∧ CurScChargeableA σ

/-- **The preempted exit's body facts** (no switch is pending, as in the loop). -/
def DelBodyPreA (ct : ObjRef) (m : McState) (σ : State Unit) : Prop :=
  BodyPreA σ m ∧ σ.curThread = ct ∧ (∀ t, σ.schedulerAction ≠ .switchThread t) ∧ DelPreSchedA ct σ ∧ DelOwnA σ

/-- `W` with the body invariant. -/
def DelWBodyA {S A : Type} (W : DelWA S A) (ct : ObjRef) (m : McState) : DelWA S A :=
  fun s a σ G => W s a σ G ∧ DelBodyInvA ct m σ ∧ DelOwnA σ

/-- `Wp` (the preempted exit) with the body facts. -/
def DelWBodyPA {S A : Type} (W : DelWA S A) (ct : ObjRef) (m : McState) : DelWA S A :=
  fun s a σ G => W s a σ G ∧ DelBodyPreA ct m σ

/-- **The exit clause of a deletion**, by result. -/
def DelBodyEndA (σ σ' : State Unit) (m : McState) (r : core.result.Result Unit error.Exc) : Prop :=
  match r with
  | .Err .Preempted => BodyPreA σ' m ∧ σ'.curThread = σ.curThread ∧ (∀ t, σ'.schedulerAction ≠ .switchThread t) ∧
      DelPreSchedA σ.curThread σ' ∧ DelOwnA σ'
  | _ => BodyEndA σ σ' m

/-- **`BodyOKA` across one hook step** (labels: writes after the delete). -/
theorem BodyOKA.stepA {σ σ' : State Unit} {m : McState} {ct : ObjRef}
    (h : DelBodyInvA ct m σ) (k : DelStepA σ σ') : DelBodyInvA ct m σ' := by
  obtain ⟨B, hct, hns, BB, PS⟩ := h
  have PS' := PS.stepA hct hns k
  have hd : ∀ y' y : SchedContext, y'.scRefills = y.scRefills → refillHd y' = refillHd y := fun y' y e => by
    unfold refillHd; rw [e]
  have ha : ∀ y' y : SchedContext, y'.scRefillMax = y.scRefillMax → scActive y' = scActive y := fun y' y e => by
    unfold scActive; rw [e]
  -- the old object behind a new one at the current SC, with the frame case
  have key : ∀ y' n, σ'.kheap σ'.curSc = some (.schedContext y' n) →
      ∃ y, σ.kheap σ.curSc = some (.schedContext y n) ∧
        ((y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb) ∨
          (σ.curSc ≠ idleScPtr ∧ scActive y' = false) ∨
        (y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ ∀ o, y'.scTcb = some o → o ∉ σ'.releaseQueue)) := by
    intro y' n hy'
    rw [k.csc] at hy'
    obtain ⟨y, hy, hc⟩ := k.sc y' n hy'
    exact ⟨y, hy, hc⟩
  have nsw : ∀ t, σ'.schedulerAction ≠ .switchThread t := fun t e => by
    rcases k.act with e2 | e2
    · exact hns t (e2.symm.trans e)
    · rw [e2] at e; cases e
  have BB' : DelBudA σ' := by
    intro y' n hk hg
    obtain ⟨y, hy, hc⟩ := key y' n hk
    rw [k.csc] at hg
    have hc' : (y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax) ∨
        (σ.curSc ≠ idleScPtr ∧ scActive y' = false) := by
      rcases hc with ⟨e1, e2, -⟩ | h | ⟨e1, e2, -⟩
      exacts [Or.inl ⟨e1, e2⟩, Or.inr h, Or.inl ⟨e1, e2⟩]
    rcases hc' with ⟨e1, e2⟩ | ⟨hni, hf⟩
    · have hg' : σ.curSc = idleScPtr ∨ scActive y = true := by
        rcases hg with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [← ha _ _ e2]; exact h)
      obtain ⟨r1, r2⟩ := BB y n hy hg'
      constructor
      · intro z j hz
        rw [hk] at hz
        obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
        rw [hd _ _ e1, k.cons, k.time]
        exact r1 y n hy
      · intro hpos z j hz hactive
        rw [hk] at hz
        obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
        rw [k.cons] at hpos
        have := r2 hpos y n hy (fun h => by
          rw [← ha _ _ e2]; exact hactive (by rw [k.csc]; exact h))
        rw [hd _ _ e1, k.cons, k.time]
        exact this
    · rcases hg with h | h
      · exact absurd (k.csc ▸ h) hni
      · rw [hf] at h; cases h
  refine ⟨⟨⟨?_, fun y' n hk hg _ => BB' y' n hk hg, fun h x hx => ?_⟩, fun t e => absurd e (nsw t), fun h => ?_,
    fun y' n hk hac hni hcn o ho => ?_⟩, k.cur.trans hct, nsw, BB', PS'⟩
  · have := B.validTime
    unfold ValidMachineTimeA at this ⊢
    rw [k.time, k.last]; exact this
  · have hr := h
    rcases k.act with e | e
    · rw [e] at h
      obtain ⟨x0, hx0, hs⟩ := k.ctSt hr x (by rw [k.cur] at hx; exact hx)
      have hx0' : σ.kheap σ.curThread = some (.tcb x0) := hx0
      rw [hs]; exact B.ctAct h x0 hx0'
    · rw [e] at h; cases h
  · rw [k.csc]; exact B.scNotIdle (fun e => h (k.csc.trans e))
  · obtain ⟨y, hy, hc⟩ := key y' n hk
    rw [k.csc] at hni
    rcases hc with ⟨e1, e2, e3⟩ | ⟨-, hf⟩ | ⟨-, -, hn⟩
    rotate_left
    · rw [hf] at hac; cases hac
    · exact hn o ho
    · rw [e3] at ho
      have hac' : scActive y = true := by rw [← ha _ _ e2]; exact hac
      exact fun hm => B.owner y n hy hac' hni (by rw [← k.cons]; exact hcn) o ho (k.rel _ hm)
  
section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **`CnodeDelOutA` with the body-end clause** (the frozen output of CNode Delete / Revoke). -/
def CnodeDelBodyOutA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64)
    (n : Nat) (m : Fl4SpecA64.McState) (ar : machine.Arch A) (Clock : A → Fl4SpecA64.MachineState → Prop) (ipa : U64)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (msp : Fl4SpecA64.SEMonad Unit Fl4SpecA64.CnodeInvocation) :
    core.result.Result Unit error.Exc × S × A → Prop
  | (r, s3, a3) =>
    (∃ e e', r = .Err e ∧ s3 = s ∧ a3 = a ∧ msp.run σ = ({(.error e', σ)}, False) ∧ SysErrRelA e e' ∧
      BodyEndA σ σ m) ∨
    ∃ inv σ1 σ3 G', msp.run σ = ({(.ok inv, σ)}, False) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((r = .Ok () ∧ (.ok (), σ3) ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1) ∨
        (r = .Err .Preempted ∧ (.error (), σ3) ∈ ((Fl4SpecA64.fl4InvokeCnode (Z := Unit) inv).run σ1).1)) ∧
      ∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
        (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
        JStage3A st AR { Z with G := G', Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
          (J5A st) (J7A st (J7R2A st ar ipa)) s3 a3 σ3 m ∧ DelBodyEndA σ σ3 m r ∧ Clock a3 σ3.machineState

end

end

end Fl4ProofsA64.P3

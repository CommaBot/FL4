/-
P3 (AArch64, A64-P3 DelBodyA, Step 0 freeze): **the body-end frame of the deletion loop** (statements only).

Every dispatch arm must end in `BodyEndA`; after a generic `cdt::delete` nothing provided it. The loop carries a
state invariant beside its record (as `DelXSV` carries `SchedValidA`):

* `DelBodyInvA ct m σ`: `BodyOKA σ m`, the current thread is still `ct`, and no switch is pending (the loop's
  steps end in `reschedule_required` or leave the action; `SwA` is then trivial).
* `BodyPreA σ m`: `BodyOKA` less `OffOKA`. The preemption point's `Preempted` exit may leave the head insufficient
  (the spec throws exactly then), so only `OffReadyA` can be promised there; the exit's `check_budget` /
  `charge_budget` (`check_budget_entry_refinesA`) need `CurInvA` and `OffReadyA`, not `OffOKA`.
* `DelWBodyA W ct m` / `DelWBodyPA W ct m`: a loop invariant `W` with the body facts (the hooks' `W` / `Wx` /
  `Wp` become `DelWBodyA (DelWTopA ..)` / `DelWBodyA (DelWxTopA ..)` / `DelWBodyPA (DelWTopA ..)`).
* `DelBodyEndA σ σ' m r`: the exit clause by result (`BodyEndA` on `Ok`, `BodyPreA` on `Preempted`).
* `CnodeDelBodyOutA`: `CnodeDelOutA` with that clause at the final state (and `BodyEndA σ σ m` on a decode error).

No named premise. New module (definitions only).
-/
import Fl4ProofsA64.P3.Stage3DelTopA
import Fl4ProofsA64.P3.Stage3TcbBodyA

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

theorem BodyOKA.toPre {σ : State Unit} {m : McState} (h : BodyOKA σ m) : BodyPreA σ m :=
  ⟨h.validTime, fun y n hk ha => (h.budget y n hk ha).1, h.ctAct, h.sw, h.scNotIdle, h.owner⟩

/-- **The per-step frame the hooks prove** (internals not frozen; see `BodyOKA.stepA`): current thread, time fields,
consumed time and current SC kept; the release queue only shrinks; the current SC object keeps refills / max / thread
or (for a non-idle current SC) is deactivated; the action is kept or `chooseNewThread` (never a switch); a resuming
current thread keeps its state. Time moves only at the preemption point, which has its own step. -/
structure DelStepA (σ σ' : State Unit) : Prop where
  cur : σ'.curThread = σ.curThread
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : ∀ t ∈ σ'.releaseQueue, t ∈ σ.releaseQueue
  sc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → ∃ y', σ'.kheap σ.curSc = some (.schedContext y' k) ∧
    ((y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax ∧ y'.scTcb = y.scTcb) ∨
      (σ.curSc ≠ idleScPtr ∧ scActive y' = false))
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  ctSt : σ'.schedulerAction = .resumeCurThread → ∀ x, σ'.kheap σ.curThread = some (.tcb x) →
    ∃ x0, σ.kheap σ.curThread = some (.tcb x0) ∧ x.tcbState = x0.tcbState

/-- **The loop's body invariant** (module docstring). -/
def DelBodyInvA (ct : ObjRef) (m : McState) (σ : State Unit) : Prop :=
  BodyOKA σ m ∧ σ.curThread = ct ∧ ∀ t, σ.schedulerAction ≠ .switchThread t

/-- **The preempted exit's body facts**. -/
def DelBodyPreA (ct : ObjRef) (m : McState) (σ : State Unit) : Prop := BodyPreA σ m ∧ σ.curThread = ct

/-- `W` with the body invariant. -/
def DelWBodyA {S A : Type} (W : DelWA S A) (ct : ObjRef) (m : McState) : DelWA S A :=
  fun s a σ G => W s a σ G ∧ DelBodyInvA ct m σ

/-- `Wp` (the preempted exit) with the body facts. -/
def DelWBodyPA {S A : Type} (W : DelWA S A) (ct : ObjRef) (m : McState) : DelWA S A :=
  fun s a σ G => W s a σ G ∧ DelBodyPreA ct m σ

/-- **The exit clause of a deletion**, by result. -/
def DelBodyEndA (σ σ' : State Unit) (m : McState) (r : core.result.Result Unit error.Exc) : Prop :=
  match r with
  | .Err .Preempted => BodyPreA σ' m ∧ σ'.curThread = σ.curThread
  | _ => BodyEndA σ σ' m

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **`CnodeDelOutA` with the body-end clause** (the frozen output of CNode Delete / Revoke). -/
def CnodeDelBodyOutA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64)
    (n : Nat) (m : Fl4SpecA64.McState) (ar : machine.Arch A) (ipa : U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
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
          (J5A st) (J7A st (J7R2A st ar ipa)) s3 a3 σ3 m ∧ DelBodyEndA σ σ3 m r

end

end

end Fl4ProofsA64.P3

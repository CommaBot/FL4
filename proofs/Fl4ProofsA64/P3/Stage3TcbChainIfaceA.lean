/-
P3 (aarch64, A64-P4 `tcbcfg`, CP0a): **the interface of a chain of TCB slot installs** (Configure, SetSpace, SetHighVSpace,
SetSchedParams): two definitions only, so that `JStage3A.delChainA` (CP0a) and `JStage3A.installTcbCapA` (CP0b) are written
against fixed statements.

* **`TcbMidA`**: the data at a *mid-invocation* state `(s, a, σ)` (after the caller's restart and `k ≥ 0` complete installs) that
  re-enters the delete engine: the unified record `JStage3A`, the scheduler facts (`SActA`, no pending switch), the delete body
  invariant against the chain's *entry* thread `ct` (`DelBodyInvA ct m σ`, `DelOwnA σ`), the time / clock facts
  (`DelPpTimeA Clock a σ` = `ValidMachineTimeA ∧ Clock ∧ CounterStepA ∧ CurEntryGA`) and the frame agreement `FrAgA st OS Ag s σ`
  (`Ag = ∅` when no buffer is installed). Every field is exported at `Ok` by `WPostA` (`DelWBodyA (DelWTopGA …)`) and kept by an
  install (`DelStepA`), so it is never a premise at a mid state.
* **`TcbChainOutA`**: the outcome of the *rest* of a chain from a state `σ`: `Ok` with the spec's invocation performed from the
  restarted state `σ1`, the record and `BodyEndA`; or `Preempted` with the spec's error, the record, `BodyPreA`, the exit facts
  `PreExitA` and `Clock` (the hpre carry; `TcbDelOutA` lacked the last two).

`JStage3A.delChainA` (CP0a): from `TcbMidA … s a σ` and a slot `sl` of the target, `cdt::delete st ar s a (cslotAddrA sl) true`
returns the post of `restartDelGA` at `(s, a, σ)` and the `TcbMidA` at the post state at `Ok`. `JStage3A.installTcbCapA` (CP0b):
`tcb.install_tcb_cap` at a `TcbMidA` state returns `TcbMidA` at the post state at `Ok` and the preempted exit at `Preempted`.
New module; no premise.
-/
import Fl4ProofsA64.P3.Stage3TcbDelGA
import Fl4ProofsA64.P3.Stage3LiftTcbBufA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **The mid-invocation state of a TCB install chain** (module docstring). `ct` is the chain's entry thread. -/
structure TcbMidA (AR : A → HwRootA → Prop) (Clock : A → Fl4SpecA64.MachineState → Prop) (ct : ObjRef)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (ar : machine.Arch A)
    (ipa : U64) (Ag : Set U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar ipa)) s a σ m
  sact : SActA σ
  nsw : ∀ u, σ.schedulerAction ≠ .switchThread u
  body : DelBodyInvA ct m σ
  own : DelOwnA σ
  time : DelPpTimeA Clock a σ
  fr : FrAgA st OS Ag s σ

/-- **The outcome of the rest of a chain** (module docstring), for the invocation `Inv` (the invoked slot's ghost name fixed) run from the restarted state `σ1`. -/
def TcbChainOutA (AR : A → HwRootA → Prop) (Clock : A → Fl4SpecA64.MachineState → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState)
    (ar : machine.Arch A) (ipa : U64) (σ σ1 : Fl4SpecA64.State Unit) (Inv : TcbInvocation)
    (r : core.result.Result Unit error.Exc) (s3 : S) (a3 : A) : Prop :=
  ∃ (σ3 : Fl4SpecA64.State Unit) (G' : MdbGhostA) (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
    (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
    JStage3A st AR { Z with G := G', Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
      (J5A st) (J7A st (J7R2A st ar ipa)) s3 a3 σ3 m ∧
    ((r = .Ok () ∧ ((.ok [], σ3) ∈ ((fl4InvokeTcb Inv).run σ1).1) ∧ Sched.BodyEndA σ σ3 m) ∨
      (r = .Err .Preempted ∧ ((.error (), σ3) ∈ ((fl4InvokeTcb Inv).run σ1).1) ∧
        BodyPreA σ3 m ∧ σ3.curThread = σ.curThread ∧ PreExitA σ3 ∧ Clock a3 σ3.machineState))

end

end

end Fl4ProofsA64.P3

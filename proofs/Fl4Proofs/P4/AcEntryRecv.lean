/-
P4 (DESIGN.md §9), X2 W4, x86: **the receive-class and yield syscalls' event bodies** (`fl4HandleSyscall`: `Recv`, `Wait`, `NBWait`, `NBRecv` are
`withoutPreemption (handleRecv blocking canReply)`; `Yield` is `withoutPreemption handleYield`).
* `handleRecv_kept` (`AcRecvS3b`) from the facts at the post-gate state (`ArmFacts`: `PasRefined`, `IpcInvA`, `VfhSpecA`, the thread is the subject's).
* `handleYield` is a charge-frame step (`IsFC`: `chargeBudget _ false` does not time out, the context writes are accounting), so
  `Integrity` and `PasRefined` follow from `FrameC` with the policy flag; no budget premise.
No other premise.
-/
import Fl4Proofs.P4.AcEntrySend
import Fl4Proofs.P4.AcYieldPre

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {τ : State Unit}

instance : IsFC (handleYield : SMonad Unit Unit) := by
  refine ⟨?_⟩
  unfold handleYield
  fcAll

theorem handleYield_kept (hm : aag.mayEditReadyQueues) (hp : PasRefined aag τ) {x : Unit × State Unit}
    (h : x ∈ ((handleYield : SMonad Unit Unit) τ).1) : Integrity aag τ x.2 ∧ PasRefined aag x.2 := by
  have F := (inferInstance : IsFC (handleYield : SMonad Unit Unit)).fc τ x h
  exact ⟨Integrity.of_frameC F hm, PasRefined.of_frameC hp F⟩

theorem sysRecvLike_body (hm : aag.mayEditReadyQueues) (F : ArmFacts aag τ) (blocking canReply : Bool) :
    ∀ y ∈ ((withoutPreemption (handleRecv blocking canReply : SMonad Unit Unit) : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := by
  intro y hy
  obtain ⟨a, s', h, e⟩ := liftE_mem hy
  rw [e]
  exact handleRecv_kept hm F.pas F.ipc F.vfh F.own blocking canReply h

theorem sysYield_body (hm : aag.mayEditReadyQueues) (F : ArmFacts aag τ) :
    ∀ y ∈ ((withoutPreemption (handleYield : SMonad Unit Unit) : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := by
  intro y hy
  obtain ⟨a, s', h, e⟩ := liftE_mem hy
  rw [e]
  exact handleYield_kept hm F.pas h

theorem sysRecv_body (hm : aag.mayEditReadyQueues) (F : ArmFacts aag τ) (rep : Bool) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysRecv : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := sysRecvLike_body hm F true true

theorem sysWait_body (hm : aag.mayEditReadyQueues) (F : ArmFacts aag τ) (rep : Bool) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysWait : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := sysRecvLike_body hm F true false

theorem sysNBWait_body (hm : aag.mayEditReadyQueues) (F : ArmFacts aag τ) (rep : Bool) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysNBWait : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := sysRecvLike_body hm F false false

theorem sysNBRecv_body (hm : aag.mayEditReadyQueues) (F : ArmFacts aag τ) (rep : Bool) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysNBRecv : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := sysRecvLike_body hm F false true

theorem sysYield_body' (hm : aag.mayEditReadyQueues) (F : ArmFacts aag τ) (rep : Bool) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysYield : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := sysYield_body hm F

end

end Fl4Proofs.P4

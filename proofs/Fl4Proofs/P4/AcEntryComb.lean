/-
P4 (DESIGN.md §9), X2 W4, x86: **the combined syscalls' event bodies** (`ReplyRecv`, `NBSendRecv`, `NBSendWait`: `fl4HandleSyscall`): read a capability
register, invoke it with `fl4HandleInvocationR rep false false true true`, and, if not preempted, `handleRecv`.
`sysComb_body`: the invocation half is `handleInvocation_dispatch`; the receive half is `handleRecv_kept` at the invocation's final state,
whose facts (`IpcInvA`, `VfhSpecA`, the current thread is the subject's) are the named premise **`hPost`** [J-bridge, W8: the P3 relation after the first half,
as A64's `RecvPreA`]. `hPost` speaks only of the states the first half reaches from `τ` on the capability reference the register holds. Open item: the
P3 → P4 transfer of these invariants across an invocation. No other premise.
-/
import Fl4Proofs.P4.AcEntryRecv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {τ : State Unit}

theorem sysComb_body [X86HwP] (hm : aag.mayEditReadyQueues) (Env : ArmEnv aag τ) (F : ArmFacts aag τ) (reg : Register)
    (rep : Bool) (b c : Bool) (rest : ∀ cptr, ArmRest aag τ false false true true cptr)
    (hPost : ∀ cptr τ2, (cptr, τ) ∈ ((getCapReg reg : SMonad Unit CapRef) τ).1 →
      (Except.ok (), τ2) ∈ ((fl4HandleInvocationR rep false false true true cptr : PMonad Unit Unit) τ).1 →
      IpcInvA τ2 ∧ VfhSpecA τ2 ∧ aag.objAbs τ2.curThread = aag.subject) :
    ∀ y ∈ ((do let cptr ← withoutPreemption (getCapReg reg : SMonad Unit CapRef)
               fl4HandleInvocationR rep false false true true cptr
               withoutPreemption (handleRecv b c : SMonad Unit Unit) : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 := by
  intro y hy
  rcases bindE_mem hy with ⟨cptr, s1, h1, h2⟩ | ⟨e, s1, h1, -⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1; simp at e'
  obtain ⟨a, s', ha, e⟩ := liftE_mem h1
  have es : s1 = s' := (Prod.mk.inj e).2
  have ec : cptr = a := by simpa using (Prod.mk.inj e).1
  have e0 : s' = τ := (roGetCapReg reg).ro τ _ ha
  rw [es, e0, ec] at h2
  rcases bindE_mem h2 with ⟨u, τ2, h3, h4⟩ | ⟨e, τ2, h3, h4⟩
  · have D := handleInvocation_dispatch rep Env F false false true true a (rest a) _ h3
    have ha' : (a, τ) ∈ ((getCapReg reg : SMonad Unit CapRef) τ).1 := by
      have h := ha
      rw [e0] at h
      exact h
    have hP := hPost a τ2 ha' (by cases u; exact h3)
    obtain ⟨a2, s2, hr, e2⟩ := liftE_mem h4
    have K := handleRecv_kept hm D.2 hP.1 hP.2.1 hP.2.2 b c hr
    rw [e2]
    exact ⟨Integrity.trans D.1 K.1, K.2⟩
  · have D := handleInvocation_dispatch rep Env F false false true true a (rest a) _ h3
    rw [h4]
    exact D

theorem sysReplyRecv_body [X86HwP] (hm : aag.mayEditReadyQueues) (Env : ArmEnv aag τ) (F : ArmFacts aag τ) (rep : Bool)
    (rest : ∀ cptr, ArmRest aag τ false false true true cptr)
    (hPost : ∀ cptr τ2, (cptr, τ) ∈ ((getCapReg replyRegister : SMonad Unit CapRef) τ).1 →
      (Except.ok (), τ2) ∈ ((fl4HandleInvocationR rep false false true true cptr : PMonad Unit Unit) τ).1 →
      IpcInvA τ2 ∧ VfhSpecA τ2 ∧ aag.objAbs τ2.curThread = aag.subject) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysReplyRecv : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 :=
  sysComb_body hm Env F replyRegister rep true true rest hPost

theorem sysNBSendRecv_body [X86HwP] (hm : aag.mayEditReadyQueues) (Env : ArmEnv aag τ) (F : ArmFacts aag τ) (rep : Bool)
    (rest : ∀ cptr, ArmRest aag τ false false true true cptr)
    (hPost : ∀ cptr τ2, (cptr, τ) ∈ ((getCapReg nbsendRecvDest : SMonad Unit CapRef) τ).1 →
      (Except.ok (), τ2) ∈ ((fl4HandleInvocationR rep false false true true cptr : PMonad Unit Unit) τ).1 →
      IpcInvA τ2 ∧ VfhSpecA τ2 ∧ aag.objAbs τ2.curThread = aag.subject) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysNBSendRecv : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 :=
  sysComb_body hm Env F nbsendRecvDest rep true true rest hPost

theorem sysNBSendWait_body [X86HwP] (hm : aag.mayEditReadyQueues) (Env : ArmEnv aag τ) (F : ArmFacts aag τ) (rep : Bool)
    (rest : ∀ cptr, ArmRest aag τ false false true true cptr)
    (hPost : ∀ cptr τ2, (cptr, τ) ∈ ((getCapReg replyRegister : SMonad Unit CapRef) τ).1 →
      (Except.ok (), τ2) ∈ ((fl4HandleInvocationR rep false false true true cptr : PMonad Unit Unit) τ).1 →
      IpcInvA τ2 ∧ VfhSpecA τ2 ∧ aag.objAbs τ2.curThread = aag.subject) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysNBSendWait : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 :=
  sysComb_body hm Env F replyRegister rep true false rest hPost

end

end Fl4Proofs.P4

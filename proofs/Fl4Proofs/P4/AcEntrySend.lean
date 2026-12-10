/-
P4 (DESIGN.md §9), X2 W4, x86: **the send-class syscalls' event bodies** (`Send`, `NBSend`, `Call`: `fl4HandleSyscall`): read the capability
register, then `fl4HandleInvocationR rep calling blocking donate false` (`handleInvocation_dispatch`). `sysInv_body`: that two-step body keeps
`Integrity ∧ PasRefined` from the facts at the post-budget-gate state (`ArmFacts`, W8) and the `ArmRest` hook (notification/TCB/SchedContext/IRQControl,
CNode/Untyped/arch). `sysSend_body`, `sysNBSend_body`, `sysCall_body` fix the flags of `fl4HandleSyscall`. No other premise.
-/
import Fl4Proofs.P4.AcEntrySys
import Fl4Proofs.P4.AcDispatchS3b
import Fl4Proofs.P4.AcRecvS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {τ : State Unit}

/-- `getCapReg`, then the invocation of the capability named by it. -/
theorem sysInv_body [X86HwP] (Env : ArmEnv aag τ) (F : ArmFacts aag τ) (reg : Register) (rep calling blocking donate : Bool)
    (rest : ∀ cptr, ArmRest aag τ blocking calling donate false cptr) :
    ∀ y ∈ ((do let cptr ← NonDetE.liftE (getCapReg reg : SMonad Unit CapRef)
               fl4HandleInvocationR rep calling blocking donate false cptr : PMonad Unit Unit) τ).1,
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
  exact handleInvocation_dispatch rep Env F calling blocking donate false a (rest a) y h2

theorem sysSend_body [X86HwP] (Env : ArmEnv aag τ) (F : ArmFacts aag τ) (rep : Bool)
    (rest : ∀ cptr, ArmRest aag τ true false false false cptr) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysSend : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 :=
  sysInv_body Env F cap_register rep false true false rest

theorem sysNBSend_body [X86HwP] (Env : ArmEnv aag τ) (F : ArmFacts aag τ) (rep : Bool)
    (rest : ∀ cptr, ArmRest aag τ false false false false cptr) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysNBSend : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 :=
  sysInv_body Env F cap_register rep false false false rest

theorem sysCall_body [X86HwP] (Env : ArmEnv aag τ) (F : ArmFacts aag τ) (rep : Bool)
    (rest : ∀ cptr, ArmRest aag τ true true true false cptr) :
    ∀ y ∈ ((fl4HandleSyscall (Z := Unit) rep .sysCall : PMonad Unit Unit) τ).1,
      Integrity aag τ y.2 ∧ PasRefined aag y.2 :=
  sysInv_body Env F cap_register rep true true true rest

end

end Fl4Proofs.P4

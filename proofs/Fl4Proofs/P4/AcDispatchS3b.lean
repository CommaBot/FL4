/-
P4 (DESIGN.md §9), X2 W4, x86: **the invocation of the current thread, over every capability kind**
(`handleInvocation_dispatch`): the shell (`AcShellS3b`) with `DecPost` dispatched on the looked-up cap.
Proved here: endpoint, Reply, IRQHandler, Domain, SchedControl and the cap kinds that only fail (`AcShellArmsS3b`).
`ArmRest` is the **named hook** for the other kinds, each a `DecPost` statement at decoder outcomes of a looked-up cap:
notification, TCB, SchedContext (mine, next), IRQControl (mine, next), CNode, Untyped and arch (S2f).
Premises: the facts at the invocation's start (`ArmFacts`, W8: from the P3 relation), `ArmEnv` (policy flags, no other premise).
-/
import Fl4Proofs.P4.AcShellArmsS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ : State Unit}

/-- The cap kinds `DecPost` is left to `ArmRest` for. -/
def RestCase (cap : Cap) : Prop :=
  (∃ p b R, cap = .notificationCap p b R) ∨ (∃ t, cap = .threadCap t) ∨ (∃ sc n, cap = .schedContextCap sc n) ∨
    cap = .irqControlCap ∨ (∃ o bits g, cap = .cnodeCap o bits g) ∨ (∃ d p n f, cap = .untypedCap d p n f) ∨
    (∃ c, cap = .archObjectCap c)

/-- **Hook**: `DecPost` in the `RestCase`s, at decoder outcomes for looked-up caps. -/
def ArmRest (aag : PASX L) (σ : State Unit) (blocking calling donate first : Bool) (cptr : CapRef) : Prop :=
  ∀ (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap) (ex : List (Cap × CslotPtr))
    (buffer : Option ObjRef), LookedUp aag σ slot cap ex → RestCase cap → ∀ r s',
    (r, s') ∈ ((fl4DecodeInvocation first label args cptr slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1 → DecPost aag σ blocking calling donate r s'

/-- The policy flags and the facts the proved arms use. -/
structure ArmEnv (aag : PASX L) (σ : State Unit) : Prop where
  mq : aag.mayEditReadyQueues
  /-- Only a subject that holds the Domain cap needs to be allowed to change domains. -/
  domains : ∀ slot : CslotPtr, aag.objAbs slot.1 = aag.subject → capsOfState σ slot = some .domainCap → aag.mayChangeDomains

/-- **The current thread's invocation** (module docstring). -/
theorem handleInvocation_dispatch [X86HwP] (rep : Bool) (Env : ArmEnv aag σ) (F : ArmFacts aag σ)
    (calling blocking donate first : Bool) (cptr : CapRef)
    (rest : ArmRest aag σ blocking calling donate first cptr) :
    ∀ y ∈ ((fl4HandleInvocationR rep calling blocking donate first cptr : PMonad Unit Unit) σ).1,
      Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  refine handleInvocation_shell rep Env.mq F.pas F.ipc F.vfh F.own F.tcb F.buf calling blocking donate first cptr ?_
  intro label args slot cap ex buffer LU r s' h
  by_cases hr : RestCase cap
  · exact rest label args slot cap ex buffer LU hr r s' h
  have noOk : (∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation first label args cptr slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1) → DecPost aag σ blocking calling donate r s' :=
    decPost_fail F h
  cases cap with
  | endpointCap p b R => exact decPost_endpoint F LU h Env.mq rfl
  | replyCap p R => exact decPost_reply F LU h Env.mq rfl
  | irqHandlerCap irq => exact decPost_irqHandler F LU h rfl Env.mq
  | domainCap => exact decPost_domain F LU h Env.mq (Env.domains _ LU.cap.own LU.cap.cap) rfl
  | schedControlCap => exact decPost_schedControl F LU h Env.mq rfl
  | notificationCap p b R => exact absurd (Or.inl ⟨p, b, R, rfl⟩) hr
  | threadCap t => exact absurd (Or.inr (Or.inl ⟨t, rfl⟩)) hr
  | schedContextCap sc k => exact absurd (Or.inr (Or.inr (Or.inl ⟨sc, k, rfl⟩))) hr
  | irqControlCap => exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hr
  | cnodeCap o bits g => exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, bits, g, rfl⟩))))) hr
  | untypedCap d p n f =>
    exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, p, n, f, rfl⟩)))))) hr
  | archObjectCap c =>
    exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl⟩)))))) hr
  | _ =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    exact throw_no hx

end

end Fl4Proofs.P4

/-
P4 (DESIGN.md §9), S3b, AArch64: **the invocation of the current thread, over every capability kind**
(`handleInvocation_entry`): the shell with `DecPost` dispatched on the looked-up cap, the facts at the post-budget state
taken from the syscall-entry record.

`ArmRest` is what is **not yet proved** (a follow-up line): `DecPost` for notification, TCB and SchedContext caps, and
for the VCPU InjectIRQ label. Other premises: `ArchInvOk` **[W]**, `ArchFinOk` **[W]**, `FinRest` and `hDel`/`hDelSrc`
(S2f's hooks), the policy flags, [P] constants, and the current thread's running state. New module.
-/
import Fl4ProofsA64.P4.AcShellArmsS3b
import Fl4ProofsA64.P4.AcInvUtA
import Fl4ProofsA64.P4.AcUtEntry
import Fl4ProofsA64.P4.AcIpcInv
import Fl4ProofsA64.P4.AcVfhBridgeA

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4AcBase Fl4Spec
  Fl4SpecA64 Classical
open Aeneas Aeneas.Std

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

/-- The cap kinds and the label `DecPost` is not yet proved for. -/
def RestCase (cap : Cap) (label : Data) : Prop :=
  (∃ p b R, cap = .notificationCap p b R) ∨ (∃ t, cap = .threadCap t) ∨ (∃ sc n, cap = .schedContextCap sc n) ∨
    fl4LabelOf label = archL .armVCPUInjectIRQ

/-- **Not yet proved**: `DecPost` in the `RestCase`s, at decoder outcomes for looked-up caps. -/
def ArmRest (aag : PASA L) (σ : State Unit) (blocking calling donate first : Bool) (cptr : CapRef) : Prop :=
  ∀ (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap) (ex : List (Cap × CslotPtr))
    (buffer : Option ObjRef), LookedUp aag σ slot cap ex → RestCase cap label → ∀ r s',
    (r, s') ∈ ((fl4DecodeInvocation calling first label args cptr slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1 → DecPost aag σ blocking calling donate r s'

/-- The policy flags, platform constants and hooks the arms use. -/
structure ArmEnv (aag : PASA L) : Prop where
  mq : aag.mayEditReadyQueues
  domains : aag.mayChangeDomains
  grant : aag.subject ∈ aag.replyGrantLabels
  limit : fl4MaxReleaseTime = MAX_RELEASE_TIME
  minBudget : fl4MinBudget = MIN_BUDGET
  chunk : ResetChunkBitsP
  arch : ArchInvOk aag
  finRest : FinRest aag FinK
  archFin : ArchFinOk aag FinK
  del : ∀ sl : CslotPtr, aag.objAbs sl.1 = aag.subject → PIV aag (capDeleteOne sl : SMonad Unit Unit)
  delSrc : ∀ sl src c, aag.objAbs sl.1 = aag.subject → ∀ s : State Unit, PasRefined aag s →
    capsOfState s src = some c → ∀ x ∈ ((capDeleteOne sl : SMonad Unit Unit) s).1, capsOfState x.2 src = some c

/-- **The current thread's invocation, at the syscall-entry record.** -/
theorem handleInvocation_entry {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type}
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
    {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {m : McState}
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (Env : ArmEnv aag) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (htcb : ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState)
    (calling blocking donate first : Bool) (cptr : CapRef)
    (rest : ArmRest aag σ blocking calling donate first cptr) :
    ∀ y ∈ ((fl4HandleInvocationR false calling blocking donate first cptr : PMonad Unit Unit) σ).1,
      Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  have I : IpcInvA σ := IpcInvA.ofEntry X
  have hv : VfhSpecA σ := vfhSpec_of_entry X.toJStage3A
  have hbuf : BufFactsA σ σ.curThread := by
    obtain ⟨t, ht, -⟩ := htcb
    exact ⟨t, ht, (I.buf ht).1, (I.buf ht).2⟩
  have F : ArmFacts aag σ := ⟨hp, I, hv, hown, htcb, hbuf,
    ⟨S, st, _, A, ar, nA, AR, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, n, s, a, m, X⟩⟩
  refine handleInvocation_shell Env.mq hp I hv hown htcb hbuf calling blocking donate first cptr ?_
  intro label args slot cap ex buffer LU r s' h
  by_cases hr : RestCase cap label
  · exact rest label args slot cap ex buffer LU hr r s' h
  have hl : fl4LabelOf label ≠ archL .armVCPUInjectIRQ := fun e => hr (Or.inr (Or.inr (Or.inr e)))
  have noOk : (∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation calling first label args cptr slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1) → DecPost aag σ blocking calling donate r s' := decPost_fail F hl h
  cases cap with
  | endpointCap p b R => exact decPost_endpoint F LU hl h Env.mq rfl
  | replyCap p R => exact decPost_reply F LU hl h Env.mq rfl
  | irqControlCap => exact decPost_irqControl F LU hl h rfl
  | irqHandlerCap irq => exact decPost_irqHandler F LU hl h rfl Env.del Env.delSrc
  | domainCap => exact decPost_domain F LU hl h Env.mq Env.domains rfl
  | schedControlCap => exact decPost_schedControl F LU hl h Env.mq Env.limit Env.minBudget rfl
  | cnodeCap o bits g => exact decPost_cnode F LU hl h Env.mq Env.finRest Env.archFin rfl
  | untypedCap dev p sz f =>
    exact decPost_untyped F LU hl h rfl (utValid_of_entry X.toJStage3A LU.cap.holder LU.cap.cap)
      (pasCurDomain_of_entry X hp hown) Env.chunk Env.grant
  | archObjectCap c => exact decPost_arch F LU hl h Env.arch rfl
  | notificationCap p b R => exact absurd (Or.inl ⟨p, b, R, rfl⟩) hr
  | threadCap t => exact absurd (Or.inr (Or.inl ⟨t, rfl⟩)) hr
  | schedContextCap sc k => exact absurd (Or.inr (Or.inr (Or.inl ⟨sc, k, rfl⟩))) hr
  | _ =>
    refine noOk (fun oper s hx => ?_)
    unfold fl4DecodeInvocation at hx
    exact throw_no hx

end

end Fl4ProofsA64.P4

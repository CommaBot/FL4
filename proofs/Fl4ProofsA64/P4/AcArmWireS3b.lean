/-
P4 (DESIGN.md §9), S3b, AArch64: **`ArmRest` at the syscall-entry record** (`armRest_entry`): S3b-A's `armRest_of_facts` with the
facts it takes from the entry (`ArmFacts`, `NtfnQueueBlockedA` by `sigSet_queueBlocked`) derived, and its remaining named
premises bundled as `RestHooksA`, so the Send and combined entry tops carry one hook record instead of `ArmRest`.

`RestHooksA` (all **not yet theorems**, S3b-A2 / S2f / line (b) replace them): `TcbHooks` (`susp`/`restart` S2f's c1,
the bound-SC ownership clause is `TcbHooks.sched` / `TcbScLink`, with `InstKeeps`), `hnw` (from `AcInvFrA`), `FinFacts` at the post-budget state (`Inv0`, `NotRecvBound`: line (b)),
`hNtfn` (design clause), `hYield` (retired with line (b)), `hFl` (VCPU flush keeps TCBs), `hNV` (the inject label's decoder
outside a VCPU cap). New module.
-/
import Fl4ProofsA64.P4.AcArmRestS3b
import Fl4ProofsA64.P4.AcEntryTwoStageS3b

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4AcBase Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {Lb : Type}

/-- The named hooks of `armRest_of_facts` (module docstring), at the post-budget record `σ`. -/
structure RestHooksA (aag : PASA Lb) (σ : State Unit) : Prop where
  hk : TcbHooks aag
  hnw : ∀ (c : Cap × CslotPtr) (a : ArchCap), c.1 = .archObjectCap a → a.isFrameCap = true →
    a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64
  fin : FinFacts σ
  hNtfn : ∀ sc s k' n, σ.kheap sc = some (.schedContext s k') → s.scNtfn = some n →
    (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy
  hYield : ∀ (σp : State Unit) sc', YieldPre aag sc' σp
  hFl : ∀ (vc : ObjRef) (τ : State Unit) (x : Unit × State Unit),
    x ∈ ((fl4VcpuFlush vc : SMonad Unit Unit) τ).1 → x.2.curThread = τ.curThread ∧
      ∀ q tc, τ.kheap q = some (.tcb tc) → x.2.kheap q = some (.tcb tc)
  hNV : ∀ (calling first : Bool) (cptr : CapRef) (label : Data) (args : List Data) (slot : CslotPtr) (cap : Cap)
    (ex : List (Cap × CslotPtr)) (buffer : Option ObjRef) (a : ArchCap), (∀ v, a ≠ ArchCap.vcpuCap v) →
    cap = .archObjectCap a → fl4LabelOf label = archL .armVCPUInjectIRQ →
    IsROE (fl4DecodeInvocation calling first label args cptr slot cap ex buffer : SEMonad Unit Fl4Invocation) ∧
    ∀ oper s, (Except.ok oper, s) ∉ ((fl4DecodeInvocation calling first label args cptr slot cap ex buffer :
      SEMonad Unit Fl4Invocation) σ).1

section
variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`ArmRest` at the syscall-entry record.** -/
theorem armRest_entry {aag : PASA Lb}
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (Env : ArmEnv aag) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (htcb : ∃ t, σ.kheap σ.curThread = some (.tcb t) ∧ IdleSt t.tcbState)
    (hMax : kernelConfig.maxIRQ = 5375) (H' : RestHooksA aag σ)
    (blocking calling donate first : Bool) (cptr : CapRef) : ArmRest aag σ blocking calling donate first cptr := by
  have I : IpcInvA σ := IpcInvA.ofEntry X
  have hbuf : BufFactsA σ σ.curThread := by
    obtain ⟨t, ht, -⟩ := htcb
    exact ⟨t, ht, (I.buf ht).1, (I.buf ht).2⟩
  have F : ArmFacts aag σ := ⟨hp, I, vfhSpec_of_entry X.toJStage3A, hown, htcb, hbuf,
    ⟨S, st, ‹_›, A, ar, nA, AR, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, n, s, a, m, X⟩⟩
  exact armRest_of_facts F Env.mq Env.finRest Env.archFin H'.hk H'.hnw H'.fin.1 H'.fin.2
    (sigSet_queueBlocked hMax X.toJStage3A) H'.hNtfn H'.hYield H'.hFl
    (fun label args slot cap ex buffer a' hv hc hL => H'.hNV calling first cptr label args slot cap ex buffer a' hv hc hL)

end

end

end Fl4ProofsA64.P4

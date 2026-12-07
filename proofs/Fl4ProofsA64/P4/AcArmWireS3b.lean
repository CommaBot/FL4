/-
P4 (DESIGN.md §9), S3b, AArch64: **`ArmRest` at the syscall-entry record** (`armRest_entry`): S3b-A's `armRest_of_factsB` with the
facts it takes from the entry (`ArmFacts`, `NtfnQueueBlockedA` by `sigSet_queueBlocked`) derived, and its remaining named
premises bundled as `RestHooksA`, so the Send and combined entry tops carry one hook record instead of `ArmRest`.

`RestHooksA` (all **not yet theorems**, S2f / line (b) replace them): `TcbHooks` (`susp`/`restart` S2f's c1,
`TcbHooks.sched` is `schedHookU`), `FinFacts` at the post-budget state (`Inv0`: line (b)),
`hYield` (retired with line (b)). `ArchInvOk` is `ArmEnv.arch`
(`ArchInvOk.of_ipa`: only the platform width remains). New module.
-/
import Fl4ProofsA64.P4.AcArmRestS3b
import Fl4ProofsA64.P4.AcArmRestNv
import Fl4ProofsA64.P4.AcFinLinks
import Fl4ProofsA64.P4.AcEntryTwoStageS3b
import Fl4ProofsA64.P4.AcTcbScLArch

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4AcBase Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {Lb : Type}

/-- The TCB hooks still unproved: `TcbHooks` without `sched` (`schedHookU`). -/
structure TcbDebtA (aag : PASA Lb) : Prop where
  susp : ∀ t, aag.objAbs t = aag.subject → PIV aag (suspend t : SMonad Unit Unit)
  restart : ∀ t, aag.objAbs t = aag.subject → PIV aag (fl4TcbRestart t : SMonad Unit Unit)
  rr : ∀ (σp : State Unit) t sS n arch, BufFactsA σp σp.curThread →
    ∀ y ∈ ((fl4InvokeTcb (.readRegisters t sS n arch) : PMonad Unit (List Data)) σp).1,
      y.2.curThread = σp.curThread ∧ BufFactsA y.2 σp.curThread
  sf : ∀ (σp : State Unit) t c s,
    ∀ y ∈ ((invokeFl4Tcb (.setFlags t c s) : PMonad Unit (List Data)) σp).1, y.2.curThread = σp.curThread

/-- The named hooks of `armRest_of_factsB` (module docstring), at the post-budget record `σ`. -/
structure RestHooksA (aag : PASA Lb) (σ : State Unit) : Prop where
  hk : TcbDebtA aag
  fin : FinFacts σ
  hYield : ∀ (σp : State Unit) sc', YieldPre aag sc' σp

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
  exact armRest_of_factsB F Env.mq Env.finRest Env.archFin Env.arch
    { susp := H'.hk.susp, restart := H'.hk.restart, sched := schedHookU, rr := H'.hk.rr, sf := H'.hk.sf } H'.fin (sigSet_boundShape hMax X.toJStage3A)
    (sigSet_queueBlocked hMax X.toJStage3A)
    (fun sl sc k hh hc => (Links.ofEntry X.toJStage3A).noIdleSc sc k ⟨sl, hh, hc⟩) H'.hYield

end

end

end Fl4ProofsA64.P4

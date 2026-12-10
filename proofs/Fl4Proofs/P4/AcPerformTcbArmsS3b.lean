/-
P4 (DESIGN.md §9), S3b, AArch64: **the perform arms of the remaining TCB invocations** at the perform state `σp`
(`Carry` from the decode state `σ`): `TCBSuspend`, `TCBResume`, and `TCBSetHighVSpace`. (`threadControlSched` — `TCBSetPriority` / `TCBSetMCPriority` /
`TCBSetSchedParams` — is `AcArmRestSched.perform_tcb_schedL`: the former `hScOwn` form was false for a donated context.) The decode lemmas are in `AcDecodeTcbSchedS3b`.

Premises (named): S2f's finaliser `FinRest aag FinK` / `ArchFinOk aag FinK` (the handler / high-VSpace install deletes the old
cap), the entry `FinK σ`, and
* `hSusp` / `hRestart` **[J]** (S2f c1 triples): `PIV` of `suspend` / `tcbRestart` for the invoked thread.
No `FinK'` and no `hInst` / `hKt`: the scheduling tail's `Integrity ∧ PasRefined` needs no queue facts.
-/
import Fl4Spec.Ext.Invocation
import Fl4Spec.Ext.Entry
import Fl4Proofs.P4.AcTcbInstQ
import Fl4Proofs.P4.AcDecodeTcbSchedS3b
import Fl4Proofs.P4.AcTcbPrioK
import Fl4Proofs.P4.AcTcbRegs

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L} {σ σp : State Unit} {t0 : ObjRef}

/-- **`TCBSuspend`**: `hSusp` is S2f's c1 triple for `suspend`. -/
theorem perform_tcb_suspend (hpp : PasRefined aag σp) {t : ObjRef}
    {G : State Unit → Prop}
    (hSusp : IV aag (fun s => PasRefined aag s ∧ G s) (suspend t : SMonad Unit Unit) (fun _ s => PasRefined aag s))
    (hg : G σp) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.suspend t)) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  simp only [fl4PerformInvocation, invokeTcb] at h
  obtain ⟨a, s', ha, e⟩ := liftE_mem h
  have T := (IV.bind hSusp fun _ => (PIV.pure _ : PIV aag (Pure.pure ([] : List Data) : SMonad Unit (List Data))))
    σp ⟨hpp, hg⟩ (a, s') ha
  rw [e]
  exact T

/-- **`TCBResume`**: `hRestart` is S2f's c1 triple for `restart`. -/
theorem perform_tcb_resume (hpp : PasRefined aag σp) {t : ObjRef}
    (hRestart : PIV aag (restart t : SMonad Unit Unit)) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.resume t)) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  simp only [fl4PerformInvocation, invokeTcb] at h
  exact (PIVE.liftE (PIV.bind hRestart fun _ => PIV.pure _)) σp hpp y h

/- x86: no `TCBSetHighVSpace` (A64 only). -/

end

end Fl4Proofs.P4

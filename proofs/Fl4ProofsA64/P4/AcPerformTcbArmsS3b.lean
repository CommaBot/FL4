/-
P4 (DESIGN.md §9), S3b, AArch64: **the perform arms of the remaining TCB invocations** at the perform state `σp`
(`Carry` from the decode state `σ`): `TCBSetPriority` / `TCBSetMCPriority` / `TCBSetSchedParams` (`threadControlSched`),
`TCBSuspend`, `TCBResume`, and `TCBSetHighVSpace`. The decode lemmas are in `AcDecodeTcbSchedS3b`.

Premises (named): S2f's finaliser `FinRest aag FinK` / `ArchFinOk aag FinK` (the handler / high-VSpace install deletes the old
cap), the entry `FinK σ`, and
* `hScOwn` **[J]** (S3b entry layer; `unbindOwn_piv`): only for the `none` scheduling-context argument (unbind the target's own
  context): that context is the subject's. The decode cannot decide it (the invocation holds no scheduling-context cap).
* `hSusp` / `hRestart` **[J]** (S2f c1 triples): `PIV` of `suspend` / `fl4TcbRestart` for the invoked thread.
No `FinK'` and no `hInst` / `hKt`: the scheduling tail's `Integrity ∧ PasRefined` needs no queue facts.
-/
import Fl4ProofsA64.P4.AcDecodeTcbSchedS3b
import Fl4ProofsA64.P4.AcTcbPrioK
import Fl4ProofsA64.P4.AcTcbRegs

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ σp : State Unit} {t0 : ObjRef}

/-- **`threadControlSched`** (`TCBSetPriority`, `TCBSetMCPriority`, `TCBSetSchedParams`). -/
theorem perform_tcb_sched (hm : aag.mayEditReadyQueues) (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK)
    (hpp : PasRefined aag σp) (I : FinK σ) (C : Carry t0 σ σp) {t : ObjRef} (ht : aag.objAbs t = aag.subject)
    {inv : TcbInvocation} (hi : SchedOk aag t inv)
    (hScOwn : ∀ sl fh mc pr, inv = .threadControlSched t sl fh mc pr (some none) →
      ∀ s : State Unit, PasRefined aag s → ∀ x sc, s.kheap t = some (.tcb x) → x.tcbSchedContext = some sc →
        aag.objAbs sc = aag.subject)
    {block call donate : Bool} {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB inv) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  cases inv <;> try exact hi.elim
  rename_i tg slot fh mcp prio sc
  obtain ⟨rfl, hfh, hsc⟩ := hi
  unfold fl4PerformInvocation at h
  have T : PIVE aag (do
      NonDetE.liftE <| NonDet.maybeM (fun (newmcp, _) => setMcpriority tg newmcp) mcp
      NonDetE.liftE <| NonDet.maybeM (fun (prio, _) => setPriority tg prio) prio
      NonDetE.liftE <| NonDet.maybeM (fun scopt =>
          match scopt with
          | none => do
              let scPtrOpt ← getTcbObjRef Tcb.tcbSchedContext tg
              NonDet.maybeM schedContextUnbindTcb scPtrOpt
          | some scPtr => fl4TcbBindSc scPtr tg) sc
      NonDetE.returnOk [] : PMonad Unit (List Data)) := by
    refine PIVE.bind (PIVE.liftE (PIV.maybeM fun a _ => ?_)) fun _ =>
      PIVE.bind (PIVE.liftE (PIV.maybeM fun a _ => ?_)) fun _ =>
        PIVE.bind (PIVE.liftE (PIV.maybeM fun scopt hs => ?_)) fun _ => PIVE.returnOk _
    · obtain ⟨newmcp, _⟩ := a
      exact setMcpriority_piv ht newmcp
    · obtain ⟨p, _⟩ := a
      exact fun s hp y hy => setPriority_piv hm hp ht p hy
    · cases scopt with
      | none => exact unbindOwn_piv hm (hScOwn _ _ _ _ (by rw [hs]))
      | some p => exact fun s hp y hy => fl4TcbBindSc_step hm hp (hsc p hs) ht hy
  have h' : y ∈ ((do
      fl4InstallTcbCap tg slot 3 fh
      NonDetE.liftE <| NonDet.maybeM (fun (newmcp, _) => setMcpriority tg newmcp) mcp
      NonDetE.liftE <| NonDet.maybeM (fun (prio, _) => setPriority tg prio) prio
      NonDetE.liftE <| NonDet.maybeM (fun scopt =>
          match scopt with
          | none => do
              let scPtrOpt ← getTcbObjRef Tcb.tcbSchedContext tg
              NonDet.maybeM schedContextUnbindTcb scPtrOpt
          | some scPtr => fl4TcbBindSc scPtr tg) sc
      NonDetE.returnOk [] : PMonad Unit (List Data)) σp).1 := h
  rcases bindE_mem h' with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · have F := fl4InstallTcbCap_fpe hr ha ht hfh σp hpp (C.k I) _ h1
    have P := T s1 F.2.1 y h2
    exact ⟨Integrity.trans F.1 P.1, P.2⟩
  · subst h2
    have F := fl4InstallTcbCap_fpe hr ha ht hfh σp hpp (C.k I) _ h1
    exact ⟨F.1, F.2.1⟩

/-- **`TCBSuspend`**: `hSusp` is S2f's c1 triple for `suspend`. -/
theorem perform_tcb_suspend (hpp : PasRefined aag σp) {t : ObjRef} (ht : aag.objAbs t = aag.subject)
    (hSusp : PIV aag (suspend t : SMonad Unit Unit)) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.suspend t)) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation fl4InvokeTcb invokeTcb at h
  exact (PIVE.bind (PIVE.liftE (fl4CancelRun_piv ht)) fun _ =>
    PIVE.liftE (PIV.bind hSusp fun _ => PIV.pure _)) σp hpp y h

/-- **`TCBResume`**: `hRestart` is S2f's c1 triple for `fl4TcbRestart`. -/
theorem perform_tcb_resume (hpp : PasRefined aag σp) {t : ObjRef}
    (hRestart : PIV aag (fl4TcbRestart t : SMonad Unit Unit)) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.resume t)) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation fl4InvokeTcb at h
  exact (PIVE.liftE (PIV.bind hRestart fun _ => PIV.pure _)) σp hpp y h

/-- **`TCBSetHighVSpace`**: the install of the seventh slot (`invokeSetHighVSpace_fin`). -/
theorem perform_setHighVSpace (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK) (hpp : PasRefined aag σp)
    (I : FinK σ) (C : Carry t0 σ σp) {i : SetHighVSpaceInvocation} (ht : aag.objAbs i.target = aag.subject)
    (hi : InstOk aag i.target (some (i.newCap, i.srcSlot))) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeSetHighVSpace i) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  have F := FPE.bind (m := invokeSetHighVSpace i) (f := fun _ => (NonDetE.returnOk [] : PMonad Unit (List Data)))
    (fl4InstallTcbCap_fpe hr ha ht hi) (fun _ => FPE.returnOk _) σp hpp (C.k I) y h
  exact ⟨F.1, F.2.1⟩

end

end Fl4ProofsA64.P4

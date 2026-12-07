/-
P4 (DESIGN.md §9), S3b, AArch64: **the perform arms of the remaining TCB invocations** at the perform state `σp`
(`Carry` from the decode state `σ`): `TCBSuspend`, `TCBResume`, and `TCBSetHighVSpace`. (`threadControlSched` — `TCBSetPriority` / `TCBSetMCPriority` /
`TCBSetSchedParams` — is `AcArmRestSched.perform_tcb_schedL`: the former `hScOwn` form was false for a donated context.) The decode lemmas are in `AcDecodeTcbSchedS3b`.

Premises (named): S2f's finaliser `FinRest aag FinK` / `ArchFinOk aag FinK` (the handler / high-VSpace install deletes the old
cap), the entry `FinK σ`, and
* `hSusp` / `hRestart` **[J]** (S2f c1 triples): `PIV` of `suspend` / `fl4TcbRestart` for the invoked thread.
No `FinK'` and no `hInst` / `hKt`: the scheduling tail's `Integrity ∧ PasRefined` needs no queue facts.
-/
import Fl4ProofsA64.P4.AcTcbInstQ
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

/-- **`TCBSuspend`**: `hSusp` is S2f's c1 triple for `suspend`. -/
theorem perform_tcb_suspend (hpp : PasRefined aag σp) {t : ObjRef} (ht : aag.objAbs t = aag.subject)
    {G : State Unit → Prop}
    (hC : IV aag (fun s => PasRefined aag s ∧ G s) (fl4CancelRun t : SMonad Unit Unit) (fun _ s => PasRefined aag s ∧ G s))
    (hSusp : IV aag (fun s => PasRefined aag s ∧ G s) (suspend t : SMonad Unit Unit) (fun _ s => PasRefined aag s))
    (hg : G σp) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.suspend t)) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation fl4InvokeTcb invokeTcb at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  swap
  · obtain ⟨_, _, _, e'⟩ := liftE_mem h1
    simp at e'
  obtain ⟨u, s2, hu, e1⟩ := liftE_mem h1
  obtain rfl : s1 = s2 := (Prod.mk.inj e1).2
  have R := hC σp ⟨hpp, hg⟩ (u, s1) hu
  obtain ⟨v, s3, hv, rfl⟩ := liftE_mem h2
  have T := (IV.bind hSusp fun _ => (PIV.pure _ : PIV aag (Pure.pure ([] : List Data) : SMonad Unit (List Data)))) s1 R.2 (v, s3) hv
  exact ⟨Integrity.trans R.1 T.1, T.2⟩

/-- **`TCBResume`**: `hRestart` is S2f's c1 triple for `fl4TcbRestart`. -/
theorem perform_tcb_resume (hpp : PasRefined aag σp) {t : ObjRef}
    (hRestart : PIV aag (fl4TcbRestart t : SMonad Unit Unit)) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeTCB (.resume t)) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation fl4InvokeTcb at h
  exact (PIVE.liftE (PIV.bind hRestart fun _ => PIV.pure _)) σp hpp y h

/-- **`TCBSetHighVSpace`**: the install of the seventh slot (`invokeSetHighVSpace_fin`). -/
theorem perform_setHighVSpace (hr : FinRest aag FinK'') (ha : ArchFinOk aag FinK'') (hpp : PasRefined aag σp)
    (I : FinK'' σ) (C : Carry t0 σ σp) {i : SetHighVSpaceInvocation} (ht : aag.objAbs i.target = aag.subject)
    (hi : InstOk aag i.target (some (i.newCap, i.srcSlot))) {block call donate : Bool}
    {y : Except Unit (List Data) × State Unit}
    (h : y ∈ ((fl4PerformInvocation block call donate (.invokeSetHighVSpace i) : PMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  unfold fl4PerformInvocation at h
  rcases bindE_mem h with ⟨u, s', h1, h2⟩ | ⟨e, s', h1, h2⟩
  · have F := fl4InstallTcbCap_fpeK hr ha ht hi σp hpp (I.carry C) _ h1
    have := returnOkE_mem h2
    subst this
    exact ⟨F.1, F.2.1⟩
  · subst h2
    have F := fl4InstallTcbCap_fpeK hr ha ht hi σp hpp (I.carry C) _ h1
    exact ⟨F.1, F.2.1⟩

end

end Fl4ProofsA64.P4

/-
P3 (AArch64): the abstract CopyRegisters invocation over named states.
[J] The selected suspend/restart, transfer and reschedule phases supply
their outcomes at their actual input states.
-/
import Fl4ProofsA64.P3.TcbInvokeCopySelectA
import Fl4ProofsA64.P3.TcbInvokeCopyTransferA

namespace Fl4ProofsA64.P3
open Fl4SpecA64
open Fl4Spec (NonDet)

/-- A64 register sanitisation selects the guest mode of the live destination. -/
theorem tcbCopyRegisters_guestA {σ : State Unit} {dest : ObjRef} {x : Tcb}
    (hk : σ.kheap dest = some (.tcb x)) :
    archGetSanitiseRegisterInfo (Z := Unit) dest σ =
      ({(decide (x.tcbArch.tcbVcpu ≠ none), σ)}, False) := by
  have hVcpu : archThreadGet (Z := Unit) ArchTcb.tcbVcpu dest σ =
      ({(x.tcbArch.tcbVcpu, σ)}, False) := by
    unfold archThreadGet
    rw [nd_bind_oneD (Notif.getTcb_eq hk)]
    rfl
  unfold archGetSanitiseRegisterInfo
  rw [nd_bind_oneD hVcpu]
  rfl

/-- Compose the four selected phases at the actual intermediate states. -/
theorem tcbCopyRegisters_specA {σ σSuspend σRestart σTransfer σFinal : State Unit}
    {dest src : ObjRef} {suspendSource resumeTarget frame gp guest : Bool}
    (hSuspend : ((), σSuspend) ∈ (NonDet.when suspendSource (do fl4CancelRun src; suspend src) σ).1)
    (hRestart : ((), σRestart) ∈ (NonDet.when resumeTarget (fl4TcbRestart dest) σSuspend).1)
    (hGuest : archGetSanitiseRegisterInfo dest σRestart = ({(guest, σRestart)}, False))
    (hTransfer : ((), σTransfer) ∈ ((do
      NonDet.when frame (do
        NonDet.mapMx (tcbCopyRegisterA dest src guest) frameRegisters
        let pc ← asUser dest getRestartPC
        asUser dest (setNextPC pc))
      NonDet.when gp (NonDet.mapMx (tcbCopyRegisterA dest src guest) gpRegisters)) σRestart).1)
    (hFinal : ((), σFinal) ∈ (NonDet.when (dest = σTransfer.curThread) rescheduleRequired σTransfer).1) :
    (.ok [], σFinal) ∈ ((fl4InvokeTcb
      (.copyRegisters dest src suspendSource resumeTarget frame gp ArchDefaultExtraRegisters)).run σ).1 := by
  simp only [fl4InvokeTcb]
  apply mem_liftED
  refine mem_bind_ndD hSuspend ?_
  refine mem_bind_ndD hRestart ?_
  rw [nd_bind_oneD hGuest]
  change ([], σFinal) ∈ ((do
    NonDet.when frame (do
      NonDet.mapMx (tcbCopyRegisterA dest src guest) frameRegisters
      let pc ← asUser dest getRestartPC
      asUser dest (setNextPC pc))
    NonDet.when gp (NonDet.mapMx (tcbCopyRegisterA dest src guest) gpRegisters)
    let cur ← NonDet.gets fun s => s.curThread
    archPostModifyRegisters cur dest
    NonDet.when (dest = cur) rescheduleRequired
    return ([] : List Data)) σRestart).1
  rw [← Sched.nd_bind_assocSc]
  refine mem_bind_ndD hTransfer ?_
  rw [Notif.nd_gets_bind]
  have hPost : archPostModifyRegisters (Z := Unit) σTransfer.curThread dest σTransfer =
      ({((), σTransfer)}, False) := rfl
  rw [nd_bind_oneD hPost]
  exact mem_bind_ndD hFinal rfl

open Aeneas Aeneas.Std Result fl4_core_a64 Fl4ProofsA64.P1 in
/-- [J] Current-thread agreement is needed only at the transfer successor.
When the destination differs, neither tail changes the successor. -/
theorem tcbCopyRegisters_noRescheduleA {S A : Type} {st : machine.Store S}
    [L : LawfulStore st] {s : S} {a : A} {σ : State Unit} {dest : U64}
    (hCur : σ.curThread = specPtr (L.curW s)) (hOther : dest ≠ L.curW s) :
    (if dest = L.curW s then do
      let s' ← sched.reschedule_required st s
      ok (core.result.Result.Ok (), s', a)
    else ok (core.result.Result.Ok (), s, a)) =
        (ok (core.result.Result.Ok (), s, a) : Result (core.result.Result Unit error.Exc × S × A)) ∧
    (NonDet.when (specPtr dest = σ.curThread) rescheduleRequired σ) = ({((), σ)}, False) := by
  have hSpecOther : specPtr dest ≠ σ.curThread := by
    rw [hCur]
    exact fun he => hOther (specPtr_inj he)
  constructor
  · rw [ite_eq_right hOther]
  · rw [NonDet.when, ite_eq_right hSpecOther]
    rfl

end Fl4ProofsA64.P3

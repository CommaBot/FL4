/-
P3 (AArch64): the abstract WriteRegisters invocation from its phases.

* **`tcbWriteRegisters_specOutcomeA`**: the abstract WriteRegisters invocation from its phases.

The register write is the `asUser` equation `hWrite` (`tcbWriteRegisters_userA` produces it).
No named premise.
-/
import Fl4ProofsA64.P3.TcbRegsContA
import Fl4ProofsA64.P3.TcbInvokeWriteSpecA
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P3.TcbInvokeCopySpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section
open Fl4Spec
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The abstract WriteRegisters invocation takes its restart and reschedule transitions after
the typed write and the `FaultIP -> NextIP` update. -/
theorem tcbWriteRegisters_specOutcomeA {σ σIp σRestart σFinal : State Unit} {t : ObjRef} {x : Tcb}
    {resume : Bool} {values : List Word} {guest : Bool}
    (hk : σ.kheap t = some (.tcb x)) (hGuest : decide (x.tcbArch.tcbVcpu ≠ none) = guest)
    (hWrite : asUser t (do
        let _ ← Fl4Spec.NonDet.zipWithM (fun r v => setRegister r (fl4SanitiseRegister guest r v))
          (frameRegisters ++ gpRegisters) values
        let pc ← getRestartPC
        setNextPC pc) σ = ({((), σIp)}, False))
    (hRestart : ((), σRestart) ∈ ((Fl4Spec.NonDet.when resume (fl4TcbRestart (Z := Unit) t)) σIp).1)
    (hReschedule : ((), σFinal) ∈
      ((Fl4Spec.NonDet.when (t = σ.curThread) (rescheduleRequired (Z := Unit))) σRestart).1) :
    (.ok [], σFinal) ∈ ((fl4InvokeTcb (Z := Unit) (.writeRegisters t resume values ArchDefaultExtraRegisters)).run σ).1 := by
  have hInfo : archGetSanitiseRegisterInfo (Z := Unit) t σ = ({(guest, σ)}, False) := by
    rw [tcbCopyRegisters_guestA hk, hGuest]
  unfold fl4InvokeTcb
  apply mem_liftED
  refine mem_bind_ndD (x := (σ.curThread, σ)) rfl ?_
  refine mem_bind_ndD (x := (guest, σ)) (by rw [hInfo]; rfl) ?_
  refine mem_bind_ndD (x := ((), σIp)) (by rw [hWrite]; rfl) ?_
  refine mem_bind_ndD (x := ((), σIp)) rfl ?_
  exact mem_bind_ndD hRestart (mem_bind_ndD hReschedule rfl)

end
end
end Fl4ProofsA64.P3.Endp

/-
P4 (DESIGN.md §9), S1, x86: **domain advance, scheduling-context switch and timer reprogramming are charge frames**.
Thread selection is not (open FPU ruling). No premises.
-/
import Fl4Proofs.P4.AcSched3

set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

instance : IsFC (nextDomain : SMonad Z Unit) := by
  unfold nextDomain
  refine ⟨FCOp.bind (FCOp.modifyFields _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => MachineKeep.refl _) (fun _ => rfl)) fun _ => ?_⟩
  unfold doExtendedOp
  exact (inferInstance : IsFC _).fc

instance [FpuBankP] : IsFC (setNextInterrupt : SMonad Z Unit) := by fcInst setNextInterrupt
instance : IsFC (switchSchedContext : SMonad Z Unit) := by fcInst switchSchedContext
instance [FpuBankP] : IsFC (scAndTimer : SMonad Z Unit) := by fcInst scAndTimer

end

end Fl4Proofs.P4

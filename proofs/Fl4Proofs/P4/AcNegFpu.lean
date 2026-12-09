/-
P4 (DESIGN.md §9), S0, x86: **the saved FPU image of an FPU owner is not kept by a thread switch.** `save_fpu_state`
writes the hardware image (`readFpuStateVal`, `opaque`) into the owner's `userFpuState`, whatever its label. So an
`integrity_fpu` clause stated on the saved `userFpuState` is violated; the clause has to read the owner's FPU state from
the machine. No premises.
-/
import Fl4Proofs.P3.ArchSwThr
import Fl4Proofs.P4.AcIntegrity

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Fl4Proofs.P1 Fl4Proofs.P3.Notif Fl4Proofs.P3 Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched
open Fl4Spec

theorem saveFpuState_changes_saved {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hE : σ.machineState.fpuEnabled = true)
    (hne : x.tcbArch.tcbContext.userFpuState ≠ readFpuStateVal σ.machineState.machineStateRest) :
    (∃ y, y ∈ (saveFpuState (Z := Unit) t σ).1) ∧
      ∀ y ∈ (saveFpuState (Z := Unit) t σ).1,
        (tcbOf y.2 t).map (fun t => t.tcbArch.tcbContext.userFpuState) ≠
          (tcbOf σ t).map (fun t => t.tcbArch.tcbContext.userFpuState) := by
  have rd : readFpuState σ.machineState =
      ({(readFpuStateVal σ.machineState.machineStateRest, σ.machineState)}, False) := by
    unfold readFpuState
    rw [Fl4Proofs.P3.nd_bind_one (show NonDet.stateAssert (fun s : MachineState => s.fpuEnabled = true) σ.machineState =
        ({((), σ.machineState)}, False) by simp [NonDet.stateAssert, NonDet.assert, hE])]
    unfold machineRestLift
    rw [nd_gets_bind]
    try dsimp only
    rw [Fl4Proofs.P3.nd_bind_one (show NonDet.selectF (σ := MachineState)
        ((NonDet.gets readFpuStateVal : MachineRestMonad FpuState) σ.machineState.machineStateRest) σ.machineState =
        ({((readFpuStateVal σ.machineState.machineStateRest, σ.machineState.machineStateRest), σ.machineState)}, False) by
      simp only [NonDet.selectF, NonDet.gets]; ext ⟨b, c⟩ <;> simp)]
    try dsimp only
    rw [nd_modify_bind']
    rfl
  have e : saveFpuState (Z := Unit) t σ = ({((), updK σ t (.tcb { x with
      tcbArch := archTcbContextSet ⟨readFpuStateVal σ.machineState.machineStateRest, x.tcbArch.tcbContext.userRegs⟩ x.tcbArch }))}, False) := by
    unfold saveFpuState
    rw [Fl4Proofs.P3.nd_bind_one (doMachineOp_one rd)]
    exact asUser_one hk _ (a := ())
      (uc' := ⟨readFpuStateVal σ.machineState.machineStateRest, x.tcbArch.tcbContext.userRegs⟩) rfl
  rw [e]
  refine ⟨⟨_, rfl⟩, fun y hy => ?_⟩
  rw [Set.mem_singleton_iff.1 hy]
  simp [updK, tcbOf, hk, archTcbContextSet, Ne.symm hne]

end Fl4Proofs.P4

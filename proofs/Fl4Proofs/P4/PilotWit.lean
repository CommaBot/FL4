/-
PILOT (not for merge): a concrete state for `vmCheckF_pending_not_integrity` — thread `1` runs a guest on VCPU `2`
with a pending exit, both labelled `1` while the subject is `0` (`aag0`). `PasRefined` of this state is not checked.
-/
import Fl4Proofs.P4.PilotVmCheck
import Fl4Proofs.P4.AcNeg

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec

noncomputable section

def pilotTcb : Tcb := { (default : Tcb) with tcbState := .runningVM, tcbIpcframe := .nullCap }

def pilotVcpu : VcpuState :=
  { VcpuState.blank with tcb := some 1, exit := { VcpuState.blank.exit with pending := true } }

def pilotSt : State Unit :=
  { σ1 with kheap := fun p => if p = 1 then some (.tcb pilotTcb) else
      if p = 2 then some (.archObj (.vcpu pilotVcpu)) else none }

end

end Fl4Proofs.P4

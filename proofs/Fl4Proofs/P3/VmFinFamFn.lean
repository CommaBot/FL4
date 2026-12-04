/-
P3 (line mmuAD, Wave 3 finish-fact families): `FN K` (IfLiveT with `K`, NtfnQB/EpQB, and the FPU owner holding a thread
cap, SpecInvFoA) across `vcpuDetachF`, the hook of `finaliseCapVF`. The pieces: P3/VmFinFamA (`IL`, `NQ`) and
P3/VmFinFamFpu (`OIK`), assembled by SpecInvFoA's `fo_ikn`.
-/
import Fl4Proofs.P3.VmFinFamA
import Fl4Proofs.P3.VmFinFamFpu

open Classical

namespace Fl4Proofs.P3.SInvF
open Fl4Spec Fl4Proofs.P3.SInv

noncomputable section

set_option maxHeartbeats 1000000

/-- **`FN K` across `vcpuDetachF`.** -/
theorem fn_vcpuDetachF {K : List ObjRef} (t : ObjRef) : IK (FN K) (vcpuDetachF (Z := Unit) t) :=
  fo_ikn (fun L => iln_ik (il_vcpuDetachF t) (nq_vcpuDetachF t)) fun _ => oif_vcpuDetachF t

end

end Fl4Proofs.P3.SInvF

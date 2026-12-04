/-
P3 (line mmuAD, Wave 3 finish-fact families): the FPU-owner frame `OIK q` (SpecInvFoG1: the owner is `q` and a TCB)
across the VM report hooks `vmReportF` and `vcpuDetachF` (spec only). The hooks write TCB words, MRs, one VCPU
object and the thread state; none writes `x64CurrentFpuOwner`. Own module: it imports no file that redefines
`oi_leaf` / `oi_auto` (SpecInvAllO1).
-/
import Fl4Proofs.P3.SpecInvFoA
import Fl4Spec.Ext.VirtReport

open Classical

namespace Fl4Proofs.P3.SInvF
open Fl4Spec Fl4Proofs.P3.SInv

noncomputable section

set_option maxHeartbeats 1000000

variable {Qo : Option ObjRef}

theorem oif_getVcpu (v : ObjRef) : OIK Qo (getVcpu (Z := Unit) v) := by
  unfold getVcpu; oi_auto
macro_rules | `(tactic| oi_leaf) => `(tactic| with_reducible exact oif_getVcpu _)

theorem oif_vcpuUpdate (v : ObjRef) (g : VcpuState → VcpuState) : OIK Qo (vcpuUpdate (Z := Unit) v g) := by
  unfold vcpuUpdate setVcpu; oi_auto
macro_rules | `(tactic| oi_leaf) => `(tactic| with_reducible exact oif_vcpuUpdate _ _)

theorem oif_vmReportF (t : ObjRef) (b : Word) : OIK Qo (vmReportF (Z := Unit) t b) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  oi_auto

theorem oif_vcpuDetachF (t : ObjRef) : OIK Qo (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu
  oi_auto

end

end Fl4Proofs.P3.SInvF

/-
P3 (line mmuAD, Wave 3 finish-fact families): `DomListOK` (`DP`, via the `DL` frame: the domain list, its start and its
index) across the VM report hooks and `finaliseCapVF` (spec only). The VF-only ops write TCB words, MRs, the thread
state and VCPU / EPT objects: pure frames for `dlV`. `finaliseCapVF` is `relk_finaliseCapVF`'s case split over the
native `dl_finaliseCap`.
-/
import Fl4Proofs.P3.VmPerfCur
import Fl4Proofs.P3.SpecInvDom
open Classical

namespace Fl4Proofs.P3.SInvDom
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.Vs

noncomputable section

set_option maxHeartbeats 1000000

theorem dl_getVcpuV (v : ObjRef) : DL (getVcpu (Z := Unit) v) := fk_of_keepSt (keepSt_getVcpu v)
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_getVcpuV _)

theorem dl_vcpuUpdateV (v : ObjRef) (g : VcpuState → VcpuState) : DL (vcpuUpdate (Z := Unit) v g) :=
  fk_vcpuUpdate (fun p _ => dl_setObject p _) v g
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_vcpuUpdateV _ _)

theorem dl_vmReportF (t : ObjRef) (badge : Word) : DL (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_vmReportF _ _)

theorem dl_vcpuDetachF (t : ObjRef) : DL (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu
  dl_auto
macro_rules | `(tactic| dl_leaf) => `(tactic| with_reducible exact dl_vcpuDetachF _)

theorem dl_guestUnmapV (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    DL (guestUnmap (Z := Unit) asid gpa ptr level table) :=
  fk_guestUnmap (fun p _ => dl_setObject p _) asid gpa ptr level table

theorem dl_ioPortRevokeV (c : ArchCap) : DL (ioPortRevoke (Z := Unit) c) :=
  fk_ioPortRevoke (fun p _ => dl_setObject p _) c

/-- **`finaliseCapVF` keeps the domain list, its start and index.** -/
theorem dl_finaliseCapVF (c : Cap) (b : Bool) : DL (finaliseCapVF (Z := Unit) c b) :=
  relk_finaliseCapVF (R := fun σ σ' => dlV σ' = dlV σ) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    dl_finaliseCap dl_vcpuDetachF dl_getVcpuV dl_guestUnmapV dl_ioPortRevokeV c b

/-- **`finaliseCapVF` keeps `DomListOK`.** -/
theorem dp_finaliseCapVF (c : Cap) (b : Bool) : DP (finaliseCapVF (Z := Unit) c b) :=
  dp_of_dl (dl_finaliseCapVF c b)

theorem dp_vcpuDetachF (t : ObjRef) : DP (vcpuDetachF (Z := Unit) t) := dp_of_dl (dl_vcpuDetachF t)

end

end Fl4Proofs.P3.SInvDom

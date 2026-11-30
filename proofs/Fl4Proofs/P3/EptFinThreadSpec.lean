/-
P3 (line mmuAD, gen 42b47): **the spec side of a final thread cap's finalisation at `VmEptState`** (P3/EptFinThread),
spec only.

* **`finCapVF_thread`**: an outcome of `finaliseCap (threadCap p) true` after `vcpuDetachF p`'s one outcome is one
  of `finaliseCapVF (threadCap p) true` (Ext/VirtKernelF: `when true (vcpuDetachF p)`, then `finaliseCap`).
* **`gk_vcpuDetachF`** (P3/SpecGlobFK's `GK`: the idle thread and the IRQ node kept) and **`ak_vcpuDetachF`**
  (P3/SpecNoSwitch's `AK`: the scheduler action kept or `choose_new_thread`, from `vmReportF`'s `setThreadState`),
  by the combinators through `gk_vmReportF` / `ak_vmReportF`, `gk_vcpuUpdateV` / `ak_vcpuUpdateV`,
  `gk_getVcpuV` / `ak_getVcpuV`.

No named premise. No existing statement changed.
-/
import Fl4Proofs.P3.SpecNoSwitch
import Fl4Proofs.P3.SpecGlobFK
import Fl4Proofs.P3.CnodeRevoke
import Fl4Spec.Ext.VirtKernelF
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

noncomputable section

/-! ## The spec side -/

section
open Fl4Spec Fl4Proofs.P3.Vs

/-- An outcome of `finaliseCap (threadCap p) true` after `vcpuDetachF p`'s one outcome is one of `finaliseCapVF`. -/
theorem finCapVF_thread {σ σ1 σ' : State Unit} {p : ObjRef} {x : Cap × Cap}
    (h : vcpuDetachF (Z := Unit) p σ = ({((), σ1)}, False))
    (hm : (x, σ') ∈ (finaliseCap (Z := Unit) (.threadCap p) true σ1).1) :
    (x, σ') ∈ (finaliseCapVF (Z := Unit) (.threadCap p) true σ).1 := by
  show _ ∈ ((NonDet.when true (vcpuDetachF p) >>= fun _ => finaliseCap (.threadCap p) true) σ).1
  refine mem_bind_nd (x := ((), σ1)) ?_ hm
  unfold NonDet.when
  rw [if_pos rfl, h]
  exact Set.mem_singleton _

theorem ak_getVcpuV (v : ObjRef) : AK (getVcpu (Z := Unit) v) := by
  unfold getVcpu
  refine ak_bind (ak_getObject _) fun o => ?_
  split
  · exact ak_pure _
  · exact ak_fail

theorem gk_getVcpuV (v : ObjRef) : GK (getVcpu (Z := Unit) v) := by
  unfold getVcpu
  refine dk_bind (dk_getObject _) fun o => ?_
  split
  · exact dk_pure _
  · exact dk_fail

theorem ak_vcpuUpdateV (v : ObjRef) (f : VcpuState → VcpuState) : AK (vcpuUpdate (Z := Unit) v f) := by
  unfold vcpuUpdate setVcpu
  exact ak_bind (ak_getVcpuV v) fun _ => ak_setObject' _ _

theorem gk_vcpuUpdateV (v : ObjRef) (f : VcpuState → VcpuState) : GK (vcpuUpdate (Z := Unit) v f) := by
  unfold vcpuUpdate setVcpu
  exact dk_bind (gk_getVcpuV v) fun _ => gk_setObject _ _

/-- One step of the `AK` proofs below: a leaf, else P3/SpecNoSwitch's `ak_step0` (bind, `split`, `dsimp only`
for the do-notation join points, …). -/
macro "fta_ak" : tactic => `(tactic| first
  | with_reducible exact ak_asUser' _ _ | with_reducible exact ak_lookupIpcBuffer' _ _
  | with_reducible exact ak_setMrs' _ _ _ | with_reducible exact ak_setThreadState' _ _
  | with_reducible exact ak_getVcpuV _ | with_reducible exact ak_vcpuUpdateV _ _ | ak_step0)

/-- One step of the `GK` proofs below (VsDom's `dk_step0`). -/
macro "fta_gk" : tactic => `(tactic| first
  | with_reducible exact gk_asUser' _ _ | with_reducible exact gk_lookupIpcBuffer' _ _
  | with_reducible exact gk_setMrs' _ _ _ | with_reducible exact gk_setThreadState' _ _
  | with_reducible exact gk_getVcpuV _ | with_reducible exact gk_vcpuUpdateV _ _ | dk_step0)

/-- `vmReportF` keeps the scheduler action or sets `choose_new_thread` (its `setThreadState`); a bounded number of
`fta_ak` steps. -/
theorem ak_vmReportF (t : ObjRef) (badge : Word) : AK (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  iterate 20 (iterate 20 (try fta_ak))

/-- `vmReportF` keeps the idle thread; a bounded number of `fta_gk` steps. -/
theorem gk_vmReportF (t : ObjRef) (badge : Word) : GK (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  iterate 20 (iterate 20 (try fta_gk))

/-- `vcpuDetachF` keeps the scheduler action or sets `choose_new_thread`. -/
theorem ak_vcpuDetachF (t : ObjRef) : AK (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu
  refine ak_bind (ak_gets _) fun vo => ?_
  cases vo with
  | none => exact ak_pure _
  | some v =>
    exact ak_bind (ak_getThreadState' _) fun _ => ak_bind (ak_when _ (ak_vmReportF _ _)) fun _ =>
      ak_vcpuUpdateV _ _

/-- `vcpuDetachF` keeps the idle thread. -/
theorem gk_vcpuDetachF (t : ObjRef) : GK (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu
  refine dk_bind (dk_gets _) fun vo => ?_
  cases vo with
  | none => exact dk_pure _
  | some v =>
    exact dk_bind (gk_getThreadState' _) fun _ => dk_bind (dk_when _ (gk_vmReportF _ _)) fun _ =>
      gk_vcpuUpdateV _ _

end

end

end Fl4Proofs.P3

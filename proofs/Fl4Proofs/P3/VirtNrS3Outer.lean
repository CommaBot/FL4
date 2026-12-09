/-
P3x for virtualization (line w10-s3, Stage B): **`NR` kept across the S3 outer top** (`VEAnyX.outerS3_nr`).

`VEAnyX.outerS3` (P3/VmEntryS3Outer) refines each of the nine concrete kernel entries against its extended-spec
outcome `S3Ev.Out` (FL4's step `fl4CallKernelVF` / `fl4KernelEntrySyscallVF` / `fl4VcpuExitSavedVF`) and ends in
`VEAnyX`. Here the same top also carries `NR` (no virtualization cap, no VCPU object, no thread running a VM) from the
entry spec state to the exit spec state, **without** the route scope `ScopeE8` / `hK` that
`VirtKEntryV3F.kernel_entry_reachV3F` takes from the native U36I path: the S3 syscall entry has no `hK`, and
P3/VirtNrS3Step shows the extended step keeps `NR` by itself.

* `nr_faultIpOutVF`: an outcome after the entry's `FaultIP` write keeps `NR`.
* **`S3Ev.Out.nr`**: the outcome of each entry but the VM-exit entry (`S3Ev.vcpu`) keeps `NR`. The user-exception,
  VM-fault, interrupt and system-call entries are the Stage A theorems; the trap, unknown-syscall and VMEnter entries
  are `FaultIpOutVF` (VMEnter needs no vacuity: under `NR` it is an ordinary unknown syscall, and the step keeps `NR`
  for any event).
* **`VEAnyX.outerS3_nr`**: `outerS3` for those eight entries with `NR` at the exit spec state.

Named premises: those of `outerS3` verbatim; `hvk : virtKind = .none` [S]; `NR σ` [J] at the entry;
`hne : ∀ w v b, e ≠ .vcpu w v b` [S] (the VM-exit entry is outside this theorem; see Stage D docstring).
No new [J]/[P]. New file only; no existing statement changed.
-/
import Fl4Proofs.P3.VirtNrS3Step
import Fl4Proofs.P3.VmEntryS3Outer
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P1 Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc
  Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvDom Fl4Proofs.P3.VirtNrS3Step Fl4Proofs.P3.VirtR7e

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

/-- **An outcome after the entry's `FaultIP` write keeps `NR`.** -/
theorem nr_faultIpOutVF (hvk : Fl4Spec.virtKind = .none) (on rc : Fl4Spec.ObjRef → Bool) (ev : Fl4Spec.Event)
    {σ σ' : Fl4Spec.State Unit} (hs : NR σ) (h : FaultIpOutVF on rc ev σ σ') : NR σ' := by
  obtain ⟨x, hx, hh⟩ := h
  exact nr_fl4CallKernelVF_free hvk on rc true ev (VirtExtTop.nr_fl4SyscallFaultIP _ σ hs x hx) _ hh

/-- **The extended-spec outcome of every entry but the VM exit keeps `NR`.** -/
theorem S3Ev.Out.nr (hvk : Fl4Spec.virtKind = .none) (e : S3Ev A) (hne : ∀ w v b, e ≠ .vcpu w v b) {s : S}
    {σ σ' : Fl4Spec.State Unit} (hs : NR σ) (h : S3Ev.Out st e s σ σ') : NR σ' := by
  cases e with
  | user n c => exact nr_fl4CallKernelVF_free hvk _ _ true _ hs ((), σ') h
  | vmf ad c ft => exact nr_fl4CallKernelVF_free hvk _ _ true _ hs ((), σ') h
  | trap v => obtain ⟨ev, -, h⟩ := h; exact nr_faultIpOutVF hvk _ _ ev hs h
  | unk n => obtain ⟨ev, -, h⟩ := h; exact nr_faultIpOutVF hvk _ _ ev hs h
  | vmEnter => exact nr_faultIpOutVF hvk _ _ _ hs h
  | irq a' w => exact nr_fl4CallKernelVF_free hvk _ _ true _ hs ((), σ') h
  | vcpu w v b => exact absurd rfl (hne w v b)
  | sys n c => exact nr_fl4KernelEntrySyscallVF_free hvk _ _ true c hs h

set_option maxHeartbeats 4000000 in
/-- **`outerS3` with `NR`** at the exit spec state, for every entry but the VM exit (module docstring). -/
theorem VEAnyX.outerS3_nr [P1.PlainStore st] (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI)
    (hVA : ZvVirtAgree arI) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hPI : PortInValMR arI MR) (hKDAR : MRKeepD arI AR) (hKD : MRKeepD arI MR)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hag : ∀ a, ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hrcb : Fl4Spec.resetChunkBits = 16)
    (hT : TimeAgree arI) (hRef : ArchRefines arI AR) (hDL : SetDlDet)
    (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hStore : P1.StoreExt st)
    (hvk : Fl4Spec.virtKind = .none)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (h : VEAnyX (L := L) arI AR s a σ) (hs : NR σ)
    (e : S3Ev A) (hne : ∀ w v b, e ≠ .vcpu w v b) (hE : S3Pre (L := L) st arI AR MR e s a σ) :
    e.run st arI s a ⦃ r => ∃ σ', S3Ev.Out st e s σ σ' ∧ NR σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  refine WP.spec_mono (VEAnyX.outerS3 hARI hAT hVA hSy hCap hPI hKDAR hKD hnd hM hMK hPA hIA hmrt hmb hmax htu hag
    hfan hrcb hT hRef hDL hFpu hFW hStore h e hE) ?_
  rintro r ⟨σ', ho, hv⟩
  exact ⟨σ', ho, S3Ev.Out.nr hvk e hne hs ho, hv⟩

end

end Fl4Proofs.P3

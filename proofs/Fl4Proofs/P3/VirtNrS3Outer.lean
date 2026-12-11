/-
P3x for virtualization (line w10-s3, Stage B): **`NR` kept across the S3 outer top** (`VEAnyX.outerS3_nr`).

`VEAnyX.outerS3` (P3/VmEntryS3Outer) refines each of the nine concrete kernel entries against its extended-spec
outcome `S3Ev.Out` (FL4's step `fl4CallKernelVF` / `fl4KernelEntrySyscallVF` / `fl4VcpuExitSavedVF`) and ends in
`VEAnyX`. Here the same top also carries `NR` (no virtualization cap, no VCPU object, no thread running a VM) from the
entry spec state to the exit spec state, **without** the route scope `ScopeE8` / `hK` that
`VirtKEntryV3F.kernel_entry_reachV3F` takes from the native U36I path: the S3 syscall entry has no `hK`, and
P3/VirtNrS3Step shows the extended step keeps `NR` by itself.

* `nr_faultIpOutVF`: an outcome after the entry's `FaultIP` write keeps `NR`.
* **`S3Ev.Out.nr`**: the outcome of every entry keeps `NR`. The user-exception, VM-fault, interrupt and system-call
  entries are the Stage A theorems; the trap, unknown-syscall and VMEnter entries are `FaultIpOutVF` (VMEnter needs no
  vacuity: under `NR` it is an ordinary unknown syscall, and the step keeps `NR` for any event). The VM-exit entry
  (`fl4VcpuExitSavedVF`) keeps `NR` by `nr_fl4VcpuExitSavedVF`: `vmCheckF` does nothing without a `runningVM` thread,
  the saved vector's delivery is `doMachineOp` or the ported interrupt (`handleInterruptVF_eq`), the exit is the
  ported exit tail; the current thread is a TCB (`VEAnyX.ctTcb`, from the entry's `VmEptState`).
* **`VEAnyX.outerS3_nr`**: `outerS3` for all nine entries with `NR` at the exit spec state.

Named premises: those of `outerS3` verbatim; `hvk : virtKind = .none` [S]; `NR σ` [J] at the entry;
No new [J]/[P]. New file only; no existing statement changed.
-/
import Fl4Proofs.P3.VirtNrS3Step
import Fl4Proofs.P3.VmEntryS3Outer
import Fl4Proofs.P3.VirtVcpuExit
import Fl4Proofs.P3.VirtReportEq
import Fl4Proofs.P3.VirtF13
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open Classical fl4_core Fl4Proofs.P1 Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc
  Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvDom Fl4Proofs.P3.VirtNrS3Step Fl4Proofs.P3.VirtR7e Fl4Proofs.P3.VirtR7b
  Fl4Proofs.P3.VirtR7d Fl4Proofs.P3.VirtNvK2 Fl4Proofs.P3.SInvTY Fl4Proofs.P3.SInvV

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

/-- **An outcome after the entry's `FaultIP` write keeps `NR`.** -/
theorem nr_faultIpOutVF (hvk : Fl4Spec.virtKind = .none) (on rc : Fl4Spec.ObjRef → Bool) (ev : Fl4Spec.Event)
    {σ σ' : Fl4Spec.State Unit} (hs : NR σ) (h : FaultIpOutVF on rc ev σ σ') : NR σ' := by
  obtain ⟨x, hx, hh⟩ := h
  exact nr_fl4CallKernelVF_free hvk on rc true ev (VirtExtTop.nr_fl4SyscallFaultIP _ σ hs x hx) _ hh

/-! ## The VM-exit entry -/

open VirtVcpuExit in
/-- `vmCheckF` of the current thread is a no-op without a `runningVM` thread. -/
theorem vmCheckF_nr {σ : Fl4Spec.State Unit} (hn : NoRunVM σ) (hc : CtTcb σ) :
    Fl4Spec.vmCheckF (Z := Unit) σ.curThread σ = ({((), σ)}, False) := by
  obtain ⟨x, hk⟩ := hc
  exact VirtReportEq.vmCheckF_not_runningVM hk (hn _ _ hk)

open VirtVcpuExit in
/-- The VM exit's prefix keeps `NR` (`vmCheckF` does nothing). -/
theorem vcpuExitPrefixVF_nr (stalled : Bool) {σ : Fl4Spec.State Unit} (hs : NR σ) (hc : CtTcb σ) :
    ∀ y ∈ (Fl4Spec.vcpuExitPrefixVF (Z := Unit) stalled σ).1, NR y.2 := by
  have hcb : SInv.IK NR (Fl4Spec.checkBudget (Z := Unit)) :=
    nr_of Fl4Proofs.P3.VirtNvcW.nvc_checkBudget ty_checkBudget SInv.ns_checkBudget
  cases stalled with
  | true => intro y hy; obtain rfl := Set.mem_singleton_iff.1 hy; exact hs
  | false =>
    intro y hy
    unfold Fl4Spec.vcpuExitPrefixVF at hy
    obtain ⟨z, hz, hy⟩ := hy
    have n1 : NR z.2 := nr_updateTimeStamp σ hs z hz
    have c1 : CtTcb z.2 := ctTcb_updateTimeStamp σ hc z hz
    obtain ⟨x, hk⟩ := c1
    obtain ⟨w, hw, hy⟩ := hy
    obtain rfl := Set.mem_singleton_iff.1 hw
    obtain ⟨u, hu, hy⟩ := hy
    have hu' := VirtReportEq.vmCheckF_not_runningVM hk (n1.2 _ _ hk)
    rw [hu'] at hu
    obtain rfl := Set.mem_singleton_iff.1 hu
    obtain ⟨v, hv, hy⟩ := hy
    have n2 : NR v.2 := hcb _ n1 v hv
    obtain rfl := Set.mem_singleton_iff.1 hy
    exact n2

/-- A saved vector's delivery keeps `NR`. -/
theorem handleSavedIrqVF_nr (onCore remoteCur : Fl4Spec.ObjRef → Bool) (irq : Fl4Spec.Irq)
    {σ : Fl4Spec.State Unit} (hs : NR σ) : ∀ y ∈ (Fl4Spec.handleSavedIrqVF onCore remoteCur irq σ).1, NR y.2 := by
  simp only [Fl4Spec.handleSavedIrqVF]
  by_cases h : irq ≤ Fl4Spec.maxIRQ ∧ σ.interruptStates irq = .irqInactive
  · rw [if_pos h]
    exact SInv.ik_doMachineOp (fun _ _ h => h) _ σ hs
  · rw [if_neg h, VirtF13.handleInterruptVF_eq onCore remoteCur hs.2 irq]
    exact nr_of (SInvV.hv_handleInterrupt irq) (ty_handleInterrupt irq) (SInv.ns_handleInterrupt irq) σ hs

/-- **The VM-exit entry keeps `NR`** (the current thread is a TCB). -/
theorem nr_fl4VcpuExitSavedVF (onCore remoteCur : Fl4Spec.ObjRef → Bool) (irq : Option Fl4Spec.Irq) (stalled : Bool)
    {σ : Fl4Spec.State Unit} (hs : NR σ) (hc : VirtVcpuExit.CtTcb σ) :
    ∀ y ∈ (Fl4Spec.fl4VcpuExitSavedVF (Z := Unit) onCore remoteCur irq stalled σ).1, NR y.2 := by
  unfold Fl4Spec.fl4VcpuExitSavedVF
  intro y ⟨z, hz, hy⟩
  have n1 : NR z.2 := vcpuExitPrefixVF_nr stalled hs hc z hz
  obtain ⟨w, hw, hy⟩ := hy
  have n2 : NR w.2 := SInv.ik_maybeM (P := NR) (fun i σ' h => handleSavedIrqVF_nr onCore remoteCur i h) irq z.2 n1 w hw
  have hy' : y ∈ (Fl4Spec.fl4KernelExitVF (Z := Unit) onCore remoteCur w.2).1 := hy
  rw [VirtF13.fl4KernelExitVF_eq' onCore remoteCur n2.2] at hy'
  exact nr_kernelExit w.2 n2 y hy'

/-- **The current thread of a `VEAnyX` state is a TCB.** -/
theorem VEAnyX.ctTcb [P1.PlainStore st] {s : S} {a : A} {σ : Fl4Spec.State Unit} (h : VEAnyX (L := L) arI AR s a σ) :
    VirtVcpuExit.CtTcb σ := by
  obtain ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, hvx, J⟩ := h
  have hct := cur_thread_eq (L := L) s
  generalize L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) = ct at hct
  have B := J.1.1
  obtain ⟨hcur, -⟩ := B.curEq hct
  have hctT : ct ∈ Z.T := TopSR.cur_mem B.xtop.fin.1 hcur.symm
  have hI := B.xtop.irelK B.ks B.buf
  obtain ⟨x, hk, -⟩ := hI.1.tcb ct hctT
  exact ⟨x, by rw [hcur]; exact hk⟩

/-- **The extended-spec outcome of every entry keeps `NR`.** -/
theorem S3Ev.Out.nr (hvk : Fl4Spec.virtKind = .none) (e : S3Ev A) {s : S}
    {σ σ' : Fl4Spec.State Unit} (hs : NR σ) (hc : VirtVcpuExit.CtTcb σ) (h : S3Ev.Out st e s σ σ') : NR σ' := by
  cases e with
  | user n c => exact nr_fl4CallKernelVF_free hvk _ _ true _ hs ((), σ') h
  | vmf ad c ft => exact nr_fl4CallKernelVF_free hvk _ _ true _ hs ((), σ') h
  | trap v => obtain ⟨ev, -, h⟩ := h; exact nr_faultIpOutVF hvk _ _ ev hs h
  | unk n => obtain ⟨ev, -, h⟩ := h; exact nr_faultIpOutVF hvk _ _ ev hs h
  | vmEnter => exact nr_faultIpOutVF hvk _ _ _ hs h
  | irq a' w => exact nr_fl4CallKernelVF_free hvk _ _ true _ hs ((), σ') h
  | vcpu w v b => exact nr_fl4VcpuExitSavedVF _ _ _ _ hs hc ((), σ') h
  | sys n c => exact nr_fl4KernelEntrySyscallVF_free hvk _ _ true c hs h

set_option maxHeartbeats 4000000 in
/-- **`outerS3` with `NR`** at the exit spec state, for all nine entries (including the VM exit) (module docstring). -/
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
    (e : S3Ev A) (hE : S3Pre (L := L) st arI AR MR e s a σ) :
    e.run st arI s a ⦃ r => ∃ σ', S3Ev.Out st e s σ σ' ∧ NR σ' ∧ VEAnyX (L := L) arI AR r.1 r.2 σ' ⦄ := by
  refine WP.spec_mono (VEAnyX.outerS3 hARI hAT hVA hSy hCap hPI hKDAR hKD hnd hM hMK hPA hIA hmrt hmb hmax htu hag
    hfan hrcb hT hRef hDL hFpu hFW hStore h e hE) ?_
  rintro r ⟨σ', ho, hv⟩
  exact ⟨σ', ho, S3Ev.Out.nr hvk e hs h.ctTcb ho, hv⟩

end

end Fl4Proofs.P3

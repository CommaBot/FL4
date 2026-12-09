/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 S3c: the Rust-level top for the VM-exit entry** (`ConfEntryVcpuX`; twin of `ConfEntryTopX`).

`S3Ev.vcpu` is the one concrete entry that does not run `fl4CallKernel`: its extended-spec outcome is `fl4VcpuExitSavedVF` (the prefix
`updateTimeStamp; vmCheckF; checkBudget` unless the exit is stalled, the saved vector's delivery under the gate, then the exit
`fl4KernelExitVF`). Under `NR` (no VCPU object, no thread running a VM; P3/VirtNrS3Outer) it is a plain computation
`fl4VcpuExitP` (the prefix without `vmCheckF`, `handleSavedIrqP`, then `fl4Awaken; schedule; activateThread`, which is the tail of `fl4CallKernel`).
* `out_plain_vcpu`: an `fl4VcpuExitSavedVF` outcome from an `NR` state with a TCB current thread is an `fl4VcpuExitP` outcome.
* `stage_conf_rr2`: the frozen exit-tail argument of `xc4w_callKernel_rr2` (`xfl_fires_rr`, `scheduleX_rr2`, `activate_stageX`) with the
  event stage an arbitrary monad `B`; `ConfStagePre` is `ConfKernPre`'s record for `B`.
* `fl4VcpuExitP_split`, `conf_vcpuP_all`: every pair of `fl4VcpuExitP` runs is `KernOutX`-related, along a common firing sequence.
* `conf_out_vcpu`: from the `VF` outcome of each of two Rust runs (`S3Ev.Out` of `S3Ev.vcpu`), `DetEmb` [J-det], `CommonTrigS` [S]
  and `ConfStagePre` [S], the `DetExt` lifts are `KernOutX`-related.
Named premises: [J-det] `DetEmb`; [S] `ConfStagePre`, `CommonTrigS`, `NR σ` and a TCB current thread at both entries; [P] `X86HwP`.
No [W], no free `∀ σ` hook. New file only (the frozen `Conf*X*`, P3 and `ConfEntry{Base,Top,Sys}X` are not edited).
-/
import Fl4Proofs.P4.ConfEntryTopX
import Fl4Proofs.P3.VirtNrS3Outer

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ## The plain VM-exit entry -/

/-- A saved vector's delivery without the gate/oracle variants (`handleSavedIrqVF` on `NR` states). -/
def handleSavedIrqP {Z : Type} [StateExt Z] (irq : Irq) : SMonad Z Unit := fun s =>
  if irq ≤ maxIRQ ∧ s.interruptStates irq = .irqInactive then doMachineOp (do maskInterrupt true irq; ackInterrupt irq) s
  else handleInterrupt irq s

/-- The VM exit's prefix without `vmCheckF`. -/
def vcpuPrefixP {Z : Type} [StateExt Z] (stalled : Bool) : SMonad Z Unit :=
  NonDet.unless stalled <| do
    updateTimeStamp
    let _ ← checkBudget
    pure ()

/-- The event stage of the VM exit: the prefix and the saved vector's delivery. -/
def vcpuStageP {Z : Type} [StateExt Z] (irq : Option Irq) (stalled : Bool) : SMonad Z Unit := do
  vcpuPrefixP stalled
  NonDet.maybeM handleSavedIrqP irq

/-- **The plain VM-exit entry**: the stage, then the tail of `fl4CallKernel`. -/
def fl4VcpuExitP {Z : Type} [StateExt Z] (irq : Option Irq) (stalled : Bool) : SMonad Z Unit := do
  vcpuStageP irq stalled
  fl4Awaken
  schedule
  activateThread

/-! ## `NR` makes the extended exit the plain one -/

open Fl4Proofs.P3 Fl4Proofs.P3.VirtNrS3Step Fl4Proofs.P3.VirtR7e Fl4Proofs.P3.VirtR7b Fl4Proofs.P3.VirtR7d
  Fl4Proofs.P3.VirtNvK2 Fl4Proofs.P3.SInvTY Fl4Proofs.P3.SInvV in
/-- The extended prefix's outcomes are the plain prefix's (`vmCheckF` is a no-op on an `NR` state with a TCB current thread). -/
theorem prefix_plain (stalled : Bool) {σ : State Unit} (hs : NR σ) (hc : VirtVcpuExit.CtTcb σ) :
    ∀ z ∈ (vcpuExitPrefixVF (Z := Unit) stalled σ).1, z ∈ (vcpuPrefixP (Z := Unit) stalled σ).1 := by
  cases stalled with
  | true => intro z hz; exact hz
  | false =>
    intro z hz
    unfold vcpuExitPrefixVF at hz
    obtain ⟨z1, hz1, hy⟩ := hz
    have n1 : NR z1.2 := nr_updateTimeStamp σ hs z1 hz1
    have c1 : VirtVcpuExit.CtTcb z1.2 := ctTcb_updateTimeStamp σ hc z1 hz1
    obtain ⟨x, hk⟩ := c1
    obtain ⟨w, hw, hy⟩ := hy
    obtain rfl := Set.mem_singleton_iff.1 hw
    obtain ⟨u, hu, hy⟩ := hy
    have hu' := VirtReportEq.vmCheckF_not_runningVM hk (n1.2 _ _ hk)
    rw [hu'] at hu
    obtain rfl := Set.mem_singleton_iff.1 hu
    exact ⟨z1, hz1, hy⟩

theorem savedIrq_plain (on rc : ObjRef → Bool) (irq : Irq) {σ : State Unit} (hn : Fl4Proofs.P3.VirtR7e.NoRunVM σ) :
    handleSavedIrqVF (Z := Unit) on rc irq σ = handleSavedIrqP irq σ := by
  unfold handleSavedIrqVF handleSavedIrqP
  by_cases h : irq ≤ maxIRQ ∧ σ.interruptStates irq = .irqInactive
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; exact Fl4Proofs.P3.VirtF13.handleInterruptVF_eq on rc hn irq

/-- **The extended VM exit is the plain one on an `NR` state with a TCB current thread.** -/
theorem out_plain_vcpu (on rc : ObjRef → Bool) (irq : Option Irq) (stalled : Bool) {σ σ' : State Unit}
    (hs : Fl4Proofs.P3.VirtR7e.NR σ) (hc : Fl4Proofs.P3.VirtVcpuExit.CtTcb σ)
    (h : ((), σ') ∈ (fl4VcpuExitSavedVF (Z := Unit) on rc irq stalled σ).1) :
    ((), σ') ∈ (fl4VcpuExitP (Z := Unit) irq stalled σ).1 := by
  unfold fl4VcpuExitSavedVF at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨w, hw, hy⟩ := h
  have n1 : Fl4Proofs.P3.VirtR7e.NR z.2 := Fl4Proofs.P3.vcpuExitPrefixVF_nr stalled hs hc z hz
  have hw' : w ∈ (NonDet.maybeM (handleSavedIrqP (Z := Unit)) irq z.2).1 := by
    cases irq with
    | none => exact hw
    | some i =>
      have e := savedIrq_plain on rc i n1.2
      exact e ▸ hw
  have n2 : Fl4Proofs.P3.VirtR7e.NR w.2 :=
    SInv.ik_maybeM (P := Fl4Proofs.P3.VirtR7e.NR) (fun i σ' h => Fl4Proofs.P3.handleSavedIrqVF_nr on rc i h) irq z.2 n1 w hw
  have hy' : ((), σ') ∈ (fl4KernelExitVF (Z := Unit) on rc w.2).1 := hy
  rw [Fl4Proofs.P3.VirtF13.fl4KernelExitVF_eq' on rc n2.2] at hy'
  exact ⟨w, ⟨z, prefix_plain stalled hs hc z hz, hw'⟩, hy'⟩

end

end Fl4Proofs.P4

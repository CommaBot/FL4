/-
P4 (DESIGN.md §9), confidentiality **C7/C8, `ConfWitArchOps`**: witnesses of the architecture arms whose machine operations are opaque lifts, on the two runs `hSvh o`, `hSvh o'` of `ConfWitVcpuHw`
(they differ only in the hidden notification `3`; `Lv` of `ConfWitVcpuHw` gives the outcomes from the definitions, no hook): the SGI invocation (`performSgiInvocation_rr`), the VSpace flush (`performVspaceInvocation_rr`),
the page flush (`performPageFlush_rr`), and the SMC invocation (`performSmcInvocation_rr`).
The two flushes take the argument-arithmetic premise `ptrFromPAddr p < ptrFromPAddr p + (vend - vstart)` (the range is non-empty, so `doFlush` really runs; `flush_lt` shows it holds, e.g. for one 4 KiB page).
**SMC:** the runs share one outcome of the opaque monitor (`SmcAgree` for *all* outcome pairs cannot be proved: `doSMC_mopImpl` is opaque, so two outcomes of it may differ). Both runs take the same machine-state
result of the monitor, so the returned words are equal; the equivalences follow as in `performSmcInvocation_rr`.
Each witness gives `PolicyWfNI`, `PasRefined` of both entry states and both outcomes, `s ≠ t`, equal values, related and different outcomes. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitVcpuHw
import Fl4ProofsA64.P4.ConfArchFlushSgi
import Fl4ProofsA64.P4.ConfArchSmc

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

theorem flush_lt : ptrFromPAddr 0 < ptrFromPAddr 0 + ((0x1000 : Word) - 0) := by
  unfold ptrFromPAddr pptrBaseOffset pptrBase paddrBase
  decide

variable {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o')
include ho ho' hne

theorem sgi_witness (irq : SgiIrq) (target : SgiTarget) :
    HwW (performSgiInvocation (.sgiSignalGenerate irq target) : SMonad DetExt Unit) o o' :=
  hw_pack (fun o => by lvt) (performSgiInvocation_rr wAagS ExL.lo _) (fun _ => trivial) ho ho' hne

theorem vspaceFlush_witness (type : FlushType) (vs ve : VSpaceRef) (ps : Paddr) (sp : ObjRef) (asid : Asid)
    (hl : ptrFromPAddr ps < ptrFromPAddr ps + (ve - vs)) :
    HwW (performVspaceInvocation (.vspaceFlush type vs ve ps sp asid) : SMonad DetExt Unit) o o' :=
  hw_pack (fun o => by cases type <;> lvt) (performVspaceInvocation_rr wAagS ExL.lo _) (fun _ => trivial) ho ho' hne

theorem pageFlush_witness (type : FlushType) (vs ve : VSpaceRef) (ps : Paddr) (sp : ObjRef) (asid : Asid)
    (hl : ptrFromPAddr ps < ptrFromPAddr ps + (ve - vs)) :
    HwW (performPageInvocation (.pageFlush type vs ve ps sp asid) : SMonad DetExt (List Data)) o o' :=
  hw_pack (fun o => by cases type <;> lvt) (performPageFlush_rr wAagS ExL.lo type vs ve ps sp asid) (fun _ => trivial) ho ho' hne

theorem smc_witness (args : EightTuple Word) :
    PolicyWfNI wAagS ∧ PasRefined wAagS (hSvh o) ∧ PasRefined wAagS (hSvh o') ∧ hSvh o ≠ hSvh o' ∧
    ∃ x y : List Word × State DetExt, x ∈ ((performSmcInvocation (.smcCall args) : SMonad DetExt (List Word)) (hSvh o)).1 ∧
      y ∈ ((performSmcInvocation (.smcCall args) : SMonad DetExt (List Word)) (hSvh o')).1 ∧ x.1 = y.1 ∧
      ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ PasRefined wAagS x.2 ∧ PasRefined wAagS y.2 ∧ x.2 ≠ y.2 := by
  have P := hS_pair o o' hne
  obtain ⟨x0, hx0, -⟩ := (show Lv (Pn o) (doMachineOp (doSMC_mop args) : SMonad DetExt (EightTuple Word)) by lvt) _ (hSvh_pn o ho)
  obtain ⟨ms', e2, h2⟩ := doMachineOp_mem hx0
  have hy0 : (x0.1, { hSvh o' with machineState := ms' }) ∈
      ((doMachineOp (doSMC_mop args) : SMonad DetExt (EightTuple Word)) (hSvh o')).1 :=
    ⟨(( hSvh o').machineState, hSvh o'), rfl, ((x0.1, ms'), hSvh o'), ⟨h2, rfl⟩, ((), { hSvh o' with machineState := ms' }), rfl, rfl⟩
  obtain ⟨a, ea⟩ := doSMC_rest hx0
  obtain ⟨b, eb⟩ := doSMC_rest hy0
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, s1⟩ := x0
  dsimp only at ea eb e2
  refine ⟨wAagS_wfNI, hSvh_ref o ho, hSvh_ref o' ho', P.2.2, ([r0, r1, r2, r3, r4, r5, r6, r7], s1),
    ([r0, r1, r2, r3, r4, r5, r6, r7], { hSvh o' with machineState := ms' }), ⟨_, hx0, Set.mem_singleton _⟩,
    ⟨_, hy0, Set.mem_singleton _⟩, rfl, ?_, ?_, ?_, ?_, fun h => hne ?_⟩
  · show ReadsEquiv wAagS s1 _
    rw [ea, eb]; exact P.1.restSet a b
  · show AffectsEquiv wAagS ExL.lo s1 _
    rw [ea, eb]; exact P.2.1.restSet a b
  · show PasRefined wAagS s1
    rw [ea]; exact PasRefined.of_frame (hSvh_ref o ho) rfl rfl rfl rfl
  · rw [eb]; exact PasRefined.of_frame (hSvh_ref o' ho') rfl rfl rfl rfl
  · have k := congrArg (fun σ : State DetExt => σ.kheap 3) h
    simp only [ea] at k
    have e := (wvc_k3 o).symm.trans (k.trans (wvc_k3 o'))
    cases e; rfl


end
end Fl4ProofsA64.P4

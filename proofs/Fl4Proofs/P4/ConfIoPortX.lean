/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e, port OUT** (l4v `perform_io_port_invocation_reads_respects`, the output arms),
and the dispatcher `archPerform_rr` widened to them.

A port write is a hardware operation that keeps the FPU read (`X86HwP.laws.out8/16/32`): `xcb_rr_machineOpLift`.
`ArchConfOkIo` is `ArchConfOk` with the three OUT invocations allowed. Not covered: port **IN** stays `False` ([S], left to X-C3:
its result is `in*Val` of `machineStateRest`, which neither equivalence compares). [P] `X86HwP`. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfVsInvX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem portOut_rr {n : Nat} {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {f : BitVec n → MachineRestMonad Unit} (w : BitVec n) (hf : KeepsRd readFpuStateVal (f w)) :
    ERun aag l (portOut (fun v => machineOpLift (f v)) w : SMonad DetExt (List Data)) s t := by
  unfold portOut
  refine rr_bind (fun x hx y hy => ?_) (fun _ _ _ _ _ hI1 hA1 => pureRR hI1 hA1 _)
  exact xcb_rr_machineOpLift hf s t hI hA trivial trivial x hx y hy

/-- The port invocation writes to the port. -/
def IsPortOut : IoPortInvocation → Prop
  | .ioPortInvocation _ (.ioPortOut8 _) => True
  | .ioPortInvocation _ (.ioPortOut16 _) => True
  | .ioPortInvocation _ (.ioPortOut32 _) => True
  | _ => False

/-- **`invoke_io_port_reads_respects`**, output arms. -/
theorem ioPortOut_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (i : IoPortInvocation) (h : IsPortOut i) :
    ERun aag l (performIoPortInvocation i : SMonad DetExt (List Data)) s t := by
  obtain ⟨port, d⟩ := i
  cases d with
  | ioPortOut8 w => exact portOut_rr (f := out8Impl port) hI hA w (X86HwP.laws.out8 _ _)
  | ioPortOut16 w => exact portOut_rr (f := out16Impl port) hI hA w (X86HwP.laws.out16 _ _)
  | ioPortOut32 w => exact portOut_rr (f := out32Impl port) hI hA w (X86HwP.laws.out32 _ _)
  | _ => exact h.elim

/-- `ArchConfOk` with port OUT allowed. -/
def ArchConfOkIo (aag : PASX L) (s t : State DetExt) : ArchInvocation → Prop
  | .invokeIOPort i => IsPortOut i
  | i => ArchConfOk aag s t i

/-- **`arch_perform_invocation_reads_respects`** (every invocation but port IN). -/
theorem archPerformIo_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hra : RootAlignedA s)
    (hal : VsAligned s) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (i : ArchInvocation)
    (h : ArchConfOkIo aag s t i) : ERun aag l (archPerformInvocation i : PMonad DetExt (List Data)) s t := by
  cases i with
  | invokeIOPort o =>
    unfold archPerformInvocation
    exact liftE_rr (ioPortOut_rr hI hA o h)
  | invokePageTable o => exact archPerform_rr hp hra hal hI hA _ h
  | invokePageDirectory o => exact archPerform_rr hp hra hal hI hA _ h
  | invokePDPT o => exact archPerform_rr hp hra hal hI hA _ h
  | invokePage o => exact archPerform_rr hp hra hal hI hA _ h
  | invokeASIDControl o => exact archPerform_rr hp hra hal hI hA _ h
  | invokeASIDPool o => exact archPerform_rr hp hra hal hI hA _ h
  | invokeIOPortControl o => exact archPerform_rr hp hra hal hI hA _ h

end

end Fl4Proofs.P4

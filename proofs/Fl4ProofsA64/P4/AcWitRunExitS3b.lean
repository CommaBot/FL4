/-
P4 (DESIGN.md §9), E2, AArch64: **`kernelEntry_runExit_integrityA` / `kernelEntry_runVppi_integrityA` are not vacuous at the
P3 guest-exit witness world** (`wit_runExit_integrityA`, `wit_runVppi_integrityA`).

Every binder is a field of P3's `wit_exitHyps` / `wit_vppiHyps` (`A64Wit3TopA`: the Send witness world `witS` / `witSA`, the
`VcpuExitInA` at the root task, the exit body's one outcome). The policy is `wsAag` (`AcWitPolS3b`). The scoped fact `hV`
(`FinFacts` at the outcome) is **proved**: P3's `wit_exit_noVm` / `wit_vppi_noVm` (no thread of the outcome runs a guest).
Named premises: `OpaqueWA` [P], the witness parameters. New module.
-/
import Fl4ProofsA64.P4.AcWitPolS3b
import Fl4ProofsA64.P4.AcEntryRunExitS3b
import Fl4ProofsA64.P3.A64Wit3TopA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

variable {mt sl : U64} {uw : U64 → U64}

/-- **`kernelEntry_runExit_integrityA` at the guest-exit witness world** (module docstring). -/
theorem wit_runExit_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {r : U64}
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (hne : stopSpec ≠ .vppi) (w1 w2 w3 : U64)
    (hLR : ∀ τp : State Unit, ((), τp) ∈ (kOpA (kRunExitE stop w1 w2 w3 stopSpec) (witSA wNow mt sl uw)).1 → τp.archState.armGicvcpuNumlistregs ≤ 64) :
    (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).PolicyWf ∧
    PasRefined (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) (witSA wNow mt sl uw) ∧
    ((wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).subject, Auth.control, true) ∉
      (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).policy ∧
    kCodeA bst AR1 (witS r wNow mt sl uw) a (kRunExitE stop w1 w2 w3 stopSpec) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) (witSA wNow mt sl uw) τ ∧
          PasRefined (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) τ)
        (kOpA (kRunExitE stop w1 w2 w3 stopSpec) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a (kRunExitE stop w1 w2 w3 stopSpec))))
        (witSA wNow mt sl uw) out ⦄ := by
  have H := wit_exitHyps O hsl hr a ha hstop hne w1 w2 w3
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntry_runExit_integrityA H.hA H.hPl H.arch H.hCs H.P H.J H.I H.hZ hstop hne w1 w2 w3 H.hGap
    (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) trivial trivial trivial O.maxIRQ (wsAag_refined _ _)
    (wsAag_own _ _) (fun _ _ τp _ op _ => hLR τp op)

/-- **`kernelEntry_runVppi_integrityA` at the guest-exit witness world.** -/
theorem wit_runVppi_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {r : U64}
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (irq : U64)
    (hLR : ∀ τp : State Unit, ((), τp) ∈ (kOpA (kRunVppiE irq) (witSA wNow mt sl uw)).1 → τp.archState.armGicvcpuNumlistregs ≤ 64) :
    (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).PolicyWf ∧
    PasRefined (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) (witSA wNow mt sl uw) ∧
    ((wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).subject, Auth.control, true) ∉
      (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).policy ∧
    kCodeA bst AR1 (witS r wNow mt sl uw) a (kRunVppiE irq) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) (witSA wNow mt sl uw) τ ∧
          PasRefined (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) τ)
        (kOpA (kRunVppiE irq) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a (kRunVppiE irq))))
        (witSA wNow mt sl uw) out ⦄ := by
  have H := wit_vppiHyps O hsl hr a ha irq
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntry_runVppi_integrityA H.hA H.hPl H.arch H.hCs H.P H.J H.I H.hZ H.hClMask irq H.hGap
    (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) trivial trivial trivial O.maxIRQ (wsAag_refined _ _)
    (wsAag_own _ _) (fun _ _ τp _ op _ => hLR τp op)

end

end Fl4ProofsA64.P4

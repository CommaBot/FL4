/-
P4 (DESIGN.md §9), S3b-W, AArch64: **`kernelEntryYield_integrityA` is not vacuous at the Send witness world** (`wit_yield_integrityA`).

`SysYield` reads no message, and P3's yield entry (`syscallYield_midA`) asks no scope premise, so the Send witness world
(`witS` / `witSA`) serves: every binder is a generic piece of the P3 witness (`wit_kRunsG` with the yield number in range,
`wit_entryIn`, `wit_hCharge`, `wit2b_hGapA`, `ar1_faultEnv`, `ar1_finPlat`, `ar1_limit`). The policy is `wsAag`
(`AcWitPolS3b`). Hypothesis: `hV` (`FinFacts` at the outcome, line (b)). Named premises: `OpaqueWA` [P], the witness parameters.
New module.
-/
import Fl4ProofsA64.P4.AcWitPolS3b
import Fl4ProofsA64.P4.AcEntryYieldS3b
import Fl4ProofsA64.P3.A64Wit2TopA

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

/-- **`kernelEntryYield_integrityA` at the Send witness world** (module docstring). -/
theorem wit_yield_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {r : U64}
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (number : I64) (rep : Bool) (hnum : number = syscallNumberA .sysYield)
    (hV : ∀ s' a' τp, kBodyA bst AR1 (witS r wNow mt sl uw) a (.syscall number rep .sysYield) = ok (s', a') →
      ((), τp) ∈ (kOpA (.syscall number rep .sysYield) (witSA wNow mt sl uw)).1 →
      A64RelS3 bst (fun _ _ => True) AR1 Wit2.ar1_plat.ipa fl4A64Platform.numNodes witZA.Cs s' a' τp (w1MA IB 1) →
        τp.archState.armGicvcpuNumlistregs ≤ 64) :
    (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).PolicyWf ∧
    PasRefined (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) (witSA wNow mt sl uw) ∧
    ((wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).subject, Auth.control, true) ∉
      (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread).policy ∧
    kCodeA bst AR1 (witS r wNow mt sl uw) a (.syscall number rep .sysYield) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) (witSA wNow mt sl uw) τ ∧
          PasRefined (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) τ)
        (kOpA (.syscall number rep .sysYield) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a (.syscall number rep .sysYield))))
        (witSA wNow mt sl uw) out ⦄ := by
  have rng : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    subst hnum
    simp only [syscallNumberA]
    first | decide | scalar_tac | (constructor <;> simp [fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX,
      fl4_abi.syscall.SysYield] <;> decide)
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntryYield_integrityA Wit2.ar1_plat (Wit2.ar1_faultEnv O witZA (wit_hCs O)) O.hlimit O.hag O.hconv O.v2
    (fun a' => Wit2.ar1_limit O a') Wit2.witArchSwOf (Wit2.ar1_finPlat O) number rep hnum
    (wit_kRunsG number rep .sysYield rng) (wit_entryIn O hsl hr a ha) (wit_hCharge O hsl a)
    (Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (.syscall number rep .sysYield))
    (wsAag (witSA wNow mt sl uw) (witSA wNow mt sl uw).curThread) trivial trivial trivial O.maxIRQ
    (wsAag_refined _ _) (wsAag_own _ _) hV

end

end Fl4ProofsA64.P4

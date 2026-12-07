/-
P4 (DESIGN.md §9), S3b-W, AArch64: **`kernelEntryRecv_integrityA` is not vacuous at the receive witness**
(`wit_recv_integrityA`).

At the P3 receive witness (`wit_recv_top`: the `w1` boot state whose CAP register names a cptr the CSpace walk rejects, so
every receive takes the cap-fault arm with a `Null` handler) the premises of `kernelEntryRecv_integrityA` are instantiated: the
P3 side is `RecvEntryHyps`, the policy is `wsAag` (`AcWitPolS3b`), `hown` and the flags hold. The theorem takes no `ArmEnv`.
Still a **hypothesis**: `hY`, the `tcbYieldTo = none` half of `Inv0` and `NotRecvBound` at the outcome (line (b)); the `runningVM` half
of `Inv0` is proved (`wit_recvNoVm`). Arm exercised: the cap-fault arm only (`w1` has no endpoint or notification). Named premises: `OpaqueWA` [P],
the witness parameters. New module.
-/
import Fl4ProofsA64.P4.AcWitPolS3b
import Fl4ProofsA64.P4.AcEntryRecvS3b
import Fl4ProofsA64.P3.A64WitRcA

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

/-- **`kernelEntryRecv_integrityA` at the receive witness** (module docstring). -/
theorem wit_recv_integrityA (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {r : U64}
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSAc cFail wNow mt sl uw).machineState) (number : I64) (rep : Bool) (call : Fl4SpecA64.Syscall)
    (hnum : number = syscallNumberA call)
    (hc : call = .sysRecv ∨ call = .sysNBRecv ∨ call = .sysWait ∨ call = .sysNBWait)
    (hY : ∀ s' a' τp, kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call) = ok (s', a') →
      ((), τp) ∈ (kOpA (.syscall number rep call) (witSAc cFail wNow mt sl uw)).1 →
      A64RelS3 bst (fun _ _ => True) AR1 Wit2.ar1_plat.ipa fl4A64Platform.numNodes witZA.Cs s' a' τp (w1MA IB 1) →
        (∀ p t, τp.kheap p = some (.tcb t) → t.tcbYieldTo = none) ∧ ∀ n, NotRecvBound n τp) :
    (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).PolicyWf ∧
    PasRefined (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) (witSAc cFail wNow mt sl uw) ∧
    ((wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).subject, Auth.control, true) ∉
      (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread).policy ∧
    kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
          Integrity (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread)
            (witSAc cFail wNow mt sl uw) τ ∧
          PasRefined (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread) τ)
        (kOpA (.syscall number rep call) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep call))))
        (witSAc cFail wNow mt sl uw) out ⦄ := by
  obtain ⟨Hy, -⟩ := wit_recv_top O hsl hr a ha number rep call hnum hc
  refine ⟨wsAag_wf _ _, wsAag_refined _ _, wsAag_nontrivial _ _, ?_⟩
  exact kernelEntryRecv_integrityA Hy.hPl Hy.Env Hy.hlimit Hy.hag Hy.hconv Hy.v2 Hy.arch Hy.P number rep call hnum hc
    Hy.run Hy.I Hy.hCharge Hy.hScope Hy.hGap (wsAag (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt sl uw).curThread)
    trivial trivial trivial O.maxIRQ (wsAag_refined _ _) (wsAag_own _ _)
    (fun s' a' τp e m' R => ⟨fun p t h => ⟨(hY s' a' τp e m' R).1 p t h,
      wit_recvNoVm O hsl hr a ha number rep call hc m' p t h⟩, (hY s' a' τp e m' R).2⟩)

end

end Fl4ProofsA64.P4

/-
P3 (aarch64, A64-P3 non-vacuity witness, Yield): **the `SysYield` entry at the Send witness world** (`wit_top_yield`).

`SysYield` reads no message, decodes no capability and runs no invocation: `kernelEntry_recGA` at `.syscall number rep .sysYield`
(`handle_yield`, then `schedule` and `finish`) with `hbody` from `syscallYield_midA` (P3 `Stage3MidA`). Every binder is a generic
piece of the P3 witness (`wit_kRunsG` with the yield number in range, `wit_entryIn`, `wit_hCharge`, `wit2b_hGapA`, `ar1_faultEnv`,
`ar1_finPlat`, `ar1_limit`) at the Send witness's state `witS` / `witSA`.

* `wit_top_yield`: the conclusion of `kernelEntry_recGA` there. Unlike `wit_top_send` it has **no interrupt-oracle premise** (the
  `hI` of the Send scope: the yield body never reaches `poll`), and no scope premise at all.
* `wit_yield_nonvacuous`: with `OpaqueWA` the only hypothesis, the witness-side parameters are existential.

Named premises: [P] `OpaqueWA`, the witness parameters (`hsl`, `hr`, `ha`). No [J], no [W]. New module.
-/
import Fl4ProofsA64.P3.A64Wit2TopA
import Fl4ProofsA64.P3.Stage3MidA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4Spec Fl4SpecA64

noncomputable section

/-- The yield number is in the syscall range. -/
theorem wit_yield_rng (number : I64) (hnum : number = syscallNumberA .sysYield) :
    ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
  subst hnum
  simp only [syscallNumberA]
  first | decide | scalar_tac | (constructor <;> simp [fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX,
    fl4_abi.syscall.SysYield] <;> decide)

set_option maxHeartbeats 4000000 in
/-- **The `SysYield` entry at the witness** (module docstring): `kernelEntry_recGA`'s conclusion, with no oracle premise. -/
theorem wit_top_yield (O : Wit2.OpaqueWA) {r mt sl : U64} {uw : U64 → U64}
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : Wit2.WA)
    (ha : Wit2.WClock a (witSA wNow mt sl uw).machineState) (number : I64) (rep : Bool)
    (hnum : number = syscallNumberA .sysYield) :
    kCodeA bst Wit2.AR1 (witS r wNow mt sl uw) a (.syscall number rep .sysYield) ⦃ out =>
      StepPostA (KExitA bst Wit2.AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1))
        (kOpA (.syscall number rep .sysYield) >>= fun _ => fl4Finish kLimitA
          (gapViewA bst Wit2.AR1 (kBodyA bst Wit2.AR1 (witS r wNow mt sl uw) a (.syscall number rep .sysYield))))
        (witSA wNow mt sl uw) out ⦄ := by
  have hbody := syscallYield_midA Wit2.ar1_plat (Wit2.ar1_faultEnv O witZA (wit_hCs O)) O.hlimit O.hag O.hconv O.v2
    (fun a' => Wit2.ar1_limit O a') number rep hnum (wit_entryIn O hsl hr a ha) (wit_hCharge O hsl a)
  exact kernelEntry_recGA Wit2.ar1_total Wit2.ar1_plat Wit2.witArchSwOf (wit_hCs O) (Wit2.ar1_finPlat O) _ a _ _
    (wit_kRunsG number rep .sysYield (wit_yield_rng number hnum))
    (WP.spec_mono hbody (by rintro _ ⟨τ, m, R, -⟩; exact ⟨τ, m, R⟩))
    (Wit2.wit2b_hGapA O Wit2.witArchSwOf (wit_hCs O) _ a _ (.syscall number rep .sysYield))

/-- **Non-vacuity of the Yield entry**: with `OpaqueWA` the only hypothesis, every witness-side parameter is existential. -/
theorem wit_yield_nonvacuous (O : Wit2.OpaqueWA) :
    ∃ (r mt sl : U64) (uw : U64 → U64) (a : Wit2.WA) (number : I64) (rep : Bool),
      number = syscallNumberA .sysYield ∧ Fl4SpecA64.MIN_BUDGET ≤ sl.bv ∧ specPtr r = Fl4SpecA64.armGlobalPtPtr ∧
      Wit2.WClock a (witSA wNow mt sl uw).machineState := by
  obtain ⟨r, hr⟩ := wit_r_ex
  obtain ⟨uw, -⟩ := witUw_ex
  exact ⟨r, 0#u64, ⟨Fl4SpecA64.MIN_BUDGET⟩, uw,
    witA0 (witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ uw).machineState, syscallNumberA .sysYield, true, rfl,
    BitVec.le_refl _, hr, rfl⟩

end

end Fl4ProofsA64.P3.Wit

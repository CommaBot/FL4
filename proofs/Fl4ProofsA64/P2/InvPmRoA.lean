-- GENERATED from Fl4Proofs/P2/InvPmRoA.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line pte, generation 16): the PageMap decode's errors write register MRs only (`roA`, first part)

* `PmNoLk e`: `e` is not a `FailedLookup` (the only `SysError` whose MRs reach the IPC buffer);
* **`dpm_run2`**: gen 15's `dpm_run` (P2/InvPmBlkB.lean, its script with the error leaf extended) with the error arm's
  `SysError` a `PmNoLk` one (`DpmOut2`, `dpmOut_of2`): at the accepted run's state `check_vspace` and the walk
  answer `Ok`, so every error is a pure check's (truncated, invalid cap / argument, alignment, illegal);
* **`syscall.error_mrs.guardN`**: for a `PmNoLk` error, `error_mrs` on a guarded store is `st`'s given only the
  receiver's registers (`set_mr` below `N_MSG_REGISTERS`), no buffer word.

No named premise. New module; no existing statement changes.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.

AArch64 copy (P2-A64I gen 8, `xtask/scripts/port_p2_a64.py`): the decode is AArch64's (`dpm_runA2`, `P2/InvPmRunA.lean`);
rule 8: the walk reads the tagged `IoRSR (ptU K) s` (`pmRSU_ioRSR`, the `…R` `IoPre` lemmas, `invCM_hmidR`);
`pmFinG`'s buffer words are the [J] premise `hbuf : InvBufJ8` (x86_64: P3 `invBufJ8_of`). A line
`-- a64: not ported` marks a declaration left out; other deltas are marked `-- a64:`.
Gen 12 (Architect 05:53Z, in place): no `K.vcpus = ∅` (`GateEp` drops it, `PmPreG` carries the [J] `VcKsA` / `VcTabA`);
`pmAccN`, `pm_tailOnce`, `pm_decOnce`, `pm_entOnce` take [J] `hK`, `pm_replyOnce` [J] `hK` and `hks`
(`pmRSU_ioRSR`, `nsK_of hK.base`); `pm_roAG`'s statement is unchanged.
-/
import Fl4ProofsA64.P2.InvPmBlkE  -- a64: x86_64 P2.InvPmBlkB
import Fl4ProofsA64.P2.InvCMG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl

noncomputable section

-- a64: not ported PmNoLk

-- a64: not ported section run2 / run3 (`PmNoLk`, `DpmOutA2`, `dpm_runA2`, `dpmOut_ofA2`: `P2/InvPmRunA.lean`)

section g
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

/-- **`error_mrs` of a `PmNoLk` error on the guarded store** (module docstring). -/
theorem syscall.error_mrs.guardN (s : S) (t buf : U64) (e : error.SysError) (he : PmNoLk e)
    (hrw : Regs W t) :
    syscall.error_mrs gS s t buf e = syscall.error_mrs st s t buf e := by
  have em : ∀ x (i v : U64), i < msg.N_MSG_REGISTERS → msg.set_mr gS x t buf i v = msg.set_mr st x t buf i v :=
    fun x i v hi => msg.set_mr.guard_reg x t buf i v hi
      (fun r hr => hrw r (post_of_ok (msg.msg_register.lt _) hr))
  have h0 : (0#u64 : U64) < msg.N_MSG_REGISTERS := by simp [msg.N_MSG_REGISTERS]
  have h1 : (1#u64 : U64) < msg.N_MSG_REGISTERS := by simp [msg.N_MSG_REGISTERS]
  unfold syscall.error_mrs
  cases e with
  | FailedLookup b lf => exact absurd rfl (he b lf)
  | _ => first | rfl | simp only [em _ 0#u64 _ h0, em _ 1#u64 _ h1]

end g

end
end Fl4ProofsA64.P2.E2EP

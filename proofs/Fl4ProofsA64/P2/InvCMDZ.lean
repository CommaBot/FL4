-- GENERATED from Fl4Proofs/P2/InvCMDZ.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line slhuf, gen 14): the Copy / Mint target's zero first word at the entry

`cmDestZ_of`: at an entry with the user-write-stable `Q` (`InvQCMW`, P2/InvCMQ.lean), the plan's own `plan_with`
(`InvExW`) on the Copy / Mint label (`InvCMArm`) gives `plan_with_cmFZ`'s target with first word `0`; the cap of the
invoked slot and the target lookup are functions of the state, so this is `CMDestZ` (P2/InvCMAccZ.lean). No premise.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvCMQ
import Fl4ProofsA64.P2.InvCMAccZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section dz
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : OwnMap.KLayout} {μ : U64 → U64}
  {s : S}

/-- (slhuf gen 14) **`CMDestZ` at an `InvQCMW` entry** (module docstring). -/
theorem cmDestZ_of (hq : InvQCMW st Cs Ω Sg Ac Locks p K μ s) : CMDestZ st p s := by
  obtain ⟨⟨-, -, harm, -⟩, -, ⟨info, ei, hpw, -⟩⟩ := hq
  have hl := harm _ _ (cur_thread_ok s) ei
  obtain ⟨cp, cr, cg, cgb, dest, -, -, -, -, -, -, -, -, -, -, -, hcap, -, -, hlt, -, -, -, -, -, hz, -⟩ :=
    plan_with_cmFZ hl hpw
  intro cp' cr' cg' cgb' dest' hcap' hlt'
  rw [hcap] at hcap'
  have e := ok_inj_ff hcap'
  cases e
  rw [hlt] at hlt'
  have e' := ok_inj_ff hlt'
  cases e'
  exact hz

end dz

end Fl4ProofsA64.P2.PathObl

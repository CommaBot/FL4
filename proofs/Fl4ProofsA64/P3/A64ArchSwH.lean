/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 8): **an inhabitant of `ArchSwFA` for the model arch.**

`witArchSwOf : ArchSwFA st AR1` is unconditional. The four facts the record does not give `JAtZAX` (the single core, the
`KERNEL_ROOT` tie, high windows off address `0`, the run links) are antecedents of `ArchSwFA.execIdle` / `execThread`
themselves (record edit F4, `P3/ScArchSwA`), so the arm lemmas (`P3/A64ArchSwA`..`G`) consume them directly; the top
theorems derive them from the record (`JStage3A.kroot`, `JStage3A.archRestA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.A64ArchSwG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`ArchSwFA` for the model arch** (module docstring). -/
def witArchSwOf : ArchSwFA st AR1 :=
  witArchSw
    (fun s a c σ Z m AR J hc _ hk hc0 => by
      have h0 : c = 0 := hc.symm.trans hc0
      subst h0
      exact witExecIdle hk)
    (fun s a c σ t Z m AR J hc ht hVS hY0 hk hRL hc0 => by
      have h0 : c = 0 := hc.symm.trans hc0
      subst h0
      exact execThread_full J ht hVS hY0 hk hRL)

end

end

end Fl4ProofsA64.P3.Wit2

/-
P3 (aarch64, A64-P4 `tcbcfg`, CP5): **`PreExitA` from a preempted deletion's exit facts** (`DelBodyPreA`). The deletion
loop's `Preempted` exit carries the body facts the dispatch's preemption path needs; this is the conversion the lift lemmas
of the cap-write arms use. New module; no premise.
-/
import Fl4ProofsA64.P3.Stage3DelFrameA
import Fl4ProofsA64.P3.Stage3DispBaseA

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

theorem DelBodyPreA.preExitA {ct : ObjRef} {m : McState} {σ' : Fl4SpecA64.State Unit} (h : DelBodyPreA ct m σ') :
    PreExitA σ' := by
  obtain ⟨-, hcur, hns, hps, hown⟩ := h
  refine ⟨hns, fun d p => ?_, fun x hx => ?_, ?_, fun hr x hx => ?_, hown.1, hown.2⟩
  · rw [hcur]; exact hps.1 d p
  · exact hps.2.1 x (by rw [← hcur]; exact hx)
  · rw [hcur]; exact hps.2.2.1
  · exact hps.2.2.2 hr x (by rw [← hcur]; exact hx)

end

end Fl4ProofsA64.P3

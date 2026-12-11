import Fl4ProofsA64.P3.S1aActUtPreStep3

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **`Post3.keep` from the write set** (`step3_keep`).

`WritesIn` carries the kernel base and the CPU index as equations, so a write set `W` (any: `W3` in particular, which names words only) keeps both: for `WritesIn bst (rcPre s c) y W`, `bL.ksb y = bL.ksb s ∧ bL.cpu y = bL.cpu s`
(the entry prefix `rcPre` is one `FAULT_IP` word write: `ksb_wr`, `cpu_wr`). This is `Post3.keep`. Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

/-- **`Post3.keep`** (module docstring). -/
theorem step3_keep {s y : BS} {c : U64} {W : U64 → Prop} (w : WritesIn bst (rcPre s c) y W) :
    bL.ksb y = bL.ksb s ∧ bL.cpu y = bL.cpu s := by
  unfold rcPre at w
  exact ⟨w.1.trans (LawfulStore.ksb_wr ..), w.2.1.trans (LawfulStore.cpu_wr ..)⟩

/-- `step3_keep` at `W3`. -/
theorem step3_keep_W3 {s y : BS} {c cn t : U64} {cf : Tcb3Cfg} {H : Heap}
    (w : WritesIn bst (rcPre s c) y (W3 s c cn t cf H)) : bL.ksb y = bL.ksb s ∧ bL.cpu y = bL.cpu s :=
  step3_keep w

end

end Fl4ProofsA64.P3

import Fl4ProofsA64.P3.S1aMainSeam67
import Fl4ProofsA64.P3.S1aMainSeam56
import Fl4ProofsA64.P3.S1aMainOldBoot

/-!
P3 (aarch64, W36 slot 5): **the seam 6→7 on the boot parameters** (`main_seam67_of`).

At the exit `z` of step 6 (`main_run_6_of`) the step-7 parameters are the step-6 ones,
`p7 := (mainBootP TT sl).withV ((mainBootP TT sl).v56 y5)` (`Main7` reads no changing `v*` value; `MainP.withV` touches only those).
From `Main6 g3.H p7 y5` (`M6`), the exit state at `y5` and the frames `main_run_6_of` returns (`WritesIn`, the `Ω` words, `t`/`r` words off `W6Off`, node words off `W6NOff`, `Q255Words`, state and queue words of `t`, `CONSUMED`),
`main_seam67` gives `Main7 g3.H p7 z`. The field equations `main_run_7_of` asks of `p7` (`r rsc cn sc crg cg cd hA`) and `RrOk` hold by `rfl` / `mainBootP_rrOk`.
Premises: hypotheses only. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P3.Wit2 (WA AR1)

noncomputable section

local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "wa" => core.num.U64.wrapping_add

/-- **The step-7 parameters**: the step-6 ones (module docstring). -/
abbrev mainP7 (sl : U64) (y5 : BS) : MainP :=
  (mainBootP TT sl).withV ((mainBootP TT sl).v56 y5)

/-- **The seam 6→7 on the boot parameters** (module docstring). -/
theorem main_seam67_of {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g3 : S1aG BS}
    {y5 z : BS} {sl : U64} {A : U64 → Prop}
    (exit5 : S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te Kt g3.U g3.Lv Re g3.bits KLv n0 ia ie K g3.Ty y5)
    (M6 : Main6 g3.H (mainP7 sl y5) y5)
    (W : WritesIn bst y5 z A)
    (qw : Q255Words (st := bst) z (bL.cpu y5) (mainP7 sl y5).t)
    (zst : bL.mem z (stA (mainP7 sl y5).t) = sched.TS_RESTART)
    (zinq : bL.mem z (inqA (mainP7 sl y5).t) = sched.Q_QUEUED)
    (zcons : bL.mem z (bL.nodeAt y5 (bL.cpu y5) layout.node.CONSUMED) = 0#u64)
    (fΩ : ∀ b ∈ g3.H.omega, bL.mem z b = bL.mem y5 b)
    (fT : ∀ u, (u = (mainP7 sl y5).r ∨ u = (mainP7 sl y5).t) → ∀ K : U64, K.val % 8 = 0 → K.val < 4096 → ¬ W6Off K.val →
      bL.mem z (wa u K) = bL.mem y5 (wa u K))
    (fN : ∀ o : U64, o.val < 136 → o.val % 8 = 0 → ¬ W6NOff o.val →
      bL.mem z (bL.nodeAt y5 (bL.cpu y5) o) = bL.mem y5 (bL.nodeAt y5 (bL.cpu y5) o)) :
    Main7 g3.H (mainP7 sl y5) z ∧
    (mainP7 sl y5).r = RT ∧ (mainP7 sl y5).rsc = bwv SCb ∧ (mainP7 sl y5).cn = bwv RRb ∧ (mainP7 sl y5).sc = bwv UTb ∧
    (mainP7 sl y5).crg = 13#u64 ∧ (mainP7 sl y5).cg = 51#u64 ∧ (mainP7 sl y5).cd = 0#u64 ∧ (mainP7 sl y5).hA = sl ∧
    (mainP7 sl y5).RrOk :=
  ⟨main_seam67 (mainP7 sl y5) exit5 M6 W.1 W.2.1 qw zst zinq zcons fΩ fT fN,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, mainBootP_rrOk TT sl⟩

end

end Fl4ProofsA64.P3.Wit

import Fl4ProofsA64.P1.S1aActYield
import Fl4ProofsA64.P1.S1aActRv

/-!
P1 (aarch64, A64-P1 Wave-29 slot 1): **`syscall::finish` with `S1aChainD` at the exit, beside `SchedAct`, `CurRun` and [J] `RunVcpuInv`**
(the use-check of `syscall.finish.chainKD`, the middle-file sibling of `finish.chainK` that W29 adds in `S1aEntryStagesA`).

* **`syscall.finish.entD`**: from the chain `D` with `DelIn`, [J] `RunVcpuInv` and `SchedAct` at the start: `∃ Ac' Ub', Ub' ⊆ Ub ∧ S1aChainD …` at the exit
  (so the next entry's `CD` needs only the user step, `S1aActUserB`), `SchedAct`, `CurRun`, `RunVcpuInv` at the exit.
  `finish.chainKD`, `finish.schedAct`, `finish.rvi`, joined by `WP.spec_and`.

The `Yield` arm (`yield.entD`: `entC`'s conclusion with the exit chain) is `yield.chain` with `finish.chainKD` for `finish.chain`; not here
(`yield.chain` is in `S1aEntrySysYieldA`, a middle file; copying its 70-line body is over the leaf limit).

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv`; `SchedAct` at the start. No `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 4000000 in
/-- **`syscall::finish` with the chain and `DelIn` at the exit** (module docstring). -/
theorem syscall.finish.entD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) :
    syscall.finish st ar s a ⦃ s' _ => (∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s') ∧
      SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  WP.spec_mono (WP.spec_and (WP.spec_and (syscall.finish.chainKD hA a D hRV) (syscall.finish.schedAct hA a D hRV hs))
    (syscall.finish.rvi hA a D hRV)) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨⟨Ac', Ub', hsub, c, -⟩, hsa, hcr⟩, hrv⟩ := h
    exact ⟨⟨Ac', Ub', hsub, c⟩, hsa, hcr, hrv⟩

end Fl4ProofsA64.P1.W7.R.ST

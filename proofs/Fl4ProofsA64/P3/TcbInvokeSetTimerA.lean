/-
P3 (AArch64): the local SetTimer Store post against fl4SetTcbTimer.
[S] A previously armed target belongs to the selected CPU.
-/
import Fl4ProofsA64.P3.TcbInvokeTimerStoreA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Cs : Set U64}

attribute [local irreducible] tdA thA fl4SetTcbTimer

set_option trace.profiler true in
/-- Combine the local removal and insertion proofs using their named
intermediate state. The cached minimum is part of the final tree. -/
theorem tcbTimerInsert_queueA (s : S) (t d bd : U64) {W : TRB.RBT}
    (hT : TcbPlaced T) (ht : t ∈ T) (hR : TimerRB st T Cs s)
    (hN : ∀ cpu ∈ Cs, NodePlaced st T s cpu) (hcpu : L.cpu s ∈ Cs)
    (hW : CoreTree st T s (L.cpu s) W)
    (hlocal : L.mem s (tdA t) ≠ 0#u64 → (L.mem s (thA t)).val >>> 8 = (L.cpu s).val) :
    timer.insert st s t d bd ⦃ sFinal => TcbTimerStorePostA st T s sFinal
      (fl4SetTcbTimer (tcbTimerQueueOfA st s W) (specPtr t) d.bv bd.bv) ⦄ := by
  have hrem := tcbTimerRemove_postA s t hT ht hR hN hcpu hW hlocal
  refine WP.spec_mono (tcbTimerInsert_orderA s t d bd hT ht hrem (fun _ h => h.localTree)) ?_
  rintro sFinal (⟨rfl, hRemoved⟩ |
    ⟨hd, sRemoved, ctx, WFinal, hRemoved, hOld, hpre, hpost, hFinal, hdeadline, hbadge, hkeys, hprog⟩)
  · exact tcbTimerCancel_postA (bd := bd) hRemoved
  · exact tcbTimerInsert_postA hRemoved hOld hFinal hd hkeys hpre hpost hdeadline hbadge hprog

end
end Fl4ProofsA64.P3

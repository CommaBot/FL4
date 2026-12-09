/-
P4 (DESIGN.md §9), S2f, AArch64: **`FinSched` from S1's charge frames** (`IsFC`, `P4/AcSched*`). The scheduler calls of
finalisation change only queues, the scheduler action and refill accounting. Premise: `aag.mayEditReadyQueues`
(the PAS flag S0's `scCharge` and S1 already assume of a kernel run; not a state premise).
-/
import Fl4ProofsA64.P4.AcFinNtfn
import Fl4ProofsA64.P4.AcSched3
import Fl4ProofsA64.P4.AcSignal1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

instance (o : Option ObjRef) : IsFC (ifSporadicCurScAssertRefillUnblockCheck o : SMonad Z Unit) := by
  unfold ifSporadicCurScAssertRefillUnblockCheck; infer_instance

theorem schedLeaf_of_fc (hm : aag.mayEditReadyQueues) (m : SMonad Z Unit) [h : IsFC m] : SchedLeaf aag m := by
  intro σ hp x hx
  have f := h.fc σ x hx
  refine ⟨Integrity.of_frameC f hm, PasRefined.of_frameC hp f, ?_, fun p ko hn => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · funext q
    unfold tcbStates tcbOf
    rcases f.kheap q with e | ⟨sc, k, sc', a, b, -⟩
    · rw [e]
    · rw [a, b]
  · exact f.back hk (by rintro ⟨sc, n, h⟩; exact hn sc n h)
  · exact f.fwd hk (by rintro ⟨sc, n, h⟩; exact hn sc n h)

theorem finSched_of_mayEdit (hm : aag.mayEditReadyQueues) : FinSched Z aag where
  switch t := schedLeaf_of_fc hm _
  resched := schedLeaf_of_fc hm _
  unblock o := schedLeaf_of_fc hm _

end

end Fl4ProofsA64.P4

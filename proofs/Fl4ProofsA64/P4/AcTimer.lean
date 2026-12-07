/-
P4 (DESIGN.md §9), S1, AArch64: **FL4's TCB timers (`fl4Awaken`).** Each fired timer is nothing or a signal of the
firing thread's bound notification, with authority from the policy (`PasRefined`: the binding is a `timerBound` edge;
`PolicyWf` under the flag `mayFireTimers`), then the reprogram flag. Tags: as in `SigInv`; policy flags `mayFireTimers`,
`mayEditReadyQueues`. No other premises.
-/
import Fl4ProofsA64.P4.AcSignal6

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L} {S : Set ObjRef}

theorem fl4Awaken_iv (hm : aag.mayEditReadyQueues) (hfire : aag.mayFireTimers) :
    IV aag (fun σ => SigInv aag S σ) (fl4Awaken : SMonad Z Unit) (fun _ σ => SigInv aag S σ) := by
  intro σ hs x hx
  have h : fl4TimerFires σ x.2 := hx
  generalize x.2 = σ' at h ⊢
  induction h with
  | refl => exact ⟨Integrity.refl _ _, hs⟩
  | @tail b c _ hstep ih =>
    obtain ⟨hi, hI⟩ := ih
    obtain ⟨σ1, h1, rfl⟩ := hstep
    have key : Integrity aag b σ1 ∧ SigInv aag S σ1 := by
      rcases h1 with rfl | ⟨t, tc, n, bd, htc, hb, hsig⟩
      · exact ⟨Integrity.refl _ _, hI⟩
      have hedge : (aag.objAbs t, .timerBound, aag.objAbs n) ∈ aag.policy :=
        hI.pas.objs _ _ _ (.bound t n .timerBound ⟨tc, by unfold tcbOf; rw [htc], hb⟩ (Or.inr (Or.inr rfl)))
      have hn := hI.pas.wf.2.2.2.2.2.2.2.2.2.2.1 hfire _ _ hedge
      exact sendSignal_iv hm n bd hn (hI.bnd t tc n htc hb) (fun t' => boundWakeChain_pending aag n t') b hI ((), σ1) (by rw [hsig]; rfl)
    have hmod : IV aag (fun s => SigInv aag S s) (NonDet.modify fun s : State Z => { s with reprogramTimer := true })
        (fun _ s => SigInv aag S s) :=
      IV.modify_frame _ (fun s _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, MachineKeep.refl _, rfl⟩)
        fun s h => ⟨PasRefined.of_frame h.pas rfl rfl rfl rfl, h.qb, h.inv0, h.bs, h.bnd⟩
    obtain ⟨hi2, hI2⟩ := hmod σ1 key.2 ((), { σ1 with reprogramTimer := true }) rfl
    exact ⟨Integrity.trans (Integrity.trans hi key.1) hi2, hI2⟩

end

end Fl4ProofsA64.P4

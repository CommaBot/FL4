/-
P4 (DESIGN.md §9), S2f, AArch64: **the closed arms at FinInv's loop invariant `FinK`** (`P4/AcFinInv`): the VCPU cap
arm and the final endpoint-cap arm with their `hQ` / `hK` / `hW` hypotheses discharged. Left: the PAS flag
`aag.mayEditReadyQueues`. `ReplyCancelStep` is S0 delta 2's `replyCancelRecv` (`replyCancelStep`, `P4/AcFinIpc`).
-/
import Fl4Proofs.P4.AcFinIpc
import Fl4Proofs.P4.AcFinInvSched
import Fl4Proofs.P4.AcFinBlkFin

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

/-- `FinK` gives the queue fact of the endpoint a cap names. -/
theorem FinK.epQueueOk {σ : State Unit} (h : FinK σ) {p : ObjRef} (hn : NamedEp σ p) : EpQueueOk σ p := by
  obtain ⟨y, hk, hq⟩ := h.ofEp hn
  intro y' hy' u hu
  rw [hk] at hy'
  cases hy'
  obtain ⟨x, hx, hst⟩ := hq u hu
  refine ⟨x.tcbState, by simp [tcbStates, tcbOf, hx], ?_⟩
  have hb : epBlocked x.tcbState = some p := by
    cases y with
    | idleEP => exact absurd hst id
    | sendEP q => exact hst
    | recvEP q => exact hst
  generalize x.tcbState = st at hb ⊢
  cases st <;> simp [epBlocked, blockedOn] at hb ⊢ <;> first | exact hb.symm | exact hb

/-- **The final endpoint-cap arm** at `FinK`. -/
theorem endpointArm_finK (hm : aag.mayEditReadyQueues) (p : ObjRef) (b : Badge)
    (r : CapRights) : FinalArm aag FinK (.endpointCap p b r) :=
  endpointArm_fin hm (replyCancelStep aag) p b r (fun _ slot hk hh hc => hk.epQueueOk ⟨b, r, slot, hh, hc⟩)
    (fun _ _ _ hk hh hc _ hx => finaliseCap_K hk hh hc (fun _ e => by cases e) hx)

/-! ## The arms at `FinK'` (`FinK` and "blocked ⇒ in queue", `P4/AcFinBlkFin`) -/

/-- **The final endpoint-cap arm** at `FinK'`. -/
theorem endpointArm_finK' (hm : aag.mayEditReadyQueues) (p : ObjRef) (b : Badge)
    (r : CapRights) : FinalArm aag FinK' (.endpointCap p b r) :=
  endpointArm_fin hm (replyCancelStep aag) p b r (fun _ slot hk hh hc => hk.k.epQueueOk ⟨b, r, slot, hh, hc⟩)
    (fun _ _ _ hk hh hc _ hx => finaliseCap_K' hk hh hc (fun _ e => by cases e) hx)

end

end Fl4Proofs.P4

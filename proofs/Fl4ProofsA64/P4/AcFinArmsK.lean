/-
P4 (DESIGN.md §9), S2f, AArch64: **the closed arms at FinInv's loop invariant `FinK`** (`P4/AcFinInv`): the VCPU cap
arm and the final endpoint-cap arm with their `hQ` / `hK` / `hW` hypotheses discharged. Left: the PAS flag
`aag.mayEditReadyQueues` and, for the endpoint arm, the missing atomic step `ReplyCancelStep` (`P4/AcFinIpc`).
-/
import Fl4ProofsA64.P4.AcFinRun
import Fl4ProofsA64.P4.AcFinIpc
import Fl4ProofsA64.P4.AcFinInvSched

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- **The VCPU cap arm** at `FinK`. -/
theorem vcpuArm_finK (v : ObjRef) : FinArm aag FinK fl4FinaliseCap (.archObjectCap (.vcpuCap v)) :=
  vcpuArm_fin (fun _ h => h.frame) v (fun σ final _ hk _ => vcpuArm_K v σ final hk)

/-- `FinK` gives the queue fact of the endpoint a cap names. -/
theorem FinK.epQueueOk {σ : State Unit} (h : FinK σ) {p : ObjRef} (hn : NamedEp σ p) : EpQueueOk σ p := by
  obtain ⟨y, hk, hq⟩ := h.ofEp hn
  intro y' hy' u hu
  rw [hk] at hy'
  cases hy'
  obtain ⟨x, hx, hst⟩ := hq u hu
  refine ⟨x.tcbState, by simp [tcbStates, tcbOf, hx], ?_⟩
  cases y with
  | idleEP => exact absurd hst id
  | sendEP q =>
    obtain ⟨d, e⟩ := hst
    rw [e]; exact rfl
  | recvEP q =>
    obtain ⟨r, d, e⟩ := hst
    rw [e]; exact rfl

/-- **The final endpoint-cap arm** at `FinK`. -/
theorem endpointArm_finK (hm : aag.mayEditReadyQueues) (hR : ReplyCancelStep aag) (p : ObjRef) (b : Badge)
    (r : CapRights) : FinalArm aag FinK (.endpointCap p b r) :=
  endpointArm_fin hm hR p b r (fun _ slot hk hh hc => hk.epQueueOk ⟨b, r, slot, hh, hc⟩)
    (fun _ _ _ hk hh hc _ hx => finaliseCap_K hk hh hc (fun _ e => by cases e) hx)

end

end Fl4ProofsA64.P4

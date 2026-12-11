/-
P4 (DESIGN.md §9), S2f, AArch64: **the closed arms at FinInv's loop invariant `FinK`** (`P4/AcFinInv`): the VCPU cap
arm and the final endpoint-cap arm with their `hQ` / `hK` / `hW` hypotheses discharged. Left: the PAS flag
`aag.mayEditReadyQueues`. `ReplyCancelStep` is S0 delta 2's `replyCancelRecv` (`replyCancelStep`, `P4/AcFinIpc`).
-/
import Fl4ProofsA64.P4.AcFinRun
import Fl4ProofsA64.P4.AcFinIpc
import Fl4ProofsA64.P4.AcFinInvSched
import Fl4ProofsA64.P4.AcFinBlkFin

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
theorem endpointArm_finK (hm : aag.mayEditReadyQueues) (p : ObjRef) (b : Badge)
    (r : CapRights) : FinalArm aag FinK (.endpointCap p b r) :=
  endpointArm_fin hm (replyCancelStep aag) p b r (fun _ slot hk hh hc => hk.epQueueOk ⟨b, r, slot, hh, hc⟩)
    (fun _ _ _ hk hh hc _ hx => finaliseCap_K hk hh hc (fun _ e => by cases e) hx)

/-! ## The arms at `FinK'` (`FinK` and "blocked ⇒ in queue", `P4/AcFinBlkFin`) -/

/-- **The VCPU cap arm** at `FinK'`. -/
theorem vcpuArm_finK' (v : ObjRef) : FinArm aag FinK' fl4FinaliseCap (.archObjectCap (.vcpuCap v)) :=
  vcpuArm_fin (fun _ h => h.k.frame) v
    (fun σ final _ hk _ x hx => ⟨vcpuArm_K v σ final hk.k x hx, vcpuArm_Q v σ final hk.blk x hx⟩)

/-- **The final endpoint-cap arm** at `FinK'`. -/
theorem endpointArm_finK' (hm : aag.mayEditReadyQueues) (p : ObjRef) (b : Badge)
    (r : CapRights) : FinalArm aag FinK' (.endpointCap p b r) :=
  endpointArm_fin hm (replyCancelStep aag) p b r (fun _ slot hk hh hc => hk.k.epQueueOk ⟨b, r, slot, hh, hc⟩)
    (fun _ _ _ hk hh hc _ hx => finaliseCap_K' hk hh hc (fun _ e => by cases e) hx)

open Aeneas Aeneas.Std Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST fl4_core_a64 in
/-- **`FinK'` holds at every kernel entry** (no premise beyond the entry record). -/
theorem FinK'.ofEntry {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} {AR : A → HwRootA → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S} {s : S}
    {a : A} {σ : State Unit} {m : McState}
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : FinK' σ :=
  ⟨FinK.ofEntry X.toJStage3A, (AcInvQA.ofEntry X.toJStage3A).blkQ⟩

end

end Fl4ProofsA64.P4

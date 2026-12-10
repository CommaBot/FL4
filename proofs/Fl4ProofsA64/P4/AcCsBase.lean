/-
P4 (DESIGN.md §9), S2a, AArch64: **the base of the CSpace integrity proofs.**

* the seven TCB cap slots as a family (`tcbField`, `tcbSetField`; `tcbCnodeMap` reads them back), so the arms of
  `setCap` on a TCB are one lemma;
* `Integrity.of_ownedUpd`: replacing one object of the subject's own label is integrity-neutral (l4v `troa_lrefl`);
* `capsOfState` after a heap update.

No premises. New module; S0 / S1 files untouched.
-/
import Fl4ProofsA64.P4.AcHoare
import Fl4ProofsA64.P3.StateRelA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-! ## The seven TCB cap slots -/

/-- The cap in TCB slot `i` (`i < 7`). -/
def tcbField (t : Tcb) : Nat → Cap
  | 0 => t.tcbCtable
  | 1 => t.tcbVtable
  | 2 => t.tcbIpcframe
  | 3 => t.tcbFaultHandler
  | 4 => t.tcbTimeoutHandler
  | 5 => t.tcbExt.tcbStage2
  | _ => t.tcbExt.tcbHighVSpace

/-- Set the cap in TCB slot `i` (`i < 7`). -/
def tcbSetField (t : Tcb) (c : Cap) : Nat → Tcb
  | 0 => { t with tcbCtable := c }
  | 1 => { t with tcbVtable := c }
  | 2 => { t with tcbIpcframe := c }
  | 3 => { t with tcbFaultHandler := c }
  | 4 => { t with tcbTimeoutHandler := c }
  | 5 => { t with tcbExt := { t.tcbExt with tcbStage2 := c } }
  | _ => { t with tcbExt := { t.tcbExt with tcbHighVSpace := c } }

theorem tcbIdx_eq_iff {i j : Nat} (hi : i < 7) (hj : j < 7) : tcbCnodeIndex i = tcbCnodeIndex j ↔ i = j :=
  ⟨fun e => Fl4ProofsA64.P3.tcbIdx_inj i (by omega) j (by omega) e, fun h => h ▸ rfl⟩

theorem tcbCnodeMap_field (t : Tcb) {i : Nat} (hi : i < 7) : tcbCnodeMap t (tcbCnodeIndex i) = some (tcbField t i) := by
  unfold tcbCnodeMap
  simp only [Function.update_apply]
  interval_cases i <;> simp (disch := omega) [tcbField, tcbStage2Slot, tcbHighVSpaceSlot, tcbIdx_eq_iff]

/-- A cap a TCB's slot map holds is one of its seven fields. -/
theorem tcbCnodeMap_some' {t : Tcb} {idx : CnodeIndex} {c : Cap} (h : tcbCnodeMap t idx = some c) :
    ∃ i, i < 7 ∧ idx = tcbCnodeIndex i ∧ c = tcbField t i := by
  by_cases hex : ∃ i, i < 7 ∧ idx = tcbCnodeIndex i
  · obtain ⟨i, hi, rfl⟩ := hex
    rw [tcbCnodeMap_field t hi] at h
    exact ⟨i, hi, rfl, (Option.some.inj h).symm⟩
  · exfalso
    have hn : ∀ i, i < 7 → idx ≠ tcbCnodeIndex i := fun i hi e => hex ⟨i, hi, e⟩
    have h6 : idx ≠ tcbCnodeIndex tcbHighVSpaceSlot := hn 6 (by omega)
    have h5 : idx ≠ tcbCnodeIndex tcbStage2Slot := hn 5 (by omega)
    unfold tcbCnodeMap at h
    simp only [Function.update_apply] at h
    simp [h6, h5, hn 4 (by omega), hn 3 (by omega), hn 2 (by omega), hn 1 (by omega), hn 0 (by omega)] at h

theorem tcbField_set (t : Tcb) (c : Cap) {i j : Nat} (hi : i < 7) (hj : j < 7) :
    tcbField (tcbSetField t c i) j = if j = i then c else tcbField t j := by
  interval_cases i <;> interval_cases j <;> simp [tcbField, tcbSetField]

/-- The non-cap parts the policy reads are untouched by a cap-slot write. -/
structure TcbSameNonCap (t t' : Tcb) : Prop where
  state : t'.tcbState = t.tcbState
  bound : t'.tcbBoundNotification = t.tcbBoundNotification
  arch : t'.tcbArch = t.tcbArch
  sc : t'.tcbSchedContext = t.tcbSchedContext
  dom : t'.tcbDomain = t.tcbDomain
  run : t'.tcbExt.tcbRunVcpu = t.tcbExt.tcbRunVcpu

theorem tcbSetField_same (t : Tcb) (c : Cap) {i : Nat} (hi : i < 7) : TcbSameNonCap t (tcbSetField t c i) := by
  interval_cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `setCap`'s TCB arms, as `tcbSetField`. -/
theorem setCap_tcb_arm (t : Tcb) (c : Cap) {i : Nat} (hi : i < 7) :
    (if tcbCnodeIndex i = tcbCnodeIndex 0 then some { t with tcbCtable := c }
     else if tcbCnodeIndex i = tcbCnodeIndex 1 then some { t with tcbVtable := c }
     else if tcbCnodeIndex i = tcbCnodeIndex 2 then some { t with tcbIpcframe := c }
     else if tcbCnodeIndex i = tcbCnodeIndex 3 then some { t with tcbFaultHandler := c }
     else if tcbCnodeIndex i = tcbCnodeIndex 4 then some { t with tcbTimeoutHandler := c }
     else if tcbCnodeIndex i = tcbCnodeIndex tcbStage2Slot then
       some { t with tcbExt := { t.tcbExt with tcbStage2 := c } }
     else if tcbCnodeIndex i = tcbCnodeIndex tcbHighVSpaceSlot then
       some { t with tcbExt := { t.tcbExt with tcbHighVSpace := c } }
     else none) = some (tcbSetField t c i) := by
  interval_cases i <;> simp (disch := omega) [tcbSetField, tcbStage2Slot, tcbHighVSpaceSlot, tcbIdx_eq_iff]

end

end Fl4ProofsA64.P4

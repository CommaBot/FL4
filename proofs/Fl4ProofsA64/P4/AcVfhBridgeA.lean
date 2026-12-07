/-
P4 (DESIGN.md §9), S0-delta / Wave 4, AArch64: **`JStage3EntryA ⇒ VfhSpecA`**, the bridge that removes the former [W] tag of
`P4/AcVfhSpecA` (`VfhSpecA` is now derived).

Wave 4's `VfhA` (`P3/Stage3Rec5A`) says every FL4 TCB's fault- and timeout-handler slot holds `Null` or an endpoint cap
that passes Rust `faults::valid_fault_handler` (`send ∧ (grant ∨ grant_reply)`); the entry record exports it
(`JStage3A.vfh`). A spec TCB at `q` is the related FL4 TCB `fl4Ptr q` (`specTcb_mem`), its slots 3 and 4 are related by
`StateRelA.tcb` to the Rust slots `slotIdx t SLOT_FAULT_HANDLER` / `SLOT_TIMEOUT_HANDLER` (`slotIdx_fhA`, `slotIdx_tmoA`),
and `CapEqA` of a `Null` / `Endpoint` cap is `absCapA` equality: `Null ↦ nullCap`, `Endpoint ↦ endpointCap` with
`rightsOfA send recv grant grant_reply`, i.e. `validFaultHandler`. No premise: `JStage3EntryA` with any `J5`.
-/
import Fl4ProofsA64.P4.AcInvQBridgeA
import Fl4ProofsA64.P4.AcVfhSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64
open Classical

noncomputable section

theorem tcbCnodeMap_fh (x : Tcb) : tcbCnodeMap x (tcbCnodeIndex 3) = some x.tcbFaultHandler := by
  have h1 : ¬ tcbCnodeIndex 3 = tcbCnodeIndex tcbHighVSpaceSlot := by unfold tcbHighVSpaceSlot; decide
  have h2 : ¬ tcbCnodeIndex 3 = tcbCnodeIndex tcbStage2Slot := by unfold tcbStage2Slot; decide
  have h3 : ¬ tcbCnodeIndex 3 = tcbCnodeIndex 4 := by decide
  simp [tcbCnodeMap, Function.update_apply, h1, h2, h3]

theorem tcbCnodeMap_tmo (x : Tcb) : tcbCnodeMap x (tcbCnodeIndex 4) = some x.tcbTimeoutHandler := by
  have h1 : ¬ tcbCnodeIndex 4 = tcbCnodeIndex tcbHighVSpaceSlot := by unfold tcbHighVSpaceSlot; decide
  have h2 : ¬ tcbCnodeIndex 4 = tcbCnodeIndex tcbStage2Slot := by unfold tcbStage2Slot; decide
  simp [tcbCnodeMap, Function.update_apply, h1, h2]

/-- A valid-handler FL4 cap is `Null`, or an endpoint cap with `send ∧ (grant ∨ grant_reply)`. -/
theorem VfhC.ep_inv {ep b0 : U64} {send recv g gr : Bool} (h : VfhC (.Endpoint ep b0 send recv g gr)) :
    send = true ∧ (g = true ∨ gr = true) := by
  unfold VfhC faults.valid_fault_handler at h
  cases send <;> cases g <;> cases gr <;> simp_all

/-- **A related valid-handler cap is a `validFaultHandler`.** -/
theorem validFaultHandler_of_vfhC {c : capability.Cap} {a : Cap} (hv : VfhC c) (he : CapEqA c a) :
    validFaultHandler a := by
  rcases hv.shape with rfl | ⟨ep, b0, b1, b2, b3, b4, rfl⟩
  · exact Or.inr he
  · have he' : Cap.endpointCap (specPtr ep) b0.bv (rightsOfA b1 b2 b3 b4) = a := he
    subst he'
    obtain ⟨hs, hg⟩ := VfhC.ep_inv hv
    left
    refine ⟨by simp [isEpCap], ?_, ?_⟩
    · simp [capRights, rightsOfA, AllowSend, hs]
    · intro hne
      have hmem : (Rights.allowGrant ∈ ({Rights.allowGrant, Rights.allowGrantReply} ∩ capRights
          (Cap.endpointCap (specPtr ep) b0.bv (rightsOfA b1 b2 b3 b4)) : Set Rights)) ∨
          Rights.allowGrantReply ∈ ({Rights.allowGrant, Rights.allowGrantReply} ∩ capRights
          (Cap.endpointCap (specPtr ep) b0.bv (rightsOfA b1 b2 b3 b4)) : Set Rights) := by
        rcases hg with hg | hg
        · exact Or.inl ⟨by simp, by simp [capRights, rightsOfA, hg]⟩
        · exact Or.inr ⟨by simp, by simp [capRights, rightsOfA, hg]⟩
      rw [hne] at hmem
      simp at hmem

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`VfhSpecA` from the entry record** (module docstring): no premise. -/
theorem vfhSpec_of_entry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : VfhSpecA σ := by
  intro q x hk
  obtain ⟨hT, hq⟩ := specTcb_mem X hk
  obtain ⟨x', hk', hsl⟩ := X.j.1.st.tcb (fl4Ptr q) ((X.j.1.thT _).2 hT)
  rw [hq, hk] at hk'
  have hxx : x' = x := (KernelObject.tcb.inj (Option.some.inj hk')).symm
  subst hxx
  have hv := X.vfh (fl4Ptr q) hT
  refine ⟨?_, ?_⟩
  · obtain ⟨ac, hac, hrel⟩ := hsl 3 (by unfold tcbSlotsA; omega)
    rw [tcbCnodeMap_fh] at hac
    have hc : x'.tcbFaultHandler = ac := Option.some.inj hac
    rw [hc]
    have hv1 := hv.1
    rw [slotIdx_fhA] at hv1
    exact validFaultHandler_of_vfhC hv1 hrel.2
  · obtain ⟨ac, hac, hrel⟩ := hsl 4 (by unfold tcbSlotsA; omega)
    rw [tcbCnodeMap_tmo] at hac
    have hc : x'.tcbTimeoutHandler = ac := Option.some.inj hac
    rw [hc]
    have hv2 := hv.2
    rw [slotIdx_tmoA] at hv2
    exact validFaultHandler_of_vfhC hv2 hrel.2

end

end

end Fl4ProofsA64.P4

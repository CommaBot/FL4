/-
P4 (DESIGN.md §9), x86, regression: **the former `ArchFinHyp.va` premise was false.** Before `VsAligned` and `VaBound` became `FinK` fields,
`archFinOk` assumed `∀ σ, FinK σ → VsAligned σ ∧ CapVaOk σ`, with `FinK` = queue facts + `FrameNoWrapA` + `RootAlignedA`. The state `badσ`
(an ASID pool naming a PML4 whose entry points at a misaligned table, no caps anywhere) satisfies every one of those old facts and is not
`VsAligned`; so the premise was unsatisfiable and `archFinOk` vacuous. `bad_not_finK`: the current `FinK` excludes `badσ`.
-/
import Fl4Proofs.P4.AcVsFin

namespace Fl4Proofs.P4
open Fl4AcBase Fl4Spec Classical

noncomputable section

def badH : KHeap := Function.update (Function.update initKheap 0x800000#64 (some (.archObj (.asidPool fun _ => some 0x900000#64))))
  0x900000#64 (some (.archObj (.pageMapL4 fun _ => .pdPointerTablePML4E ((1 : ObjRef) - pptrBase) default default)))
noncomputable def badσ : State Unit := { (initASt : State Unit) with
  kheap := badH, archState := { initArchState with x64AsidTable := fun _ => some 0x800000#64 } }

theorem bad_nocap {sl : CslotPtr} {c : Cap} (h : capsOfState badσ sl = some c) : c = .nullCap := by
  obtain ⟨o, l⟩ := sl
  simp only [capsOfState, badσ, badH, initKheap, Function.update_apply] at h
  split_ifs at h <;> simp only [Option.bind_some, Option.bind_none, Fl4Spec.capOf, tcbCnodeMap, emptyCnode,
    Function.update_apply] at h <;> (try split_ifs at h) <;> cases h <;> rfl


theorem bad_qcap : AcInvQcapA badσ where
  epCap _ _ _ _ _ h := by cases bad_nocap h
  ntfnCap _ _ _ _ _ h := by cases bad_nocap h
  replyCap _ _ _ _ h := by cases bad_nocap h

theorem bad_nocap_frame : FrameNoWrapA badσ := fun _ _ _ _ _ _ _ _ h => by cases bad_nocap h

theorem bad_rootAligned : RootAlignedA badσ := by
  intro hi pl ko r ht hk hp
  have e : pl = 0x800000#64 := by simpa [badσ] using ht.symm
  subst e
  have k : ko = .archObj (.asidPool fun _ => some 0x900000#64) := by
    simpa [badσ, badH, Function.update_apply] using hk.symm
  subst k
  obtain ⟨lo, h⟩ := hp
  have : r = 0x900000#64 := by simpa [nativeAsidRoot] using h.symm
  subst this
  show isAligned (0x900000#64) pml4Bits
  unfold isAligned pml4Bits
  first | decide | (simp [pml4Bits, tableSize, ptTranslationBits, wordSizeBits]; done) | rfl

theorem bad_not_aligned : ¬ VsAligned badσ := by
  intro H
  have h1 : VsReach badσ 0x800000#64 := .pool 0 _ (fun _ => some 0x900000#64) rfl (by simp [badσ, badH, Function.update_apply])
  have h2 : VsReach badσ 0x900000#64 := .root _ _ (.archObj (.asidPool fun _ => some 0x900000#64)) h1
    (by simp [badσ, badH, Function.update_apply]) ⟨0, by simp [nativeAsidRoot]⟩
  have := H 0x900000#64 (.archObj (.pageMapL4 fun _ => .pdPointerTablePML4E ((1 : ObjRef) - pptrBase) default default)) 1 h2
    (by simp [badσ, badH]) ⟨0, _, _, _, by simp [UserPml4], rfl, by simp [ptrFromPAddr]⟩
  simp at this

/-- The old premise's first half is false over the old `FinK` facts (`AcInvQcapA`, `FrameNoWrapA`, `RootAlignedA`). -/
theorem old_va_false : ¬ ∀ σ : State Unit, AcInvQcapA σ → FrameNoWrapA σ → RootAlignedA σ → VsAligned σ :=
  fun H => bad_not_aligned (H badσ bad_qcap bad_nocap_frame bad_rootAligned)

theorem bad_not_finK : ¬ FinK badσ := fun h => bad_not_aligned h.vsAligned

end

end Fl4Proofs.P4

/-
P4 (DESIGN.md §9), S2f, x86 W9: **the arch arm is not vacuous**: at `σU`, which holds an unmapped small page cap, the decode of
`X86PageGetAddress` and its perform run, and all premises of `page_nomap_decode_perform` (`VsAligned`, `RootAlignedA`, `VsCapsA`) hold.
`[VsMachP]` is the hardware premise [H]. The map arms and the other arch arms are not witnessed here.
-/
import Fl4Proofs.P4.AcWitU
import Fl4Proofs.P4.AcVsDecTab
import Fl4Proofs.P3.FrontEndLabel

namespace Fl4Proofs.P4

open Aeneas Aeneas.Std Result
open fl4_core Fl4AcBase Fl4Spec
open Classical

noncomputable section

def pgU : ArchCap := .pageCap false 0x600000#64 ∅ .vmNoMap .x64SmallPage none

theorem σU_page : capsOfState σU (cU, [true, true]) = some (.archObjectCap pgU) := by
  simp [pgU, capsOfState, σU_kheap, csU, Fl4Spec.capOf]

/-- The only arch cap of `σU` is `pgU`. -/
theorem σU_arch {sl : CslotPtr} {c : ArchCap} (h : capsOfState σU sl = some (.archObjectCap c)) : c = pgU := by
  obtain ⟨o, l⟩ := sl
  unfold capsOfState at h
  by_cases ho : o = cU
  · subst ho
    simp only [σU_kheap, Option.bind_some, Fl4Spec.capOf] at h
    unfold csU at h
    split_ifs at h <;> cases h
    rfl
  · have e : σU.kheap o = initKheap o := by simp [σU, Function.update_of_ne ho]
    simp only [e, initKheap, Function.update_apply] at h
    split_ifs at h <;> simp only [Option.bind_some, Option.bind_none, Fl4Spec.capOf, tcbCnodeMap, emptyCnode,
      Function.update_apply] at h <;> (try split_ifs at h) <;> cases h

theorem σU_vsAligned : VsAligned σU := by
  intro q _ _ hr
  exfalso
  induction hr with
  | pool _ _ _ ht => simp [σU, initASt, initArchState] at ht
  | root _ _ _ _ _ _ ih => exact ih
  | child _ _ _ _ _ _ ih => exact ih

theorem σU_rootAligned : RootAlignedA σU := fun _ _ _ _ ht => by simp [σU, initASt, initArchState] at ht

theorem σU_vsCaps : VsCapsA σU where
  pool _ _ _ _ h := by cases σU_arch h
  pml4 _ _ _ _ h := by cases σU_arch h
  page _ _ _ _ _ _ _ _ _ h := by cases σU_arch h
  pageLarge _ _ _ _ _ _ _ h := by cases σU_arch h
  pt _ _ _ _ h := by cases σU_arch h
  pd _ _ _ _ h := by cases σU_arch h
  pdpt _ _ _ _ h := by cases σU_arch h

theorem labA : invocationType fl4_abi.label.X86PageGetAddress.bv = .archInvocationLabel .x64PageGetAddress := by
  rw [Fl4Proofs.P3.invocationType_eq, Fl4Proofs.P3.dataToNat_bv,
    show fl4_abi.label.X86PageGetAddress.val = 59 by simp [fl4_abi.label.X86PageGetAddress]]
  first | rfl | decide

theorem decA : ((archDecodeInvocation fl4_abi.label.X86PageGetAddress.bv [] [] (cU, [true, true]) pgU [] :
    SEMonad Unit ArchInvocation).run σU) = ({(Except.ok (.invokePage (.pageGetAddr 0x600000#64)), σU)}, False) := by
  simp only [pgU, archDecodeInvocation, decodePageInvocation]
  rw [if_neg (by rw [labA]; decide), if_neg (by rw [labA]; decide), if_pos labA]
  rfl

/-- **The page arm (get-address), end to end** at `σU`. -/
theorem wit_arch_integrity [VsMachP] : ∃ y : List Data × State Unit, Integrity witAagU σU y.2 ∧ PasRefined witAagU y.2 := by
  have hy : (([addrFromPPtr (0x600000#64)], σU) : List Data × State Unit) ∈
      ((performPageInvocation (.pageGetAddr 0x600000#64) : SMonad Unit (List Data)) σU).1 := rfl
  exact ⟨_, page_nomap_decode_perform (xs := ([] : CapRef)) (carryRefl cU σU) (witAagU_refined σU) (witAagU_refined σU) σU_vsAligned σU_rootAligned
    σU_vsCaps ⟨Or.inr ⟨2, csU, σU_kheap, csU_wf⟩, rfl, σU_page⟩ (by rw [labA]; decide) (Fl4Proofs.P3.mem_of_run decA) rfl hy⟩

end

end Fl4Proofs.P4

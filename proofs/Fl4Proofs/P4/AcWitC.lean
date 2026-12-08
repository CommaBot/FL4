/-
P4 (DESIGN.md §9), S2f, x86 W9: **the CNode arm is not vacuous** — at `σU` a CNode_Copy of the untyped cap into the empty slot `[false, true]`.
-/
import Fl4Proofs.P4.AcWitU
import Fl4Proofs.P4.AcInvCnode
import Fl4Proofs.P3.CnodeSpec
import Fl4Proofs.P3.CnodeCopy
import Fl4Proofs.P3.CnodeCaps

namespace Fl4Proofs.P4

open Aeneas Aeneas.Std Result
open fl4_core Fl4AcBase Fl4Spec
open Classical

noncomputable section

open Fl4Proofs.P3

def cnU : Cap := .cnodeCap cU 2 []

theorem cptr1 : (dataToCptr (1 : Data)).drop ((dataToCptr (1 : Data)).length - 2) = [false, true] := by
  simp [dataToCptr]; decide

theorem cptr0 : (dataToCptr (0 : Data)).drop ((dataToCptr (0 : Data)).length - 2) = [false, false] := by
  simp [dataToCptr]; decide

theorem slotU (l : List Bool) (hl : l = [false, true] ∨ l = [false, false]) (b : Bool) (idx : Data)
    (hi : (dataToCptr idx).drop ((dataToCptr idx).length - 2) = l) :
    (lookupSlotForCnodeOp (Z := Unit) b cnU (dataToCptr idx) 2).run σU = ({(.ok (cU, l), σU)}, False) := by
  have hl2 : l.length = 2 := by rcases hl with rfl | rfl <;> rfl
  have hw : (resolveAddressBits' (Z := Unit) (cnU, (dataToCptr idx).drop ((dataToCptr idx).length - 2))).run σU =
      ({(.ok ((cU, l), []), σU)}, False) := by
    rw [hi]
    have := rab_last (Z := Unit) cU 2 [] l σU (by simp) (by simp) (by simp [hl2]) (by simp [hl2])
    have ht : l.take 2 = l := List.take_of_length_le (by omega)
    simpa [cnU, hl2, ht] using this
  rw [lsfco_walk b cnU (dataToCptr idx) 2 σU rfl (by simp [wordBits]) hw]
  rfl

theorem hlabC : genInvocationType (28 : Data) = .cnodeCopy := by
  have h : (28 : Data) = fl4_abi.label.CNodeCopy.bv := by simp [fl4_abi.label.CNodeCopy]
  rw [h, genInvocationType_eq, dataToNat_bv, lbl_copy_val]
  try rfl

def argsC : List Data := [1, 2, 0, 2, 7]

def uiC : CnodeInvocation := .insertCall (.untypedCap false pU 12 0) (cU, [false, false]) (cU, [false, true])

theorem σU_slot01 : csU [false, true] = some .nullCap := by simp [csU]
theorem σU_slot00 : csU [false, false] = some (.untypedCap false pU 12 0) := by simp [csU]

theorem copyRestC : ((copyRest (28 : Data) [7] (cU, [false, false]) (cU, [false, true]) (.untypedCap false pU 12 0)).run σU) =
    ({(Except.ok uiC, σU)}, False) := by
  have hn : (ensureNoChildren (Z := Unit) (cU, [false, false])).run σU = ({(.ok (), σU)}, False) := by
    rw [ensureNoChildren_run, if_neg (by simp [σU, initASt, initCdt])]
  have hd : (deriveCap (Z := Unit) (cU, [false, false]) (.untypedCap false pU 12 0)).run σU =
      ({(.ok (.untypedCap false pU 12 0), σU)}, False) := by
    unfold deriveCap
    simp only []
    rw [run_bind_ok hn, run_returnOk]
  have hm : ∀ r, maskCap r (.untypedCap false pU 12 0) = .untypedCap false pU 12 0 := fun _ => rfl
  unfold copyRest
  simp only [hlabC]
  simp only [NonDetE.returnOk, ndE_pure_bind, hm, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ok hd]
  rw [run_bind_whenE_false (by simp)]
  rfl

theorem decC : ((decodeCnodeInvocation (28 : Data) argsC cnU [cnU] : SEMonad Unit CnodeInvocation).run σU) =
    ({(Except.ok uiC, σU)}, False) := by
  have hg : IsCopyLabel (genInvocationType (28 : Data)) := Or.inl hlabC
  have hr : genInvocationType (28 : Data) ∈ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := hg.facts.1
  have hd2 : dataToNat (2 : Data) = 2 := by simp [dataToNat]
  unfold argsC
  rw [decode_lookup _ _ _ hr]
  simp only [lookupTargetSlot, hd2]
  rw [run_bind_ok (slotU [false, true] (Or.inl rfl) false 1 cptr1)]
  rw [copyTail_body (28 : Data) hg]
  simp only [lookupSourceSlot, hd2]
  have he : (ensureEmpty (Z := Unit) (cU, [false, true])).run σU = ({(.ok (), σU)}, False) := by
    rw [ensureEmpty_run _ σU (σU_getCap σU_slot01)]; simp
  rw [run_bind_ok he]
  rw [run_bind_ok (slotU [false, false] (Or.inr rfl) true 0 cptr0)]
  rw [run_bind_ok (run_liftE (σU_getCap σU_slot00))]
  rw [run_bind_whenE_false (by simp)]
  exact copyRestC

/-! ### The perform run -/

def fullC : Cap := maxFreeIndexUpdate (.untypedCap false pU 12 0)
def σc1 : State Unit := setCnodeSlot σU cU 2 csU [false, false] fullC
def σc2 : State Unit := setCnodeSlot σc1 cU 2 (Function.update csU [false, false] (some fullC)) [false, true]
  (.untypedCap false pU 12 0)

theorem invC : ∃ y, y ∈ ((invokeCnode uiC : PMonad Unit Unit) σU).1 := by
  have h1 : setUntypedCapAsFull (Z := Unit) (.untypedCap false pU 12 0) (.untypedCap false pU 12 0) (cU, [false, false]) σU =
      ({((), σc1)}, False) := by
    unfold setUntypedCapAsFull
    rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
    exact setCap_cnode _ σU_kheap csU_wf rfl
  have h2 : setCap (Z := Unit) (.untypedCap false pU 12 0) (cU, [false, true]) σc1 = ({((), σc2)}, False) :=
    setCap_cnode (σ := σc1) _ (by simp [σc1, setCnodeSlot]) (wf_update _ csU_wf rfl) rfl
  have h := capInsert_eq (σ := σU) (σ1 := σc1) (σ2 := σc2) (σU_getCap σU_slot00) (σU_getCap σU_slot01) h1 h2 rfl rfl
  unfold invokeCnode uiC withoutPreemption
  exact ⟨_, Fl4Proofs.P3.mem_of_run (run_liftE_st h)⟩

/-- **The CNode arm, end to end**: at `σU` the decode of a CNode_Copy (`decC`) is authorised (`decodeCnodeInvocation_auth`) and its perform runs
(`invC`), so the conclusion of `invokeCnode_step` is exhibited. Revoke, delete and cancelBadgedSends are not witnessed here. -/
theorem wit_cnode_integrity : ∃ y : Except Unit Unit × State Unit, Integrity witAagU σU y.2 ∧ PasRefined witAagU y.2 := by
  obtain ⟨y, hy⟩ := invC
  have hauth := decodeCnodeInvocation_auth (aag := witAagU) (σ := σU) (witAagU_refined σU) (label := 28) (args := argsC)
    (cap := cnU) (excaps := [cnU]) (fun _ _ _ _ => rfl) (fun c hc => by
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨(cU, [true, false]), rfl, by simp [cnU, capsOfState, σU_kheap, csU, Fl4Spec.capOf]⟩) (Fl4Proofs.P3.mem_of_run decC)
  exact ⟨y, invokeCnode_step (witAagU_refined σU) hauth.2 hy⟩

end

end Fl4Proofs.P4

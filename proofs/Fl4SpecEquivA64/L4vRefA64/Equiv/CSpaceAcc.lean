/-
Equivalence proofs for `Fl4SpecA64/CSpaceAcc.lean` directly against unmodified
`L4vRefA64.Spec.{CSpaceAcc_A, Sporadic_A}`.

Includes:
- Exact equivalence of `getCap`, `setCap`, `ensureEmpty` on all non-ext slots
  (`cref ∉ {tcbCnodeIndex 5, tcbCnodeIndex 6}`).
- **Delta #4b (`getCap_tcb_slots56_delta`)** and **Delta #4c (`setCap_tcb_slots56_delta`)**:
  explicit machine-checked delta theorems against unmodified `CSpaceAcc_A.{get_cap, set_cap}`
  on TCB slots 5 (`tcbStage2Slot`) and 6 (`tcbHighVSpaceSlot`).
- Exact unconditional equivalence of all CDT helpers (`setCdt`, `updateCdt`, `setOriginal`,
  `isCdtParent`, `cdtParentRel`, `parentOf`, `parentOfTrancl`, `parentOfRtrancl`,
  `descendantsOf`) and all `Sporadic_A` operations.
-/
import L4vRefA64.Equiv.KHeap

namespace L4vRefA64.Equiv.CSpaceAcc

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open L4vRefA64.Equiv.Deterministic
open L4vRefA64.Equiv.KHeap
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## CSpaceAcc_A: Pure CDT Predicates & Closures -/

theorem isCdtParent_iff (t : Cdt) (p c : CslotPtr) :
    CSpaceAcc_A.is_cdt_parent t p c = true ↔ Fl4SpecA64.isCdtParent t p c := by
  unfold CSpaceAcc_A.is_cdt_parent Fl4SpecA64.isCdtParent
  simp [holEq_eq_true]

theorem cdtParentRel_eq (t : Cdt) :
    Fl4SpecA64.cdtParentRel t = CSpaceAcc_A.cdt_parent_rel t := by
  unfold Fl4SpecA64.cdtParentRel CSpaceAcc_A.cdt_parent_rel
  ext ⟨p, c⟩
  simp [holCollect_eq, holCaseProd_eq, isCdtParent_iff]

theorem parentOf_iff (t : Cdt) (p c : CslotPtr) :
    CSpaceAcc_A.parent_of t p c = true ↔ Fl4SpecA64.parentOf t p c := by
  unfold CSpaceAcc_A.parent_of Fl4SpecA64.parentOf
  rw [cdtParentRel_eq]
  simp [holMember_eq_true]

theorem parentOfTrancl_iff (t : Cdt) (x y : CslotPtr) :
    CSpaceAcc_A.parent_of_trancl t x y = true ↔ Fl4SpecA64.parentOfTrancl t x y := by
  unfold CSpaceAcc_A.parent_of_trancl Fl4SpecA64.parentOfTrancl
  rw [← cdtParentRel_eq]
  simp only [holMember_eq_true]
  unfold holTrancl
  change Relation.TransGen (fun a b => (a, b) ∈ Fl4SpecA64.cdtParentRel t) x y ↔
    Relation.TransGen (Fl4SpecA64.parentOf t) x y
  rfl

theorem parentOfRtrancl_iff (t : Cdt) (x y : CslotPtr) :
    CSpaceAcc_A.parent_of_rtrancl t x y = true ↔ Fl4SpecA64.parentOfRtrancl t x y := by
  unfold CSpaceAcc_A.parent_of_rtrancl Fl4SpecA64.parentOfRtrancl
  rw [← cdtParentRel_eq]
  simp only [holMember_eq_true]
  unfold holRtrancl
  change Relation.ReflTransGen (fun a b => (a, b) ∈ Fl4SpecA64.cdtParentRel t) x y ↔
    Relation.ReflTransGen (Fl4SpecA64.parentOf t) x y
  rfl

theorem descendantsOf_eq (p : CslotPtr) (t : Cdt) :
    Fl4SpecA64.descendantsOf p t = CSpaceAcc_A.descendants_of p t := by
  unfold Fl4SpecA64.descendantsOf CSpaceAcc_A.descendants_of
  ext q
  have h := parentOfTrancl_iff t p q
  unfold CSpaceAcc_A.parent_of_trancl at h
  simp only [holCollect_eq, Set.mem_ofPred_eq, h]

/-! ## Sporadic_A: Pure Helpers -/

theorem canMergeRefill_iff (r1 r2 : Structures_A.refill) :
    Sporadic_A.can_merge_refill r1 r2 = true ↔
      Fl4SpecA64.canMergeRefill (embRefill r1) (embRefill r2) := by
  unfold Sporadic_A.can_merge_refill Fl4SpecA64.canMergeRefill
  simp [embRefill, holLe_eq_true, HolOrd.leVal, HolAdd.addVal]

theorem mergeRefill_eq (r1 r2 : Structures_A.refill) :
    Fl4SpecA64.mergeRefill (embRefill r1) (embRefill r2) =
      embRefill (Sporadic_A.merge_refill r1 r2) := rfl

/-! ## CSpaceAcc_A & Sporadic_A: Monadic Operations -/

section CSpaceAccMonad

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

/-- Predicate: `cref` is not one of the two FL4 TCB ext slots (5 = stage2, 6 = highVSpace). -/
def NonExtTcbSlot (cref : CnodeIndex) : Prop :=
  cref ≠ Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot ∧
  cref ≠ Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot

theorem getCap_equiv_nonExt (slot : CslotPtr) (hslot : NonExtTcbSlot slot.2) :
    MRel SR (FunRel embCap)
      (CSpaceAcc_A.get_cap slot) (Fl4SpecA64.getCap slot) := by
  rcases slot with ⟨oref, cref⟩
  simp only [NonExtTcbSlot] at hslot
  unfold CSpaceAcc_A.get_cap Fl4SpecA64.getCap
  simp only [holCaseProd_eq]
  refine mrel_bind (getObject_equiv oref) fun koH koL hko => ?_
  subst hko
  cases koH with
  | CNode sz cn =>
    simp only [Structures_A.case_kernel_object, embKernelObject]
    rw [holBind_assoc]
    refine mrel_bind (mrel_assert (wellFormedCnodeN_iff sz cn)) fun _ _ _ => ?_
    simp only [holKBind_eq]
    refine mrel_bind (Ra := fun (fH : List Bool → Option Structures_A.cap) (fL : CnodeIndex → Option Cap) =>
        OptRel (FunRel embCap) (fH cref) (fL cref))
      (mrel_return (by rw [optRel_funRel]; rfl))
      fun _ _ hf => mrel_assertOpt hf
  | TCB tcb =>
    simp only [Structures_A.case_kernel_object, embKernelObject]
    refine mrel_bind (Ra := fun (fH : List Bool → Option Structures_A.cap) (fL : CnodeIndex → Option Cap) =>
        OptRel (FunRel embCap) (fH cref) (fL cref))
      (mrel_return ((optRel_funRel embCap _ _).mpr (tcbCnodeMap_eq_nonExt tcb cref hslot.1 hslot.2)))
      fun _ _ hf => mrel_assertOpt hf
  | Endpoint _ | Notification _ | SchedContext _ _ | Reply _ | ArchObj _ =>
    simp only [Structures_A.case_kernel_object, embKernelObject]
    exact mrel_bind mrel_fail fun _ _ h => (False.elim h)

/-- **Delta #4b (`PORTING.md` — TCB slots 5–6 in `get_cap`)**:
On a TCB object and slot 5 (`tcbStage2Slot`) or 6 (`tcbHighVSpaceSlot`), unmodified
`CSpaceAcc_A.get_cap` fails while `Fl4SpecA64.getCap` returns `Cap.nullCap`
(for `embTcb`, whose `tcbExt = ExtTcb.default .nullCap`). -/
theorem getCap_tcb_slots56_delta {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) {oref : ObjRef} {tcb : Structures_A.tcb}
    (htcb : sH.kheap oref = some (.TCB tcb))
    {cref : CnodeIndex}
    (h56 : cref = Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot ∨
           cref = Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot) :
    CSpaceAcc_A.get_cap (oref, cref) sH = (∅, true) ∧
    Fl4SpecA64.getCap (oref, cref) sL = ({(Cap.nullCap, sL)}, False) := by
  have hmap : Structures_A.tcb_cnode_map tcb cref = none ∧
      Fl4SpecA64.tcbCnodeMap (embTcb tcb) cref = some .nullCap := by
    have hd := tcbCnodeMap_slots56_delta tcb
    rcases h56 with rfl | rfl
    · exact ⟨by simpa [Fl4SpecA64.tcbStage2Slot, tcbCnodeIndex_eq 5] using hd.1.2, hd.1.1⟩
    · exact ⟨by simpa [Fl4SpecA64.tcbHighVSpaceSlot, tcbCnodeIndex_eq 6] using hd.2.2, hd.2.1⟩
  have htcbL : sL.kheap oref = some (.tcb (embTcb tcb)) := by
    rw [hs.kheap_eq oref, htcb]; rfl
  constructor
  · unfold CSpaceAcc_A.get_cap KHeap_A.get_object KHeap_A.read_object holSwp
    simp [holCaseProd_eq, holBind, holGetsThe, holAssertOpt, htcb,
      Structures_A.case_kernel_object, holReturn, hmap.1, holFail]
  · unfold Fl4SpecA64.getCap Fl4SpecA64.getObject Fl4SpecA64.readObject
    simp [NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, Pure.pure, Bind.bind, htcbL, hmap.2]

theorem setCap_equiv_nonExt (cap : Structures_A.cap) (slot : CslotPtr)
    (hslot : NonExtTcbSlot slot.2) :
    MRel SR Eq
      (CSpaceAcc_A.set_cap cap slot) (Fl4SpecA64.setCap (embCap cap) slot) := by
  rcases slot with ⟨oref, cref⟩
  simp only [NonExtTcbSlot] at hslot
  unfold CSpaceAcc_A.set_cap Fl4SpecA64.setCap
  simp only [holCaseProd_eq]
  refine mrel_bind (getObject_equiv oref) fun koH koL hko => ?_
  subst hko
  cases koH with
  | CNode sz cn =>
    simp only [Structures_A.case_kernel_object, embKernelObject]
    have hcond : holConj (holMember cref (holDom cn)) (Structures_A.well_formed_cnode_n sz cn) = true ↔
        cref ∈ Fl4SpecA64.dom (embCnodeContents cn) ∧ Fl4SpecA64.wellFormedCnodeN sz (embCnodeContents cn) := by
      simp [holConj_eq_true, holMember_eq_true, Fl4SpecA64.dom, holDom, embCnodeContents,
        wellFormedCnodeN_iff]
    by_cases hL : cref ∈ Fl4SpecA64.dom (embCnodeContents cn) ∧ Fl4SpecA64.wellFormedCnodeN sz (embCnodeContents cn)
    · have hH : holConj (holMember cref (holDom cn)) (Structures_A.well_formed_cnode_n sz cn) = true := hcond.mpr hL
      simp only [hH, hL, holIf_true]
      have hcn : Function.update (embCnodeContents cn) cref (some (embCap cap)) =
          embCnodeContents (holFunUpd cn cref (some cap)) := by
        funext k; unfold embCnodeContents holFunUpd Function.update
        split_ifs <;> first | (subst ‹k = _›; rfl) | rfl
      refine mrel_bind (Ra := FunRel embKernelObject)
        (mrel_return (by simp [FunRel, embKernelObject, hcn])) fun ko'H ko'L hko' => ?_
      subst hko'
      exact setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) oref ko'H
    · have hH : holConj (holMember cref (holDom cn)) (Structures_A.well_formed_cnode_n sz cn) = false := by
        cases hb : holConj (holMember cref (holDom cn)) (Structures_A.well_formed_cnode_n sz cn)
        · rfl
        · exact absurd (hcond.mp hb) hL
      simp only [hH, hL, holIf_false]
      exact mrel_bind mrel_fail fun _ _ h => (False.elim h)
  | TCB tcb =>
    simp only [Structures_A.case_kernel_object, embKernelObject]
    by_cases h0 : cref = Fl4SpecA64.tcbCnodeIndex 0
    · have h0H : holEq cref (Structures_A.tcb_cnode_index (HolZero.zeroVal (α := Nat))) = true := by
        simp [holEq_eq_true, ← tcbCnodeIndex_eq 0, HolZero.zeroVal, h0]
      rw [h0H, holIf_true]; simp only [h0, ↓reduceIte, holFunApp]
      exact mrel_bind (Ra := FunRel embKernelObject)
        (mrel_return (by simp [FunRel, embKernelObject, embTcb, Structures_A.tcb.tcb_ctable_update]))
        fun ko'H ko'L hko' => by
          subst hko'; exact setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) oref ko'H
    · have h0H : holEq cref (Structures_A.tcb_cnode_index (HolZero.zeroVal (α := Nat))) = false := by
        simp [holEq, ← tcbCnodeIndex_eq 0, HolZero.zeroVal, h0]
      rw [h0H, holIf_false]; simp only [h0, ↓reduceIte]
      by_cases h1 : cref = Fl4SpecA64.tcbCnodeIndex 1
      · have h1H : holEq cref (Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))) = true := by
          simp [holEq_eq_true, ← tcbCnodeIndex_eq 1, HolOne.oneVal, h1]
        rw [h1H, holIf_true]; simp only [h1, ↓reduceIte, holFunApp]
        exact mrel_bind (Ra := FunRel embKernelObject)
          (mrel_return (by simp [FunRel, embKernelObject, embTcb, Structures_A.tcb.tcb_vtable_update]))
          fun ko'H ko'L hko' => by
            subst hko'; exact setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) oref ko'H
      · have h1H : holEq cref (Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))) = false := by
          simp [holEq, ← tcbCnodeIndex_eq 1, HolOne.oneVal, h1]
        rw [h1H, holIf_false]; simp only [h1, ↓reduceIte]
        by_cases h2 : cref = Fl4SpecA64.tcbCnodeIndex 2
        · have h2H : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 2)) = true := by
            simp [holEq_eq_true, ← tcbCnodeIndex_eq 2, HolNumeral.ofNatVal, h2]
          rw [h2H, holIf_true]; simp only [h2, ↓reduceIte, holFunApp]
          exact mrel_bind (Ra := FunRel embKernelObject)
            (mrel_return (by simp [FunRel, embKernelObject, embTcb, Structures_A.tcb.tcb_ipcframe_update]))
            fun ko'H ko'L hko' => by
              subst hko'; exact setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) oref ko'H
        · have h2H : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 2)) = false := by
            simp [holEq, ← tcbCnodeIndex_eq 2, HolNumeral.ofNatVal, h2]
          rw [h2H, holIf_false]; simp only [h2, ↓reduceIte]
          by_cases h3 : cref = Fl4SpecA64.tcbCnodeIndex 3
          · have h3H : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 3)) = true := by
              simp [holEq_eq_true, ← tcbCnodeIndex_eq 3, HolNumeral.ofNatVal, h3]
            rw [h3H, holIf_true]; simp only [h3, ↓reduceIte, holFunApp]
            exact mrel_bind (Ra := FunRel embKernelObject)
              (mrel_return (by simp [FunRel, embKernelObject, embTcb, Structures_A.tcb.tcb_fault_handler_update]))
              fun ko'H ko'L hko' => by
                subst hko'; exact setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) oref ko'H
          · have h3H : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 3)) = false := by
              simp [holEq, ← tcbCnodeIndex_eq 3, HolNumeral.ofNatVal, h3]
            rw [h3H, holIf_false]; simp only [h3, ↓reduceIte]
            by_cases h4 : cref = Fl4SpecA64.tcbCnodeIndex 4
            · have h4H : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 4)) = true := by
                simp [holEq_eq_true, ← tcbCnodeIndex_eq 4, HolNumeral.ofNatVal, h4]
              rw [h4H, holIf_true]; simp only [h4, ↓reduceIte, holFunApp]
              exact mrel_bind (Ra := FunRel embKernelObject)
                (mrel_return (by simp [FunRel, embKernelObject, embTcb, Structures_A.tcb.tcb_timeout_handler_update]))
                fun ko'H ko'L hko' => by
                  subst hko'; exact setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) oref ko'H
            · have h4H : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 4)) = false := by
                simp [holEq, ← tcbCnodeIndex_eq 4, HolNumeral.ofNatVal, h4]
              rw [h4H, holIf_false]; simp only [h4, hslot.1, hslot.2, ↓reduceIte]
              exact mrel_bind mrel_fail fun _ _ h => (False.elim h)
  | Endpoint _ | Notification _ | SchedContext _ _ | Reply _ | ArchObj _ =>
    simp only [Structures_A.case_kernel_object, embKernelObject]
    exact mrel_bind mrel_fail fun _ _ h => (False.elim h)

/-- **Delta #4c (`PORTING.md` — TCB slots 5–6 in `set_cap`)**:
On a TCB object and slot 5 (`tcbStage2Slot`) or 6 (`tcbHighVSpaceSlot`), unmodified
`CSpaceAcc_A.set_cap` fails while `Fl4SpecA64.setCap` succeeds and updates `tcbExt`;
in particular, writing `Cap.nullCap` to slot 5 or 6 on a `StateRel` state is a no-op
that leaves `sL` unchanged! -/
theorem setCap_tcb_slots56_delta {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) {oref : ObjRef} {tcb : Structures_A.tcb}
    (htcb : sH.kheap oref = some (.TCB tcb))
    {cref : CnodeIndex}
    (h56 : cref = Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot ∨
           cref = Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot)
    (cap : Structures_A.cap) :
    CSpaceAcc_A.set_cap cap (oref, cref) sH = (∅, true) ∧
    (cap = .NullCap → Fl4SpecA64.setCap (embCap cap) (oref, cref) sL = ({((), sL)}, False)) := by
  have htcbL : sL.kheap oref = some (.tcb (embTcb tcb)) := by
    rw [hs.kheap_eq oref, htcb]; rfl
  have hne0 : cref ≠ Fl4SpecA64.tcbCnodeIndex 0 := by rcases h56 with rfl | rfl <;> decide
  have hne1 : cref ≠ Fl4SpecA64.tcbCnodeIndex 1 := by rcases h56 with rfl | rfl <;> decide
  have hne2 : cref ≠ Fl4SpecA64.tcbCnodeIndex 2 := by rcases h56 with rfl | rfl <;> decide
  have hne3 : cref ≠ Fl4SpecA64.tcbCnodeIndex 3 := by rcases h56 with rfl | rfl <;> decide
  have hne4 : cref ≠ Fl4SpecA64.tcbCnodeIndex 4 := by rcases h56 with rfl | rfl <;> decide
  constructor
  · have hf0 : holEq cref (Structures_A.tcb_cnode_index (HolZero.zeroVal (α := Nat))) = false := by
      simp [holEq, ← tcbCnodeIndex_eq 0, HolZero.zeroVal, hne0]
    have hf1 : holEq cref (Structures_A.tcb_cnode_index (HolOne.oneVal (α := Nat))) = false := by
      simp [holEq, ← tcbCnodeIndex_eq 1, HolOne.oneVal, hne1]
    have hf2 : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 2)) = false := by
      simp [holEq, ← tcbCnodeIndex_eq 2, HolNumeral.ofNatVal, hne2]
    have hf3 : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 3)) = false := by
      simp [holEq, ← tcbCnodeIndex_eq 3, HolNumeral.ofNatVal, hne3]
    have hf4 : holEq cref (Structures_A.tcb_cnode_index (HolNumeral.ofNatVal 4)) = false := by
      simp [holEq, ← tcbCnodeIndex_eq 4, HolNumeral.ofNatVal, hne4]
    have hgo : KHeap_A.get_object oref sH = ({(.TCB tcb, sH)}, false) := by
      unfold KHeap_A.get_object KHeap_A.read_object holSwp
      simp [holFunApp, holGetsThe, holAssertOpt, htcb, holReturn]
    unfold CSpaceAcc_A.set_cap
    simp only [holCaseProd_eq, holBind, hgo, Set.mem_singleton_iff,
      Structures_A.case_kernel_object, hf0, hf1, hf2, hf3, hf4, holIf_false]
    apply Prod.ext
    · ext p; simp [holFail]
    · simp [holFail]
  · intro hnull
    subst hnull
    have hgoL : Fl4SpecA64.getObject oref sL = ({(.tcb (embTcb tcb), sL)}, False) := by
      unfold Fl4SpecA64.getObject Fl4SpecA64.readObject
      simp [NonDet.getsThe, NonDet.assertOpt, NonDet.pure, htcbL]
    have hupd : Function.update sL.kheap oref (some (.tcb (embTcb tcb))) = sL.kheap := by
      funext p; by_cases hp : p = oref
      · subst hp; simp [Function.update, htcbL]
      · simp [Function.update, hp]
    have hsetL : Fl4SpecA64.setObject oref (.tcb (embTcb tcb)) sL = ({((), sL)}, False) := by
      unfold Fl4SpecA64.setObject
      simp [Bind.bind, NonDet.bind, hgoL, NonDet.assert, NonDet.get, NonDet.put, hupd]
    have htcb5 : { embTcb tcb with tcbExt := { (embTcb tcb).tcbExt with tcbStage2 := .nullCap } } = embTcb tcb := rfl
    have htcb6 : { embTcb tcb with tcbExt := { (embTcb tcb).tcbExt with tcbHighVSpace := .nullCap } } = embTcb tcb := rfl
    unfold Fl4SpecA64.setCap
    rcases h56 with rfl | rfl
    · simp [Bind.bind, Pure.pure, NonDet.bind, NonDet.pure, hgoL, hne0, hne1, hne2, hne3, hne4,
        embCap, htcb5, hsetL]
    · have hne5 : Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbHighVSpaceSlot ≠
          Fl4SpecA64.tcbCnodeIndex Fl4SpecA64.tcbStage2Slot := by decide
      simp [Bind.bind, Pure.pure, NonDet.bind, NonDet.pure, hgoL, hne0, hne1, hne2, hne3, hne4,
        hne5, embCap, htcb6, hsetL]

theorem ensureEmpty_equiv_nonExt (slot : CslotPtr) (hslot : NonExtTcbSlot slot.2) :
    MRelE SR (FunRel embSyscallError) Eq
      (CSpaceAcc_A.ensure_empty slot) (Fl4SpecA64.ensureEmpty slot) := by
  unfold CSpaceAcc_A.ensure_empty Fl4SpecA64.ensureEmpty
  refine mrele_bindE (mrele_liftE (getCap_equiv_nonExt slot hslot)) fun cH cL hc => ?_
  subst hc
  have hneq : holNot (holEq cH .NullCap) = true ↔ embCap cH ≠ .nullCap := by
    cases cH <;> simp [embCap, holNot, holEq]
  exact mrele_whenE hneq fun _ => mrele_throwError rfl

theorem setCdt_equiv (t : Cdt) :
    MRel SR Eq
      (CSpaceAcc_A.set_cdt t) (Fl4SpecA64.setCdt t) := by
  unfold CSpaceAcc_A.set_cdt Fl4SpecA64.setCdt
  refine mrel_bind (mrel_get (Rs := SR)) fun sH sL hs => ?_
  exact mrel_put { hs with cdt_eq := rfl }

theorem updateCdt_equiv (f : Cdt → Cdt) :
    MRel SR Eq
      (CSpaceAcc_A.update_cdt f) (Fl4SpecA64.updateCdt f) := by
  unfold CSpaceAcc_A.update_cdt Fl4SpecA64.updateCdt
  refine mrel_bind (mrel_gets fun _ _ hs => hs.cdt_eq.symm) fun tH tL ht => ?_
  subst ht
  exact setCdt_equiv (f tH)

theorem setOriginal_equiv (slot : CslotPtr) (v : Bool) :
    MRel SR Eq
      (CSpaceAcc_A.set_original slot v) (Fl4SpecA64.setOriginal slot v) := by
  unfold CSpaceAcc_A.set_original Fl4SpecA64.setOriginal
  refine mrel_bind (mrel_gets fun _ _ hs => hs.isOriginalCap_eq.symm) fun rH rL hr => ?_
  subst hr
  refine mrel_modify fun _ _ hs => { hs with isOriginalCap_eq := ?_ }
  dsimp only [Structures_A.abstract_state.is_original_cap_update]
  funext k
  unfold holFunUpd Function.update
  split_ifs <;> first | (subst ‹k = _›; rfl) | rfl

/-! ## Sporadic_A Monadic Operations -/

theorem isRoundRobin_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (Sporadic_A.is_round_robin scPtr) (Fl4SpecA64.isRoundRobin scPtr) := by
  unfold Sporadic_A.is_round_robin Fl4SpecA64.isRoundRobin
  refine mrel_bind (getSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  refine mrel_return ?_
  apply Bool.eq_iff_iff.mpr
  simp only [embSchedContext, holEq_eq_true, HolZero.zeroVal]
  by_cases h : scH.sc_period = 0#64 <;> simp [h]

theorem refillPopHead_equiv (scPtr : ObjRef) :
    MRel SR (FunRel embRefill)
      (Sporadic_A.refill_pop_head scPtr) (Fl4SpecA64.refillPopHead scPtr) := by
  unfold Sporadic_A.refill_pop_head Fl4SpecA64.refillPopHead
  refine mrel_bind (getRefillHead_equiv scPtr) fun rH rL hr => ?_
  refine mrel_kbind (updateSchedContext_equiv (fun sc => by
    simp only [embSchedContext, scRefillsUpdate, Structures_A.sched_context.sc_refills_update, holTl]
    cases sc.sc_refills <;> rfl) scPtr) (mrel_return hr)

theorem refillHeadOverlapping_equiv (scPtr : ObjRef) :
    LookupRel SR Eq
      (Sporadic_A.refill_head_overlapping scPtr) (Fl4SpecA64.refillHeadOverlapping scPtr) := by
  unfold Sporadic_A.refill_head_overlapping Fl4SpecA64.refillHeadOverlapping
  refine lookup_bind (readSchedContext_equiv scPtr) fun scH scL hsc => ?_
  subst hsc
  refine lookup_oreturn ?_
  apply Bool.eq_iff_iff.mpr
  simp only [holConj_eq_true, holLt_eq_true, holLe_eq_true, HolOrd.ltVal, HolOrd.leVal,
    HolOne.oneVal, HolAdd.addVal, holSize_list, decide_eq_true_eq, embSchedContext,
    List.length_map, gt_iff_lt]
  constructor
  · rintro ⟨hlen, hle⟩
    refine ⟨hlen, ?_⟩
    cases h : scH.sc_refills with
    | nil => simp [h] at hlen
    | cons r0 rs =>
      cases rs with
      | nil => simp [h] at hlen
      | cons r1 rs' =>
        simp only [h, holTl, holHd, List.map_cons, List.tail_cons, List.head?_cons, the,
          Fl4SpecA64.refillHd, embRefill] at hle ⊢
        exact hle
  · rintro ⟨hlen, hle⟩
    refine ⟨hlen, ?_⟩
    cases h : scH.sc_refills with
    | nil => simp [h] at hlen
    | cons r0 rs =>
      cases rs with
      | nil => simp [h] at hlen
      | cons r1 rs' =>
        simp only [h, holTl, holHd, List.map_cons, List.tail_cons, List.head?_cons, the,
          Fl4SpecA64.refillHd, embRefill] at hle ⊢
        exact hle

/-- State predicate: `scPtr` holds a `SchedContext` with a non-empty `sc_refills` list. -/
def HasNonEmptyRefills (scPtr : ObjRef) (sH : Structures_A.state ZH) : Prop :=
  ∃ sc n, sH.kheap scPtr = some (.SchedContext sc n) ∧ sc.sc_refills ≠ []

/-- State predicate: `scPtr` holds a `SchedContext` with at least 2 refills. -/
def HasTwoRefills (scPtr : ObjRef) (sH : Structures_A.state ZH) : Prop :=
  ∃ sc n, sH.kheap scPtr = some (.SchedContext sc n) ∧ sc.sc_refills.length > 1

theorem updateRefillHd_equiv_nonEmpty (scPtr : ObjRef)
    {fH : Structures_A.refill → Structures_A.refill} {fL : Refill → Refill}
    (hf : ∀ r, fL (embRefill r) = embRefill (fH r)) :
    MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
      (Sporadic_A.update_refill_hd scPtr fH) (Fl4SpecA64.updateRefillHd scPtr fL) := by
  intro sH sL ⟨hs, sc, n, hkh, hne⟩
  have hkhL : sL.kheap scPtr = some (.schedContext (embSchedContext sc) n) := by
    rw [hs.kheap_eq scPtr, hkh]; rfl
  cases href : sc.sc_refills with
  | nil => exact absurd href hne
  | cons r rs =>
    let sc'H := Structures_A.sched_context.sc_refills_update
      (fun refills => fH (holHd refills) :: holTl refills) sc
    let sc'L := scRefillsUpdate (fun refills => fL (the refills.head?) :: refills.tail)
      (embSchedContext sc)
    have hsc' : sc'L = embSchedContext sc'H := by
      simp [sc'L, sc'H, embSchedContext, scRefillsUpdate,
        Structures_A.sched_context.sc_refills_update, href, holHd, holTl, the, hf]
    have hne' : sc'H.sc_refills ≠ [] := by
      simp [sc'H, Structures_A.sched_context.sc_refills_update]
    have hstep := setObject_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
      scPtr (.SchedContext sc'H n) sH sL hs
    have hH_eq : Sporadic_A.update_refill_hd scPtr fH sH =
        KHeap_A.set_object scPtr (.SchedContext sc'H n) sH := by
      unfold Sporadic_A.update_refill_hd KHeap_A.update_sched_context
        KHeap_A.get_object KHeap_A.read_object holSwp
      apply Prod.ext
      · ext p
        simp [holFunApp, holBind, holGetsThe, holAssertOpt, holReturn, hkh,
          Structures_A.case_kernel_object, sc'H]
      · simp [holFunApp, holBind, holGetsThe, holAssertOpt, holReturn, hkh,
          Structures_A.case_kernel_object, sc'H]
    have hL_eq : Fl4SpecA64.updateRefillHd scPtr fL sL =
        Fl4SpecA64.setObject scPtr (.schedContext (embSchedContext sc'H) n) sL := by
      unfold Fl4SpecA64.updateRefillHd Fl4SpecA64.updateSchedContext Fl4SpecA64.getObject
        Fl4SpecA64.readObject Fl4SpecA64.setSchedContext
      rw [← hsc']
      apply Prod.ext
      · ext p
        simp [Bind.bind, NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, hkhL, sc'L]
      · simp [Bind.bind, NonDet.bind, NonDet.getsThe, NonDet.assertOpt, NonDet.pure, hkhL, sc'L]
    rw [hH_eq, hL_eq]
    refine ⟨hstep.1, ?_, ?_⟩
    · intro aH sH' hm
      obtain ⟨aL, sL', hmL, ha, hs'⟩ := hstep.2.1 aH sH' hm
      have hkh' : sH'.kheap scPtr = some (.SchedContext sc'H n) := by
        unfold KHeap_A.set_object KHeap_A.get_object KHeap_A.read_object holSwp at hm
        simp [holFunApp, holBind, holGetsThe, holAssertOpt, hkh, holAssert, holGet, holPut,
          holReturn, Structures_A.a_type, holEq] at hm
        rcases hm with ⟨_, _, _, rfl⟩
        simp [Structures_A.abstract_state.kheap_update]
      exact ⟨aL, sL', hmL, ha, hs', sc'H, n, hkh', hne'⟩
    · intro aL sL' hm
      obtain ⟨aH, sH', hmH, ha, hs'⟩ := hstep.2.2 aL sL' hm
      have hkh' : sH'.kheap scPtr = some (.SchedContext sc'H n) := by
        unfold KHeap_A.set_object KHeap_A.get_object KHeap_A.read_object holSwp at hmH
        simp [holFunApp, holBind, holGetsThe, holAssertOpt, hkh, holAssert, holGet, holPut,
          holReturn, Structures_A.a_type, holEq] at hmH
        rcases hmH with ⟨_, _, _, rfl⟩
        simp [Structures_A.abstract_state.kheap_update]
      exact ⟨aH, sH', hmH, ha, hs', sc'H, n, hkh', hne'⟩

private theorem mrel_whileLoop_guarded {σH σL αH αL : Type}
    {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {CH : αH → σH → Bool} {CL : αL → σL → Prop}
    {BH : αH → HolNonDet σH αH} {BL : αL → NonDet σL αL}
    (hC : ∀ rH rL, Ra rH rL → ∀ sH sL, Rs sH sL → (CH rH sH = true ↔ CL rL sL))
    (hB : ∀ rH rL, Ra rH rL → ∀ sH sL, Rs sH sL → CH rH sH = true →
      ((BH rH sH).2 = true ↔ (BL rL sL).2) ∧
      (∀ aH sH', (aH, sH') ∈ (BH rH sH).1 → ∃ aL sL', (aL, sL') ∈ (BL rL sL).1 ∧ Ra aH aL ∧ Rs sH' sL') ∧
      (∀ aL sL', (aL, sL') ∈ (BL rL sL).1 → ∃ aH sH', (aH, sH') ∈ (BH rH sH).1 ∧ Ra aH aL ∧ Rs sH' sL'))
    {rH : αH} {rL : αL} (hr : Ra rH rL) :
    MRel Rs Ra (holWhileLoop CH BH rH) (NonDet.whileLoop CL BL rL) := by
  have hRes1 : ∀ {rH sH x}, HolWhileResults CH BH rH sH x →
      ∀ rL sL, Ra rH rL → Rs sH sL →
      ∃ rL' sL', NonDet.WhileResults CL BL rL sL (rL', sL') ∧ Ra x.1 rL' ∧ Rs x.2 sL' := by
    intro rH sH x h
    induction h with
    | @done rH sH hcf =>
      intro rL sL hr hs
      have hnc : ¬CL rL sL := fun hc => by have := (hC rH rL hr sH sL hs).mpr hc; simp [hcf] at this
      exact ⟨rL, sL, .done hnc, hr, hs⟩
    | @step rH sH rH' sH' x hct hmem _ ih =>
      intro rL sL hr hs
      have hcL : CL rL sL := (hC rH rL hr sH sL hs).mp hct
      obtain ⟨rL', sL', hmemL, hr', hs'⟩ := (hB rH rL hr sH sL hs hct).2.1 rH' sH' hmem
      obtain ⟨rL'', sL'', hres, ha'', hs''⟩ := ih rL' sL' hr' hs'
      exact ⟨rL'', sL'', .step hcL hmemL hres, ha'', hs''⟩
  have hRes2 : ∀ {rL sL x}, NonDet.WhileResults CL BL rL sL x →
      ∀ rH sH, Ra rH rL → Rs sH sL →
      ∃ rH' sH', HolWhileResults CH BH rH sH (rH', sH') ∧ Ra rH' x.1 ∧ Rs sH' x.2 := by
    intro rL sL x h
    induction h with
    | @done rL sL hnc =>
      intro rH sH hr hs
      have hcf : CH rH sH = false := by
        cases hc : CH rH sH
        · rfl
        · exfalso; exact hnc ((hC rH rL hr sH sL hs).mp hc)
      exact ⟨rH, sH, .done hcf, hr, hs⟩
    | @step rL sL rL' sL' x hcL hmem _ ih =>
      intro rH sH hr hs
      have hct : CH rH sH = true := (hC rH rL hr sH sL hs).mpr hcL
      obtain ⟨rH', sH', hmemH, hr', hs'⟩ := (hB rH rL hr sH sL hs hct).2.2 rL' sL' hmem
      obtain ⟨rH'', sH'', hres, ha'', hs''⟩ := ih rH' sH' hr' hs'
      exact ⟨rH'', sH'', .step hct hmemH hres, ha'', hs''⟩
  have hReach1 : ∀ {r0H s0H rH sH}, HolWhileReach CH BH r0H s0H rH sH →
      ∀ r0L s0L, Ra r0H r0L → Rs s0H s0L →
      ∃ rL sL, NonDet.WhileReach CL BL r0L s0L rL sL ∧ Ra rH rL ∧ Rs sH sL := by
    intro r0H s0H rH sH h
    induction h with
    | start => intro r0L s0L hr0 hs0; exact ⟨r0L, s0L, .start, hr0, hs0⟩
    | @step rH sH rH' sH' _ hct hmem ih =>
      intro r0L s0L hr0 hs0
      obtain ⟨rL, sL, hreach, hr, hs⟩ := ih r0L s0L hr0 hs0
      have hcL : CL rL sL := (hC rH rL hr sH sL hs).mp hct
      obtain ⟨rL', sL', hmemL, hr', hs'⟩ := (hB rH rL hr sH sL hs hct).2.1 rH' sH' hmem
      exact ⟨rL', sL', .step hreach hcL hmemL, hr', hs'⟩
  have hReach2 : ∀ {r0L s0L rL sL}, NonDet.WhileReach CL BL r0L s0L rL sL →
      ∀ r0H s0H, Ra r0H r0L → Rs s0H s0L →
      ∃ rH sH, HolWhileReach CH BH r0H s0H rH sH ∧ Ra rH rL ∧ Rs sH sL := by
    intro r0L s0L rL sL h
    induction h with
    | start => intro r0H s0H hr0 hs0; exact ⟨r0H, s0H, .start, hr0, hs0⟩
    | @step rL sL rL' sL' _ hcL hmem ih =>
      intro r0H s0H hr0 hs0
      obtain ⟨rH, sH, hreach, hr, hs⟩ := ih r0H s0H hr0 hs0
      have hct : CH rH sH = true := (hC rH rL hr sH sL hs).mpr hcL
      obtain ⟨rH', sH', hmemH, hr', hs'⟩ := (hB rH rL hr sH sL hs hct).2.2 rL' sL' hmem
      exact ⟨rH', sH', .step hreach hct hmemH, hr', hs'⟩
  intro sH sL hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [holWhileLoop, NonDet.whileLoop, decide_eq_true_eq]
    constructor
    · rintro (⟨rH', sH', hreach, hct, hfail⟩ | ⟨fH, hf0, hfstep⟩)
      · obtain ⟨rL', sL', hreachL, hr', hs'⟩ := hReach1 hreach rL sL hr hs
        exact Or.inl ⟨rL', sL', hreachL, (hC rH' rL' hr' sH' sL' hs').mp hct,
          (hB rH' rL' hr' sH' sL' hs' hct).1.mp hfail⟩
      · let stepL : ∀ n, {p : αL × σL // Ra (fH n).1 p.1 ∧ Rs (fH n).2 p.2} :=
          Nat.rec
            ⟨(rL, sL), by rw [hf0]; exact ⟨hr, hs⟩⟩
            (fun n ih =>
              let h1 := hfstep n
              let ex := (hB (fH n).1 ih.1.1 ih.2.1 (fH n).2 ih.1.2 ih.2.2 h1.1).2.1
                (fH (n + 1)).1 (fH (n + 1)).2 h1.2
              ⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
               (Classical.choose_spec (Classical.choose_spec ex)).2⟩)
        refine Or.inr ⟨fun n => (stepL n).1, rfl, fun n => ?_⟩
        have h1 := hfstep n
        refine ⟨(hC (fH n).1 (stepL n).1.1 (stepL n).2.1 (fH n).2 (stepL n).1.2 (stepL n).2.2).mp h1.1, ?_⟩
        exact (Classical.choose_spec (Classical.choose_spec
          ((hB (fH n).1 (stepL n).1.1 (stepL n).2.1 (fH n).2 (stepL n).1.2 (stepL n).2.2 h1.1).2.1
            (fH (n + 1)).1 (fH (n + 1)).2 h1.2))).1
    · rintro (⟨rL', sL', hreach, hcL, hfail⟩ | ⟨fL, hf0, hfstep⟩)
      · obtain ⟨rH', sH', hreachH, hr', hs'⟩ := hReach2 hreach rH sH hr hs
        have hct := (hC rH' rL' hr' sH' sL' hs').mpr hcL
        exact Or.inl ⟨rH', sH', hreachH, hct,
          (hB rH' rL' hr' sH' sL' hs' hct).1.mpr hfail⟩
      · let stepH : ∀ n, {p : αH × σH // Ra p.1 (fL n).1 ∧ Rs p.2 (fL n).2} :=
          Nat.rec
            ⟨(rH, sH), by rw [hf0]; exact ⟨hr, hs⟩⟩
            (fun n ih =>
              let h1 := hfstep n
              let hct := (hC ih.1.1 (fL n).1 ih.2.1 ih.1.2 (fL n).2 ih.2.2).mpr h1.1
              let ex := (hB ih.1.1 (fL n).1 ih.2.1 ih.1.2 (fL n).2 ih.2.2 hct).2.2
                (fL (n + 1)).1 (fL (n + 1)).2 h1.2
              ⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
               (Classical.choose_spec (Classical.choose_spec ex)).2⟩)
        refine Or.inr ⟨fun n => (stepH n).1, rfl, fun n => ?_⟩
        have h1 := hfstep n
        have hct := (hC (stepH n).1.1 (fL n).1 (stepH n).2.1 (stepH n).1.2 (fL n).2 (stepH n).2.2).mpr h1.1
        refine ⟨hct, ?_⟩
        exact (Classical.choose_spec (Classical.choose_spec
          ((hB (stepH n).1.1 (fL n).1 (stepH n).2.1 (stepH n).1.2 (fL n).2 (stepH n).2.2 hct).2.2
            (fL (n + 1)).1 (fL (n + 1)).2 h1.2))).1
  · intro aH sH' hmem; exact hRes1 hmem rL sL hr hs
  · intro aL sL' hmem; exact hRes2 hmem rH sH hr hs

theorem mergeOverlappingRefills_equiv_two (scPtr : ObjRef)
    {sH : Structures_A.state ZH} {sL : State ZL}
    (hs : SR sH sL) (htwo : HasTwoRefills scPtr sH) :
    ((Sporadic_A.merge_overlapping_refills scPtr sH).2 = true ↔
      (Fl4SpecA64.mergeOverlappingRefills scPtr sL).2) ∧
    (∀ aH sH', (aH, sH') ∈ (Sporadic_A.merge_overlapping_refills scPtr sH).1 →
      ∃ aL sL', (aL, sL') ∈ (Fl4SpecA64.mergeOverlappingRefills scPtr sL).1 ∧
        aH = aL ∧ SR sH' sL' ∧ HasNonEmptyRefills scPtr sH') ∧
    (∀ aL sL', (aL, sL') ∈ (Fl4SpecA64.mergeOverlappingRefills scPtr sL).1 →
      ∃ aH sH', (aH, sH') ∈ (Sporadic_A.merge_overlapping_refills scPtr sH).1 ∧
        aH = aL ∧ SR sH' sL' ∧ HasNonEmptyRefills scPtr sH') := by
  obtain ⟨sc, n, hkh, hlen⟩ := htwo
  cases href : sc.sc_refills with
  | nil => simp [href] at hlen
  | cons r0 rs =>
    cases rs with
    | nil => simp [href] at hlen
    | cons r1 rs' =>
      -- Evaluate directly via `refillPopHead_equiv` + `updateRefillHd_equiv_nonEmpty`
      have hp := refillPopHead_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr sH sL hs
      have hp_ne : ∀ rH sH', (rH, sH') ∈ (Sporadic_A.refill_pop_head scPtr sH).1 →
          HasNonEmptyRefills scPtr sH' := by
        intro rH sH' hm
        have hgh : KHeap_A.get_refill_head scPtr sH = ({(r0, sH)}, false) := by
          unfold KHeap_A.get_refill_head KHeap_A.read_refill_head KHeap_A.read_sched_context
            KHeap_A.read_object holSwp
          simp [holGetsThe, holAssertOpt, holOBind, holOAssert, holOReturn,
            holReturn, hkh, href, Structures_A.case_kernel_object, holNot, holEq, holHd]
        have hgo : KHeap_A.get_object scPtr sH = ({(.SchedContext sc n, sH)}, false) := by
          unfold KHeap_A.get_object KHeap_A.read_object holSwp
          simp [holFunApp, holGetsThe, holAssertOpt, hkh, holReturn]
        unfold Sporadic_A.refill_pop_head KHeap_A.update_sched_context KHeap_A.set_object at hm
        simp [holBind, holKBind, hgh, hgo, Structures_A.case_kernel_object,
          holAssert, holGet, holPut, holReturn, Structures_A.a_type, holEq] at hm
        rcases hm with ⟨_, rfl⟩
        refine ⟨Structures_A.sched_context.sc_refills_update holTl sc, n, ?_, ?_⟩
        · simp [Structures_A.abstract_state.kheap_update]
        · simp [Structures_A.sched_context.sc_refills_update, holTl, href]
      unfold Sporadic_A.merge_overlapping_refills Fl4SpecA64.mergeOverlappingRefills
      refine ⟨?_, ?_, ?_⟩
      · simp only [holBind, Bind.bind, NonDet.bind, decide_eq_true_eq]
        constructor
        · rintro (hf | ⟨⟨rH, sH'⟩, hm, hf⟩)
          · exact Or.inl (hp.1.mp hf)
          · obtain ⟨rL, sL', hmL, hr, hs'⟩ := hp.2.1 rH sH' hm
            subst hr
            have hupd := updateRefillHd_equiv_nonEmpty (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
              scPtr (fun r => mergeRefill_eq rH r) sH' sL' ⟨hs', hp_ne rH sH' hm⟩
            exact Or.inr ⟨(embRefill rH, sL'), hmL, hupd.1.mp hf⟩
        · rintro (hf | ⟨⟨rL, sL'⟩, hm, hf⟩)
          · exact Or.inl (hp.1.mpr hf)
          · obtain ⟨rH, sH', hmH, hr, hs'⟩ := hp.2.2 rL sL' hm
            subst hr
            have hupd := updateRefillHd_equiv_nonEmpty (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
              scPtr (fun r => mergeRefill_eq rH r) sH' sL' ⟨hs', hp_ne rH sH' hmH⟩
            exact Or.inr ⟨(rH, sH'), hmH, hupd.1.mpr hf⟩
      · rintro aH sH'' ⟨⟨rH, sH'⟩, hm1, hm2⟩
        obtain ⟨rL, sL', hm1L, hr, hs'⟩ := hp.2.1 rH sH' hm1
        subst hr
        have hupd := updateRefillHd_equiv_nonEmpty (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
          scPtr (fun r => mergeRefill_eq rH r) sH' sL' ⟨hs', hp_ne rH sH' hm1⟩
        obtain ⟨aL, sL'', hm2L, ha, hs'', hne''⟩ := hupd.2.1 aH sH'' hm2
        exact ⟨aL, sL'', ⟨(embRefill rH, sL'), hm1L, hm2L⟩, ha, hs'', hne''⟩
      · rintro aL sL'' ⟨⟨rL, sL'⟩, hm1, hm2⟩
        obtain ⟨rH, sH', hm1H, hr, hs'⟩ := hp.2.2 rL sL' hm1
        subst hr
        have hupd := updateRefillHd_equiv_nonEmpty (RestRel := RestRel) (ZH := ZH) (ZL := ZL)
          scPtr (fun r => mergeRefill_eq rH r) sH' sL' ⟨hs', hp_ne rH sH' hm1H⟩
        obtain ⟨aH, sH'', hm2H, ha, hs'', hne''⟩ := hupd.2.2 aL sL'' hm2
        exact ⟨aH, sH'', ⟨(rH, sH'), hm1H, hm2H⟩, ha, hs'', hne''⟩

theorem refillHeadOverlappingLoop_equiv_nonEmpty (scPtr : ObjRef) :
    MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
      (Sporadic_A.refill_head_overlapping_loop scPtr)
      (Fl4SpecA64.refillHeadOverlappingLoop scPtr) := by
  unfold Sporadic_A.refill_head_overlapping_loop Fl4SpecA64.refillHeadOverlappingLoop
  refine mrel_whileLoop_guarded (Ra := Eq) ?_ ?_ rfl
  · intro _ _ _ sH sL ⟨hs, sc, n, hkh, _⟩
    have ho := refillHeadOverlapping_equiv (RestRel := RestRel) (ZH := ZH) (ZL := ZL) scPtr sH sL hs
    have hsome : ∃ b, Sporadic_A.refill_head_overlapping scPtr sH = some b := by
      unfold Sporadic_A.refill_head_overlapping KHeap_A.read_sched_context KHeap_A.read_object holSwp
      simp [holOBind, hkh, Structures_A.case_kernel_object, holOReturn]
    obtain ⟨b, hb⟩ := hsome
    rw [hb] at ho ⊢
    cases hL : Fl4SpecA64.refillHeadOverlapping scPtr sL with
    | none => simp [hL, OptRel] at ho
    | some bL =>
      simp only [hL, OptRel] at ho
      subst ho
      simp [holTheOpt, the]
  · intro _ _ _ sH sL ⟨hs, sc, n, hkh, _⟩ hct
    have htwo : HasTwoRefills scPtr sH := by
      unfold Sporadic_A.refill_head_overlapping KHeap_A.read_sched_context KHeap_A.read_object holSwp at hct
      simp [holOBind, hkh, Structures_A.case_kernel_object, holOReturn, holTheOpt,
        holConj_eq_true, holLt_eq_true, HolOrd.ltVal, HolOne.oneVal, holSize_list] at hct
      exact ⟨sc, n, hkh, hct.1⟩
    exact mergeOverlappingRefills_equiv_two scPtr hs htwo

theorem refillUnblockCheck_equiv (scPtr : ObjRef) :
    MRel SR Eq
      (Sporadic_A.refill_unblock_check scPtr) (Fl4SpecA64.refillUnblockCheck scPtr) := by
  unfold Sporadic_A.refill_unblock_check Fl4SpecA64.refillUnblockCheck
  refine mrel_bind (isRoundRobin_equiv scPtr) fun robH robL hrob => ?_
  subst hrob
  -- Track that after `getScRefillReady scPtr` succeeds, `HasNonEmptyRefills scPtr` holds!
  have hready : MRel SR
      (fun bH bL => bH = bL)
      (KHeap_A.get_sc_refill_ready scPtr) (Fl4SpecA64.getScRefillReady scPtr) :=
    getScRefillReady_equiv scPtr
  intro sH sL hs
  obtain ⟨hf, h1, h2⟩ := hready sH sL hs
  have hne_after : ∀ b sH', (b, sH') ∈ (KHeap_A.get_sc_refill_ready scPtr sH).1 →
      HasNonEmptyRefills scPtr sH' := by
    intro b sH' hm
    unfold KHeap_A.get_sc_refill_ready KHeap_A.read_sc_refill_ready KHeap_A.read_refill_head
      KHeap_A.read_sched_context KHeap_A.read_object holSwp at hm
    cases hkh : sH.kheap scPtr with
    | none => simp [holGetsThe, holAssertOpt, holOBind, hkh, holFail] at hm
    | some ko =>
      cases ko with
      | SchedContext sc n =>
        by_cases hne : sc.sc_refills = []
        · have hnot : holNot (holEq sc.sc_refills []) = false := by
            simp [hne, holNot, holEq]
          simp [holGetsThe, holAssertOpt, holOBind, holOAssert, holOReturn,
            hkh, hnot, Structures_A.case_kernel_object, holOFail, holFail] at hm
        · have hnot : holNot (holEq sc.sc_refills []) = true := by
            simp [holNot_eq_true, ne_eq, holEq_eq_true, hne]
          simp [holFunApp, holGetsThe, holAssertOpt, holOBind, holOAssert, holAsks, holOReturn,
            holReturn, hkh, hnot, Structures_A.case_kernel_object] at hm
          rcases hm with ⟨_, rfl⟩
          exact ⟨sc, n, hkh, hne⟩
      | _ => simp [holGetsThe, holAssertOpt, holOBind, hkh,
              Structures_A.case_kernel_object, holOFail, holFail] at hm
  have hcont : ∀ (rd : Bool) (stH : Structures_A.state ZH) (stL : State ZL),
      SR stH stL → HasNonEmptyRefills scPtr stH →
      ((holWhen (holConj rd (holNot robH))
          (holBind (holGets Structures_A.abstract_state_ext.cur_time) fun ct =>
            holBind (Sporadic_A.update_refill_hd scPtr (Structures_A.refill.r_time_update fun _ => ct))
              (holKBind (holBind (holModify fun s => Structures_A.abstract_state.reprogram_timer_update (fun _ => true) s)
                (holKBind (Sporadic_A.refill_head_overlapping_loop scPtr))))) stH).2 = true ↔
        (NonDet.when (rd = true ∧ ¬robH = true) (do
          let ct ← NonDet.gets fun s : State ZL => s.curTime
          Fl4SpecA64.updateRefillHd scPtr fun r => { r with rTime := ct }
          NonDet.modify fun s => { s with reprogramTimer := true }
          Fl4SpecA64.refillHeadOverlappingLoop scPtr) stL).2) ∧
      (∀ aH sH', (aH, sH') ∈ (holWhen (holConj rd (holNot robH))
          (holBind (holGets Structures_A.abstract_state_ext.cur_time) fun ct =>
            holBind (Sporadic_A.update_refill_hd scPtr (Structures_A.refill.r_time_update fun _ => ct))
              (holKBind (holBind (holModify fun s => Structures_A.abstract_state.reprogram_timer_update (fun _ => true) s)
                (holKBind (Sporadic_A.refill_head_overlapping_loop scPtr))))) stH).1 →
        ∃ aL sL', (aL, sL') ∈ (NonDet.when (rd = true ∧ ¬robH = true) (do
          let ct ← NonDet.gets fun s : State ZL => s.curTime
          Fl4SpecA64.updateRefillHd scPtr fun r => { r with rTime := ct }
          NonDet.modify fun s => { s with reprogramTimer := true }
          Fl4SpecA64.refillHeadOverlappingLoop scPtr) stL).1 ∧ aH = aL ∧ SR sH' sL') ∧
      (∀ aL sL', (aL, sL') ∈ (NonDet.when (rd = true ∧ ¬robH = true) (do
          let ct ← NonDet.gets fun s : State ZL => s.curTime
          Fl4SpecA64.updateRefillHd scPtr fun r => { r with rTime := ct }
          NonDet.modify fun s => { s with reprogramTimer := true }
          Fl4SpecA64.refillHeadOverlappingLoop scPtr) stL).1 →
        ∃ aH sH', (aH, sH') ∈ (holWhen (holConj rd (holNot robH))
          (holBind (holGets Structures_A.abstract_state_ext.cur_time) fun ct =>
            holBind (Sporadic_A.update_refill_hd scPtr (Structures_A.refill.r_time_update fun _ => ct))
              (holKBind (holBind (holModify fun s => Structures_A.abstract_state.reprogram_timer_update (fun _ => true) s)
                (holKBind (Sporadic_A.refill_head_overlapping_loop scPtr))))) stH).1 ∧ aH = aL ∧ SR sH' sL') := by
    intro rd stH stL hst hne
    have hm : MRel (fun sH sL => SR sH sL ∧ HasNonEmptyRefills scPtr sH) Eq
        (holWhen (holConj rd (holNot robH))
          (holBind (holGets Structures_A.abstract_state_ext.cur_time) fun ct =>
            holBind (Sporadic_A.update_refill_hd scPtr (Structures_A.refill.r_time_update fun _ => ct))
              (holKBind (holBind (holModify fun s => Structures_A.abstract_state.reprogram_timer_update (fun _ => true) s)
                (holKBind (Sporadic_A.refill_head_overlapping_loop scPtr))))))
        (NonDet.when (rd = true ∧ ¬robH = true) (do
          let ct ← NonDet.gets fun s : State ZL => s.curTime
          Fl4SpecA64.updateRefillHd scPtr fun r => { r with rTime := ct }
          NonDet.modify fun s => { s with reprogramTimer := true }
          Fl4SpecA64.refillHeadOverlappingLoop scPtr)) := by
      refine mrel_when (by simp [holConj_eq_true, holNot_eq_true]) fun _ => ?_
      refine mrel_bind (mrel_gets fun _ _ h => h.1.curTime_eq.symm) fun ctH ctL hct => ?_
      subst hct
      refine mrel_kbind (updateRefillHd_equiv_nonEmpty scPtr (fun _ => rfl)) ?_
      refine mrel_kbind (mrel_modify fun _ _ h => ⟨{ h.1 with reprogramTimer_eq := rfl }, h.2⟩) ?_
      exact refillHeadOverlappingLoop_equiv_nonEmpty scPtr
    obtain ⟨cf, c1, c2⟩ := hm stH stL ⟨hst, hne⟩
    exact ⟨cf, fun aH sH' m => by obtain ⟨aL, sL', mL, ha, hs', _⟩ := c1 aH sH' m; exact ⟨aL, sL', mL, ha, hs'⟩,
      fun aL sL' m => by obtain ⟨aH, sH', mH, ha, hs', _⟩ := c2 aL sL' m; exact ⟨aH, sH', mH, ha, hs'⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [holBind, Bind.bind, NonDet.bind, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨⟨rd, sH'⟩, hm, h⟩)
      · exact Or.inl (hf.mp h)
      · obtain ⟨rdL, sL', hmL, hrd, hs'⟩ := h1 rd sH' hm
        subst hrd
        exact Or.inr ⟨(rd, sL'), hmL, (hcont rd sH' sL' hs' (hne_after rd sH' hm)).1.mp h⟩
    · rintro (h | ⟨⟨rdL, sL'⟩, hm, h⟩)
      · exact Or.inl (hf.mpr h)
      · obtain ⟨rd, sH', hmH, hrd, hs'⟩ := h2 rdL sL' hm
        subst hrd
        exact Or.inr ⟨(rd, sH'), hmH, (hcont rd sH' sL' hs' (hne_after rd sH' hmH)).1.mpr h⟩
  · rintro aH sH'' ⟨⟨rd, sH'⟩, hm1, hm2⟩
    obtain ⟨rdL, sL', hm1L, hrd, hs'⟩ := h1 rd sH' hm1
    subst hrd
    obtain ⟨aL, sL'', hm2L, ha, hs''⟩ := (hcont rd sH' sL' hs' (hne_after rd sH' hm1)).2.1 aH sH'' hm2
    exact ⟨aL, sL'', ⟨(rd, sL'), hm1L, hm2L⟩, ha, hs''⟩
  · rintro aL sL'' ⟨⟨rdL, sL'⟩, hm1, hm2⟩
    obtain ⟨rd, sH', hm1H, hrd, hs'⟩ := h2 rdL sL' hm1
    subst hrd
    obtain ⟨aH, sH'', hm2H, ha, hs''⟩ := (hcont rd sH' sL' hs' (hne_after rd sH' hm1H)).2.2 aL sL'' hm2
    exact ⟨aH, sH'', ⟨(rd, sH'), hm1H, hm2H⟩, ha, hs''⟩

theorem ifCondRefillUnblockCheck_equiv (scOpt : Option ObjRef) (active asst : Option Bool) :
    MRel SR Eq
      (Sporadic_A.if_cond_refill_unblock_check scOpt active asst)
      (Fl4SpecA64.ifCondRefillUnblockCheck scOpt active asst) := by
  unfold Sporadic_A.if_cond_refill_unblock_check Fl4SpecA64.ifCondRefillUnblockCheck
  refine mrel_maybeM (Ra := Eq) (fun scpH scpL hscp => ?_) (by cases scOpt <;> simp [OptRel])
  subst hscp
  refine mrel_bind (getSchedContext_equiv scpH) fun scH scL hsc => ?_
  subst hsc
  refine mrel_bind (mrel_gets fun _ _ hs => hs.curSc_eq.symm) fun curH curL hcur => ?_
  subst hcur
  refine mrel_bind (Ra := fun gH gL => gH = true ↔ gL) (mrel_return ?_) fun gH gL hg => ?_
  · cases active with
    | none => simp [holNot_eq_true, embSchedContext]
    | some b =>
      cases b with
      | true => simp [holConj_eq_true, embSchedContext, Fl4SpecA64.scActive, activeSc_eq]
      | false => simp [embSchedContext]
  · refine mrel_when (by simp [holConj_eq_true, holImp_eq_true, holEq_eq_true, holNot_eq_true,
        ne_eq, hg]) fun _ => ?_
    refine mrel_when (by simp [holImp_eq_true, holEq_eq_true, holNot_eq_true, ne_eq]) fun _ => ?_
    exact refillUnblockCheck_equiv scpH

theorem ifSporadicCurScAssertRefillUnblockCheck_equiv (scOpt : Option ObjRef) :
    MRel SR Eq
      (Sporadic_A.if_sporadic_cur_sc_assert_refill_unblock_check scOpt)
      (Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck scOpt) :=
  ifCondRefillUnblockCheck_equiv scOpt (some false) (some true)

theorem ifSporadicAndActiveRefillUnblockCheck_equiv (scOpt : Option ObjRef) :
    MRel SR Eq
      (Sporadic_A.if_sporadic_and_active_refill_unblock_check scOpt)
      (Fl4SpecA64.ifSporadicAndActiveRefillUnblockCheck scOpt) :=
  ifCondRefillUnblockCheck_equiv scOpt (some true) none

theorem ifSporadicCurScTestRefillUnblockCheck_equiv (scOpt : Option ObjRef) :
    MRel SR Eq
      (Sporadic_A.if_sporadic_cur_sc_test_refill_unblock_check scOpt)
      (Fl4SpecA64.ifSporadicCurScTestRefillUnblockCheck scOpt) :=
  ifCondRefillUnblockCheck_equiv scOpt (some false) (some false)

theorem ifSporadicActiveCurScTestRefillUnblockCheck_equiv (scOpt : Option ObjRef) :
    MRel SR Eq
      (Sporadic_A.if_sporadic_active_cur_sc_test_refill_unblock_check scOpt)
      (Fl4SpecA64.ifSporadicActiveCurScTestRefillUnblockCheck scOpt) :=
  ifCondRefillUnblockCheck_equiv scOpt (some true) (some false)

theorem ifSporadicActiveCurScAssertRefillUnblockCheck_equiv (scOpt : Option ObjRef) :
    MRel SR Eq
      (Sporadic_A.if_sporadic_active_cur_sc_assert_refill_unblock_check scOpt)
      (Fl4SpecA64.ifSporadicActiveCurScAssertRefillUnblockCheck scOpt) :=
  ifCondRefillUnblockCheck_equiv scOpt (some true) (some true)

theorem ifConstantBandwidthRefillUnblockCheck_equiv (scOpt : Option ObjRef) :
    MRel SR Eq
      (Sporadic_A.if_constant_bandwidth_refill_unblock_check scOpt)
      (Fl4SpecA64.ifConstantBandwidthRefillUnblockCheck scOpt) :=
  ifCondRefillUnblockCheck_equiv scOpt none none

end CSpaceAccMonad

end
end L4vRefA64.Equiv.CSpaceAcc

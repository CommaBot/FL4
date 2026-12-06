/-
Equivalence proofs for `Fl4SpecA64/Deterministic.lean` directly against
unmodified `L4vRefA64.Spec.{List_Lib, Deterministic_A, Exceptions_A}`.

Includes the full graph-equivalence and on-domain equality theorems for
the `function (domintros)` partial definition `next_not_child` / `next_slot`.
-/
import L4vRefA64.Equiv.Structures

namespace L4vRefA64.Equiv.Deterministic

open L4vRefA64.Prim
open L4vRefA64.Spec
open L4vRefA64.Rel
open L4vRefA64.Equiv.Machine
open L4vRefA64.Equiv.Types
open L4vRefA64.Equiv.ArchStructs
open L4vRefA64.Equiv.Structures
open Fl4Spec
open Fl4SpecA64
open Classical

noncomputable section

/-! ## List_Lib -/

theorem listReplace_eq {α : Type} [Nonempty α] [DecidableEq α] (xs : List α) (a b : α) :
    Fl4SpecA64.listReplace xs a b = List_Lib.list_replace xs a b := by
  unfold Fl4SpecA64.listReplace List_Lib.list_replace
  simp only [holListMap, holIf_eq, holEq_eq_true]

theorem listReplaceList_eq {α : Type} [Nonempty α] [DecidableEq α] (xs : List α) (a : α) (ys : List α) :
    Fl4SpecA64.listReplaceList xs a ys = List_Lib.list_replace_list xs a ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Fl4SpecA64.listReplaceList, List_Lib.list_replace_list,
      holIf_eq, holEq_eq_true, holListAppend_eq, ih]

theorem listSwap_eq {α : Type} [Nonempty α] [DecidableEq α] (xs : List α) (a b : α) :
    Fl4SpecA64.listSwap xs a b = List_Lib.list_swap xs a b := by
  unfold Fl4SpecA64.listSwap List_Lib.list_swap
  simp only [holListMap, holIf_eq, holEq_eq_true]

theorem listInsertAfter_eq {α : Type} [Nonempty α] [DecidableEq α] (xs : List α) (a b : α) :
    Fl4SpecA64.listInsertAfter xs a b = List_Lib.list_insert_after xs a b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Fl4SpecA64.listInsertAfter, List_Lib.list_insert_after,
      holIf_eq, holEq_eq_true, ih]

theorem listRemove_eq {α : Type} [Nonempty α] [DecidableEq α] (xs : List α) (a : α) :
    Fl4SpecA64.listRemove xs a = List_Lib.list_remove xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Fl4SpecA64.listRemove, List_Lib.list_remove,
      holIf_eq, holEq_eq_true, ih]

theorem afterInList_eq {α : Type} [Nonempty α] [DecidableEq α] (xs : List α) (a : α) :
    Fl4SpecA64.afterInList xs a = List_Lib.after_in_list xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [Fl4SpecA64.afterInList, List_Lib.after_in_list,
        holIf_eq, holEq_eq_true, ih]

/-! ## Deterministic_A Pure Helpers & `next_not_child` -/

theorem workUnitsLimit_eq : Fl4SpecA64.workUnitsLimit = Deterministic_A.work_units_limit := rfl

theorem transState_rel
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {AH AL BH BL : Type} [Nonempty AH] [Nonempty BH]
    {RA : AH → AL → Prop} {RB : BH → BL → Prop}
    (tH : AH → BH) (tL : AL → BL) (ht : ∀ aH aL, RA aH aL → RB (tH aH) (tL aL))
    {sH : Structures_A.state AH} {sL : State AL}
    (hs : StateRel RestRel RA sH sL) :
    StateRel RestRel RB (Deterministic_A.trans_state tH sH) (Fl4SpecA64.transState tL sL) :=
  { kheap_eq := hs.kheap_eq
    cdt_eq := hs.cdt_eq
    isOriginalCap_eq := hs.isOriginalCap_eq
    curThread_eq := hs.curThread_eq
    idleThread_eq := hs.idleThread_eq
    consumedTime_eq := hs.consumedTime_eq
    curTime_eq := hs.curTime_eq
    curSc_eq := hs.curSc_eq
    reprogramTimer_eq := hs.reprogramTimer_eq
    schedulerAction_eq := hs.schedulerAction_eq
    domainList_eq := hs.domainList_eq
    domainIndex_eq := hs.domainIndex_eq
    domainStartIndex_eq := hs.domainStartIndex_eq
    curDomain_eq := hs.curDomain_eq
    domainTime_eq := hs.domainTime_eq
    readyQueues_eq := hs.readyQueues_eq
    releaseQueue_eq := hs.releaseQueue_eq
    machineState_rel := hs.machineState_rel
    interruptIrqNode_eq := hs.interruptIrqNode_eq
    interruptStates_eq := hs.interruptStates_eq
    archState_eq := hs.archState_eq
    exst_rel := ht _ _ hs.exst_rel }

theorem truncateState_rel
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {AH AL : Type} [Nonempty AH] {RA : AH → AL → Prop}
    {sH : Structures_A.state AH} {sL : State AL}
    (hs : StateRel RestRel RA sH sL) :
    StateRel RestRel Eq (Deterministic_A.truncate_state sH) (Fl4SpecA64.truncateState sL) :=
  transState_rel _ _ (fun _ _ _ => rfl) hs

theorem workUnitsCompleted_eq
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {sH : Structures_A.state Deterministic_A.det_ext} {sL : DetState}
    (hs : StateRel RestRel (FunRel embDetExt) sH sL) :
    Fl4SpecA64.workUnitsCompleted sL = Deterministic_A.work_units_completed sH := by
  simp [Fl4SpecA64.workUnitsCompleted, Deterministic_A.work_units_completed,
    Structures_A.state.exst, hs.exst_rel, embDetExt]

theorem cdtList_eq
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {sH : Structures_A.state Deterministic_A.det_ext} {sL : DetState}
    (hs : StateRel RestRel (FunRel embDetExt) sH sL) :
    Fl4SpecA64.cdtList sL = Deterministic_A.cdt_list sH := by
  simp [Fl4SpecA64.cdtList, Deterministic_A.cdt_list, Structures_A.state.exst, hs.exst_rel, embDetExt]

theorem nextChild_eq (slot : CslotPtr) (t : CdtList) :
    Fl4SpecA64.nextChild slot t = Deterministic_A.next_child slot t := by
  unfold Fl4SpecA64.nextChild Deterministic_A.next_child
  cases t slot <;> rfl

theorem nextSib_eq (slot : CslotPtr) (t : CdtList) (m : Cdt) :
    Fl4SpecA64.nextSib slot t m = Deterministic_A.next_sib slot t m := by
  unfold Fl4SpecA64.nextSib Deterministic_A.next_sib
  cases m slot with
  | none => rfl
  | some p => exact afterInList_eq (t p) slot

/-- Universal Tarski `lfp` unfolding for binary Bool-valued relations (used by all `*_graph` defs). -/
theorem holLfp_rel_eq_true {α β : Type} (F : (α → β → Bool) → α → β → Bool) (x : α) (y : β) :
    HolCompleteLattice.holLfp F x y = true ↔
      ∀ P : α → β → Bool, (∀ a b, F P a b = true → P a b = true) → P x y = true := by
  simp only [HolCompleteLattice.holLfp, HolCompleteLattice.holInfSet, HolCompleteLattice.holLe,
    decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · intro h P hP
    exact h (P x y) ⟨P x, ⟨P, hP, rfl⟩, rfl⟩
  · rintro h b ⟨g, ⟨P, hP, rfl⟩, rfl⟩
    exact h P hP

/-- Exact graph equivalence between Isabelle's `function (domintros)` `next_not_child_graph`
and Lean's inductive `NextNotChildGraph`. -/
theorem next_not_child_graph_iff (slot : CslotPtr) (t : CdtList) (m : Cdt) (r : Option CslotPtr) :
    Deterministic_A.next_not_child_graph (slot, t, m) r = true ↔
      Fl4SpecA64.NextNotChildGraph t m slot r := by
  unfold Deterministic_A.next_not_child_graph
  rw [holLfp_rel_eq_true]
  constructor
  · intro h
    let P0 : (CslotPtr × CdtList × Cdt) → Option CslotPtr → Bool :=
      fun x y => decide (Fl4SpecA64.NextNotChildGraph x.2.1 x.2.2 x.1 y)
    have hP0 := h P0 (by
      rintro ⟨s', t', m'⟩ r' hF
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true] at hF
      rcases hF with ⟨f, s0, t0, m0, hpair, hr', hrec⟩
      have hs0 : s' = s0 := congrArg Prod.fst hpair
      have ht0 : t' = t0 := congrArg (fun p => p.2.1) hpair
      have hm0 : m' = m0 := congrArg (fun p => p.2.2) hpair
      subst hs0; subst ht0; subst hm0
      simp only [P0, decide_eq_true_eq]
      rw [hr']
      by_cases hns : Deterministic_A.next_sib s' t' m' = none
      · have hnsL : Fl4SpecA64.nextSib s' t' m' = none := by rw [nextSib_eq]; exact hns
        simp only [holIf_eq, holEq_eq_true, hns, ↓reduceIte]
        cases hm : m' s' with
        | none =>
          simp only [holCaseOption]
          exact Fl4SpecA64.NextNotChildGraph.noSibNoParent hnsL hm
        | some p =>
          simp only [holCaseOption]
          have hp := hrec p hns hm
          simp only [P0, decide_eq_true_eq] at hp
          exact Fl4SpecA64.NextNotChildGraph.noSibParent hnsL hm hp
      · have hnsL : Fl4SpecA64.nextSib s' t' m' ≠ none := by rw [nextSib_eq]; exact hns
        simp only [holIf_eq, holEq_eq_true, ← nextSib_eq, hnsL, ↓reduceIte]
        exact Fl4SpecA64.NextNotChildGraph.sib hnsL)
    simpa [P0] using hP0
  · intro hG P hclosed
    induction hG with
    | @noSibNoParent s hns hm =>
      apply hclosed
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true]
      refine ⟨fun _ => none, s, t, m, rfl, ?_, ?_⟩
      · have hnsH : Deterministic_A.next_sib s t m = none := by rw [← nextSib_eq]; exact hns
        simp [holIf_eq, holEq_eq_true, hnsH, hm, holCaseOption]
      · intro p _ hmp; rw [hm] at hmp; cases hmp
    | @noSibParent s p r hns hm _ ih =>
      apply hclosed
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true]
      refine ⟨fun _ => r, s, t, m, rfl, ?_, ?_⟩
      · have hnsH : Deterministic_A.next_sib s t m = none := by rw [← nextSib_eq]; exact hns
        simp [holIf_eq, holEq_eq_true, hnsH, hm, holCaseOption]
      · intro p' _ hmp'
        rw [hm] at hmp'; cases hmp'
        exact ih
    | @sib s hns =>
      apply hclosed
      simp only [holEx_eq_true, holConj_eq_true, holEq_eq_true, holAll_eq_true, holImp_eq_true]
      refine ⟨fun _ => none, s, t, m, rfl, ?_, ?_⟩
      · have hnsH : Deterministic_A.next_sib s t m ≠ none := by rw [← nextSib_eq]; exact hns
        simp [holIf_eq, holEq_eq_true, hnsH, nextSib_eq]
      · intro p hnsH _; exact absurd (by rw [nextSib_eq]; exact hnsH) hns

theorem nextNotChildGraph_unique {t : CdtList} {m : Cdt} {slot : CslotPtr} {r₁ r₂ : Option CslotPtr}
    (h₁ : Fl4SpecA64.NextNotChildGraph t m slot r₁)
    (h₂ : Fl4SpecA64.NextNotChildGraph t m slot r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | noSibNoParent hns hm =>
    cases h₂ with
    | noSibNoParent => rfl
    | noSibParent _ hm2 => rw [hm] at hm2; cases hm2
    | sib hns2 => exact absurd hns hns2
  | noSibParent hns hm _ ih =>
    cases h₂ with
    | noSibNoParent _ hm2 => rw [hm] at hm2; cases hm2
    | noSibParent _ hm2 h2' => rw [hm] at hm2; cases hm2; exact ih h2'
    | sib hns2 => exact absurd hns hns2
  | sib hns =>
    cases h₂ with
    | noSibNoParent hns2 => exact absurd hns2 hns
    | noSibParent hns2 => exact absurd hns2 hns
    | sib => rfl

/-- On its domain (`∃ r, NextNotChildGraph t m slot r`, equivalent to Isabelle's
`next_not_child_dom`), `Fl4SpecA64.nextNotChild` equals `Deterministic_A.next_not_child`. -/
theorem nextNotChild_eq_on_dom (slot : CslotPtr) (t : CdtList) (m : Cdt)
    (hdom : ∃ r, Fl4SpecA64.NextNotChildGraph t m slot r) :
    Fl4SpecA64.nextNotChild slot t m = Deterministic_A.next_not_child slot t m := by
  obtain ⟨r, hr⟩ := hdom
  have huniq : ∀ y, Fl4SpecA64.NextNotChildGraph t m slot y ↔ y = r := fun y =>
    ⟨fun hy => nextNotChildGraph_unique hy hr, fun hy => hy ▸ hr⟩
  have huniqH : ∃! y, Deterministic_A.next_not_child_graph (slot, t, m) y = true :=
    ⟨r, (next_not_child_graph_iff slot t m r).mpr hr,
      fun y hy => (huniq y).mp ((next_not_child_graph_iff slot t m y).mp hy)⟩
  have hL : Fl4SpecA64.nextNotChild slot t m = r := by
    unfold Fl4SpecA64.nextNotChild Fl4SpecA64.The
    have huniqL : ∃! y, Fl4SpecA64.NextNotChildGraph t m slot y :=
      ⟨r, hr, fun y hy => nextNotChildGraph_unique hy hr⟩
    simp only [huniqL, ↓reduceDIte]
    exact nextNotChildGraph_unique (Classical.choose_spec huniqL).1 hr
  have hH : Deterministic_A.next_not_child slot t m = r := by
    unfold Deterministic_A.next_not_child Deterministic_A.next_not_child_sumC holTheDefault
    simp only [huniqH, ↓reduceDIte]
    exact (huniq _).mp ((next_not_child_graph_iff slot t m _).mp (Classical.choose_spec huniqH).1)
  rw [hL, hH]

theorem nextSlot_eq_on_dom (slot : CslotPtr) (t : CdtList) (m : Cdt)
    (hdom : t slot ≠ [] ∨ ∃ r, Fl4SpecA64.NextNotChildGraph t m slot r) :
    Fl4SpecA64.nextSlot slot t m = Deterministic_A.next_slot slot t m := by
  unfold Fl4SpecA64.nextSlot Deterministic_A.next_slot
  simp only [holIf_eq, holNot_eq_true, ne_eq, holEq_eq_true]
  by_cases h : t slot ≠ []
  · simp [h, nextChild_eq]
  · simp only [h, ↓reduceIte]
    exact nextNotChild_eq_on_dom slot t m (hdom.resolve_left h)

theorem nextRevokeCap_eq_on_some
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    (slot : CslotPtr) {sH : Structures_A.state Deterministic_A.det_ext} {sL : DetState}
    (hs : StateRel RestRel (FunRel embDetExt) sH sL)
    (hchild : Deterministic_A.next_child slot (Deterministic_A.cdt_list sH) ≠ none) :
    Fl4SpecA64.nextRevokeCap slot sL = Deterministic_A.next_revoke_cap slot sH := by
  unfold Fl4SpecA64.nextRevokeCap Deterministic_A.next_revoke_cap
  rw [cdtList_eq hs, nextChild_eq]
  unfold Deterministic_A.cdt_list at hchild ⊢
  cases h : Deterministic_A.next_child slot (Structures_A.state.exst sH).cdt_list_internal with
  | some v => rfl
  | none => exact absurd h hchild

theorem freeAsidSelect_eq {α : Type} [Nonempty α] (asidTable : AsidHighIndex → Option α) :
    Fl4SpecA64.freeAsidSelect asidTable = Deterministic_A.free_asid_select asidTable := by
  unfold Fl4SpecA64.freeAsidSelect Deterministic_A.free_asid_select
  have hassocs : Fl4SpecA64.assocs asidTable = holAssocs asidTable := rfl
  have hpow : ((2 : AsidHighIndex) ^ Fl4SpecA64.asidHighBits - 1) =
      HolSub.subVal (HolPow.powVal (HolNumeral.ofNatVal (α := BitVec 7) 2) MiscMachine_A.asid_high_bits)
        (HolOne.oneVal (α := BitVec 7)) := by decide
  have hfilt : (Fl4SpecA64.assocs asidTable).filter (fun (x, y) =>
      decide (x ≤ 2 ^ Fl4SpecA64.asidHighBits - 1 ∧ y = none)) =
    holListFilter (holCaseProd fun x y => holConj (holLe x (HolSub.subVal
      (HolPow.powVal (HolNumeral.ofNatVal (α := BitVec 7) 2) MiscMachine_A.asid_high_bits)
      (HolOne.oneVal (α := BitVec 7)))) (holEq y none)) (holAssocs asidTable) := by
    rw [hassocs]; unfold holListFilter
    apply congrArg (fun p => List.filter p (holAssocs asidTable))
    funext ⟨x, y⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, holCaseProd_eq, holConj_eq_true, holLe_eq_true, holEq_eq_true,
      HolOrd.leVal]
    rw [hpow]
  rw [hfilt]
  cases holListFilter _ (holAssocs asidTable) with
  | cons p _ => rfl
  | nil =>
    -- Both sides evaluate `(holUndefined : AsidHighIndex × Option α).1` vs `(Fl4SpecA64.undefined : AsidHighIndex × Option α).1`
    rfl

theorem freeAsidPoolSelect_eq {α : Type} [Nonempty α]
    (pool : AsidLowIndex → Option α) (base : Asid) :
    Fl4SpecA64.freeAsidPoolSelect pool base = Deterministic_A.free_asid_pool_select pool base := by
  unfold Fl4SpecA64.freeAsidPoolSelect Deterministic_A.free_asid_pool_select
  have hassocs : Fl4SpecA64.assocs pool = holAssocs pool := rfl
  have hfilt : (Fl4SpecA64.assocs pool).filter (fun (x, y) =>
      decide (Fl4SpecA64.ucast Fl4SpecA64.asidRepLen x + base ≠ 0 ∧ y = none)) =
    holListFilter (holCaseProd fun x y => holConj
      (holNot (holEq (HolAdd.addVal ((holUcast (w := 16)) x) base) (HolZero.zeroVal (α := BitVec 16))))
      (holEq y none)) (holAssocs pool) := by
    rw [hassocs]; unfold holListFilter
    apply congrArg (fun p => List.filter p (holAssocs pool))
    funext ⟨x, y⟩
    apply Bool.eq_iff_iff.mpr
    simp [holCaseProd_eq, holConj_eq_true, holNot_eq_true, ne_eq, holEq_eq_true,
      Fl4SpecA64.ucast, holUcast, HolAdd.addVal, HolZero.zeroVal]
  rw [hfilt]
  cases holListFilter _ (holAssocs pool) with
  | cons p _ => rfl
  | nil => rfl

theorem validList2_iff (t : CdtList) (m : Cdt) :
    Deterministic_A.valid_list_2 t m = true ↔ Fl4SpecA64.validList2 t m := by
  unfold Deterministic_A.valid_list_2 Fl4SpecA64.validList2
  have hdist : ∀ xs : List CslotPtr, holListDistinct xs = true ↔ xs.Nodup := by
    intro xs
    induction xs with
    | nil => simp [holListDistinct]
    | cons x xs ih => simp [holListDistinct, ih]
  simp only [holConj_eq_true, holAll_eq_true, holEq_eq_true, hdist, holListSet_eq, holCollect_eq]

theorem validList_iff
    {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
    {sH : Structures_A.state Deterministic_A.det_ext} {sL : DetState}
    (hs : StateRel RestRel (FunRel embDetExt) sH sL) :
    Deterministic_A.valid_list sH = true ↔ Fl4SpecA64.validList sL := by
  unfold Deterministic_A.valid_list Fl4SpecA64.validList
  rw [cdtList_eq hs, hs.cdt_eq]
  exact validList2_iff _ _

/-! ## Deterministic_A Monadic Operations -/

section DetMonadEquiv
variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}

theorem setCdtList_equiv (t : CdtList) :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      (Deterministic_A.set_cdt_list t) (Fl4SpecA64.setCdtList t) := by
  unfold Deterministic_A.set_cdt_list Fl4SpecA64.setCdtList
  refine mrel_bind (mrel_get (Rs := StateRel RestRel (FunRel embDetExt))) ?_
  intro sH sL hs
  refine mrel_put (transState_rel _ _ (fun dH dL hd => ?_) hs)
  subst hd; rfl

theorem updateCdtList_equiv (f : CdtList → CdtList) :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      (Deterministic_A.update_cdt_list f) (Fl4SpecA64.updateCdtList f) := by
  unfold Deterministic_A.update_cdt_list Fl4SpecA64.updateCdtList
  refine mrel_bind (mrel_gets (Ra := Eq) fun sH sL hs => (cdtList_eq hs).symm) ?_
  rintro tH tL rfl
  exact setCdtList_equiv (f tH)

theorem capSwapExt_equiv (slot1 slot2 : CslotPtr) (slot1Op slot2Op : Option CslotPtr) :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      (Deterministic_A.cap_swap_ext slot1 slot2 slot1Op slot2Op)
      (Fl4SpecA64.capSwapExt slot1 slot2 slot1Op slot2Op) := by
  unfold Deterministic_A.cap_swap_ext Fl4SpecA64.capSwapExt
  have h1 : (fun list : CdtList =>
      holFunUpd (holFunUpd list slot1 (list slot2)) slot2 (list slot1)) =
    (fun list : CdtList =>
      Function.update (Function.update list slot1 (list slot2)) slot2 (list slot1)) := by
    funext list k; simp [holFunUpd_eq, Function.update]
  have h2 : (fun list : CdtList =>
      holCaseOption
        (holCaseOption list (fun slot2_p => holFunUpd list slot2_p (List_Lib.list_replace (list slot2_p) slot1 slot2))
          (holIf (holEq slot1Op (some slot1)) (some slot2) (holIf (holEq slot1Op (some slot2)) (some slot1) slot1Op)))
        (fun slot1_p => holCaseOption
          (holFunUpd list slot1_p (List_Lib.list_replace (list slot1_p) slot2 slot1))
          (fun slot2_p => holIf (holEq slot1_p slot2_p)
            (holFunUpd list slot1_p (List_Lib.list_swap (list slot1_p) slot1 slot2))
            (holFunUpd (holFunUpd list slot1_p (List_Lib.list_replace (list slot1_p) slot2 slot1))
              slot2_p (List_Lib.list_replace (list slot2_p) slot1 slot2)))
          (holIf (holEq slot1Op (some slot1)) (some slot2) (holIf (holEq slot1Op (some slot2)) (some slot1) slot1Op)))
        (holIf (holEq slot2Op (some slot1)) (some slot2) (holIf (holEq slot2Op (some slot2)) (some slot1) slot2Op))) =
    (fun list : CdtList =>
      match (if slot2Op = some slot1 then some slot2 else if slot2Op = some slot2 then some slot1 else slot2Op) with
      | none =>
        match (if slot1Op = some slot1 then some slot2 else if slot1Op = some slot2 then some slot1 else slot1Op) with
        | none => list
        | some slot2P => Function.update list slot2P (Fl4SpecA64.listReplace (list slot2P) slot1 slot2)
      | some slot1P =>
        match (if slot1Op = some slot1 then some slot2 else if slot1Op = some slot2 then some slot1 else slot1Op) with
        | none => Function.update list slot1P (Fl4SpecA64.listReplace (list slot1P) slot2 slot1)
        | some slot2P =>
          if slot1P = slot2P
          then Function.update list slot1P (Fl4SpecA64.listSwap (list slot1P) slot1 slot2)
          else Function.update (Function.update list slot1P (Fl4SpecA64.listReplace (list slot1P) slot2 slot1))
                 slot2P (Fl4SpecA64.listReplace (list slot2P) slot1 slot2)) := by
    funext list k
    simp only [holIf_eq, holEq_eq_true, holFunUpd_eq, ← listReplace_eq, ← listSwap_eq]
    cases (if slot2Op = some slot1 then some slot2 else if slot2Op = some slot2 then some slot1 else slot2Op) <;>
    cases (if slot1Op = some slot1 then some slot2 else if slot1Op = some slot2 then some slot1 else slot1Op) <;>
    simp [holCaseOption, Function.update]
    split_ifs <;> simp [Function.update]
  rw [h1, h2]
  exact mrel_kbind (updateCdtList_equiv _) (updateCdtList_equiv _)

theorem capMoveExt_equiv (srcSlot destSlot : CslotPtr) (srcP destP : Option CslotPtr) :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      (Deterministic_A.cap_move_ext srcSlot destSlot srcP destP)
      (Fl4SpecA64.capMoveExt srcSlot destSlot srcP destP) := by
  unfold Deterministic_A.cap_move_ext Fl4SpecA64.capMoveExt
  have h1 : (fun list : CdtList =>
      holCaseOption list (fun p => holFunUpd list p (List_Lib.list_remove (list p) destSlot)) destP) =
    (fun list : CdtList => match destP with
      | none => list
      | some p => Function.update list p (Fl4SpecA64.listRemove (list p) destSlot)) := by
    funext list k; cases destP <;> simp [holCaseOption, holFunUpd_eq, ← listRemove_eq, Function.update]
  have h2 : (fun list : CdtList =>
      holCaseOption list (fun p => holFunUpd list p (List_Lib.list_replace (list p) srcSlot destSlot)) srcP) =
    (fun list : CdtList => match srcP with
      | none => list
      | some p => Function.update list p (Fl4SpecA64.listReplace (list p) srcSlot destSlot)) := by
    funext list k; cases srcP <;> simp [holCaseOption, holFunUpd_eq, ← listReplace_eq, Function.update]
  have h3 : (fun list : CdtList =>
      holFunUpd (holFunUpd list srcSlot []) destSlot (holListAppend (list srcSlot) (list destSlot))) =
    (fun list : CdtList =>
      Function.update (Function.update list srcSlot []) destSlot (list srcSlot ++ list destSlot)) := by
    funext list k; simp [holFunUpd_eq, holListAppend_eq, Function.update]
  rw [h1, h2, h3]
  refine mrel_kbind (updateCdtList_equiv _) (mrel_if (by simp [holEq_eq_true]) (fun _ => mrel_return rfl) fun _ => ?_)
  exact mrel_kbind (updateCdtList_equiv _) (updateCdtList_equiv _)

theorem capInsertExt_equiv (srcParent : Bool) (srcSlot destSlot : CslotPtr) (srcP destP : Option CslotPtr) :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      (Deterministic_A.cap_insert_ext srcParent srcSlot destSlot srcP destP)
      (Fl4SpecA64.capInsertExt srcParent srcSlot destSlot srcP destP) := by
  unfold Deterministic_A.cap_insert_ext Fl4SpecA64.capInsertExt
  have h1 : (fun list : CdtList =>
      holCaseOption list (fun p => holFunUpd list p (List_Lib.list_remove (list p) destSlot)) destP) =
    (fun list : CdtList => match destP with
      | none => list
      | some p => Function.update list p (Fl4SpecA64.listRemove (list p) destSlot)) := by
    funext list k; cases destP <;> simp [holCaseOption, holFunUpd_eq, ← listRemove_eq, Function.update]
  have h2 : (fun list : CdtList =>
      holCaseOption
        (holFunUpd list srcSlot (holIf srcParent (holListAppend [destSlot] (list srcSlot)) (list srcSlot)))
        (fun p => holFunUpd
          (holFunUpd list srcSlot (holIf srcParent (holListAppend [destSlot] (list srcSlot)) (list srcSlot)))
          p (holIf (holConj srcParent (holNot (holEq p srcSlot))) (list p)
              (holIf (holNot (holEq srcSlot destSlot)) (List_Lib.list_insert_after (list p) srcSlot destSlot)
                (destSlot :: list p))))
        srcP) =
    (fun list : CdtList => match srcP with
      | none => Function.update list srcSlot (if srcParent then [destSlot] ++ list srcSlot else list srcSlot)
      | some p => Function.update
          (Function.update list srcSlot (if srcParent then [destSlot] ++ list srcSlot else list srcSlot))
          p (if srcParent ∧ p ≠ srcSlot then list p
             else if srcSlot ≠ destSlot then Fl4SpecA64.listInsertAfter (list p) srcSlot destSlot
             else destSlot :: list p)) := by
    funext list k
    cases srcP <;>
      simp [holCaseOption, holFunUpd_eq, holIf_eq, holConj_eq_true, holNot_eq_true,
        holEq_eq_true, holListAppend_eq, ← listInsertAfter_eq, Function.update]
  rw [h1, h2]
  exact mrel_kbind (updateCdtList_equiv _) (updateCdtList_equiv _)

theorem emptySlotExt_equiv (slot : CslotPtr) (slotP : Option CslotPtr) :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      (Deterministic_A.empty_slot_ext slot slotP)
      (Fl4SpecA64.emptySlotExt slot slotP) := by
  unfold Deterministic_A.empty_slot_ext Fl4SpecA64.emptySlotExt
  have h1 : (fun list : CdtList =>
      holCaseOption (holFunUpd list slot [])
        (fun p => holIf (holEq p slot)
          (holFunUpd list p (List_Lib.list_remove (list p) slot))
          (holFunUpd (holFunUpd list p (List_Lib.list_replace_list (list p) slot (list slot))) slot []))
        slotP) =
    (fun list : CdtList => match slotP with
      | none => Function.update list slot []
      | some p =>
        if p = slot then Function.update list p (Fl4SpecA64.listRemove (list p) slot)
        else Function.update (Function.update list p (Fl4SpecA64.listReplaceList (list p) slot (list slot))) slot []) := by
    funext list k
    cases slotP with
    | none => simp [holCaseOption, holFunUpd_eq, Function.update]
    | some p =>
      simp only [holCaseOption, holIf_eq, holEq_eq_true, holFunUpd_eq, ← listRemove_eq, ← listReplaceList_eq]
      split_ifs <;> simp [Function.update]
  rw [h1]
  exact updateCdtList_equiv _

theorem createCapExt_equiv (untyped dest : CslotPtr) (destP : Option CslotPtr) :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      (Deterministic_A.create_cap_ext untyped dest destP)
      (Fl4SpecA64.createCapExt untyped dest destP) := by
  unfold Deterministic_A.create_cap_ext Fl4SpecA64.createCapExt
  have h1 : (fun list : CdtList =>
      holCaseOption list (fun p => holFunUpd list p (List_Lib.list_remove (list p) dest)) destP) =
    (fun list : CdtList => match destP with
      | none => list
      | some p => Function.update list p (Fl4SpecA64.listRemove (list p) dest)) := by
    funext list k; cases destP <;> simp [holCaseOption, holFunUpd_eq, ← listRemove_eq, Function.update]
  have h2 : (fun list : CdtList => holFunUpd list untyped (holListAppend [dest] (list untyped))) =
    (fun list : CdtList => Function.update list untyped ([dest] ++ list untyped)) := by
    funext list k; simp [holFunUpd_eq, holListAppend_eq, Function.update]
  rw [h1, h2]
  exact mrel_kbind (updateCdtList_equiv _) (updateCdtList_equiv _)

theorem updateWorkUnits_equiv :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      Deterministic_A.update_work_units Fl4SpecA64.updateWorkUnits := by
  unfold Deterministic_A.update_work_units Fl4SpecA64.updateWorkUnits
  refine mrel_modify fun sH sL hs => transState_rel _ _ (fun dH dL hd => ?_) hs
  subst hd
  simp only [FunRel, embDetExt, Deterministic_A.det_ext.work_units_completed_internal_update,
    HolAdd.addVal, HolOne.oneVal]
  congr 1
  rw [workUnitsCompleted_eq hs]
  rfl

theorem resetWorkUnits_equiv :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      Deterministic_A.reset_work_units Fl4SpecA64.resetWorkUnits := by
  unfold Deterministic_A.reset_work_units Fl4SpecA64.resetWorkUnits
  refine mrel_modify fun sH sL hs => transState_rel _ _ (fun dH dL hd => ?_) hs
  subst hd
  simp [FunRel, embDetExt, Deterministic_A.det_ext.work_units_completed_internal_update,
    HolZero.zeroVal]

theorem workUnitsLimitReached_equiv :
    MRel (StateRel RestRel (FunRel embDetExt)) Eq
      Deterministic_A.work_units_limit_reached Fl4SpecA64.workUnitsLimitReached := by
  unfold Deterministic_A.work_units_limit_reached Fl4SpecA64.workUnitsLimitReached
  refine mrel_bind (mrel_gets (Ra := Eq) fun sH sL hs => (workUnitsCompleted_eq hs).symm) ?_
  rintro wH wL rfl
  refine mrel_return ?_
  apply Bool.eq_iff_iff.mpr
  rw [holLe_eq_true, workUnitsLimit_eq]
  change Deterministic_A.work_units_limit ≤ wH ↔ decide (Deterministic_A.work_units_limit ≤ wH) = true
  by_cases h : Deterministic_A.work_units_limit ≤ wH <;> simp [h]

/-! ## `OR_choice`, `OR_choiceE`, `do_extended_op`, `select_ext` -/

section ExtOps
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

theorem mrel_selectF_mkEf {σH σL αH αL : Type} {Rs : σH → σL → Prop} {Ra : αH → αL → Prop}
    {mH : Set (αH × σH) × Bool} {mL : Set (αL × σL) × Prop}
    (hfail : mH.2 = true ↔ mL.2)
    (h1 : ∀ aH sH', (aH, sH') ∈ mH.1 → ∃ aL sL', (aL, sL') ∈ mL.1 ∧ Ra aH aL ∧ Rs sH' sL')
    (h2 : ∀ aL sL', (aL, sL') ∈ mL.1 → ∃ aH sH', (aH, sH') ∈ mH.1 ∧ Ra aH aL ∧ Rs sH' sL') :
    MRel Rs (ProdRel Ra Rs) (holSelectF (holMkEf mH)) (NonDet.selectF (NonDet.mkEf mL)) := by
  refine mrel_selectF (Ra := ProdRel Ra Rs) ?_ ⟨?_, ?_⟩
  · unfold holMkEf NonDet.mkEf
    simp only [decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl (by
          ext ⟨aL, sL'⟩; simp only [Set.mem_empty_iff_false, iff_false]
          intro hm; obtain ⟨aH, sH', hmH, _, _⟩ := h2 aL sL' hm; rw [h] at hmH; exact hmH)
      · exact Or.inr (hfail.mp h)
    · rintro (h | h)
      · exact Or.inl (by
          ext ⟨aH, sH'⟩; simp only [Set.mem_empty_iff_false, iff_false]
          intro hm; obtain ⟨aL, sL', hmL, _, _⟩ := h1 aH sH' hm; rw [h] at hmL; exact hmL)
      · exact Or.inr (hfail.mpr h)
  · rintro ⟨aH, sH'⟩ hmH
    obtain ⟨aL, sL', hmL, ha, hs'⟩ := h1 aH sH' hmH
    exact ⟨(aL, sL'), hmL, ha, hs'⟩
  · rintro ⟨aL, sL'⟩ hmL
    obtain ⟨aH, sH', hmH, ha, hs'⟩ := h2 aL sL' hmL
    exact ⟨(aH, sH'), hmH, ha, hs'⟩

theorem orChoice_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {cH : HolNonDet (Structures_A.state Deterministic_A.det_ext) Bool}
    {cL : DetExtMonad Bool}
    {fH gH : HolNonDet (Structures_A.state ZH) αH}
    {fL gL : NonDet (State ZL) αL}
    (hc : MRel (StateRel RestRel (FunRel embDetExt)) Eq cH cL)
    (hf : MRel (StateRel RestRel ser.exstRel) Ra fH fL)
    (hg : MRel (StateRel RestRel ser.exstRel) Ra gH gL) :
    MRel (StateRel RestRel ser.exstRel) Ra
      (Deterministic_A.OR_choice cH fH gH) (Fl4SpecA64.orChoice cL fL gL) := by
  unfold Deterministic_A.OR_choice Fl4SpecA64.orChoice
  refine mrel_bind (mrel_get (Rs := StateRel RestRel ser.exstRel)) ?_
  intro exH exL hex
  obtain ⟨hfail, h1, h2⟩ := ser.wrapExtBool_rel cH cL hc exH exL hex
  refine mrel_bind (mrel_selectF_mkEf hfail h1 h2) ?_
  rintro ⟨rvH, _⟩ ⟨rvL, _⟩ ⟨hrv, _⟩
  subst hrv
  simp only [holCaseProd_eq]
  exact mrel_if Iff.rfl (fun _ => hf) (fun _ => hg)

theorem orChoiceE_equiv {εH εL αH αL : Type} [Nonempty εH] [Nonempty αH]
    {Re : εH → εL → Prop} {Ra : αH → αL → Prop}
    {cH : HolNonDet (Structures_A.state Deterministic_A.det_ext) Bool}
    {cL : DetExtMonad Bool}
    {fH gH : HolNonDet (Structures_A.state ZH) (Sum εH αH)}
    {fL gL : NonDetE (State ZL) εL αL}
    (hc : MRel (StateRel RestRel (FunRel embDetExt)) Eq cH cL)
    (hf : MRelE (StateRel RestRel ser.exstRel) Re Ra fH fL)
    (hg : MRelE (StateRel RestRel ser.exstRel) Re Ra gH gL) :
    MRelE (StateRel RestRel ser.exstRel) Re Ra
      (Deterministic_A.OR_choiceE cH fH gH) (Fl4SpecA64.orChoiceE cL fL gL) := by
  unfold Deterministic_A.OR_choiceE Fl4SpecA64.orChoiceE
  refine mrele_bindE (mrele_liftE (mrel_get (Rs := StateRel RestRel ser.exstRel))) ?_
  intro exH exL hex
  obtain ⟨hfail, h1, h2⟩ := ser.wrapExtBool_rel cH cL hc exH exL hex
  refine mrele_bindE (mrele_liftE (mrel_selectF_mkEf hfail h1 h2)) ?_
  rintro ⟨rvH, _⟩ ⟨rvL, _⟩ ⟨hrv, _⟩
  subst hrv
  simp only [holCaseProd_eq]
  exact mrel_if Iff.rfl (fun _ => hf) (fun _ => hg)

theorem doExtendedOp_equiv
    {eopH : HolNonDet (Structures_A.state Deterministic_A.det_ext) Unit}
    {eopL : DetExtMonad Unit}
    (heop : MRel (StateRel RestRel (FunRel embDetExt)) Eq eopH eopL) :
    MRel (StateRel RestRel ser.exstRel) Eq
      (Deterministic_A.do_extended_op eopH) (Fl4SpecA64.doExtendedOp eopL) := by
  unfold Deterministic_A.do_extended_op Fl4SpecA64.doExtendedOp
  refine mrel_bind (mrel_get (Rs := StateRel RestRel ser.exstRel)) ?_
  intro exH exL hex
  obtain ⟨hfail, h1, h2⟩ := ser.wrapExtOp_rel eopH eopL heop exH exL hex
  refine mrel_bind (mrel_selectF_mkEf hfail h1 h2) ?_
  rintro ⟨_, esH'⟩ ⟨_, esL'⟩ ⟨_, hes'⟩
  simp only [holCaseProd_eq]
  exact mrel_modify fun sH sL hs => { hs with exst_rel := hes'.exst_rel }

theorem selectExt_equiv {DH DL : Type} [Nonempty DH] {Rd : DH → DL → Prop}
    {aH : Structures_A.state Deterministic_A.det_ext → DH}
    {aL : DetState → DL}
    {SH : Set DH} {SL : Set DL}
    (ha : ∀ sH sL, StateRel RestRel (FunRel embDetExt) sH sL → Rd (aH sH) (aL sL))
    (hS : SetRel Rd SH SL)
    (hSmem : ∀ xH xL, Rd xH xL → (xH ∈ SH ↔ xL ∈ SL)) :
    MRel (StateRel RestRel ser.exstRel) Rd
      (Deterministic_A.select_ext aH SH) (Fl4SpecA64.selectExt aL SL) := by
  unfold Deterministic_A.select_ext Fl4SpecA64.selectExt
  refine mrel_bind (mrel_get (Rs := StateRel RestRel ser.exstRel)) ?_
  intro sH sL hs
  have hsw := ser.selectSwitch_eq sH.more.exst sL.exst hs.exst_rel
  change MRel _ _ (holBind (holIf (Deterministic_A.state_ext_class.select_switch sH.more.exst) _ _) _) _
  by_cases htrue : StateExt.selectSwitch sL.exst = true
  · have hH : Deterministic_A.state_ext_class.select_switch sH.more.exst = true := by
      rw [hsw, htrue]
    rw [hH]
    simp only [htrue, holIf_true, ↓reduceIte]
    refine mrel_bind (mrel_return (ha _ _ (ser.unwrapExt_rel sH sL hs htrue))) fun xH xL hx => ?_
    exact mrel_kbind (mrel_assert (by simp [holMember_eq_true, hSmem xH xL hx])) (mrel_return hx)
  · have hH : Deterministic_A.state_ext_class.select_switch sH.more.exst = false := by
      rw [hsw]; cases hb : StateExt.selectSwitch sL.exst <;> simp_all
    rw [hH]
    simp only [htrue, holIf_false, Bool.false_eq_true, ↓reduceIte]
    refine mrel_bind (mrel_select hS) fun xH xL hx => ?_
    exact mrel_kbind (mrel_assert (by simp [holMember_eq_true, hSmem xH xL hx])) (mrel_return hx)

/-! ## Exceptions_A -/

theorem withoutPreemption_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) αH} {mL : SMonad ZL αL}
    (hm : MRel (StateRel RestRel ser.exstRel) Ra mH mL) :
    MRelE (StateRel RestRel ser.exstRel) Eq Ra
      (Exceptions_A.without_preemption mH) (Fl4SpecA64.withoutPreemption mL) :=
  mrele_liftE hm

theorem capFaultOnFailure_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    (cptr : ObjRef) (rp : Bool)
    {mH : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure αH)}
    {mL : LFMonad ZL αL}
    (hm : MRelE (StateRel RestRel ser.exstRel) (FunRel embLookupFailure) Ra mH mL) :
    MRelE (StateRel RestRel ser.exstRel) (FunRel embFault) Ra
      (Exceptions_A.cap_fault_on_failure cptr rp mH) (Fl4SpecA64.capFaultOnFailure cptr rp mL) := by
  unfold Exceptions_A.cap_fault_on_failure Fl4SpecA64.capFaultOnFailure
  refine mrele_handleE' hm fun eH eL he => ?_
  subst he
  exact mrele_throwError (by simp [FunRel, embFault])

theorem lookupErrorOnFailure_equiv {αH αL : Type} [Nonempty αH] {Ra : αH → αL → Prop}
    (s : Bool)
    {mH : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure αH)}
    {mL : LFMonad ZL αL}
    (hm : MRelE (StateRel RestRel ser.exstRel) (FunRel embLookupFailure) Ra mH mL) :
    MRelE (StateRel RestRel ser.exstRel) (FunRel embSyscallError) Ra
      (Exceptions_A.lookup_error_on_failure s mH) (Fl4SpecA64.lookupErrorOnFailure s mL) := by
  unfold Exceptions_A.lookup_error_on_failure Fl4SpecA64.lookupErrorOnFailure
  refine mrele_handleE' hm fun eH eL he => ?_
  subst he
  exact mrele_throwError (by simp [FunRel, embSyscallError])

theorem nullCapOnFailure_equiv
    {mH : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.lookup_failure Structures_A.cap)}
    {mL : LFMonad ZL Cap}
    (hm : MRelE (StateRel RestRel ser.exstRel) (FunRel embLookupFailure) (FunRel embCap) mH mL) :
    MRel (StateRel RestRel ser.exstRel) (FunRel embCap)
      (Exceptions_A.null_cap_on_failure mH) (Fl4SpecA64.nullCapOnFailure mL) := by
  unfold Exceptions_A.null_cap_on_failure Fl4SpecA64.nullCapOnFailure
  refine mrel_liftM (fun aH aL ha => ?_) hm
  cases aH <;> cases aL <;> simp [SumExceptRel] at ha
  · rfl
  · exact ha

theorem unifyFailure_equiv {FH FL αH αL : Type} [Nonempty FH] [Nonempty αH]
    {Rf : FH → FL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) (Sum FH αH)}
    {mL : NonDetE (State ZL) FL αL}
    (hm : MRelE (StateRel RestRel ser.exstRel) Rf Ra mH mL) :
    MRelE (StateRel RestRel ser.exstRel) Eq Ra
      (Exceptions_A.unify_failure mH) (Fl4SpecA64.unifyFailure mL) :=
  mrele_handleE' hm fun _ _ _ => mrele_throwError rfl

theorem emptyOnFailure_equiv {FH FL αH αL : Type} [Nonempty FH] [Nonempty αH]
    {Rf : FH → FL → Prop} {Ra : αH → αL → Prop}
    {mH : HolNonDet (Structures_A.state ZH) (Sum FH (List αH))}
    {mL : NonDetE (State ZL) FL (List αL)}
    (hm : MRelE (StateRel RestRel ser.exstRel) Rf (ListRel Ra) mH mL) :
    MRel (StateRel RestRel ser.exstRel) (ListRel Ra)
      (Exceptions_A.empty_on_failure mH) (Fl4SpecA64.emptyOnFailure mL) :=
  mrele_catch hm fun _ _ _ => mrel_return ListRel.nil

theorem constOnFailure_equiv {FH FL αH αL : Type} [Nonempty FH] [Nonempty αH]
    {Rf : FH → FL → Prop} {Ra : αH → αL → Prop}
    {cH : αH} {cL : αL} (hc : Ra cH cL)
    {mH : HolNonDet (Structures_A.state ZH) (Sum FH αH)}
    {mL : NonDetE (State ZL) FL αL}
    (hm : MRelE (StateRel RestRel ser.exstRel) Rf Ra mH mL) :
    MRel (StateRel RestRel ser.exstRel) Ra
      (Exceptions_A.const_on_failure cH mH) (Fl4SpecA64.constOnFailure cL mL) :=
  mrele_catch hm fun _ _ _ => mrel_return hc

theorem rangeCheck_equiv (v minV maxV : Word) :
    MRelE (StateRel RestRel ser.exstRel) (FunRel embSyscallError) Eq
      (Exceptions_A.range_check v minV maxV) (Fl4SpecA64.rangeCheck v minV maxV) := by
  unfold Exceptions_A.range_check Fl4SpecA64.rangeCheck
  refine mrele_unlessE ?_ (fun _ => mrele_throwError (by simp [FunRel, embSyscallError]))
  simp [holConj_eq_true, holLe_eq_true, HolOrd.leVal]

end ExtOps
end DetMonadEquiv

end
end L4vRefA64.Equiv.Deterministic

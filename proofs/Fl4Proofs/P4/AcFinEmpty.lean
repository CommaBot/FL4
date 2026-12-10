/-
P4 (DESIGN.md §9), S2f, AArch64: **`emptySlot` and `capSwapForDelete` keep `Integrity` and `PasRefined`** (l4v
`empty_slot_integrity`, `empty_slot_pas_refined`, `cap_swap_for_delete_*`). `emptySlot` re-parents the children of the
emptied slot to its parent: the children are in the subject's objects (`PasRefined.cdt_child_owned`), and the new link
`parent -> child` carries the same labels as the old link `parent -> slot`. Authority premises: the slot is in an
object of the subject's label, and the IRQ named by the clean-up cap (if any) is the subject's (`CleanupOk`). No other
premises.
-/
import Fl4Proofs.P4.AcCsSwap
import Fl4Proofs.P4.AcUtIVE

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- The post-deletion cap `cl` asks only for IRQs of the subject's label. -/
def CleanupOk (aag : PASX L) (cl : Cap) : Prop :=
  (∀ i, cl = .irqHandlerCap i → aag.irqAbs i = aag.subject) ∧
  ∀ f l o q, cl = .archObjectCap (.ioPortCap f l o) → f ≤ q → q ≤ l →
    aag.hasAuthToLabel {aag.subject} .control (HasIoAbs.ioAbs q)

theorem CleanupOk.null : CleanupOk aag .nullCap := ⟨fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

/-- The null cap confers nothing. -/
theorem CapPolicyOk.nullCap (σ : State Z) (x : ObjRef) : CapPolicyOk aag σ x .nullCap where
  objs a o ho _ := by simp [objRefsAc, objRefs] at ho
  untyped o ho := by simp [untypedRange] at ho
  reply r r' rep t a hc := by cases hc
  replyLbl r r' hc := by cases hc
  replyGrantOk r r' hc _ := by cases hc
  asid a asid hc := by cases hc
  irq i hi := by simp [capIrqsControlled] at hi
  io f l o q hc := by cases hc
  ioCtl hc := by cases hc

theorem setIrqState_fin {σ : State Z} {st : IrqState} {i : Irq} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hi : aag.irqAbs i = aag.subject) (h : x ∈ ((setIrqState st i : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold setIrqState at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  have e : y = ((), { σ with interruptStates := Function.update σ.interruptStates i st }) := hy
  subst e
  have I1 : Integrity aag σ { σ with interruptStates := Function.update σ.interruptStates i st } := by
    refine { Integrity.refl aag σ with irq := fun j => ?_ }
    by_cases hj : j = i
    · subst hj
      exact Or.inr (show aag.irqAbs j ∈ ({aag.subject} : Set L) by rw [hi]; rfl)
    · exact Or.inl (by simp [Function.update_of_ne hj])
  have P1 : PasRefined aag { σ with interruptStates := Function.update σ.interruptStates i st } :=
    hp.of_same rfl rfl rfl rfl
  have hk : MKp (maskInterrupt (decide (st = .irqInactive)) i) := by
    unfold maskInterrupt
    exact MKp.modify _ fun _ => ⟨rfl, rfl, rfl⟩
  obtain ⟨I2, P2⟩ := PIV.doMachineOp (aag := aag) (Z := Z) hk _ P1 x h1
  exact ⟨Integrity.trans I1 I2, P2⟩

theorem postCapDeletion_fin {σ : State Z} {cl : Cap} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hcl : CleanupOk aag cl) (h : x ∈ ((postCapDeletion cl : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have triv : x = ((), σ) → Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
    rintro rfl; exact ⟨Integrity.refl _ _, hp⟩
  cases cl
  case irqHandlerCap i =>
    exact setIrqState_fin hp (hcl.1 i rfl) h
  case archObjectCap a =>
    cases a
    case ioPortCap f l o =>
      unfold postCapDeletion archPostCapDeletion freeIoportRange setIoportMask at h
      obtain ⟨y1, hy1, h1⟩ := bind_mem h
      obtain ⟨y2, hy2, h2⟩ := bind_mem h1
      have e : x = ((), { σ with archState := { σ.archState with
          x64AllocatedIoPorts := fun p => if p ≥ f ∧ p ≤ l then false else σ.archState.x64AllocatedIoPorts p } }) := by
        have a1 : y1 = (σ.archState.x64AllocatedIoPorts, σ) := hy1
        subst a1
        have a2 := pure_mem hy2
        subst a2
        exact h2
      subst e
      refine ⟨{ Integrity.refl aag σ with io := fun q => ?_ }, hp.of_same rfl rfl rfl rfl⟩
      by_cases hq : q ≥ f ∧ q ≤ l
      · exact Or.inr (hcl.2 f l o q rfl hq.1 hq.2)
      · exact Or.inl (by simp [hq])
    all_goals exact triv h
  all_goals exact triv h

/-- **`emptySlot`** (module docstring). -/
theorem emptySlot_fin {σ : State Z} {slot : CslotPtr} {cl : Cap} {x : Unit × State Z} (hp : PasRefined aag σ)
    (hown : aag.objAbs slot.1 = aag.subject) (hcl : CleanupOk aag cl)
    (h : x ∈ ((emptySlot slot cl : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨p, cref⟩ := slot
  dsimp only at hown
  unfold emptySlot at h
  obtain ⟨⟨c, s0⟩, hy, h1⟩ := bind_mem h
  obtain ⟨-, e0⟩ := getCap_memC hy
  dsimp only at e0 h1
  subst e0
  by_cases hc : c = .nullCap
  · rw [if_pos hc] at h1
    have e := pure_mem h1
    subst e
    exact ⟨Integrity.refl _ _, hp⟩
  rw [if_neg hc] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := (show y2 = (s0.cdt (p, cref), s0) from hy2)
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := (show y3 = (s0.cdt, s0) from hy3)
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨⟨u5, t5⟩, hy5, h5⟩ := bind_mem h4
  have S5 := setCdt_step hp (fun q hq => by
      by_cases hqs : q = (p, cref)
      · subst hqs; exact hown
      rw [Function.update_of_ne hqs] at hq
      by_cases hch : s0.cdt q = some (p, cref)
      · exact hp.cdt_child_owned hch hown
      · simp [hch] at hq)
    (fun s s' hs' => by
      by_cases hqs : s' = (p, cref)
      · subst hqs; simp at hs'
      rw [Function.update_of_ne hqs] at hs'
      by_cases hch : s0.cdt s' = some (p, cref)
      · simp only [hch, if_true] at hs'
        refine CdtEdgeOk.old hp hs' rfl ?_
        show aag.objAbs p = aag.objAbs s'.1
        rw [hown, hp.cdt_child_owned hch hown]
      · simp only [if_neg hch] at hs'
        exact CdtEdgeOk.old hp hs' rfl rfl) hy5
  obtain ⟨I5, P5, -⟩ := S5
  simp only at I5 P5
  obtain ⟨⟨u6, t6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨I6, P6, -⟩ := doExtendedOp_step P5 hy6
  simp only at I6 P6
  obtain ⟨⟨u7, t7⟩, hy7, h7⟩ := bind_mem h6
  obtain ⟨I7, P7, -⟩ := setOriginal_step P6 (slot := (p, cref)) hown hy7
  simp only at I7 P7
  obtain ⟨⟨u8, t8⟩, hy8, h8⟩ := bind_mem h7
  obtain ⟨I8, P8, -⟩ := setCap_step P7 hown (CapPolicyOk.nullCap _ _) hy8
  simp only at I8 P8
  obtain ⟨I9, P9⟩ := postCapDeletion_fin P8 hcl h8
  exact ⟨Integrity.trans I5 (Integrity.trans I6 (Integrity.trans I7 (Integrity.trans I8 I9))), P9⟩

/-- **`capSwapForDelete`** on two slots of the subject's objects. -/
theorem capSwapForDelete_fin {σ : State Z} {s1 s2 : CslotPtr} {x : Unit × State Z} (hp : PasRefined aag σ)
    (h1 : aag.objAbs s1.1 = aag.subject) (h2 : aag.objAbs s2.1 = aag.subject)
    (h : x ∈ ((capSwapForDelete s1 s2 : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold capSwapForDelete NonDet.when at h
  by_cases hne : s1 ≠ s2
  · rw [if_pos hne] at h
    obtain ⟨⟨c1, t1⟩, hy1, h1'⟩ := bind_mem h
    obtain ⟨hc1, e1⟩ := getCap_memC hy1
    dsimp only at e1 h1' hc1
    subst e1
    obtain ⟨⟨c2, t2⟩, hy2, h2'⟩ := bind_mem h1'
    obtain ⟨hc2, e2⟩ := getCap_memC hy2
    dsimp only at e2 h2' hc2
    subst e2
    exact capSwap_step hp h1 h2 ⟨c1, hc1, AuthDerived.refl _⟩ ⟨c2, hc2, AuthDerived.refl _⟩ h2'
  · rw [if_neg hne] at h
    have e : x = ((), σ) := h
    subst e
    exact ⟨Integrity.refl _ _, hp⟩

end

end Fl4Proofs.P4

/-
P3 (line mmuAD, Stage 3 Wave 2, IPC-transfer bridge): **the VM record across the base step of a send's transfer**.

`xferStepGJX`'s `XferBase` is either no step (`y = s`) or FL4's one cap insert from a source slot into the empty
receive slot. For the insert the record follows `VmEptState.ofCn`: `CnVtx` with the identity relabelling (the
inserted cap's view is none or the source's, and `NewOK`: `derive_vt`; the source slot keeps its view, `fullF` only
changes an untyped cap), `EptSlotStep` from the TCBs' own slots kept, `MdbStep` and the slot-word writes from the
insert. **`VmEptState.xferBaseV`** gives the record at the base `(y, σy)`.

No named premise. New file.
-/
import Fl4Proofs.P3.XTopJointXferG
import Fl4Proofs.P3.VmCnodeVtx
import Fl4Proofs.P3.P3JSendFootBase
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical

noncomputable section

theorem vkeyF_fullF (a b : capability.Cap) : vkeyF ((fullF a b).getD a) = vkeyF a := by
  cases a with
  | Untyped p1 b1 f1 d1 =>
    cases b with
    | Untyped p2 b2 f2 d2 => unfold fullF; dsimp only; split <;> rfl
    | _ => rfl
  | _ => cases b <;> rfl

/-- **`CnVtx` of one cap insert** (identity relabelling). -/
theorem cnVtx_ins {th : TypedHeap} {m m' : U64 → U64} {x d : U64} {cv c' : capability.Cap}
    (hx : IsSlot th x) (hd : IsSlot th d) (hxd : x ≠ d) (hxv : capV m x = cv) (hdv : capV m d = .Null)
    (hdc : capV m' d = c') (hxc : capV m' x = (fullF cv c').getD cv)
    (hoth : ∀ z, IsSlot th z → z ≠ x → z ≠ d → capV m' z = capV m z) (hvt : VtOK cv c') : CnVtx th m m' := by
  refine ⟨fun y => y, fun y hy => hy, fun y y' _ _ h => h, fun y hy => ⟨y, hy, rfl⟩, fun z hz => ?_⟩
  by_cases ed : z = d
  · subst ed
    refine Or.inr ⟨hdv, x, hx, ?_⟩
    rw [hdc, hxv]
    exact hvt
  · by_cases ex : z = x
    · subst ex
      refine Or.inl ?_
      show vkeyF (capV m' z) = vkeyF (capV m z)
      rw [hxc, hxv]; exact vkeyF_fullF _ _
    · refine Or.inl ?_
      show vkeyF (capV m' z) = vkeyF (capV m z)
      rw [hoth z hz ex ed]

/-- **`EptSlotStep` from the TCBs' own `SLOT_EPT` slots kept** (as `VmEptState.cnStep`). -/
theorem eptSlotStep_of_tcb {th : TypedHeap} {m m' : U64 → U64}
    (hT : ∀ t, th t = some .tcb → capAt m' (slotOf t 5) = capAt m (slotOf t 5)) : EptSlotStep th th m m' := by
  intro t ht
  refine Or.inr (Or.inr ⟨ht, ?_⟩)
  have hc5 : cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 5) = slotOf t 5 := by
    show slotAddr t.bv (Fl4Spec.ofBl _) = _
    rw [slotAddr_ofBl, tcbCnodeIndex_blVal 5 (by decide)]
  have h5 := hT t ht
  rw [capAt_capV, capAt_capV] at h5
  rw [hc5]; exact eq_of_ok_eq h5

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- **The record at the base of a send's transfer** (module docstring). -/
theorem VmEptState.xferBaseV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {y : S} {σy : Fl4Spec.State Unit} {G' : MdbGhost}
    (Jy : JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac Lst D y a σy)
    (hB : XferBase (L := L) Z s y σ σy G') (hcn : Ipc.CnK σ σy) :
    VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac Lst D y a σy := by
  rcases hB with ⟨rfl, rfl, rfl⟩ | ⟨hmS, hw, hT, cv, c', x, d, hx, hd, hxd, hxv, hdv, hdc, hxc, hoth, hvt⟩
  · exact J
  · exact J.ofCn Jy hw (cnVtx_ins hx hd hxd hxv hdv hdc hxc hoth hvt) hmS
      (eptSlotStep_of_tcb fun t ht => hT 5 (by decide) t ht) hcn

end

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64} {Lst : U64 → List U64}


end

end

end Fl4Proofs.P3

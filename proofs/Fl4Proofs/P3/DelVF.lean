/-
P3 (line mmuAD, gen 42b49): **the generic deletion loop at `finaliseCapVF`**. P3/DelSpec's `recDelFG Fn` (l4v's
`rec_del` equations over a spec finaliser `Fn`) at Ext/VirtKernelF's `finaliseCapVF` is `recDelFVF`, and `capDeleteG
finaliseCapVF` is `capDeleteVF` (`recDelFG_vf`, `recDelG_vf`, `capDeleteG_vf`, all `rfl`); `finaliseCapVF` is
`finaliseCap` on every cap the loop finalises itself (`finAgree_vf`: not `FinObjKind`). So P3/DelFull's
`delete_fullWRZG` at `finaliseCapVF` is FL4's `delete(slot, true)` against `capDeleteVF` (**`delete_fullVF`**), from a
`DelHypsWRZG finaliseCapVF` bundle (its object-cap field `FinObjHypWRcZG finaliseCapVF`; gens 42b50–42b51 build it at
`VmEptState`). No named premise. (gen 42b62) `capRevokeG capDeleteVF` is `capRevokeVF` (`capRevokeG_vf`, `rfl`).
-/
import Fl4Proofs.P3.DelFull
import Fl4Spec.Ext.VirtKernelF
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical

noncomputable section

theorem recDelFG_vf : recDelFG Fl4Spec.finaliseCapVF = Fl4Spec.recDelFVF (Z := Unit) := rfl

theorem recDelG_vf : recDelG Fl4Spec.finaliseCapVF = Fl4Spec.recDelVF (Z := Unit) := rfl

theorem capDeleteG_vf : capDeleteG Fl4Spec.finaliseCapVF = Fl4Spec.capDeleteVF (Z := Unit) := rfl

theorem capRevokeG_vf : capRevokeG Fl4Spec.capDeleteVF = Fl4Spec.capRevokeVF (Z := Unit) := rfl

/-- `finaliseCapVF` is `finaliseCap` off the object caps. -/
theorem finAgree_vf : FinAgree Fl4Spec.finaliseCapVF := by
  intro c hc
  cases c <;> simp [FinObjKind] at hc <;> first | rfl | (funext b; rfl)

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

/-- **`delete(slot, true)` refines `capDeleteVF`** (`delete_fullWRZG` at `finaliseCapVF`). -/
theorem delete_fullVF [Fl4Proofs.P1.PlainStore st] (W Wx Wp : S → A → Fl4Spec.State Unit → MdbGhost → Prop)
    (Rd Rz : S → A → Fl4Spec.State Unit → MdbGhost → U64 → Prop) (th : TypedHeap) (hP : Placed th)
    (hF : FinalHyp (L := L) th) (hH : DelHypsWRZG (L := L) arI Fl4Spec.finaliseCapVF W Wx Wp Rd Rz th)
    (K : Nat) (hK : ∀ p r, th p = some (.cnode r) → 2 ^ r ≤ K) (hK6 : 6 ≤ K)
    (sl : Fl4Spec.CslotPtr) (hA : AbsSlot th sl) (s : S) (a : A) (σ : Fl4Spec.State Unit) (G : MdbGhost)
    (hDS : DState (L := L) th s σ G) (hWs : W s a σ G) (hxn : capV (L.mem s) (cslotAddr sl) ≠ .Null)
    (hbound : psiD (L.mem s) G + 2 * K + 2 < 2 ^ 64 - 1) :
    cdt.delete st arI s a (cslotAddr sl) true ⦃ r => ∃ σ' G', DState (L := L) th r.2.1 σ' G' ∧
      psiD (L.mem r.2.1) G' ≤ psiD (L.mem s) G ∧ (nnS G').card ≤ (nnS G).card ∧
      MdbStep (L.mem s) G (L.mem r.2.1) G' ∧
      ((r.1 = .Ok () ∧ (.ok (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1 ∧
          psiD (L.mem r.2.1) G' < psiD (L.mem s) G ∧ capV (L.mem r.2.1) (cslotAddr sl) = .Null ∧
          ∀ y, IsSlot th y → y ≠ cslotAddr sl → ChgZ (L.mem s) (L.mem r.2.1) y) ∨
        (r.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((Fl4Spec.capDeleteVF (Z := Unit) sl).run σ).1)) ∧
      WPost W Wp r.1 r.2.1 r.2.2 σ' G' ⦄ :=
  delete_fullWRZG arI Fl4Spec.finaliseCapVF W Wx Wp Rd Rz th hP hF hH K hK hK6 sl hA s a σ G hDS hWs hxn hbound

end

end

end Fl4Proofs.P3

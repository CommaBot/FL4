/-
P3 (line mmuAD, Wave 3 step (c), VG arms): **SetEPTRoot's call-site facts from the concrete state** (the Architect's
standing ruling: "`(t,5)` is null or a level-0 EPT cap" is derived from `EptSlotOK` at the call site, an internal
hypothesis of `sg_/vg_fl4PerformInvocationVF`, not a premise). `VmEptState.nullOrEpt0`: from `EptCore.eslot` and the
slot-cap relation (`StateRel.abs_cap`), the spec's slot 5 of a TCB holds null or a level-0 EPT cap.
`srcNe_of_cnode`: a CNode slot is not a TCB's slot 5 (`cnode_slot_ne_tcb`). No named premise.
-/
import Fl4Proofs.P3.EptSetRoot
import Fl4Proofs.P3.VmFinArmVgC
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P1

/-- **A TCB's spec slot 5 holds null or a level-0 EPT cap** at `VmEptState` (from `EptCore.eslot`). -/
theorem VmEptState.nullOrEpt0 (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64}
    (ht : Z.th t = some .tcb) : SInvU.NullOrEpt0 σ (t.bv, Fl4Spec.tcbCnodeIndex 5) := by
  have hR := J.1.1.xtop.rel.2.1.1
  have hAd : AbsSlot Z.th (t.bv, Fl4Spec.tcbCnodeIndex 5) := ⟨t, rfl, Or.inr ⟨ht, 5, by decide, rfl⟩⟩
  obtain ⟨c0, a0, hc0, hca, hg⟩ := hR.abs_cap hAd
  have hcap : SInvU.capAt σ (t.bv, Fl4Spec.tcbCnodeIndex 5) = some a0 :=
    (SInvU.getCap_capAt (x := (a0, σ)) (by rw [hg]; exact Set.mem_singleton _)).2
  rw [hca.abs] at hcap
  rcases J.2.eslot t ht with h0 | ⟨p, a', v', h0⟩
  · rw [capAt_capV, h0] at hc0
    obtain rfl := eq_of_ok_eq hc0
    exact Or.inl hcap
  · rw [capAt_capV, h0] at hc0
    obtain rfl := eq_of_ok_eq hc0
    exact Or.inr ⟨_, _, hcap⟩

end

/-- **A CNode slot is no TCB's slot 5** (SetEPTRoot's `srcNe`). -/
theorem srcNe_of_cnode {th : TypedHeap} (hP : Placed th) {ps t : U64} {rs : Nat} (hps : th ps = some (.cnode rs))
    {idxs : List Bool} (hls : idxs.length = rs) (ht : th t = some .tcb) :
    ((ps.bv, idxs) : Fl4Spec.CslotPtr) ≠ (t.bv, Fl4Spec.tcbCnodeIndex 5) :=
  fun e => cnode_slot_ne_tcb hP hps hls ht 5 (by decide) (by rw [e])

end Fl4Proofs.P3

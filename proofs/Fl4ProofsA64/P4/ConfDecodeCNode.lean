/-
P4 (DESIGN.md §9), confidentiality **C4 decode, the CNode invocations** (l4v `decode_cnode_invocation_reads_respects`): `decodeCnodeInvocation label args cap excaps`
(revoke, delete, copy/mint/move/mutate, rotate, cancelBadgedSends) behaves identically in two `ReadsEquiv`-related states: `NdSimE`.

Every slot it reads or walks is a slot of a subject object: the target slot (`lookupTargetSlot` from the invoked CNode cap, a subject CNode by `hcap`), the
source and pivot slots (`lookupSourceSlot` / `lookupPivotSlot` from the extra caps, subject CNodes by `hex`: caps read from subject slots, `cnodeCap_owned`),
so `getCap` agrees (`getCap_sim`); `deriveCap` is `deriveCap_sim` (its `ensureNoChildren` reads the CDT children of an owned slot: owned). Both states are
`PasRefined` (as `ensureNoChildren_sim`).

Premises: the invoked cap and the extra caps are the same in both runs (arguments of the call, read from the subject's own slots). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

theorem decodeCnodeInvocation_sim (aag : PASA L) (l : L) {s s' : State Unit} (hp : PasRefined aag s) (hp' : PasRefined aag s')
    (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (label : Data) (args : List Data) {cap : Cap} {excaps : List Cap}
    (hcap : ∀ o r g, cap = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState s ptr = some c) :
    NdSimE (decodeCnodeInvocation label args cap excaps : SEMonad Unit CnodeInvocation) s s' := by
  have hroot : ∀ c ∈ excaps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro c hc o r g hcg
    obtain ⟨ptr, hown, hcs⟩ := hex c hc
    subst hcg
    exact hp.cnodeCap_owned hown hcs
  have own : ∀ {isSource : Bool} {croot : Cap} {ptr : CapRef} {depth : Nat} {slot : CslotPtr},
      (∀ o r g, croot = .cnodeCap o r g → aag.objAbs o = aag.subject) →
      (Except.ok slot, s) ∈ ((lookupSlotForCnodeOp isSource croot ptr depth : SEMonad Unit CslotPtr) s).1 →
      aag.objAbs slot.1 = aag.subject := fun hc h => (lookupSlotForCnodeOp_owned' hp hc h).2
  unfold decodeCnodeInvocation
  refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun index _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun bits _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun args _ => ?_)
  refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hcap _ _) (fun destSlot hd => ?_)
  have hdest := own hcap hd
  refine NdSimE.ite (fun hbig => ?_) (fun _ => NdSimE.ite (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.ite
    (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.ite (fun _ => ?_) (fun _ => NdSimE.ite (fun hrot => ?_)
    (fun _ => NdSimE.throwError _ s s')))))
  · -- copy / mint / move / mutate
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun srcRootCap hrc => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hrc)).1
    refine NdSimE.bind (ensureEmpty_sim aag l hI hA hdest) (fun _ _ => ?_)
    have hsr := hroot _ (the_getElem_mem excaps 0 (by have := hbig.2.1; omega))
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA true hsr _ _) (fun srcSlot hs => ?_)
    have hsrc := own hsr hs
    refine NdSimE.bind (NdSimE.liftE (getCap_sim aag l hI hA hsrc)) (fun srcCap _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind ?_ (fun a _ => ?_)
    · generalize genInvocationType label = ty
      generalize List.drop 2 (List.drop 2 args) = al
      rcases al with _ | ⟨w1, _ | ⟨w2, rest⟩⟩ <;> cases ty <;> (try dsimp only) <;>
        first
        | exact NdSimE.returnOk _ s s'
        | exact NdSimE.throwError _ s s'
        | exact NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => NdSimE.returnOk _ s s')
    · obtain ⟨rights, capData, isMove⟩ := a
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun srcCap' _ => ?_)
      refine NdSimE.bind ?_ (fun newCap _ => ?_)
      · by_cases hm : isMove = true
        · simp only [hm, if_true]; exact NdSimE.returnOk _ s s'
        · simp only [hm]; exact deriveCap_sim aag l hp hp' hI hsrc _
      · exact NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s')
  · exact NdSimE.bind (NdSimE.liftE (getCap_sim aag l hI hA hdest)) (fun c _ =>
      NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => NdSimE.returnOk _ s s'))
  · -- rotate
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun pivRoot hpr => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun srcRoot hsr' => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hpr)).1
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hsr')).1
    have hs1 := hroot _ (the_getElem_mem excaps 1 (by have := hrot.2.2; omega))
    have hp0 := hroot _ (the_getElem_mem excaps 0 (by have := hrot.2.2; omega))
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA true hs1 _ _) (fun srcSlot hs => ?_)
    have hsrc := own hs1 hs
    refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA true hp0 _ _) (fun pivSlot hv => ?_)
    have hpiv := own hp0 hv
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.unlessE fun _ => ensureEmpty_sim aag l hI hA hdest) (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (getCap_sim aag l hI hA hsrc)) (fun srcCap _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.liftE (getCap_sim aag l hI hA hpiv)) (fun pivCap _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    exact NdSimE.returnOk _ s s'

end

end Fl4ProofsA64.P4

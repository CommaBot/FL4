/-
P4 (DESIGN.md §9), confidentiality **C4 decode, untyped retype** (l4v `decode_untyped_invocation_reads_respects`): `decodeUntypedInvocation label args slot cap excaps`
behaves identically in two `ReadsEquiv`-related states (`NdSimE`).

It reads: the destination CNode (`lookupTargetSlot` from the root cap, a subject CNode by `hex`; `getCap` of the node slot, which holds a CNode cap of the
subject's: `cnodeCap_owned`), the emptiness of every destination slot (`ensureEmpty` over slots of that CNode: owned), and whether the untyped's own slot has
CDT children (`ensureNoChildren slot`, `slot` owned: `hslot`). Everything else is arithmetic on the arguments and the untyped cap. The `isCnodeCap` check
makes the destination CNode the subject's before any slot is read.

Premises: `hslot` (the untyped cap sits in a subject slot), `hex` (extra caps read from subject slots). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfDecodeBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

section
variable {S ε α β : Type}

theorem NdSimE.mapMEx {f : α → NonDetE S ε β} {s s' : S} :
    ∀ (l : List α), (∀ a ∈ l, NdSimE (f a) s s') → NdSimE (NonDetE.mapMEx f l) s s'
  | [], _ => by unfold NonDetE.mapMEx; exact NdSimE.returnOk _ s s'
  | a :: rest, h => by
    unfold NonDetE.mapMEx
    exact NdSimE.bind (h a (by simp)) (fun _ _ => NdSimE.mapMEx rest (fun x hx => h x (by simp [hx])))

end

variable {L : Type}

theorem dataToObjType_sim {s s' : State Unit} (t : Data) : NdSimE (dataToObjType t : SEMonad Unit ApiObjectType) s s' := by
  unfold dataToObjType
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  repeat' (first
    | exact NdSimE.returnOk _ s s'
    | exact NdSimE.throwError _ s s'
    | refine NdSimE.ite (fun _ => ?_) (fun _ => ?_)
    | split)

/-- A node cap is a subject CNode's: either the root cap, or a cap read from an owned slot. -/
theorem nodeCap_owned (aag : PASA L) {s : State Unit} (hp : PasRefined aag s) {rootCap nodeCap : Cap} {idx : CapRef} {depth : Nat}
    (hroot : ∀ o r g, rootCap = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hm : (Except.ok nodeCap, s) ∈ ((ExceptT.run (if depth = 0 then NonDetE.returnOk rootCap else (do
        let nodeSlot ← lookupTargetSlot rootCap idx depth
        NonDetE.liftE <| getCap nodeSlot : SEMonad Unit Cap)) : NonDet (State Unit) _) s).1) :
    ∀ o r g, nodeCap = .cnodeCap o r g → aag.objAbs o = aag.subject := by
  intro o r g hn
  by_cases hd : depth = 0
  · rw [if_pos hd] at hm
    have := Except.ok.inj (Prod.mk.inj (returnOkE_mem hm)).1
    subst this
    exact hroot o r g hn
  · rw [if_neg hd] at hm
    rcases bindE_mem hm with ⟨slot, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
    · obtain ⟨hs1, hown⟩ := lookupSlotForCnodeOp_owned' hp hroot h1
      subst hs1
      obtain ⟨c, s2, h3, e3⟩ := liftE_mem h2
      obtain ⟨hcs, rfl⟩ := getCap_memC h3
      have e4 : nodeCap = c := Except.ok.inj (Prod.mk.inj e3).1
      subst e4
      subst hn
      exact hp.cnodeCap_owned hown hcs
    · simp at h2

theorem decodeUntypedInvocation_sim (aag : PASA L) (l : L) {s s' : State Unit} (hp : PasRefined aag s) (hp' : PasRefined aag s')
    (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (label : Data) (args : List Data) {slot : CslotPtr} {cap : Cap}
    {excaps : List Cap} (hslot : aag.objAbs slot.1 = aag.subject)
    (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState s ptr = some c) :
    NdSimE (decodeUntypedInvocation label args slot cap excaps : SEMonad Unit UntypedInvocation) s s' := by
  have hroot : ∀ c ∈ excaps, ∀ o r g, c = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro c hc o r g hcg
    obtain ⟨ptr, hown, hcs⟩ := hex c hc
    subst hcg
    exact hp.cnodeCap_owned hown hcs
  unfold decodeUntypedInvocation
  refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ hm => ?_)
  have hl := (whenE_throw_ok hm).1
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun rootCap hrc => ?_)
  have hrc' : rootCap = the excaps[0]? := Except.ok.inj (Prod.mk.inj (returnOkE_mem hrc)).1
  have hrm : rootCap ∈ excaps := by
    rw [hrc']; exact the_getElem_mem excaps 0 (by omega)
  have hroot' := hroot rootCap hrm
  refine NdSimE.bind (dataToObjType_sim _) (fun newType _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.unlessE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
  refine NdSimE.bind (NdSimE.returnOk _ s s') (fun nodeDepth _ => ?_)
  refine NdSimE.bind ?_ (fun nodeCap hnc => ?_)
  · by_cases hd : nodeDepth = 0
    · rw [if_pos hd]; exact NdSimE.returnOk _ s s'
    · rw [if_neg hd]
      refine NdSimE.bind (lookupSlotForCnodeOp_sim aag l hp hI hA false hroot' _ _) (fun ns hns => ?_)
      exact NdSimE.liftE (getCap_sim aag l hI hA (lookupSlotForCnodeOp_owned' hp hroot' hns).2)
  · have hco := nodeCap_owned aag hp hroot' hnc
    refine NdSimE.bind (NdSimE.ite (P := isCnodeCap nodeCap) (fun _ => NdSimE.returnOk _ s s') (fun _ => NdSimE.throwError _ s s')) (fun _ hm => ?_)
    have hcn : isCnodeCap nodeCap := by
      by_contra hc
      rw [if_neg hc] at hm
      have := throwE_mem hm
      simp at this
    have horef : aag.objAbs (objRefOf nodeCap) = aag.subject := by
      cases nodeCap <;> simp [isCnodeCap] at hcn
      rename_i o r g
      exact hco o r g rfl
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun oref hor => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hor)).1
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
    refine NdSimE.bind (NdSimE.returnOk _ s s') (fun slots hsl => ?_)
    obtain rfl := Except.ok.inj (Prod.mk.inj (returnOkE_mem hsl)).1
    refine NdSimE.bind (NdSimE.mapMEx _ (fun sl hsl' => ?_)) (fun _ _ => ?_)
    · obtain ⟨cref, -, rfl⟩ := List.mem_map.1 hsl'
      exact ensureEmpty_sim aag l hI hA horef
    · refine NdSimE.bind (NdSimE.liftE (NdSim.catch ?_ (fun _ _ => NdSim.pure _ s s'))) (fun _ _ => ?_)
      · exact NdSimE.bind (ensureNoChildren_sim aag l hp hp' hI hslot) (fun _ _ => NdSimE.returnOk _ s s')
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
      refine NdSimE.bind (NdSimE.returnOk _ s s') (fun _ _ => ?_)
      refine NdSimE.bind ?_ (fun r _ => ?_)
      · split
        · exact NdSimE.returnOk _ s s'
        · exact NdSimE.liftE (NdSim.fail s s')
      · obtain ⟨ptr, isDevice⟩ := r
        refine NdSimE.bind (NdSimE.whenE fun _ => NdSimE.throwError _ s s') (fun _ _ => ?_)
        exact NdSimE.returnOk _ s s'

end

end Fl4ProofsA64.P4

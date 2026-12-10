/-
P4 (DESIGN.md §9), confidentiality **C6-4c2: the decode → perform bridge of the untyped retype arm** (`ConfDecodeUntyped` into `ConfInvTopFull2`).

`utOk_of_decode`: a successful `decodeUntypedInvocation` yields `UtOk` of the decoded invocation: the source slot is the held untyped cap's (a subject slot), and every destination slot lies in the destination CNode,
which is a subject CNode (the root cap's, or read from an owned slot by `lookupTargetSlot`), so each destination is observed and carries the source's label. `topPre3_untyped` assembles the arm precondition
`TopPre3` of a covered retype from the decode, `PasRefined` and `K`. The remaining premises are the ones of `decodeUntypedInvocation_sim`: the untyped cap sits in a subject slot, the extra caps are read from subject slots. No new premise.
-/
import Fl4ProofsA64.P4.ConfInvTopFull2
import Fl4ProofsA64.P4.ConfDecodeUntyped
import Fl4ProofsA64.P4.AcDecodeS2c

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

theorem dataToObjType_st {t : Data} {σ : State DetExt} {nt : ApiObjectType} {s' : State DetExt}
    (h : (Except.ok nt, s') ∈ ((dataToObjType t : SEMonad DetExt ApiObjectType) σ).1) : s' = σ := by
  unfold dataToObjType at h
  obtain ⟨n, s1, h1, h⟩ := bindE_ok h
  obtain ⟨hn, e1⟩ := returnOkE_ok h1
  obtain rfl : σ = s1 := e1.symm
  subst hn
  split_ifs at h <;> first | exact (returnOkE_ok h).2 | (exfalso; have := throwE_mem h; simp at this) | skip
  all_goals (rcases ho : archDataToObjType (dataToNat t - 7) with _ | tp <;> simp only [ho] at h <;>
    first | exact (returnOkE_ok h).2 | (exfalso; have := throwE_mem h; simp at this))

theorem unlessE_ok' {ε β : Type} {σ : State DetExt} {c : Prop} [Decidable c] {e : ε} {f : Unit → NonDetE (State DetExt) ε β} {b : β} {s' : State DetExt}
    (h : (Except.ok b, s') ∈ ((NonDetE.unlessE c (NonDetE.throwError e) >>= f : NonDetE (State DetExt) ε β) σ).1) : (Except.ok b, s') ∈ ((f ()) σ).1 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e', s1, h1, h2⟩
  · unfold NonDetE.unlessE at h1
    by_cases hc : c
    · rw [if_pos hc] at h1
      obtain ⟨-, rfl⟩ := returnOkE_ok h1
      exact h2
    · rw [if_neg hc] at h1
      exact absurd (throwE_mem h1) (by simp)
  · unfold NonDetE.unlessE at h1
    by_cases hc : c
    · rw [if_pos hc] at h1
      exact absurd (returnOkE_mem h1) (by simp)
    · simp at h2

/-- The destination node of a retype is a subject CNode, and the look-up leaves the state alone. -/
theorem nodeCap_st (aag : PASA L) {σ : State DetExt} (hp : PasRefined aag σ) {rootCap nodeCap : Cap} {idx : CapRef} {depth : Nat} {s1 : State DetExt}
    (hroot : ∀ o r g, rootCap = .cnodeCap o r g → aag.objAbs o = aag.subject)
    (hm : (Except.ok nodeCap, s1) ∈ (((if depth = 0 then NonDetE.returnOk rootCap else (do
        let nodeSlot ← lookupTargetSlot rootCap idx depth
        NonDetE.liftE <| getCap nodeSlot : SEMonad DetExt Cap)) : SEMonad DetExt Cap) σ).1) :
    s1 = σ ∧ ∀ o r g, nodeCap = .cnodeCap o r g → aag.objAbs o = aag.subject := by
  by_cases hd : depth = 0
  · rw [if_pos hd] at hm
    obtain ⟨e, es⟩ := returnOkE_ok hm
    subst e
    exact ⟨es, hroot⟩
  · rw [if_neg hd] at hm
    rcases bindE_mem hm with ⟨slot, s2, h1, h2⟩ | ⟨e, s2, h1, h2⟩
    · obtain ⟨hs2, hown⟩ := lookupSlotForCnodeOp_owned' hp hroot h1
      subst hs2
      obtain ⟨c, s3, h3, e3⟩ := liftE_mem h2
      obtain ⟨hcs, rfl⟩ := getCap_memC h3
      obtain ⟨e4, e5⟩ := Prod.mk.inj e3
      obtain rfl := Except.ok.inj e4
      refine ⟨e5, fun o r g hn => ?_⟩
      subst hn
      exact hp.cnodeCap_owned hown hcs
    · simp at h2

theorem objRef_owned {aag : PASA L} {nc : Cap} (hc : isCnodeCap nc) (hco : ∀ o r g, nc = .cnodeCap o r g → aag.objAbs o = aag.subject) :
    aag.objAbs (objRefOf nc) = aag.subject := by
  cases nc with
  | cnodeCap o r g => exact hco o r g rfl
  | _ => simp [isCnodeCap] at hc

set_option maxHeartbeats 800000 in
/-- **A decoded retype satisfies `UtOk`.** -/
theorem utOk_of_decode (aag : PASA L) {σ : State DetExt} (hp : PasRefined aag σ) {label : Data} {args : List Data} {slot : CslotPtr} {cap : Cap} {excaps : List Cap}
    (hslot : aag.objAbs slot.1 = aag.subject) (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c)
    {i : UntypedInvocation} {s' : State DetExt}
    (h : (Except.ok i, s') ∈ ((decodeUntypedInvocation label args slot cap excaps : SEMonad DetExt UntypedInvocation) σ).1) : UtOk aag i := by
  unfold decodeUntypedInvocation at h
  have h := unlessE_ok' h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨hz, h⟩ := bindE_when h
  have h := bindE_ret h
  obtain ⟨nt, s2, h2, h⟩ := bindE_ok h
  obtain rfl : σ = s2 := (dataToObjType_st h2).symm
  have h := bindE_ret h
  have h := bindE_ret h
  have h := unlessE_ok' h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  obtain ⟨-, h⟩ := bindE_when h
  have h := bindE_ret h
  have h := bindE_ret h
  have hroot : ∀ o r g, the excaps[0]? = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro o r g hcg
    obtain ⟨ptr, hown, hcs⟩ := hex _ (the_getElem_mem excaps 0 (by omega))
    rw [hcg] at hcs
    exact hp.cnodeCap_owned hown hcs
  obtain ⟨nc, s3, h3, h⟩ := bindE_ok h
  obtain ⟨hs3, hco⟩ := nodeCap_st aag hp hroot h3
  obtain rfl : σ = s3 := hs3.symm
  dsimp only at h
  by_cases hc : isCnodeCap nc
  · rw [if_pos hc] at h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    obtain ⟨-, h⟩ := bindE_when h
    obtain ⟨-, h⟩ := bindE_when h
    obtain ⟨-, h⟩ := bindE_when h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have horef := objRef_owned hc hco
    obtain ⟨_, _, _, h⟩ := bindE_ok h
    obtain ⟨_, _, _, h⟩ := bindE_ok h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    have h := bindE_ret h
    obtain ⟨-, h⟩ := bindE_when h
    have h := bindE_ret h
    cases cap <;> try (exfalso; obtain ⟨_, _, h1, _⟩ := bindE_ok h; obtain ⟨_, _, h2, _⟩ := liftE_mem h1; simp [NonDet.fail] at h2; done)
    have h := bindE_ret h
    obtain ⟨_, s1, h1, h⟩ := bindE_ok h
    unfold NonDetE.whenE at h1
    split at h1
    · exact absurd (throwE_mem h1) (by simp)
    obtain ⟨hi, -⟩ := returnOkE_ok h
    subst hi
    refine ⟨canRead_subject hslot, fun d hd => ?_⟩
    obtain ⟨cref, -, rfl⟩ := List.mem_map.1 hd
    exact ⟨canRead_subject horef, by rw [hslot, horef]⟩
  · rw [if_neg hc] at h
    thr h

/-- **The untyped arm precondition from the decode**: `TopPre3` of a decoded untyped invocation, from `PasRefined`, `K` and `hW` (the uncovered retypes). -/
theorem topPre3_untyped (aag : PASA L) {K : State DetExt → Prop} {W : Invocation → State DetExt → Prop} {block call canDonate : Bool} {σ : State DetExt}
    (hp : PasRefined aag σ) (hK : K σ) {label : Data} {args : List Data} {slot : CslotPtr} {cap : Cap} {excaps : List Cap}
    (hslot : aag.objAbs slot.1 = aag.subject) (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c)
    {i : UntypedInvocation} {s' : State DetExt}
    (h : (Except.ok i, s') ∈ ((decodeUntypedInvocation label args slot cap excaps : SEMonad DetExt UntypedInvocation) σ).1)
    (hW : ¬ UtCov i → W (.invokeUntyped i) σ) : TopPre3 aag K W block call canDonate (.invokeUntyped i) σ :=
  ⟨fun _ => ⟨utOk_of_decode aag hp hslot hex h, hp, hK⟩, hW⟩

end

end Fl4ProofsA64.P4

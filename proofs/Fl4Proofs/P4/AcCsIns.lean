/-
P4 (DESIGN.md §9), S2a, AArch64: **`capInsert` keeps `Integrity` and `PasRefined`** (l4v `cap_insert_integrity` /
`cap_insert_pas_refined`), with `setUntypedCapAsFull` and the CDT insertion step.

Authority premises (l4v `authorised_cnode_inv`): source and destination slots are in objects of the subject's label; the
cap inserted is authority-derived from the cap in the source slot. No other premises.
-/
import Fl4Proofs.P4.AcCsPrim

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem authDerived_freeIndex (g : Nat → Nat) (c : Cap) : AuthDerived (freeIndexUpdate g c) c := by
  cases c with
  | untypedCap d p b f =>
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun r r' h => (by cases h), fun a asid h => (by cases h), fun _ h => h, fun _ _ _ _ h => (by cases h), fun h => (by cases h)⟩
  | _ => exact AuthDerived.refl _

/-- **`setUntypedCapAsFull`** on a slot of the subject's objects. -/
theorem setUntypedCapAsFull_step {σ : State Z} {srcCap newCap : Cap} {src : CslotPtr} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hs : aag.objAbs src.1 = aag.subject) (hsrc : capsOfState σ src = some srcCap)
    (h : x ∈ ((setUntypedCapAsFull srcCap newCap src : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  obtain ⟨p, cr⟩ := src
  unfold setUntypedCapAsFull at h
  by_cases hc : isUntypedCap srcCap ∧ isUntypedCap newCap ∧ objRefOf srcCap = objRefOf newCap ∧
      capBitsUntyped srcCap = capBitsUntyped newCap
  · rw [if_pos hc] at h
    have hpol : CapPolicyOk aag σ p (maxFreeIndexUpdate srcCap) :=
      (CapPolicyOk.of_slot hp hsrc).of_derived (authDerived_freeIndex _ srcCap) (ReplyKeep.refl σ)
    obtain ⟨i, pr, rk, -, -, -⟩ := setCap_step hp hs hpol h
    exact ⟨i, pr, rk⟩
  · rw [if_neg hc] at h
    have : x = ((), σ) := h
    subst this
    exact ⟨Integrity.refl _ _, hp, ReplyKeep.refl _⟩

/-- The CDT step of `capInsert`: the destination slot gets the source as parent, or the source's parent. -/
theorem cdtInsert_step {σ : State Z} {src dest : CslotPtr} (b : Bool) {x : Unit × State Z} (hp : PasRefined aag σ)
    (hs : aag.objAbs src.1 = aag.subject) (hd : aag.objAbs dest.1 = aag.subject)
    (h : x ∈ ((updateCdt (fun cdt => Function.update cdt dest (if b = true then some src else cdt src)) :
      SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  refine updateCdt_step hp ?_ ?_ h
  · intro q hq
    by_cases hqd : q = dest
    · subst hqd; exact hd
    · exact absurd (by simp [Function.update_of_ne hqd]) hq
  · intro s s' hs'
    by_cases hqd : s' = dest
    · subst hqd
      simp only [Function.update_self] at hs'
      by_cases hb : b = true
      · rw [if_pos hb] at hs'
        have : s = src := (Option.some.inj hs').symm
        subst this
        exact CdtEdgeOk.owned hp hs hd
      · rw [if_neg hb] at hs'
        exact CdtEdgeOk.old hp hs' rfl (by rw [hs, hd])
    · simp only [Function.update_of_ne hqd] at hs'
      exact CdtEdgeOk.old hp hs' rfl rfl

/-- **`capInsert`** (module docstring). -/
theorem capInsert_step_gen {σ : State Z} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hs : aag.objAbs src.1 = aag.subject) (hd : aag.objAbs dest.1 = aag.subject)
    (hpolK : ∀ srcCap s5, capsOfState σ src = some srcCap → ReplyKeep σ s5 → CapPolicyOk aag s5 dest.1 newCap)
    (h : x ∈ ((capInsert newCap src dest : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨dp, dc⟩ := dest
  dsimp only at hd
  unfold capInsert at h
  obtain ⟨⟨srcCap, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hsrc, e1⟩ := getCap_memC hy1
  simp only at hsrc e1
  have e1' := e1.symm
  subst e1'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨oldCap, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨-, e3⟩ := getCap_memC hy3
  simp only at e3
  have e3' := e3.symm
  subst e3'
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 : y4 = ((), σ) := hy4.2
  subst e4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨I5, P5, R5⟩ := setUntypedCapAsFull_step hp hs hsrc hy5
  simp only at I5 P5 R5
  obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
  have hpol : CapPolicyOk aag s5 dp newCap := hpolK srcCap s5 hsrc R5
  obtain ⟨I6, P6, R6, -, -, -⟩ := setCap_step P5 hd hpol hy6
  simp only at I6 P6 R6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 := (show y7 = (s6.isOriginalCap, s6) from hy7)
  subst e7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  have e8 := pure_mem hy8
  subst e8
  obtain ⟨y9, hy9, h9⟩ := bind_mem h8
  have e9 := (show y9 = (s6.cdt src, s6) from hy9)
  subst e9
  obtain ⟨y10, hy10, h10⟩ := bind_mem h9
  have e10 := (show y10 = (s6.cdt (dp, dc), s6) from hy10)
  subst e10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  obtain ⟨I11, P11, R11⟩ := cdtInsert_step _ P6 hs hd hy11
  simp only at I11 P11 R11
  obtain ⟨⟨u12, s12⟩, hy12, h12⟩ := bind_mem h11
  obtain ⟨I12, P12, R12⟩ := doExtendedOp_step P11 hy12
  simp only at I12 P12 R12
  obtain ⟨I13, P13, -⟩ := setOriginal_step P12 hd h12
  exact ⟨Integrity.trans I5 (Integrity.trans I6 (Integrity.trans I11 (Integrity.trans I12 I13))), P13⟩

/-- **`capInsert`**, with the new cap derived from the source cap. -/
theorem capInsert_step {σ : State Z} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State Z}
    (hp : PasRefined aag σ) (hs : aag.objAbs src.1 = aag.subject) (hd : aag.objAbs dest.1 = aag.subject)
    (hder : ∀ srcCap, capsOfState σ src = some srcCap → AuthDerived newCap srcCap)
    (h : x ∈ ((capInsert newCap src dest : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 :=
  capInsert_step_gen hp hs hd (fun srcCap _ hsrc R5 =>
    ((CapPolicyOk.of_slot hp hsrc).of_derived (hder srcCap hsrc) R5).relabel (x := src.1) (x' := dest.1)
      (by rw [hd, hs])) h

end

end Fl4Proofs.P4

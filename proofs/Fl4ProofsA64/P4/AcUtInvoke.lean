/-
P4 (DESIGN.md §9), S2b, AArch64: **`fl4InvokeUntypedA64` keeps `Integrity` and `PasRefined`** on every outcome
(l4v `invoke_untyped_integrity` / `invoke_untyped_pas_refined`, the retype arm; FL4's `vcpu::init` included).

The decode's `authorised_untyped_inv` (S2b-decode) supplies: `srcSlot` is in an object of the subject's label and holds
`untypedCap isDevice base bits free0`; every destination slot is in a subject object; every new object's extent is
subject-labelled (`NewCapFacts`); `pas_cur_domain` (policy premise, l4v `pas_cur_domain`; derived at entry by `pasCurDomain_of_entry` from
`objAbs curThread = subject`), and, when the invocation resets, `UtGeom base bits` (derived: `UtValid.geom`) and
`3 ≤ resetChunkBits` (the platform constant [P] `ResetChunkBitsP`).
-/
import Fl4ProofsA64.P4.AcUtBody
import Fl4ProofsA64.P4.AcUtVcpu
import Fl4ProofsA64.P4.AcUtKeep2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The range of an Untyped cap in a slot of the subject's objects is subject-labelled (`untyped` edge + `PolicyWf.1`). -/
theorem untypedRegion_owned {σ : State Z} {p : ObjRef} {cref : CnodeIndex} {dev : Bool} {base : ObjRef} {sz fi : Nat}
    (hp : PasRefined aag σ) (hs : aag.objAbs p = aag.subject)
    (hcap : capsOfState σ (p, cref) = some (.untypedCap dev base sz fi)) :
    ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + 2 ^ sz → aag.objAbs x = aag.subject := by
  intro x h1 h2
  have hx : x ∈ untypedRange (Cap.untypedCap dev base sz fi) := ⟨h1, h2⟩
  have := hp.objs _ _ _ (.untyped (p, cref) _ x hcap hx)
  rw [hs] at this
  exact (hp.wf.1 _ this).symm

theorem whenReset_step {σ : State Z} {p : ObjRef} {cref : CnodeIndex} {reset : Bool} {dev : Bool} {base : ObjRef}
    {bits fi : Nat} {y1 : Except Unit Unit × State Z} (hp : PasRefined aag σ) (hs : aag.objAbs p = aag.subject)
    (hcap : capsOfState σ (p, cref) = some (.untypedCap dev base bits fi))
    (hg : reset = true → UtGeom base bits) (hcb : reset = true → 3 ≤ resetChunkBits)
    (h : y1 ∈ ((NonDetE.whenE (reset = true) (resetUntypedCap (p, cref)) : PMonad Z Unit) σ).1) :
    Integrity aag σ y1.2 ∧ PasRefined aag y1.2 ∧ ResetInv (p, cref) dev base bits σ.curDomain y1.2 := by
  have hK : ResetInv (p, cref) dev base bits σ.curDomain σ :=
    ⟨fun c hc => ⟨fi, by rw [hcap] at hc; exact (Option.some.inj hc).symm⟩, rfl⟩
  by_cases hr : reset = true
  · unfold NonDetE.whenE at h
    rw [if_pos hr] at h
    obtain ⟨I, P⟩ := resetUntypedCap_step hp hs hcap (hg hr) (hcb hr) h
    exact ⟨I, P, resetUntypedCap_inv hK ⟨fi, hcap⟩ h⟩
  · unfold NonDetE.whenE at h
    rw [if_neg hr] at h
    have := returnOkE_mem h
    subst this
    exact ⟨Integrity.refl _ _, hp, hK⟩

theorem invoke_step {σ : State Z} {p : ObjRef} {cref : CnodeIndex} {reset : Bool} {base retypeBase : ObjRef}
    {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool} {bits free0 : Nat}
    {y : Except Unit Unit × State Z} (hp : PasRefined aag σ) (hs : aag.objAbs p = aag.subject)
    (hcap : capsOfState σ (p, cref) = some (.untypedCap isDevice base bits free0))
    (hg : reset = true → UtGeom base bits) (hcb : reset = true → 3 ≤ resetChunkBits)
    (hdom : aag.subject ∈ aag.domainAbs σ.curDomain)
    (hown : ∀ k, k < slots.length →
      aag.objAbs (ptrAdd retypeBase (k * 2 ^ fl4ObjBitsApi newType objSz)) = aag.subject)
    (hslots : ∀ d ∈ slots, aag.objAbs d.1 = aag.subject)
    (hfacts : ∀ k, k < slots.length →
      NewCapFacts aag newType objSz isDevice (ptrAdd retypeBase (k * 2 ^ fl4ObjBitsApi newType objSz)))
    (h : y ∈ ((fl4InvokeUntyped (.retype (p, cref) reset base retypeBase newType objSz slots isDevice) : PMonad Z Unit)
      σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  have hrw : (fl4InvokeUntyped (.retype (p, cref) reset base retypeBase newType objSz slots isDevice) : PMonad Z Unit) =
      (NonDetE.whenE (reset = true) (resetUntypedCap (p, cref)) >>= fun _ =>
        NonDetE.liftE (untypedBody fl4ObjBitsApi (p, cref) base retypeBase newType objSz slots isDevice)) := rfl
  rw [hrw] at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨I1, P1, K1⟩ := whenReset_step hp hs hcap hg hcb h1
    obtain ⟨a', s', hm, e1⟩ := liftE_mem h2
    subst e1
    obtain ⟨I2, P2⟩ := untypedBody_step (σ := s1) P1 hs K1.1 (untypedRegion_owned hp hs hcap)
      (by rw [K1.2]; exact hdom) hown hslots hfacts hm
    exact ⟨Integrity.trans I1 I2, P2⟩
  · obtain ⟨I1, P1, -⟩ := whenReset_step hp hs hcap hg hcb h1
    subst h2
    exact ⟨I1, P1⟩

theorem fl4InvokeUntypedA64_step {σ : State Z} {p : ObjRef} {cref : CnodeIndex} {reset : Bool}
    {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool}
    {bits free0 : Nat} {y : Except Unit Unit × State Z} (hp : PasRefined aag σ) (hs : aag.objAbs p = aag.subject)
    (hcap : capsOfState σ (p, cref) = some (.untypedCap isDevice base bits free0))
    (hg : reset = true → UtGeom base bits) (hcb : reset = true → 3 ≤ resetChunkBits)
    (hdom : aag.subject ∈ aag.domainAbs σ.curDomain)
    (hown : ∀ k, k < slots.length →
      aag.objAbs (ptrAdd retypeBase (k * 2 ^ fl4ObjBitsApi newType objSz)) = aag.subject)
    (hslots : ∀ d ∈ slots, aag.objAbs d.1 = aag.subject)
    (hfacts : ∀ k, k < slots.length →
      NewCapFacts aag newType objSz isDevice (ptrAdd retypeBase (k * 2 ^ fl4ObjBitsApi newType objSz)))
    (h : y ∈ ((fl4InvokeUntypedA64 (.retype (p, cref) reset base retypeBase newType objSz slots isDevice) : PMonad Z Unit)
      σ).1) : Integrity aag σ y.2 ∧ PasRefined aag y.2 := by
  unfold fl4InvokeUntypedA64 at h
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · obtain ⟨I1, P1⟩ := invoke_step hp hs hcap hg hcb hdom hown hslots hfacts h1
    obtain ⟨a', s', hm, e1⟩ := liftE_mem h2
    subst e1
    by_cases hc : newType = .archObject .vcpuObj
    · unfold NonDet.when at hm
      rw [if_pos hc] at hm
      obtain ⟨I2, P2⟩ := vcpuInitLoop_step _ P1 (fun v hv => by
        unfold fl4RetypeAddrs at hv
        obtain ⟨k, hk, rfl⟩ := mem_retypeAddrs hv
        exact hown k hk) hm
      exact ⟨Integrity.trans I1 I2, P2⟩
    · unfold NonDet.when at hm
      rw [if_neg hc] at hm
      have : (a', s') = ((), s1) := hm
      have e2 := (Prod.mk.inj this).2
      subst e2
      exact ⟨I1, P1⟩
  · obtain ⟨I1, P1⟩ := invoke_step hp hs hcap hg hcb hdom hown hslots hfacts h1
    subst h2
    exact ⟨I1, P1⟩

end

end Fl4ProofsA64.P4

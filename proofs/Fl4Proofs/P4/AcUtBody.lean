/-
P4 (DESIGN.md §9), S2b, AArch64: **the retype body of `invokeUntypedWith`** (everything after the optional reset)
keeps `Integrity` and `PasRefined` (l4v `invoke_untyped_pas_refined` / `_integrity`, retype arm).

Premises (the decode's `authorised_untyped_inv`): the Untyped cap in `srcSlot` is `untypedCap isDevice base bits free0`
(only its free index changes); `srcSlot` and every destination slot are in objects of the subject's label; every new
object's extent is subject-labelled (`range_cover` + the Untyped cap's range, `NewCapFacts`); `pas_cur_domain`.
-/
import Fl4Proofs.P4.AcUtCreate
import Fl4Proofs.P4.AcUtMach
import Fl4Proofs.P4.AcUtKeep
import Fl4Proofs.P4.AcUtInit

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- The body `invokeUntypedWith` runs inside `liftE`, after the optional reset. -/
def untypedBody (bitsApi : ApiObjectType → Nat → Nat) (srcSlot : CslotPtr) (base retypeBase : ObjRef)
    (newType : ApiObjectType) (objSz : Nat) (slots : List CslotPtr) (isDevice : Bool) : SMonad Z Unit := do
  let cap ← getCap srcSlot
  let totalObjectSize ← pure (BitVec.ofNat 64 slots.length <<< bitsApi newType objSz)
  let freeRef ← pure (retypeBase + totalObjectSize)
  setCap (.untypedCap isDevice base (bitsOf cap) (unat (freeRef - base))) srcSlot
  let orefs ← retypeRegionWith bitsApi retypeBase slots.length objSz newType isDevice
  initArchObjects newType isDevice retypeBase slots.length objSz orefs
  NonDet.mapMx (createCap newType objSz srcSlot isDevice) (slots.zip orefs)

theorem untypedBody_step {bitsApi : ApiObjectType → Nat → Nat} {σ : State Z} {srcSlot : CslotPtr}
    {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool}
    {x : Unit × State Z} (hp : PasRefined aag σ) (hs : aag.objAbs srcSlot.1 = aag.subject)
    {bits : Nat} (hcap : CapOk srcSlot isDevice base bits σ)
    (hreg : ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + 2 ^ bits → aag.objAbs x = aag.subject)
    (hdom : aag.subject ∈ aag.domainAbs σ.curDomain)
    (hown : ∀ k, k < slots.length →
      aag.objAbs (ptrAdd retypeBase (k * 2 ^ bitsApi newType objSz)) = aag.subject)
    (hslots : ∀ d ∈ slots, aag.objAbs d.1 = aag.subject)
    (hfacts : ∀ k, k < slots.length →
      NewCapFacts aag newType objSz isDevice (ptrAdd retypeBase (k * 2 ^ bitsApi newType objSz)))
    (hal4 : newType = .archObject .pml4Obj → ∀ k, k < slots.length →
      (ptrAdd retypeBase (k * 2 ^ bitsApi newType objSz)).toNat % 4096 = 0)
    (h : x ∈ ((untypedBody bitsApi srcSlot base retypeBase newType objSz slots isDevice : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  obtain ⟨sp, sc⟩ := srcSlot
  dsimp only at hs
  unfold untypedBody at h
  obtain ⟨⟨c1, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hc1, e1⟩ := getCap_memC hy1
  simp only at hc1 e1
  have e1' := e1.symm
  subst e1'
  obtain ⟨f1, hc1'⟩ := hcap c1 hc1
  subst hc1'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := pure_mem hy3
  subst e3
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  have hpol : CapPolicyOk aag σ sp (.untypedCap isDevice base bits
      (unat (retypeBase + BitVec.ofNat 64 slots.length <<< bitsApi newType objSz - base))) :=
    CapPolicyOk.of_new hp hs (fun o ho => by simp [objRefsAc, objRefs] at ho)
      (fun o ho => by simp only [untypedRange, ptrRange, Set.mem_setOf_eq] at ho; exact hreg o ho.1 ho.2)
      (fun r r' rep t hc => by cases hc) (fun a hc => by cases hc) (by simp [capIrqsControlled])
      (fun r r' hc => by cases hc) (fun f l o hc => by cases hc)
  obtain ⟨I4, P4, R4, -, -, -⟩ := setCap_step hp hs hpol hy4
  simp only at I4 P4 R4
  have hd4 : s4.curDomain = σ.curDomain := by
    obtain ⟨ko, ko', -, -, e⟩ := setCap_mem hy4
    rw [(Prod.mk.inj e).2]
  obtain ⟨⟨orefs, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨I5, P5, hq5, hdef5, -, -, -⟩ := retypeRegionWith_step P4 hown (by rw [hd4]; exact hdom) hy5
  obtain ⟨e5, -, -⟩ := retypeRegionWith_mem hy5
  simp only at I5 P5 hq5 hdef5 e5
  obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
  obtain ⟨I6, P6, R6⟩ := initArchObjects_step P5 hq5
    (fun hty q hq => by
      rw [e5] at hq
      obtain ⟨k, hk, hqk⟩ := mem_retypeAddrs hq
      rw [hqk]; exact hal4 hty k hk)
    (fun hty q hq => by
      have := hdef5 (by rw [hty]; intro h; cases h) q hq
      rw [hty] at this
      exact ⟨_, by simpa [defaultObject, defaultArchObject] using this⟩) hy6
  simp only at I6 P6 R6
  obtain ⟨I7, P7, -⟩ := createCapLoop_step (aag := aag) (ty := newType) (bits := objSz) (ut := (sp, sc))
    (dev := isDevice) (slots.zip orefs) P6 hs
    (fun q hq => by
      obtain ⟨h1, h2⟩ := List.of_mem_zip hq
      have h2' := h2
      rw [e5] at h2'
      obtain ⟨k, hk, hqk⟩ := mem_retypeAddrs h2'
      rw [hqk]
      exact ⟨hslots _ h1, hown k hk, hfacts k hk⟩)
    (fun hty q hq rep t hk => by
      have h2 := (List.of_mem_zip hq).2
      have hne : newType ≠ .untyped := by rw [hty]; intro h; cases h
      have hk5 := R6 _ _ hk
      rw [hdef5 hne _ h2] at hk5
      subst hty
      simp only [defaultObject, Option.some.injEq, KernelObject.reply.injEq] at hk5
      subst hk5
      simp [defaultReply])
    h6
  exact ⟨Integrity.trans I4 (Integrity.trans I5 (Integrity.trans I6 I7)), P7⟩

end

end Fl4Proofs.P4

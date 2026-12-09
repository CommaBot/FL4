/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, `invokeUntypedWith` retype** (FL4's `fl4InvokeUntyped`, `obj_bits_api` a parameter;
a TCB is 4 KiB), closing the TCB exclusion of X-C3.

`xc4_retypeBody_rr` is `retypeBody_rr` with `retypeRegionWith bits` (copy of its proof: the size function enters only the new
addresses and the used space). `xc4_invokeUntypedWith_rr` is the whole `retype` arm with the optional reset, as `invokeUntyped_rr_any`
without the PML4 premises: the types here are non-architecture ones (`hna`), the TCB among them. Premises: those of `invokeUntyped_rr`
(`XugFar` in both runs when it resets, [S]). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfC4RetypeWithX1
import Fl4Proofs.P4.ConfUtTopAnyX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

def xc4_retypeBody (bits : ApiObjectType → Nat → Nat) (srcSlot : CslotPtr) (base retypeBase : ObjRef) (newType : ApiObjectType) (objSz : Nat) (slots : List CslotPtr)
    (isDevice : Bool) : SMonad DetExt Unit := do
  let cap ← getCap srcSlot
  let totalObjectSize ← pure (BitVec.ofNat 64 slots.length <<< bits newType objSz)
  let freeRef ← pure (retypeBase + totalObjectSize)
  setCap (.untypedCap isDevice base (bitsOf cap) (unat (freeRef - base))) srcSlot
  let orefs ← retypeRegionWith bits retypeBase slots.length objSz newType isDevice
  initArchObjects newType isDevice retypeBase slots.length objSz orefs
  NonDet.mapMx (createCap newType objSz srcSlot isDevice) (slots.zip orefs)


/-- **`invoke_untyped`'s retype, without the reset, respects the equivalence** (l4v `invoke_untyped_reads_respects`). -/
theorem xc4_retypeBody_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {bits : ApiObjectType → Nat → Nat} {srcSlot : CslotPtr} {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr}
    {isDevice : Bool} (hsrc : aag.canRead srcSlot.1)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs srcSlot.1 = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hna : ∀ a, newType ≠ .archObject a) {x y : Unit × State DetExt}
    (hx : x ∈ ((xc4_retypeBody bits srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((xc4_retypeBody bits srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold xc4_retypeBody at hx hy
  obtain ⟨⟨cap, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨capt, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨hc, hs1, ht1⟩ := getCap_pair hI hA hsrc h1 g1
  dsimp only at hc hs1 ht1
  subst hc
  obtain rfl : s = s1 := hs1.symm
  obtain rfl : t = t1 := ht1.symm
  obtain ⟨y2, hy2, hx2⟩ := bind_mem hx1
  obtain ⟨z2, hz2, hy2'⟩ := bind_mem hy1
  have e2 := pure_mem hy2
  have f2 := pure_mem hz2
  subst e2 f2
  obtain ⟨y3, hy3, hx3⟩ := bind_mem hx2
  obtain ⟨z3, hz3, hy3'⟩ := bind_mem hy2'
  have e3 := pure_mem hy3
  have f3 := pure_mem hz3
  subst e3 f3
  obtain ⟨⟨u4, s4⟩, hy4, hx4⟩ := bind_mem hx3
  obtain ⟨⟨v4, t4⟩, hz4, hy4'⟩ := bind_mem hy3'
  obtain ⟨hI4, hA4⟩ := xci_setCap hI hA hsrc hy4 hz4
  obtain ⟨⟨orefs, s5⟩, hy5, hx5⟩ := bind_mem hx4
  obtain ⟨⟨orefs', t5⟩, hz5, hy5'⟩ := bind_mem hy4'
  obtain ⟨ho, hr⟩ := xc4_retypeRegionWith_mem hy5
  obtain ⟨ho', hr'⟩ := xc4_retypeRegionWith_mem hz5
  dsimp only at ho ho' hr hr'
  have hcd : s4.curDomain = t4.curDomain := hI4.curDomain
  obtain ⟨hI5, hA5⟩ : ReadsEquivX aag s5 t5 ∧ AffectsEquivX aag l s5 t5 := by
    rcases hr with ⟨hu, e⟩ | ⟨hu, e⟩
    · rcases hr' with ⟨-, e'⟩ | ⟨hu', -⟩
      · rw [e, e']; exact ⟨hI4, hA4⟩
      · exact absurd hu hu'
    · rcases hr' with ⟨hu', -⟩ | ⟨-, e'⟩
      · exact absurd hu' hu
      · rw [e, e', ← hcd]
        exact rgSt_equiv hI4 hA4 (defaultObject_nonArch hna hu _ _ _) _
  obtain ⟨⟨u6, s6⟩, hy6, hx6⟩ := bind_mem hx5
  obtain ⟨⟨v6, t6⟩, hz6, hy6'⟩ := bind_mem hy5'
  rw [ho] at hy6 hx6
  rw [ho'] at hz6 hy6'
  have c4 := setCap_cdt' hy4
  have d4 := setCap_cdt' hz4
  have cs5 : CdtLab aag s5 := by
    rcases hr with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro a p hap <;>
      (have h' : s4.cdt a = some p := hap; rw [c4] at h'; exact cs a p h')
  have ct5 : CdtLab aag t5 := by
    rcases hr' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro a p hap <;>
      (have h' : t4.cdt a = some p := hap; rw [d4] at h'; exact ct a p h')
  dsimp only at hy6 hz6
  have ei := initArchObjects_nonArch hna isDevice retypeBase slots.length objSz _ hy6
  have ej := initArchObjects_nonArch hna isDevice retypeBase slots.length objSz _ hz6
  obtain rfl : s6 = s5 := (Prod.mk.inj ei).2
  obtain rfl : t6 = t5 := (Prod.mk.inj ej).2
  exact createCapLoop_rr _ hI5 hA5 cs5 ct5 (fun z hz => hdest z.1 (List.of_mem_zip hz).1) hx6 hy6'


theorem xc4_invokeUntypedWith_rr (bits : ApiObjectType → Nat → Nat) (aag : PASX L) (l : L) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} {cref : CnodeIndex} {reset : Bool} {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {isDevice : Bool} (hp : aag.canRead p) (hc : aag.canRead s.curSc)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs p = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hfar : reset = true → XugFar s (p, cref) ∧ XugFar t (p, cref)) (hna : ∀ a, newType ≠ .archObject a) :
    ERun aag l (invokeUntypedWith bits (.retype (p, cref) reset base retypeBase newType objSz slots isDevice) : PMonad DetExt Unit) s t := by
  unfold invokeUntypedWith
  refine err_bind (fun x hx y hy => ?_) (fun _ s1 t1 h1 g1 hI1 hA1 => ?_)
  · by_cases hr : reset = true
    · subst hr
      unfold NonDetE.whenE at hx hy
      rw [if_pos rfl] at hx hy
      exact resetUntypedCap_rr aag l hI hA hp hc x hx y hy
    · unfold NonDetE.whenE at hx hy
      rw [if_neg hr] at hx hy
      obtain rfl := returnOkE_mem hx
      obtain rfl := returnOkE_mem hy
      exact ⟨rfl, hI, hA⟩
  · have k1 : s1.cdt = s.cdt := KVE.whenE (K := fun σ : State DetExt => σ.cdt = s.cdt) _ (fun _ => resetUntypedCap_cdt _ _) s rfl _ h1
    have k2 : t1.cdt = t.cdt := KVE.whenE (K := fun σ : State DetExt => σ.cdt = t.cdt) _ (fun _ => resetUntypedCap_cdt _ _) t rfl _ g1
    have cs1 : CdtLab aag s1 := fun a q h => cs a q (by have h' : s1.cdt a = some q := h; rw [k1] at h'; exact h')
    have ct1 : CdtLab aag t1 := fun a q h => ct a q (by have h' : t1.cdt a = some q := h; rw [k2] at h'; exact h')
    exact liftE_rr (fun a ha b hb => ⟨rfl, xc4_retypeBody_rr hI1 hA1 hp hdest cs1 ct1 hna ha hb⟩)

/-- FL4's `invoke_untyped`. -/
theorem xc4_fl4InvokeUntyped_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} {cref : CnodeIndex} {reset : Bool} {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {isDevice : Bool} (hp : aag.canRead p) (hc : aag.canRead s.curSc)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs p = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hfar : reset = true → XugFar s (p, cref) ∧ XugFar t (p, cref)) (hna : ∀ a, newType ≠ .archObject a) :
    ERun aag l (fl4InvokeUntyped (.retype (p, cref) reset base retypeBase newType objSz slots isDevice) : PMonad DetExt Unit) s t :=
  xc4_invokeUntypedWith_rr fl4ObjBitsApi aag l hI hA hp hc hdest cs ct hfar hna

end

end Fl4Proofs.P4

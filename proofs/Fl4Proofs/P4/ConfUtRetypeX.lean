/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e Untyped, retype body** (l4v `invoke_untyped_reads_respects`, the part after the
optional reset; port of the AArch64 `ConfInvUntyped` rest).

`retypeBody` is the second half of the `retype` arm of `invokeUntyped`: update the untyped cap, `retypeRegion` (write the default object
at every new address), `initArchObjects` (a no-op unless the type is a PML4), then the `createCap` loop. Architecture object types are
excluded here (`hna`, a later stage); the source slot and every destination slot are observed and the destinations share the source's label.
No premises beyond those hypotheses. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfUtCreateX
import Fl4Proofs.P4.AcIpcPush

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The addresses of the new objects. -/
def ptrsOf (ptr : ObjRef) (n oBits : Nat) (type : ApiObjectType) : List ObjRef :=
  (List.range n).map fun p => ptrAdd ptr (p * 2 ^ objBitsApi type oBits)

/-- The state after writing `ko` at every address of `ptrs`. -/
def rgSt (σ : State DetExt) (ptrs : List ObjRef) (ko : KernelObject) : State DetExt :=
  { σ with kheap := ptrs.foldr (fun p kh => Function.update kh p (some ko)) σ.kheap }

theorem rgSt_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {ko : KernelObject} (hko : NonArchObj ko) (ptrs : List ObjRef) :
    ReadsEquivX aag (rgSt s ptrs ko) (rgSt t ptrs ko) ∧ AffectsEquivX aag l (rgSt s ptrs ko) (rgSt t ptrs ko) := by
  induction ptrs with
  | nil => exact ⟨hI, hA⟩
  | cons p ps ih =>
    exact ⟨xcb_reads_write ih.1 hko hko (fun _ => rfl), xcb_affects_write ih.2 hko hko (fun _ => rfl)⟩

theorem retypeRegion_mem {ptr : ObjRef} {n oBits : Nat} {type : ApiObjectType} {dev : Bool} {σ : State DetExt}
    {x : List ObjRef × State DetExt} (h : x ∈ ((retypeRegion ptr n oBits type dev : SMonad DetExt (List ObjRef)) σ).1) :
    x.1 = ptrsOf ptr n oBits type ∧ ((type = .untyped ∧ x.2 = σ) ∨
      (type ≠ .untyped ∧ x.2 = rgSt σ (ptrsOf ptr n oBits type) (defaultObject type dev oBits σ.curDomain))) := by
  unfold retypeRegion at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨u3, s3⟩, hy3, h3⟩ := bind_mem h2
  have hx := pure_mem h3
  subst hx
  refine ⟨rfl, ?_⟩
  rcases when_memS hy3 with ⟨hc, hm⟩ | ⟨hc, e⟩
  · right
    refine ⟨hc, ?_⟩
    obtain ⟨y4, hy4, h4⟩ := bind_mem hm
    have e4 : y4 = (σ.kheap, σ) := hy4
    subst e4
    obtain ⟨y5, hy5, h5⟩ := bind_mem h4
    have e5 : y5 = (σ.curDomain, σ) := hy5
    subst e5
    obtain ⟨y6, hy6, h6⟩ := bind_mem h5
    have e6 := pure_mem hy6
    subst e6
    have e7 : (u3, s3) = ((), { σ with kheap := (ptrsOf ptr n oBits type).foldr (fun p kh => Function.update kh p (some (defaultObject type dev oBits σ.curDomain))) σ.kheap }) := h6
    exact (Prod.mk.inj e7).2
  · left
    exact ⟨not_not.mp hc, (Prod.mk.inj e).2⟩

/-- The second half of the `retype` arm of `invokeUntyped` (after the optional reset). -/
def retypeBody (srcSlot : CslotPtr) (base retypeBase : ObjRef) (newType : ApiObjectType) (objSz : Nat) (slots : List CslotPtr)
    (isDevice : Bool) : SMonad DetExt Unit := do
  let cap ← getCap srcSlot
  let totalObjectSize ← pure (BitVec.ofNat 64 slots.length <<< objBitsApi newType objSz)
  let freeRef ← pure (retypeBase + totalObjectSize)
  setCap (.untypedCap isDevice base (bitsOf cap) (unat (freeRef - base))) srcSlot
  let orefs ← retypeRegion retypeBase slots.length objSz newType isDevice
  initArchObjects newType isDevice retypeBase slots.length objSz orefs
  NonDet.mapMx (createCap newType objSz srcSlot isDevice) (slots.zip orefs)

theorem defaultObject_nonArch {type : ApiObjectType} (hna : ∀ a, type ≠ .archObject a) (hu : type ≠ .untyped) (dev : Bool) (n : Nat)
    (d : Domain) : NonArchObj (defaultObject type dev n d) := by
  cases type with
  | untyped => exact absurd rfl hu
  | capTableObject => trivial
  | tcbObject => trivial
  | endpointObject => trivial
  | notificationObject => trivial
  | schedContextObject => trivial
  | replyObject => trivial
  | archObject a => exact absurd rfl (hna a)

theorem initArchObjects_nonArch {type : ApiObjectType} (hna : ∀ a, type ≠ .archObject a) (isDevice : Bool) (ptr : ObjRef)
    (n sz : Nat) (refs : List ObjRef) {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((initArchObjects type isDevice ptr n sz refs : SMonad DetExt Unit) σ).1) : x = ((), σ) := by
  unfold initArchObjects at h
  rcases when_memS h with ⟨hc, -⟩ | ⟨-, e⟩
  · exact absurd hc (hna _)
  · exact e

/-- **`invoke_untyped`'s retype, without the reset, respects the equivalence** (l4v `invoke_untyped_reads_respects`). -/
theorem retypeBody_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {srcSlot : CslotPtr} {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr}
    {isDevice : Bool} (hsrc : aag.canRead srcSlot.1)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs srcSlot.1 = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hna : ∀ a, newType ≠ .archObject a) {x y : Unit × State DetExt}
    (hx : x ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold retypeBody at hx hy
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
  obtain ⟨ho, hr⟩ := retypeRegion_mem hy5
  obtain ⟨ho', hr'⟩ := retypeRegion_mem hz5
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

end

end Fl4Proofs.P4

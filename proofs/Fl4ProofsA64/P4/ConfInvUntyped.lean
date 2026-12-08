/-
P4 (DESIGN.md §9), confidentiality **C4, `invoke_untyped` (retype, without the reset)** (l4v `invoke_untyped_reads_respects`).

`retypeBody` is the second half of `invokeUntyped`'s `retype` arm (everything after the optional `resetUntypedCap`): read the untyped cap, rewrite its free index (`setCap`), `retypeRegion` (the new objects are written at the
addresses `ptrsOf`: **the same default object at the same addresses in both runs**, whatever the old contents), `initArchObjects` (a no-op for a non-arch type) and one `createCap` per destination slot (the CDT parent, the original flag
and the new cap: the same values at the same destination slot in both runs, a readable slot of the invoking subject's CNode).

No new premise beyond: the source slot and the destination slots are observed (`canRead`: the subject's own CNodes, from the decode), the new type is not an architecture type (`hna`; arch objects: C6), `reset = false`
(`resetUntypedCap` has preemption points and `deleteObjects`/`clearMemory`: not covered). No `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvCapInsert
import Fl4ProofsA64.P4.ConfSc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- The state after the CDT / original-flag part of `createCap`. -/
def crS (σ : State DetExt) (dest untyped : CslotPtr) : State DetExt :=
  { σ with cdt := Function.update σ.cdt dest (some untyped), isOriginalCap := Function.update σ.isOriginalCap dest true }

/-- … and the child-list rewrite (`createCapExt`). -/
def crSD (σ : State DetExt) (dest untyped : CslotPtr) : State DetExt :=
  cdtLSet (crS σ dest untyped) (createL untyped dest (σ.cdt dest) σ.exst.cdtListInternal)

namespace StatesEquivFor

variable {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}

theorem crS (h : StatesEquivFor P Q R S s t) (dest untyped : CslotPtr) :
    StatesEquivFor P Q R S (Fl4ProofsA64.P4.crS s dest untyped) (Fl4ProofsA64.P4.crS t dest untyped) where
  kheap := h.kheap
  machine := h.machine
  cdt := fun x hx => by
    show Function.update s.cdt dest (some untyped) x = Function.update t.cdt dest (some untyped) x
    by_cases e : x = dest
    · subst e; simp [Function.update_self]
    · simp [Function.update_of_ne e, h.cdt x hx]
  cdtList := h.cdtList
  isOriginal := fun x hx => by
    show Function.update s.isOriginalCap dest true x = Function.update t.isOriginalCap dest true x
    by_cases e : x = dest
    · subst e; simp [Function.update_self]
    · simp [Function.update_of_ne e, h.isOriginal x hx]
  irqStates := h.irqStates
  irqNode := h.irqNode
  readyQueues := h.readyQueues
  asids := h.asids
  hyp := h.hyp
  fpu := h.fpu
  releaseQueue := h.releaseQueue

end StatesEquivFor

theorem ReadsEquiv.crS {aag : PASA L} {s t : State DetExt} (h : ReadsEquiv aag s t) (dest untyped : CslotPtr) :
    ReadsEquiv aag (Fl4ProofsA64.P4.crS s dest untyped) (Fl4ProofsA64.P4.crS t dest untyped) where
  states := fun P hP => (h.states P hP).crS dest untyped
  curThread := h.curThread
  curDomain := h.curDomain
  schedulerAction := h.schedulerAction
  irqState := h.irqState
  curSc := h.curSc
  curTime := h.curTime
  consumedTime := h.consumedTime
  domainTime := h.domainTime
  domSched := h.domSched
  workUnits := h.workUnits
  timeState := h.timeState
  lastMachineTime := h.lastMachineTime
  irqMasks := h.irqMasks
  releaseQueue := h.releaseQueue

theorem AffectsEquiv.crS {aag : PASA L} {l : L} {s t : State DetExt} (h : AffectsEquiv aag l s t) (dest untyped : CslotPtr) :
    AffectsEquiv aag l (Fl4ProofsA64.P4.crS s dest untyped) (Fl4ProofsA64.P4.crS t dest untyped) :=
  fun hc => StatesEquivFor.crS (h hc) dest untyped

/-- One run of `createCap`: the CDT / flag rewrite, then `setCap` of the default cap. -/
theorem createCap_decomp {type : ApiObjectType} {bits : Nat} {untyped : CslotPtr} {isDev : Bool} {dest : CslotPtr} {oref : ObjRef}
    {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((createCap type bits untyped isDev (dest, oref) : SMonad DetExt Unit) σ).1) :
    ((), x.2) ∈ ((setCap (defaultCap type oref bits isDev) dest : SMonad DetExt Unit) (crSD σ dest untyped)).1 := by
  unfold createCap at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.cdt dest, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.cdt, σ) := hy2
  subst e2
  obtain ⟨⟨u3, s3⟩, hy3, h3⟩ := bind_mem h2
  have e3 := setCdt_mem hy3
  obtain ⟨⟨u4, s4⟩, hy4, h4⟩ := bind_mem h3
  have e4' := createCapExt_mem hy4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  have e5 := setOriginal_mem hy5
  have hs3 := (Prod.mk.inj e3).2
  have hs4 := (Prod.mk.inj e4').2
  have hs5 := (Prod.mk.inj e5).2
  have hstate : s5 = crSD σ dest untyped := by
    rw [hs5, hs4, hs3]
    rfl
  rw [hstate] at h5
  have hx : ((), x.2) = x := Prod.ext rfl rfl
  rw [hx]
  exact h5

theorem CdtLab.crSD {aag : PASA L} {σ : State DetExt} (h : CdtLab aag σ) {untyped dest : CslotPtr}
    (hl : aag.objAbs untyped.1 = aag.objAbs dest.1) : CdtLab aag (crSD σ dest untyped) := by
  intro a p hap
  change Function.update σ.cdt dest (some untyped) a = some p at hap
  by_cases ha : a = dest
  · subst ha
    simp only [Function.update_self] at hap
    cases hap; exact hl
  · rw [Function.update_of_ne ha] at hap
    exact h a p hap

/-- `createCap` into a slot of the untyped's label keeps the CDT labelled. -/
theorem createCap_cdtLab {aag : PASA L} {σ : State DetExt} {type : ApiObjectType} {bits : Nat} {untyped : CslotPtr} {isDev : Bool}
    {dest : CslotPtr} {oref : ObjRef} (h : CdtLab aag σ) (hl : aag.objAbs untyped.1 = aag.objAbs dest.1) {x : Unit × State DetExt}
    (hx : x ∈ ((createCap type bits untyped isDev (dest, oref) : SMonad DetExt Unit) σ).1) : CdtLab aag x.2 := by
  have h1 := createCap_decomp hx
  obtain ⟨c1, -⟩ := setCap_cdt h1
  intro a p hap
  rw [c1] at hap
  exact (h.crSD hl) a p hap

/-- **`createCap` at an observed destination slot respects the equivalence** (the destination and the untyped are in one label). -/
theorem createCap_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {type : ApiObjectType}
    {bits : Nat} {untyped : CslotPtr} {isDev : Bool} {dest : CslotPtr} {oref : ObjRef} (hd : aag.canRead dest.1)
    (hl : aag.objAbs untyped.1 = aag.objAbs dest.1) (cs : CdtLab aag s) (ct : CdtLab aag t) {x y : Unit × State DetExt}
    (hx : x ∈ ((createCap type bits untyped isDev (dest, oref) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((createCap type bits untyped isDev (dest, oref) : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨p, c⟩ := dest
  have I1 : ReadsEquiv aag (crSD s (p, c) untyped) (crSD t (p, c) untyped) :=
    (hI.crS (p, c) untyped).cdtLSet' _ _ fun d hdd x hx => (hI.states d hdd).createL_eq
      (iso_of_label (Pl := fun l' => l' = d) hl (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _)) x hx
  have A1 : AffectsEquiv aag l (crSD s (p, c) untyped) (crSD t (p, c) untyped) :=
    (hA.crS (p, c) untyped).cdtLSet' _ _ fun hc x hx => (hA hc).createL_eq
      (iso_of_label (Pl := fun l' => SubjectReads aag.policy l l') hl (cs.parent _) (cs.parent _) (ct.parent _) (ct.parent _)) x hx
  exact setCap_rr aag l I1 A1 hd (createCap_decomp hx) (createCap_decomp hy)

/-- **The `createCap` loop** over the destination slots and the new objects. -/
theorem createCapLoop_rr (aag : PASA L) (l : L) {type : ApiObjectType} {bits : Nat} {untyped : CslotPtr} {isDev : Bool} :
    ∀ (zs : List (CslotPtr × ObjRef)) {s t : State DetExt}, ReadsEquiv aag s t → AffectsEquiv aag l s t → CdtLab aag s → CdtLab aag t →
    (∀ z ∈ zs, aag.canRead z.1.1 ∧ aag.objAbs untyped.1 = aag.objAbs z.1.1) →
    ∀ {x y : Unit × State DetExt}, x ∈ ((NonDet.mapMx (createCap type bits untyped isDev) zs : SMonad DetExt Unit) s).1 →
    y ∈ ((NonDet.mapMx (createCap type bits untyped isDev) zs : SMonad DetExt Unit) t).1 → ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2
  | [], s, t, hI, hA, _, _, _, x, y, hx, hy => by
    unfold NonDet.mapMx at hx hy
    have e1 : x = ((), s) := hx
    have e2 : y = ((), t) := hy
    rw [e1, e2]; exact ⟨hI, hA⟩
  | z :: zs, s, t, hI, hA, cs, ct, hd, x, y, hx, hy => by
    unfold NonDet.mapMx at hx hy
    obtain ⟨y1, hy1, h1⟩ := bind_mem hx
    obtain ⟨z1, hz1, g1⟩ := bind_mem hy
    obtain ⟨hdz, hlz⟩ := hd z (List.mem_cons_self ..)
    obtain ⟨hI1, hA1⟩ := createCap_rr aag l hI hA hdz hlz cs ct hy1 hz1
    exact createCapLoop_rr aag l zs hI1 hA1 (createCap_cdtLab cs hlz hy1) (createCap_cdtLab ct hlz hz1)
      (fun w hw => hd w (List.mem_cons_of_mem _ hw)) h1 g1

/-- The addresses of the new objects. -/
def ptrsOf (ptr : ObjRef) (n oBits : Nat) (type : ApiObjectType) : List ObjRef :=
  (List.range n).map fun p => ptrAdd ptr (p * 2 ^ objBitsApi type oBits)

/-- The state after writing `ko` at every address of `ptrs`. -/
def rgSt (σ : State DetExt) (ptrs : List ObjRef) (ko : KernelObject) : State DetExt :=
  { σ with kheap := ptrs.foldr (fun p kh => Function.update kh p (some ko)) σ.kheap }

theorem rgSt_equiv {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {ko : KernelObject}
    (hko : NonArch ko) (ptrs : List ObjRef) : ReadsEquiv aag (rgSt s ptrs ko) (rgSt t ptrs ko) ∧ AffectsEquiv aag l (rgSt s ptrs ko) (rgSt t ptrs ko) := by
  induction ptrs with
  | nil => exact ⟨hI, hA⟩
  | cons p ps ih => exact ⟨ih.1.write_same p hko, ih.2.write_same p hko⟩

theorem retypeRegion_mem {ptr : ObjRef} {n oBits : Nat} {type : ApiObjectType} {dev : Bool} {σ : State DetExt} {x : List ObjRef × State DetExt}
    (h : x ∈ ((retypeRegion ptr n oBits type dev : SMonad DetExt (List ObjRef)) σ).1) :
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

theorem defaultObject_nonArch {type : ApiObjectType} (hna : ∀ a, type ≠ .archObject a) (hu : type ≠ .untyped) (dev : Bool) (n : Nat) (d : Domain) :
    NonArch (defaultObject type dev n d) := by
  cases type with
  | untyped => exact absurd rfl hu
  | capTableObject => exact NonArch.cnode _ _
  | tcbObject => exact NonArch.tcb _
  | endpointObject => exact NonArch.endpoint _
  | notificationObject => exact NonArch.notification _
  | schedContextObject => exact NonArch.schedContext _ _
  | replyObject => exact fun _ h => KernelObject.noConfusion h
  | archObject a => exact absurd rfl (hna a)

theorem initArchObjects_nonArch {type : ApiObjectType} (hna : ∀ a, type ≠ .archObject a) (isDevice : Bool) (ptr : ObjRef) (n sz : Nat)
    (refs : List ObjRef) {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((initArchObjects type isDevice ptr n sz refs : SMonad DetExt Unit) σ).1) :
    x = ((), σ) := by
  unfold initArchObjects at h
  have h1 : ¬ (type ∈ ({.archObject .smallPageObj, .archObject .largePageObj, .archObject .hugePageObj} : Set ApiObjectType)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (e | e | e) <;> exact hna _ e
  have h2 : ¬ (type ∈ ({.archObject .pageTableObj, .archObject .vspaceObj} : Set ApiObjectType)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (e | e) <;> exact hna _ e
  rw [if_neg (fun hh => h1 hh.2), if_neg h2] at h
  exact pure_mem h

/-- `retypeBody_rr` over the two type-dependent steps: writing the default objects (`hobj`, in states with the start's arch state) and `initArchObjects` (`hinit`, which keeps the CDT). -/
theorem retypeBody_rrP (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {srcSlot : CslotPtr}
    {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool} (hsrc : aag.canRead srcSlot.1)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs srcSlot.1 = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hobj : newType ≠ .untyped → ∀ u v : State DetExt, u.archState = s.archState → ReadsEquiv aag u v → AffectsEquiv aag l u v → ∀ (ptrs : List ObjRef) (cd : Domain),
      ReadsEquiv aag (rgSt u ptrs (defaultObject newType isDevice objSz cd)) (rgSt v ptrs (defaultObject newType isDevice objSz cd)) ∧
      AffectsEquiv aag l (rgSt u ptrs (defaultObject newType isDevice objSz cd)) (rgSt v ptrs (defaultObject newType isDevice objSz cd)))
    (hinit : ∀ u v : State DetExt, ReadsEquiv aag u v → AffectsEquiv aag l u v → ∀ (refs : List ObjRef) (x y : Unit × State DetExt),
      x ∈ ((initArchObjects newType isDevice retypeBase slots.length objSz refs : SMonad DetExt Unit) u).1 →
      y ∈ ((initArchObjects newType isDevice retypeBase slots.length objSz refs : SMonad DetExt Unit) v).1 →
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.cdt = u.cdt ∧ y.2.cdt = v.cdt)
    {x y : Unit × State DetExt}
    (hx : x ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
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
  obtain ⟨hI4, hA4⟩ : ReadsEquiv aag s4 t4 ∧ AffectsEquiv aag l s4 t4 := by
    obtain ⟨p, c⟩ := srcSlot
    exact setCap_rr aag l hI hA hsrc hy4 hz4
  obtain ⟨⟨orefs, s5⟩, hy5, hx5⟩ := bind_mem hx4
  obtain ⟨⟨orefs', t5⟩, hz5, hy5'⟩ := bind_mem hy4'
  obtain ⟨ho, hr⟩ := retypeRegion_mem hy5
  obtain ⟨ho', hr'⟩ := retypeRegion_mem hz5
  dsimp only at ho ho' hr hr'
  have hcd : s4.curDomain = t4.curDomain := hI4.curDomain
  obtain ⟨hI5, hA5⟩ : ReadsEquiv aag s5 t5 ∧ AffectsEquiv aag l s5 t5 := by
    rcases hr with ⟨hu, e⟩ | ⟨hu, e⟩
    · rcases hr' with ⟨-, e'⟩ | ⟨hu', -⟩
      · rw [e, e']; exact ⟨hI4, hA4⟩
      · exact absurd hu hu'
    · rcases hr' with ⟨hu', -⟩ | ⟨-, e'⟩
      · exact absurd hu' hu
      · rw [e, e', ← hcd]
        refine hobj hu s4 t4 ?_ hI4 hA4 _ _
        obtain ⟨_, _, -, -, e4⟩ := setCap_mem (p := srcSlot.1) (cref := srcSlot.2) hy4
        exact congrArg (fun z : Unit × State DetExt => z.2.archState) e4
  obtain ⟨⟨u6, s6⟩, hy6, hx6⟩ := bind_mem hx5
  obtain ⟨⟨v6, t6⟩, hz6, hy6'⟩ := bind_mem hy5'
  rw [ho] at hy6 hx6
  rw [ho'] at hz6 hy6'
  obtain ⟨c4, -⟩ := setCap_cdt hy4
  obtain ⟨d4, -⟩ := setCap_cdt hz4
  have cs5 : CdtLab aag s5 := by
    rcases hr with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro a p hap <;>
      (have h' : s4.cdt a = some p := hap; rw [c4] at h'; exact cs a p h')
  have ct5 : CdtLab aag t5 := by
    rcases hr' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro a p hap <;>
      (have h' : t4.cdt a = some p := hap; rw [d4] at h'; exact ct a p h')
  obtain ⟨hI6, hA6, c6, d6⟩ := hinit s5 t5 hI5 hA5 _ _ _ hy6 hz6
  have cs6 : CdtLab aag s6 := fun a p h => cs5 a p (c6 ▸ h)
  have ct6 : CdtLab aag t6 := fun a p h => ct5 a p (d6 ▸ h)
  exact createCapLoop_rr aag l _ hI6 hA6 cs6 ct6 (fun z hz => hdest z.1 (List.of_mem_zip hz).1) hx6 hy6'

/-- **`invoke_untyped`'s retype, without the reset, respects the equivalence** (l4v `invoke_untyped_reads_respects`). -/
theorem retypeBody_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {srcSlot : CslotPtr}
    {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool} (hsrc : aag.canRead srcSlot.1)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs srcSlot.1 = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t) (hna : ∀ a, newType ≠ .archObject a) {x y : Unit × State DetExt}
    (hx : x ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  retypeBody_rrP aag l hI hA hsrc hdest cs ct (fun hu _ _ _ hI hA _ _ => rgSt_equiv hI hA (defaultObject_nonArch hna hu _ _ _) _)
    (fun u v hI hA refs x y hx hy => by
      rw [initArchObjects_nonArch hna _ _ _ _ _ hx, initArchObjects_nonArch hna _ _ _ _ _ hy]
      exact ⟨hI, hA, rfl, rfl⟩) hx hy

end

end Fl4ProofsA64.P4

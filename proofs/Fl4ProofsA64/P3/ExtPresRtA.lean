/-
P3x (aarch64, a64p8 line W10-S3, V2 stage S3): **retype keeps `NE`**, first part (`epr_*`).

* `epr_OffExt api`: the retype type word is off the extension gate: not Untyped, not the VCPU (12), not an `ext` type (13, 14).
  It is the state-level scope [S] `OffExtRetypeAt` of the V2 plan (`ExtRetypeGate`'s complement; AArch64's `HighVSpace` can be
  created without virtualization, so the gate cannot be dropped).
* **`epr_defaultObject_ok`**: the default object of such a type is `ObjOk` (an empty CNode holds only null caps, a default TCB has
  no VCPU link, no run link and is `inactive`, the other kinds hold no cap and are no `ext` / VCPU object).
* **`epr_retypeRegion_ne`**: `retypeRegion` of such a type keeps `NE` (it writes only default objects).

Named premise: `epr_OffExt` [S] at the retype call. No [J]/[P]/[W]. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.ExtPresTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

/-- The retype type is off the extension gate (module docstring). -/
def epr_OffExt : ApiObjectType → Prop
  | .untyped => False
  | .archObject .vcpuObj => False
  | .archObject (.ext _) => False
  | _ => True

theorem epr_ok_of_nocaps {ko : KernelObject} (hc : ∀ c ∈ capsOf ko, ¬ IsExtCap c) (ho : ∀ o, ko ≠ .archObj (.ext o))
    (hv : ∀ v, ko ≠ .archObj (.vcpu v)) (ht : ∀ t, ko ≠ .tcb t) : ObjOk ko :=
  ⟨hc, ho, hv, fun t e => absurd e (ht t)⟩

theorem epr_capsOf_none {ko : KernelObject} (h : ∀ n cs, ko ≠ .cnode n cs) (h2 : ∀ t, ko ≠ .tcb t) :
    ∀ c ∈ capsOf ko, ¬ IsExtCap c := by
  intro c hc
  obtain ⟨i, hi⟩ := hc
  cases ko with
  | cnode n cs => exact absurd rfl (h n cs)
  | tcb t => exact absurd rfl (h2 t)
  | _ => simp [capOf] at hi

theorem epr_defaultTcb_ok (d : Domain) : ObjOk (.tcb (defaultTcb d)) := by
  refine ⟨?_, (fun o e => by cases e), (fun v e => by cases e), ?_⟩
  · intro c hc
    obtain ⟨i, hi⟩ := hc
    have h : c = .nullCap := by
      simp only [capOf, tcbCnodeMap, defaultTcb, ExtTcb.default, Function.update_apply] at hi
      split_ifs at hi <;> first | (injection hi with h; exact h.symm) | cases hi
    rw [h]; exact fun x => x
  · intro t e
    cases e
    exact ⟨rfl, rfl, by intro h; cases h⟩

theorem epr_emptyCnode_ok (n : Nat) : ObjOk (.cnode n (emptyCnode n)) := by
  refine ⟨?_, (fun o e => by cases e), (fun v e => by cases e), (fun t e => by cases e)⟩
  intro c hc
  obtain ⟨i, hi⟩ := hc
  have h : c = .nullCap := by
    simp only [capOf, emptyCnode] at hi
    split_ifs at hi
    · injection hi with h; exact h.symm
  rw [h]; exact fun x => x

theorem epr_archDefault_ok (tp : AObjectType) (dev : Bool) (n : Nat) (h : epr_OffExt (.archObject tp)) :
    ObjOk (.archObj (defaultArchObject tp dev n)) := by
  refine ⟨epr_capsOf_none (fun _ _ e => by cases e) (fun _ e => by cases e), ?_, ?_, fun t e => by cases e⟩
  · intro o e
    cases tp <;> first | exact h.elim | (simp [defaultArchObject] at e)
  · intro v e
    cases tp <;> first | exact h.elim | (simp [defaultArchObject] at e)

/-- **The default object of an off-gate type is `ObjOk`.** -/
theorem epr_defaultObject_ok {api : ApiObjectType} (h : epr_OffExt api) (dev : Bool) (n : Nat) (d : Domain) :
    ObjOk (defaultObject api dev n d) := by
  cases api with
  | untyped => exact h.elim
  | capTableObject => exact epr_emptyCnode_ok n
  | tcbObject => exact epr_defaultTcb_ok d
  | endpointObject => exact simple_ok (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  | notificationObject => exact simple_ok (Or.inr (Or.inl ⟨_, rfl⟩))
  | schedContextObject => exact simple_ok (Or.inl ⟨_, _, rfl⟩)
  | replyObject => exact simple_ok (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))
  | archObject tp => exact epr_archDefault_ok tp dev n h

theorem epr_foldr_ne {σ : State Unit} (hN : NE σ) (ptrs : List ObjRef) {o : KernelObject} (ho : ObjOk o) :
    NE { σ with kheap := ptrs.foldr (fun p kh => Function.update kh p (some o)) σ.kheap } := by
  induction ptrs with
  | nil => exact hN
  | cons p tl ih => exact NE.update (σ := { σ with kheap := tl.foldr (fun p kh => Function.update kh p (some o)) σ.kheap }) ih ho

/-- **`retypeRegionWith` (and `retypeRegion`, FL4's) of an off-gate type keeps `NE`.** -/
theorem epr_retypeRegionWith_ne (bitsApi : ApiObjectType → Nat → Nat) (ptr : ObjRef) (num oBits : Nat)
    {type : ApiObjectType} (h : epr_OffExt type) (dev : Bool) :
    PresR NeR (retypeRegionWith (Z := Unit) bitsApi ptr num oBits type dev) := by
  intro σ x hx hN
  have hne : type ≠ .untyped := by intro e; subst e; exact h
  unfold retypeRegionWith at hx
  obtain ⟨z1, hz1, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hz1
  obtain ⟨z2, hz2, hx⟩ := hx
  obtain rfl := Set.mem_singleton_iff.1 hz2
  obtain ⟨z3, hz3, hx⟩ := hx
  unfold NonDet.when at hz3
  rw [if_pos hne] at hz3
  obtain ⟨w1, hw1, hz3⟩ := hz3
  obtain rfl := Set.mem_singleton_iff.1 hw1
  obtain ⟨w2, hw2, hz3⟩ := hz3
  obtain rfl := Set.mem_singleton_iff.1 hw2
  obtain ⟨w3, hw3, hz3⟩ := hz3
  obtain rfl := Set.mem_singleton_iff.1 hw3
  obtain rfl := Set.mem_singleton_iff.1 hz3
  obtain rfl := Set.mem_singleton_iff.1 hx
  exact epr_foldr_ne hN _ (epr_defaultObject_ok h dev oBits _)

theorem epr_retypeRegion_ne (ptr : ObjRef) (num oBits : Nat) {type : ApiObjectType} (h : epr_OffExt type) (dev : Bool) :
    PresR NeR (retypeRegion (Z := Unit) ptr num oBits type dev) :=
  epr_retypeRegionWith_ne objBitsApi ptr num oBits h dev

/-! ## Instances for the retype chain -/

/-- The retype type is off the extension gate (instance form). -/
class OffExtT (t : ApiObjectType) : Prop where ok : epr_OffExt t

theorem epr_defaultCap_noExt {type : ApiObjectType} (h : epr_OffExt type) (oref : ObjRef) (bits : Nat) (dev : Bool) :
    ¬ IsExtCap (defaultCap type oref bits dev) := by
  cases type with
  | untyped => exact h.elim
  | archObject tp => cases tp <;> first | exact h.elim | (simp [defaultCap, archDefaultCap, IsExtCap])
  | _ => simp [defaultCap, IsExtCap]

instance (t : ApiObjectType) [h : OffExtT t] (oref : ObjRef) (bits : Nat) (dev : Bool) :
    NotExtC (defaultCap t oref bits dev) := ⟨epr_defaultCap_noExt h.ok oref bits dev⟩

instance (d : Bool) (b : ObjRef) (n f : Nat) : NotExtC (.untypedCap d b n f) := ⟨fun h => h⟩

instance (bitsApi : ApiObjectType → Nat → Nat) (ptr : ObjRef) (num oBits : Nat) (type : ApiObjectType) [h : OffExtT type]
    (dev : Bool) : PI NeR (retypeRegionWith (Z := Unit) bitsApi ptr num oBits type dev) :=
  ⟨epr_retypeRegionWith_ne bitsApi ptr num oBits h.ok dev⟩

instance (type : ApiObjectType) [OffExtT type] (bits : Nat) (untyped : CslotPtr) (dev : Bool) (x : CslotPtr × ObjRef) :
    PI NeR (createCap (Z := Unit) type bits untyped dev x) := ⟨by obtain ⟨d, o⟩ := x; unfold createCap; pi⟩

instance (t : ApiObjectType) (dev : Bool) (p : ObjRef) (n : Nat) (sz : Nat) (refs : List ObjRef) :
    PI NeR (initArchObjects (Z := Unit) t dev p n sz refs) := ⟨by unfold initArchObjects; pi⟩

instance (dev : Bool) (sz : Nat) : PI NeR (archPostResetUntyped (Z := Unit) dev sz) :=
  ⟨by unfold archPostResetUntyped; pi⟩

theorem epr_detype_ne (S : Set ObjRef) {σ : State Unit} (hN : NE σ) : NE (detype S σ) := by
  refine ⟨fun p ko h => ?_, hN.2⟩
  by_cases hp : p ∈ S
  · simp [detype, hp] at h
  · simp [detype, hp] at h
    exact hN.1 p ko h

instance (ptr : Word) (bits : Nat) : PI NeR (deleteObjects (Z := Unit) ptr bits) :=
  ⟨by
    unfold deleteObjects
    refine PresR.bind PI.pres (fun _ => ?_)
    exact PresR.modify _ (fun σ hN => epr_detype_ne _ hN)⟩

/-! ## Reset and the untyped invocation -/

theorem epr_mapMEx {α : Type} {f : α → NonDetE (State Unit) Unit Unit} (hf : ∀ a, PresE NeR (f a)) :
    ∀ l : List α, PresE NeR (NonDetE.mapMEx f l)
  | [] => by unfold NonDetE.mapMEx; exact PresE.pure ()
  | a :: tl => by
    unfold NonDetE.mapMEx
    exact PresE.bind (hf a) (fun _ => epr_mapMEx hf tl)

theorem epr_preemptionPoint : PresE NeR (preemptionPoint (Z := Unit)) := by
  unfold preemptionPoint orChoiceE
  pie

theorem epr_resetUntypedCap_ne (srcSlot : CslotPtr) : PresE NeR (resetUntypedCap (Z := Unit) srcSlot) := by
  unfold resetUntypedCap
  pie
  all_goals first
    | exact epr_mapMEx (fun _ => PresE.bind PIE.pres (fun _ => PresE.bind PIE.pres (fun _ => epr_preemptionPoint))) _
    | skip

/-- The scope [S] at the call: the invocation's retype type (if any) is off the gate. -/
def epr_OffInv (ui : UntypedInvocation) : Prop :=
  ∀ srcSlot reset base retypeBase newType objSz slots dev,
    ui = .retype srcSlot reset base retypeBase newType objSz slots dev → epr_OffExt newType

/-- **`invokeUntypedWith` keeps `NE`** (off the retype gate). -/
theorem epr_invokeUntypedWith_ne (bitsApi : ApiObjectType → Nat → Nat) (ui : UntypedInvocation) (h : epr_OffInv ui) :
    PresE NeR (invokeUntypedWith (Z := Unit) bitsApi ui) := by
  cases ui with
  | retype srcSlot reset base retypeBase newType objSz slots dev =>
    haveI : OffExtT newType := ⟨h _ _ _ _ _ _ _ _ rfl⟩
    unfold invokeUntypedWith
    dsimp only
    refine PresE.bind ?_ (fun _ => ?_)
    · unfold NonDetE.whenE
      exact PresE.ite' (epr_resetUntypedCap_ne srcSlot) (PresE.pure ())
    · exact PresE.lift (by pi)

/-- **FL4's `fl4InvokeUntypedA64` keeps `NE`** (off the retype gate: the VCPU initialisation is the no-op). -/
theorem epr_fl4InvokeUntypedA64_ne (ui : UntypedInvocation) (h : epr_OffInv ui) :
    PresE NeR (fl4InvokeUntypedA64 (Z := Unit) ui) := by
  unfold fl4InvokeUntypedA64
  refine PresE.bind (epr_invokeUntypedWith_ne fl4ObjBitsApi ui h) (fun _ => ?_)
  cases ui with
  | retype srcSlot reset base retypeBase newType objSz slots dev =>
    have hv : newType ≠ .archObject .vcpuObj := by
      intro e
      have := h _ _ _ _ _ _ _ _ rfl
      rw [e] at this
      exact this
    dsimp only
    refine PresE.lift ?_
    unfold NonDet.when
    rw [if_neg hv]
    exact PresR.pure ()

end

end Fl4ProofsA64.P3.Sched

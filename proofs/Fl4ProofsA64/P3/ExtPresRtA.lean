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

/-- **`retypeRegion` of an off-gate type keeps `NE`.** -/
theorem epr_retypeRegion_ne (ptr : ObjRef) (num oBits : Nat) {type : ApiObjectType} (h : epr_OffExt type) (dev : Bool) :
    PresR NeR (retypeRegion (Z := Unit) ptr num oBits type dev) := by
  intro σ x hx hN
  have hne : type ≠ .untyped := by intro e; subst e; exact h
  unfold retypeRegion at hx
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

end

end Fl4ProofsA64.P3.Sched

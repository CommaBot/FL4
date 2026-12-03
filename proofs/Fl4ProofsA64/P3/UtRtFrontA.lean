/-
P3 (aarch64, A64-P3 Untyped W5, spec side): **`reset_untyped_cap` in front of `invoke_untyped`** (lead 01:47Z,
item 3).

FL4's `invoke_untyped` is the reset (when the invocation resets) then the body `utRtBodyA`
(`utInvoke_eqA`); `fl4InvokeUntypedA64` appends `vcpu::init` for a VCPU retype.

* Outcomes, as memberships (what a refinement post asks): `utInvoke_noReset_memA`, `utInvoke_reset_memA` (the reset
  returned `Ok`, then the body), `utInvoke_preempted_memA` (the reset was preempted: nothing is created), and
  `utInvokeA64_memA` for a type other than the VCPU.
* `utInvoke_reset_invA`: every outcome of a resetting invocation is one of those two shapes.

The reset's own outcomes are `UtResetLoopA`'s. That the body has an outcome is a premise here. No named premise.
-/
import Fl4ProofsA64.P3.UtRtInvA
import Fl4ProofsA64.P3.UtResetLoopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3

noncomputable section

open Fl4SpecA64 Fl4Spec

section
variable {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat} {slots : List CslotPtr}
  {dev : Bool}

theorem utInvoke_noReset_memA {σ σ' : State Unit}
    (h : ((), σ') ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σ).1) :
    (.ok (), σ') ∈ ((fl4InvokeUntyped (Z := Unit)
      (.retype srcSlot false base retypeBase t objSz slots dev)).run σ).1 := by
  rw [utInvoke_eqA]
  refine mem_bindE_okD (a := ()) (s' := σ) ?_ (mem_liftED h)
  exact mem_of_runD (run_returnOkD _ σ)

theorem utInvoke_reset_memA {σ σr σ' : State Unit}
    (hr : (.ok (), σr) ∈ ((resetUntypedCap (Z := Unit) srcSlot).run σ).1)
    (h : ((), σ') ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σr).1) :
    (.ok (), σ') ∈ ((fl4InvokeUntyped (Z := Unit)
      (.retype srcSlot true base retypeBase t objSz slots dev)).run σ).1 := by
  rw [utInvoke_eqA]
  exact mem_bindE_okD (a := ()) (s' := σr) hr (mem_liftED h)

theorem utInvoke_preempted_memA {σ σr : State Unit}
    (hr : (.error (), σr) ∈ ((resetUntypedCap (Z := Unit) srcSlot).run σ).1) :
    (.error (), σr) ∈ ((fl4InvokeUntyped (Z := Unit)
      (.retype srcSlot true base retypeBase t objSz slots dev)).run σ).1 := by
  rw [utInvoke_eqA]
  exact mem_bindE_errD hr

/-- Every outcome of a resetting invocation. -/
theorem utInvoke_reset_invA {σ : State Unit} {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((fl4InvokeUntyped (Z := Unit)
      (.retype srcSlot true base retypeBase t objSz slots dev)).run σ).1) :
    (∃ σr, (.error (), σr) ∈ ((resetUntypedCap (Z := Unit) srcSlot).run σ).1 ∧ y = (.error (), σr)) ∨
      ∃ σr σ', (.ok (), σr) ∈ ((resetUntypedCap (Z := Unit) srcSlot).run σ).1 ∧
        ((), σ') ∈ (utRtBodyA srcSlot base retypeBase t objSz slots dev σr).1 ∧ y = (.ok (), σ') := by
  rw [utInvoke_eqA] at hy
  rw [ExceptT.run_bind] at hy
  obtain ⟨x, hx, hy⟩ := hy
  obtain ⟨e, σr⟩ := x
  cases e with
  | error u =>
    cases u
    change y = (.error (), σr) at hy
    exact Or.inl ⟨σr, hx, hy⟩
  | ok u =>
    cases u
    change y ∈ ((NonDetE.liftE (ε := Unit) (utRtBodyA srcSlot base retypeBase t objSz slots dev)).run σr).1 at hy
    rw [liftE_runD] at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨⟨⟩, σ'⟩ := z
    change y = (.ok (), σ') at hy
    exact Or.inr ⟨σr, σ', hx, hz, hy⟩

/-- FL4's `invoke_untyped` with `vcpu::init`, for a type other than the VCPU: the same outcomes. -/
theorem utInvokeA64_memA {reset : Bool} (ht : t ≠ .archObject .vcpuObj) {σ : State Unit}
    {y : Except Unit Unit × State Unit}
    (h : y ∈ ((fl4InvokeUntyped (Z := Unit)
      (.retype srcSlot reset base retypeBase t objSz slots dev)).run σ).1) :
    y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype srcSlot reset base retypeBase t objSz slots dev)).run σ).1 := by
  unfold fl4InvokeUntypedA64
  obtain ⟨e, σ'⟩ := y
  cases e with
  | error u => cases u; exact mem_bindE_errD h
  | ok u =>
    cases u
    refine mem_bindE_okD (a := ()) (s' := σ') h (mem_liftED ?_)
    unfold NonDet.when
    rw [ite_eq_right ht]
    exact Set.mem_singleton _

end

end

end Fl4ProofsA64.P3

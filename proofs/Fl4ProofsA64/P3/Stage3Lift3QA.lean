/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **`QKeepA` from a backward object relation.** `QKeepA.ofBwd`: if every object of the
post-state is the same-address pre-state object related by `QObjA`, the step is `QKeepA`. The lift-3 arms replace one or two
objects by a copy with a changed link field; each gives its `QKeepA` (the `Qk` argument of `of_stepFinA` /
`of_ipcStepA`) from its `key` lemma.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SortA

namespace Fl4ProofsA64.P3
open Fl4SpecA64

/-- Every object is `QObjA`-related to itself. -/
theorem QObjA.refl (o : KernelObject) : QObjA o o :=
  ⟨fun y h => ⟨y, h, rfl⟩, fun x' h => ⟨x', h, List.Sublist.refl _⟩, fun x' h => ⟨x', h, List.Sublist.refl _⟩,
    fun y' k h => ⟨y', k, h, fun r => ⟨r, id⟩⟩, fun y h => ⟨y, h, id⟩⟩

/-- `QKeepA` from a backward object relation. -/
theorem QKeepA.ofBwd {σ σ' : State Unit}
    (bw : ∀ q o', σ'.kheap q = some o' → ∃ o, σ.kheap q = some o ∧ QObjA o o')
    (D : DomKeepA σ σ' := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact DomKeepA.refl _) : QKeepA σ σ' := by
  refine ⟨fun q y e => ?_, fun q y e => ?_, fun q y e => ?_, fun q y k e => ?_, fun q y e => ?_, D⟩
  · obtain ⟨o, ho, R⟩ := bw q _ e
    obtain ⟨x, hx, k⟩ := R.prio y rfl
    exact ⟨x, by rw [ho, hx], k⟩
  · obtain ⟨o, ho, R⟩ := bw q _ e
    obtain ⟨x, hx, k⟩ := R.ep y rfl
    exact ⟨x, by rw [ho, hx], k⟩
  · obtain ⟨o, ho, R⟩ := bw q _ e
    obtain ⟨x, hx, k⟩ := R.ntfn y rfl
    exact ⟨x, by rw [ho, hx], k⟩
  · obtain ⟨o, ho, R⟩ := bw q _ e
    obtain ⟨x, k0, hx, k⟩ := R.sc y k rfl
    exact ⟨x, k0, by rw [ho, hx], k⟩
  · obtain ⟨o, ho, R⟩ := bw q _ e
    obtain ⟨x, hx, k⟩ := R.rt y rfl
    exact ⟨x, by rw [ho, hx], k⟩

end Fl4ProofsA64.P3

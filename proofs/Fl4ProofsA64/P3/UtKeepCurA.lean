/-
P3 (aarch64, A64-P3 Untyped, Stage 4 dispatch, reset arm): **what a Retype that resets keeps of the caller's spec state**
(`Sched.BodyOKA`): the globals (`SpecGlobA`), the last machine time, and the *current* thread's TCB and the *current*
SC. `UtKeepA` keeps every TCB and SC, which a reset does not (it deletes the objects of the untyped's region).

* `UtKeepCurA σ σ'`: the four facts; `refl`, `trans`.
* `UtKeepCurA.ofDelStep`: from `delete_objects` of a region (`utDelStA`) followed by CNode writes (`UtCnStepA`), given that
  the current thread and SC exist afterwards (the record at the dropped sets).

No named premise. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtFrA
import Fl4ProofsA64.P3.UtResetSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Classical

noncomputable section

/-- The facts of a Retype invocation that resets that `BodyOKA` reads (module docstring). -/
structure UtKeepCurA (σ σ' : State Unit) : Prop where
  glob : SpecGlobA σ σ'
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  tcb : ∀ x, σ.kheap σ.curThread = some (.tcb x) → σ'.kheap σ.curThread = some (.tcb x)
  sc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → σ'.kheap σ.curSc = some (.schedContext y k)

theorem UtKeepCurA.refl (σ : State Unit) : UtKeepCurA σ σ :=
  ⟨SpecGlobA.refl σ, rfl, fun _ h => h, fun _ _ h => h⟩

theorem UtKeepCurA.trans {σ1 σ2 σ3 : State Unit} (h1 : UtKeepCurA σ1 σ2) (h2 : UtKeepCurA σ2 σ3) :
    UtKeepCurA σ1 σ3 where
  glob := h1.glob.trans h2.glob
  last := h2.last.trans h1.last
  tcb x h := by
    have h' := h2.tcb x (by rw [h1.glob.cur]; exact h1.tcb x h)
    rwa [h1.glob.cur] at h'
  sc y k h := by
    have h' := h2.sc y k (by rw [h1.glob.csc]; exact h1.sc y k h)
    rwa [h1.glob.csc] at h'

theorem utDelStA_lastA (pu : Fl4SpecA64.Word) (sz : Nat) (σ : State Unit) :
    (utDelStA pu sz σ).machineState.lastMachineTime = σ.machineState.lastMachineTime := rfl

/-- **`delete_objects` of a region and CNode writes keep the current thread and SC** (module docstring). -/
theorem UtKeepCurA.ofDelStep {σ σ3 : State Unit} {pu : Fl4SpecA64.Word} {sz : Nat}
    (hS : UtCnStepA (utDelStA pu sz σ) σ3)
    (hl : σ3.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (hT : ∃ y, σ3.kheap σ3.curThread = some (.tcb y))
    (hC : ∃ y k, σ3.kheap σ3.curSc = some (.schedContext y k)) : UtKeepCurA σ σ3 := by
  have hg : SpecGlobA σ σ3 :=
    (SpecGlobA.ofKey rfl : SpecGlobA σ (utDelStA pu sz σ)).trans hS.toSpecGlobA
  have key : ∀ q o, (∀ r cs, o ≠ KernelObject.cnode r cs) → σ3.kheap q = some o → σ.kheap q = some o := by
    intro q o ho h
    rcases hS.kh q with e | ⟨r, cs, cs', h1, h2⟩
    · rw [e] at h
      by_cases hq : q ∈ {x | pu ≤ x ∧ x ≤ pu + 2 ^ sz - 1}
      · have e3 : (utDelStA pu sz σ).kheap q = none := by
          unfold utDelStA detype
          dsimp only
          exact if_pos hq
        rw [e3] at h
        cases h
      · have e3 : (utDelStA pu sz σ).kheap q = σ.kheap q := by
          unfold utDelStA detype
          dsimp only
          exact if_neg hq
        rw [e3] at h
        exact h
    · rw [h2] at h
      cases h
      exact absurd rfl (ho _ _)
  refine ⟨hg, hl, fun x hx => ?_, fun y k hk => ?_⟩
  · obtain ⟨y, hy⟩ := hT
    rw [hg.cur] at hy
    have h := key _ _ (fun r cs e => by cases e) hy
    rw [hx] at h
    cases h
    exact hy
  · obtain ⟨y', k', hy⟩ := hC
    rw [hg.csc] at hy
    have h := key _ _ (fun r cs e => by cases e) hy
    rw [hk] at h
    cases h
    exact hy

end

end Fl4ProofsA64.P3

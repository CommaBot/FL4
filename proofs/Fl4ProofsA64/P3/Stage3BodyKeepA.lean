/-
P3 (aarch64, A64-P3 Stage 3, Plan B step 2): **a spec step that keeps what the body-end facts read**
(`P3/Stage3BodyOKA`).

`BodyKeepA σ σ'`: the scheduler action, the clock and counter observation, the current thread and SC, the consumed
time and the release queue are kept; every SC and every TCB state of `σ'` was in `σ`. A preorder. It follows from
`SpecSlotA` with the machine state kept (cap writes) and from `VsSpecA` (VSpace writes).

Named premises: none.

New module.
-/
import Fl4ProofsA64.P3.Stage3VsWriteA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-- **The step relation** (module docstring). -/
structure BodyKeepA (σ σ' : State Unit) : Prop where
  act : σ'.schedulerAction = σ.schedulerAction
  time : σ'.curTime = σ.curTime
  last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  cur : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  cons : σ'.consumedTime = σ.consumedTime
  rel : σ'.releaseQueue = σ.releaseQueue
  sc : ∀ p y k, σ'.kheap p = some (.schedContext y k) → σ.kheap p = some (.schedContext y k)
  tcb : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbState = x.tcbState

namespace BodyKeepA

theorem refl (σ : State Unit) : BodyKeepA σ σ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => h, fun _ x h => ⟨x, h, rfl⟩⟩

theorem trans {a b c : State Unit} (h1 : BodyKeepA a b) (h2 : BodyKeepA b c) : BodyKeepA a c where
  act := h2.act.trans h1.act
  time := h2.time.trans h1.time
  last := h2.last.trans h1.last
  cur := h2.cur.trans h1.cur
  csc := h2.csc.trans h1.csc
  cons := h2.cons.trans h1.cons
  rel := h2.rel.trans h1.rel
  sc := fun p y k h => h1.sc p y k (h2.sc p y k h)
  tcb := fun p x h => by
    obtain ⟨y, hy, e⟩ := h2.tcb p x h
    obtain ⟨z, hz, f⟩ := h1.tcb p y hy
    exact ⟨z, hz, e.trans f⟩

/-- A cap-slot step with the machine state kept. -/
theorem ofSlot {σ σ' : State Unit} (H : SpecSlotA σ σ') (hm : σ'.machineState = σ.machineState) :
    BodyKeepA σ σ' where
  act := H.act
  time := H.time
  last := by rw [hm]
  cur := H.cur
  csc := H.csc
  cons := H.cons
  rel := H.rls
  sc := fun p y k h => H.back h (fun _ _ e => by cases e) (fun _ e => by cases e)
  tcb := fun p x' h => by
    rcases H.kh p with e | ⟨r, cs, cs', -, e⟩ | ⟨x, y', e1, e2, f⟩
    · exact ⟨x', e ▸ h, rfl⟩
    · rw [h] at e; cases e
    · rw [h] at e2; cases e2
      exact ⟨x, e1, (tcbNcA_eq f).1⟩

/-- A VSpace-write step. -/
theorem ofVs {σ σ' : State Unit} (H : VsSpecA σ σ') : BodyKeepA σ σ' := by
  have e := H.eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p y k h => ?_, fun p x' h => ?_⟩
  · rw [e]
  · rw [e]
  · rw [e]
  · rw [e]
  · rw [e]
  · rw [e]
  · rw [e]
  · rcases H.kh p with e1 | ⟨a, a', -, e2, -⟩
    · rwa [e1] at h
    · rw [h] at e2; cases e2
  · rcases H.kh p with e1 | ⟨a, a', -, e2, -⟩
    · exact ⟨x', e1 ▸ h, rfl⟩
    · rw [h] at e2; cases e2

/-- One object replaced by one that is neither a TCB nor an SC. -/
theorem ofOther (σ : State Unit) (p : ObjRef) {o : KernelObject} (hs : ∀ y k, o ≠ .schedContext y k)
    (ht : ∀ x, o ≠ .tcb x) : BodyKeepA σ { σ with kheap := Function.update σ.kheap p (some o) } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q y k h => ?_, fun q x' h => ?_⟩
  · by_cases e : q = p
    · subst e
      simp only [Function.update_self, Option.some.injEq] at h
      exact absurd h (hs y k)
    · simpa only [Function.update_of_ne e] using h
  · by_cases e : q = p
    · subst e
      simp only [Function.update_self, Option.some.injEq] at h
      exact absurd h (ht x')
    · exact ⟨x', by simpa only [Function.update_of_ne e] using h, rfl⟩

end BodyKeepA

end

end Fl4ProofsA64.P3.Sched

/-
P3 (aarch64, A64-P3 Lift 3b): **shape lemmas for `BodyOKA` after a TCB arm** (`P3/Stage3BodyOKA`).

Every lift-3 TCB / SchedContext arm ends with the Plan B `DispPostA`, which needs `Sched.BodyOKA σ' m` at the arm's
spec state. The arms replace one or two heap objects of the post-`Restart` state; the lemmas here give `BodyKeepA`
for the object replacements that keep every TCB state and every SC (`ofTcbUpd`, `ofKh`), and `BodyOKA` from the
entry record across `Restart` and such a step (`BodyOKA.ofRestartKh`).

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P3.ScRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3

noncomputable section

/-- A TCB replaced by one with the same state. -/
theorem BodyKeepA.ofTcbUpd {σ : State Unit} {p : ObjRef} {y y' : Tcb} (hy : σ.kheap p = some (.tcb y))
    (hs : y'.tcbState = y.tcbState) : BodyKeepA σ (updKSc σ p (.tcb y')) where
  act := rfl
  time := rfl
  last := rfl
  cur := rfl
  csc := rfl
  cons := rfl
  rel := rfl
  sc := fun q z k h => by
    by_cases e : q = p
    · subst e; simp [updKSc] at h
    · simpa [updKSc, Function.update_of_ne e] using h
  tcb := fun q x' h => by
    by_cases e : q = p
    · subst e
      simp only [updKSc, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨y, hy, hs⟩
    · exact ⟨x', by simpa [updKSc, Function.update_of_ne e] using h, rfl⟩

/-- A step that keeps the scalar fields and changes the heap only by TCBs with the same state and objects that are
neither TCBs nor SCs (both before and after). -/
theorem BodyKeepA.ofKh {σ σ' : State Unit} (act : σ'.schedulerAction = σ.schedulerAction)
    (time : σ'.curTime = σ.curTime) (last : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime)
    (cur : σ'.curThread = σ.curThread) (csc : σ'.curSc = σ.curSc) (cons : σ'.consumedTime = σ.consumedTime)
    (rel : σ'.releaseQueue = σ.releaseQueue)
    (kh : ∀ q, σ'.kheap q = σ.kheap q ∨
      (∃ x x', σ.kheap q = some (.tcb x) ∧ σ'.kheap q = some (.tcb x') ∧ x'.tcbState = x.tcbState) ∨
      (∀ o, σ'.kheap q = some o → (∀ y k, o ≠ .schedContext y k) ∧ ∀ x, o ≠ .tcb x)) :
    BodyKeepA σ σ' where
  act := act
  time := time
  last := last
  cur := cur
  csc := csc
  cons := cons
  rel := rel
  sc := fun q y k h => by
    rcases kh q with e | ⟨x, x', -, e2, -⟩ | f
    · rw [← e]; exact h
    · rw [h] at e2; cases e2
    · exact absurd rfl ((f _ h).1 y k)
  tcb := fun q x' h => by
    rcases kh q with e | ⟨x, x2, e1, e2, f⟩ | f
    · exact ⟨x', by rw [← e]; exact h, rfl⟩
    · rw [h] at e2; cases e2; exact ⟨x, e1, f⟩
    · exact absurd rfl ((f _ h).2 x')

/-- **What a dispatch arm leaves at its end state** (`DispPostA`): the body-end facts and the unchanged current thread. -/
def BodyEndA (σ σ' : State Unit) (m : McState) : Prop := BodyOKA σ' m ∧ σ'.curThread = σ.curThread

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

/-- `BodyEndA` across `Restart` of the caller and a `BodyKeepA` step. -/
theorem BodyEndA.ofKeep (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (K : BodyKeepA (stUpdA σ σ.curThread x .restart) σ') : BodyEndA σ σ' m :=
  ⟨BodyOKA.ofKeep J hk K, K.cur⟩

/-- `BodyEndA` across `Restart` of the caller and one TCB replaced by one with the same state. -/
theorem BodyEndA.ofTcbUpd (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {p : ObjRef} {y y' : Tcb}
    (hy : (stUpdA σ σ.curThread x .restart).kheap p = some (.tcb y)) (hs : y'.tcbState = y.tcbState) :
    BodyEndA σ (updKSc (stUpdA σ σ.curThread x .restart) p (.tcb y')) m :=
  BodyEndA.ofKeep J hk (BodyKeepA.ofTcbUpd hy hs)

end

end

end Fl4ProofsA64.P3.Sched

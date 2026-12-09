/-
P4 (DESIGN.md §9), confidentiality **W11-B2a-3, AArch64: the Send entry — the perform and the stage relation** (`ConfEntrySendB`, over `ConfEntrySendA`).

`CesF IsCn sl st s`: the invariant of the Send world with the root thread in state `st`: `CesI`, and the facts the finish needs (`FinPreI`'s fields, the root TCB
exactly `witTcbA` with state `st`). `CesQF st` relates two such states that differ at the idle SC only. `CesAg.ofOuts`: a computation with one explicit outcome
on both states is a frame step. (Next: the root thread's state change with `schedulable` at the witness, `setCap`/`capInsert`, the epilogue and the finish wiring.) New module.
-/
import Fl4ProofsA64.P4.ConfEntrySendA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Wit Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit
open Classical

noncomputable section

theorem CesAg.ofOuts {Q Q' : State Unit → State Unit → Prop} {α : Type} {R : α → Prop} {m : NonDet (State Unit) α} {a : α}
    {f : State Unit → State Unit} (hO : ∀ s t, Q s t → Outs m s {(a, f s)} ∧ Outs m t {(a, f t)})
    (hQ : ∀ s t, Q s t → Q' (f s) (f t)) (hR : R a) : CesAg Q Q' R m := fun s t h x hx y hy => by
  have ex := ((hO s t h).1 x).1 hx
  have ey := ((hO s t h).2 y).1 hy
  rw [Set.mem_singleton_iff] at ex ey
  subst ex; subst ey; exact ⟨rfl, hQ s t h, hR⟩

/-- `setObject` of an object of the same type: its one outcome. -/
theorem cesb_outs_setObject {Z : Type} [StateExt Z] {s : State Z} {p : ObjRef} {k o : KernelObject} (h : s.kheap p = some k)
    (ht : aType k = aType o) : Outs (setObject p o : SMonad Z Unit) s {((), {s with kheap := Function.update s.kheap p (some o)})} := by
  unfold setObject
  refine Outs.bind1 (m := getObject p) (a := k) (s' := s) (Outs.getsThe' s h) ?_
  refine Outs.bind1 (Outs.assert_true ht s) ?_
  refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
  intro x; exact Iff.rfl

section
variable (IsCn : ObjRef → Prop) (sl : U64)

/-- The Send world with the root thread in state `st`. -/
structure CesF (st : ThreadState) (s : State Unit) : Prop where
  base : CesI IsCn s
  cs : s.curSc = specPtr (bwv SCb)
  rq : s.releaseQueue = []
  act : s.schedulerAction = .resumeCurThread
  rt : s.reprogramTimer = true
  cons : s.consumedTime = 0
  tcb : s.kheap (specPtr (bwv RTb)) = some (.tcb {witTcbA WitMsg.copy with tcbState := st})
  sc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)
  nb : ∀ t tc, s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none

/-- The stage relation. -/
def CesQF (st : ThreadState) (s t : State Unit) : Prop := CesSm s t ∧ CesF IsCn sl st s

variable {IsCn sl}

end

end

end Fl4ProofsA64.P4

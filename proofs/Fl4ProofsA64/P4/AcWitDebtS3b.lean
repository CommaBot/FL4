/-
P4 (DESIGN.md §9), S3b, AArch64: **which fields of `EntryDebtA` can hold** (the lead's non-vacuity gate).

| field | verdict | by |
|---|---|---|
| `delSrc` | **refutable** (it allows `src = sl`, the deleted slot) | `delSrc_refutable` |
| `hooks.hYield` | **refutable** as soon as the policy has two labels | `hYield_refutable` |
| `hooks.hk.sf` | holds for every policy | `AcArmRestSf.invokeFl4Tcb_setFlags_cur` |
| `noVM` | holds at `w1` | `AcWitSyscallS3b.wit_hNoVM` |
| `archFin` | unknown (`FinK` lacks the root alignment its proof needs; being removed) | |
| `finRest`, `hk.sched`, `hk.rr` | unknown (all states under an invariant; not yet proved) | |
| `del`, `hk.susp`, `hk.restart` | unknown, **suspect**: every `PasRefined` state, with no queue invariant | |
| `hooks.fin`, `hooks.hne`, `preempt`, `finish` | unknown (facts of the run's own states; not yet proved at `w1`) | |

No premise. New module.
-/
import Fl4ProofsA64.P4.AcArmWireS3b
import Fl4ProofsA64.P4.AcWitPolS3b

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4Spec Fl4SpecA64
open Classical

noncomputable section

def replyTcb (b : ObjRef) : Tcb := { (default : Tcb) with tcbCtable := .replyCap b ∅, tcbVtable := .replyCap b ∅ }

/-- `σ` with its heap replaced by one TCB at `a`, holding the reply cap of `b` in its first two slots. -/
def twoReply (σ : State Unit) (a b : ObjRef) : State Unit :=
  { σ with kheap := fun p => if p = a then some (.tcb (replyTcb b)) else none }

theorem twoReply_cap (σ : State Unit) (a b : ObjRef) :
    capsOfState (twoReply σ a b) (a, tcbCnodeIndex 0) = some (.replyCap b ∅) := by
  simp (config := { decide := true }) [capsOfState, twoReply, replyTcb, capOf, tcbCnodeMap, tcbCnodeIndex,
    Function.update_apply]

/-- `hooks.hYield` forces every object into one label. -/
theorem hYield_refutable {L : Type} (aag : PASA L) (σ : State Unit) (a b : ObjRef) (hab : aag.objAbs a ≠ aag.objAbs b) :
    ¬ ∀ (σp : State Unit) sc', YieldPre aag sc' σp := fun h =>
  have hp : PasRefined aag (twoReply σ a b) :=
    (h (twoReply σ a b) 0 none ((), twoReply σ a b) (by simp [NonDet.when]; rfl)).2.1
  hab (hp.replyCapLabel (a, tcbCnodeIndex 0) b ∅ (twoReply_cap σ a b))

/-- `delSrc` fails for a refined policy whose subject holds two copies of a cap. -/
theorem delSrc_refutable (σ0 : State Unit) (a : ObjRef) :
    PasRefined (wsAag (twoReply σ0 a a) a) (twoReply σ0 a a) ∧
    ¬ ∀ sl src c, (wsAag (twoReply σ0 a a) a).objAbs sl.1 = (wsAag (twoReply σ0 a a) a).subject → ∀ s : State Unit,
      PasRefined (wsAag (twoReply σ0 a a) a) s → capsOfState s src = some c →
      ∀ x ∈ ((capDeleteOne sl : SMonad Unit Unit) s).1, capsOfState x.2 src = some c := by
  refine ⟨wsAag_refined _ _, fun h => ?_⟩
  have hg : ∀ (σ : State Unit) (i : Nat), i = 0 ∨ i = 1 → σ.kheap = (twoReply σ0 a a).kheap →
      ((getCap (a, tcbCnodeIndex i) : SMonad Unit Cap) σ).1 = {(.replyCap a ∅, σ)} := fun σ i hi e => by
    rcases hi with rfl | rfl <;>
      simp (config := { decide := true }) [getCap, getObject, e, twoReply, replyTcb, tcbCnodeMap, NonDet.getsThe,
        readObject, NonDet.assertOpt, Bind.bind, NonDet.bind, Pure.pure, NonDet.pure, tcbCnodeIndex,
        Function.update_apply]
  have nf : ¬ isFinalCap' (.replyCap a ∅) (twoReply σ0 a a) := by
    rintro ⟨cref, e⟩
    have m : ∀ i, i = 0 ∨ i = 1 → (a, tcbCnodeIndex i) = cref := fun i hi => by
      have : (a, tcbCnodeIndex i) ∈ ({cref} : Set CslotPtr) := by
        rw [← e]
        exact ⟨.replyCap a ∅, hg _ i hi rfl, Set.nonempty_iff_ne_empty.1
          ⟨.objRef a, by simp [genObjRefs, objRefs], by simp [genObjRefs, objRefs]⟩⟩
      simpa using this
    have ne01 : tcbCnodeIndex 0 ≠ tcbCnodeIndex 1 := by decide
    exact ne01 (Prod.mk.inj ((m 0 (Or.inl rfl)).trans (m 1 (Or.inr rfl)).symm)).2
  let P : Unit × State Unit → Prop := fun x => capsOfState x.2 (a, tcbCnodeIndex 0) = some .nullCap
  have mb : ∀ {α : Type} {m : SMonad Unit α} {f : α → SMonad Unit Unit} {s : State Unit} (v : α) (s' : State Unit),
      (v, s') ∈ (m s).1 → (∃ r ∈ (f v s').1, P r) → ∃ r ∈ ((m >>= f) s).1, P r :=
    fun v s' h1 ⟨r, h2, h3⟩ => ⟨r, ⟨(v, s'), h1, h2⟩, h3⟩
  have run : ∃ x ∈ ((capDeleteOne (a, tcbCnodeIndex 0) : SMonad Unit Unit) (twoReply σ0 a a)).1,
      P x := by
    have g : ∀ σ : State Unit, σ.kheap = (twoReply σ0 a a).kheap →
        (Cap.replyCap a ∅, σ) ∈ ((getCap (a, tcbCnodeIndex 0) : SMonad Unit Cap) σ).1 := fun σ e => by
      rw [hg σ 0 (Or.inl rfl) e]; rfl
    have hs : ∀ σ : State Unit, σ.kheap = (twoReply σ0 a a).kheap →
        ((), { σ with kheap := Function.update σ.kheap a (some (.tcb { replyTcb a with tcbCtable := .nullCap })) }) ∈
          ((setCap .nullCap (a, tcbCnodeIndex 0) : SMonad Unit Unit) σ).1 := fun σ e => by
      simp (config := { decide := true }) [setCap, getObject, setObject, e, twoReply, replyTcb, NonDet.getsThe,
        readObject, NonDet.assertOpt, NonDet.assert, NonDet.get, NonDet.put, Bind.bind, NonDet.bind, Pure.pure,
        NonDet.pure, tcbCnodeIndex, aType]
    have hp : ∀ σ : State Unit, ((), σ) ∈ ((postCapDeletion .nullCap : SMonad Unit Unit) σ).1 := fun σ => by
      unfold postCapDeletion; exact Set.mem_singleton _
    unfold capDeleteOne
    refine mb _ _ (g _ rfl) ?_
    unfold NonDet.«unless»
    split
    case isTrue hn => cases hn
    refine mb false (twoReply σ0 a a) (show (false, _) = (decide _, _) by rw [decide_eq_false nf])
      (mb () (twoReply σ0 a a) rfl ?_)
    unfold emptySlot
    refine mb _ _ (g _ rfl) ?_
    split
    case isTrue hn => cases hn
    refine mb _ _ rfl ?_
    refine mb _ _ rfl ?_
    refine mb _ _ rfl ?_
    refine mb () _ ⟨_, rfl, rfl⟩ ?_
    refine mb () _ ⟨_, rfl, (((), _), _), ⟨rfl, rfl⟩, rfl⟩ ?_
    refine mb () _ ⟨_, rfl, rfl⟩ ?_
    refine mb () _ (hs _ rfl) ⟨_, hp _, ?_⟩
    simp (config := { decide := true }) [P, capsOfState, capOf, tcbCnodeMap, tcbCnodeIndex, Function.update_apply]
  obtain ⟨x, hx, e⟩ := run
  have := h _ _ _ (wsAag_own _ _) _ (wsAag_refined _ _) (twoReply_cap σ0 a a) x hx
  rw [e] at this
  cases this

end

end Fl4ProofsA64.P4

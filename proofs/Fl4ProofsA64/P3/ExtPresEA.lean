/-
P3x (aarch64, a64p8 W4-p3x V1): **the exception-monad layer of the `NE` calculus**. `PresE R m` is `PresR R m.run`
for `m : NonDetE (State Unit) ε α`; `PIE` is the class, `pie` the tactic (`pi` plus the `NonDetE` combinators:
bind, lift, throw, `catch`, `whenE`, `mapMEx`). No premise; new module.
-/
import Fl4ProofsA64.P3.ExtPresDelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec

noncomputable section

/-- `PresR R` of an exception-monad computation. -/
def PresE {ε α : Type} (R : State Unit → State Unit → Prop) (m : NonDetE (State Unit) ε α) : Prop :=
  PresR R (ExceptT.run m)

namespace PresE
variable {R : State Unit → State Unit → Prop} [PreO R] {ε α β : Type}

theorem pure (a : α) : PresE R (Pure.pure a : NonDetE (State Unit) ε α) := PresR.pure _

theorem bind {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β} (hm : PresE R m)
    (hf : ∀ a, PresE R (f a)) : PresE R (m >>= f) := by
  show PresR R (NonDet.bind (ExceptT.run m) (ExceptT.bindCont f))
  refine PresR.bind hm ?_
  intro r
  cases r with
  | ok a => exact hf a
  | error e => exact PresR.pure _

theorem lift {m : NonDet (State Unit) α} (h : PresR R m) : PresE R (NonDetE.liftE (ε := ε) m : NonDetE (State Unit) ε α) :=
  PresR.bind h (fun _ => PresR.pure _)

theorem throw (e : ε) : PresE R (NonDetE.throwError e : NonDetE (State Unit) ε α) := PresR.pure _

theorem throwOpt (e : ε) (o : Option α) : PresE R (NonDetE.throwOpt e o) := by
  cases o <;> exact PresR.pure _

theorem ite' {P : Prop} {d : Decidable P} {a b : NonDetE (State Unit) ε α} (ha : PresE R a) (hb : PresE R b) :
    PresE R (@ite _ P d a b) := by
  by_cases h : P
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem catch' {m : NonDetE (State Unit) ε α} {h : ε → NonDet (State Unit) α} (hm : PresE R m)
    (hh : ∀ e, PresR R (h e)) : PresR R (NonDetE.catch m h) := by
  refine PresR.bind hm ?_
  intro r
  cases r with
  | ok a => exact PresR.pure _
  | error e => exact hh e

end PresE

class PIE {ε α : Type} (R : State Unit → State Unit → Prop) (m : NonDetE (State Unit) ε α) : Prop where
  pres : PresE R m

macro "pie" : tactic => `(tactic|
  repeat' (first
    | exact PIE.pres
    | exact PI.pres
    | refine PresE.bind ?_ (fun _ => ?_)
    | refine PresE.lift ?_
    | refine PresE.ite' ?_ ?_
    | refine PresE.catch' ?_ (fun _ => ?_)
    | exact PresE.throw _
    | exact PresE.throwOpt _ _
    | exact PresE.pure _
    | (simp only [NonDetE.unlessE, NonDetE.whenE, NonDetE.returnOk]; done)
    | simp only [NonDetE.unlessE, NonDetE.whenE]
    | refine PresR.bind_pure _ _ ?_
    | refine PresR.bind ?_ (fun _ => ?_)
    | refine PresR.when ?_
    | refine PresR.unless' ?_
    | refine PresR.ite' ?_ ?_
    | exact PresR.modify _ (fun _ => NeR.of_eq rfl rfl)
    | dsimp only
    | split))

/-- A `NonDet` instance is an exception-monad instance after `liftE`. -/
instance {ε α : Type} {R : State Unit → State Unit → Prop} [PreO R] (m : NonDet (State Unit) α) [h : PI R m] :
    PIE R (NonDetE.liftE (ε := ε) m) := ⟨PresE.lift h.pres⟩

end

end Fl4ProofsA64.P3.Sched

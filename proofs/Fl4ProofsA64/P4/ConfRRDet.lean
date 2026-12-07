/-
P4 (DESIGN.md §9), confidentiality **C3x, composing `reads_respects`** .

C1 already has the relational bind with a hoare postcondition (`EquivValid.bind`, `mapMx`, `ite`, `liftM`); C3x adds what the extra-cap
transfer needs on top, for `State Unit` and `ReadsRespects`:

* `ReadsRespects.of_ndsim`: a computation with `NdSim` at every pair of related states satisfying `P` (a read-only deterministic lookup,
  C3i) is `ReadsRespects`; `NdSim.keep`: such a computation leaves the state alone (for the hoare side of the bind);
* `ReadsRespects.bindE`: sequencing in the exception monad, the results compared as `Except` values (equal in both runs);
* `ReadsRespects.catch`: `constOnFailure`/`emptyOnFailure` with a constant handler.

**Not yet used** (written for C3x-B, the copied-cap branch of the extra-cap loop, whose `capInsert` is a chain of steps composed with `bindE`).
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfExtraLookup

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

theorem ReadsRespects.of_ndsim {α : Type} (aag : PASA L) (l : L) {P : State Unit → Prop} {m : NonDet (State Unit) α}
    (h : ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → P s → P t → NdSim m s t) : ReadsRespects aag l P m := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨-, hM, -, -, hD'⟩ := h s t hI hA hs ht
  obtain ⟨hx2, hx'⟩ := hM x hx
  have e : y = (x.1, t) := hD'.1 hy hx'
  subst e
  rw [hx2]
  exact ⟨rfl, hI, hA⟩

/-- A read-only computation (`NdSim` at a state and itself) leaves the state alone. -/
theorem NdSim.keep {α : Type} {m : NonDet (State Unit) α} {s : State Unit} (h : NdSim m s s) :
    ∀ z ∈ (m s).1, z.2 = s := fun z hz => (h.2.1 z hz).1

/-- Sequencing in the exception monad, the results compared as `Except` values (equal in both runs). `hv` carries the first half's
postcondition (on `ok` results) into the second half's precondition. -/
theorem ReadsRespects.bindE {ε α β : Type} (aag : PASA L) (l : L) {P Q : State Unit → Prop} {Pg : α → State Unit → Prop}
    {m : NonDetE (State Unit) ε α} {f : α → NonDetE (State Unit) ε β}
    (hm : ReadsRespects aag l P (ExceptT.run m))
    (hv : NonDet.Valid Q (ExceptT.run m) fun r s => ∀ a, r = .ok a → Pg a s)
    (hf : ∀ a, ReadsRespects aag l (Pg a) (ExceptT.run (f a))) :
    ReadsRespects aag l (fun s => P s ∧ Q s) (ExceptT.run (m >>= f)) := by
  show ReadsRespects aag l _ (NonDet.bind (ExceptT.run m) (fun e => ExceptT.bindCont f e))
  refine EquivValid.bind (Pg := fun r s => ∀ a, r = .ok a → Pg a s) (fun r => ?_) hm hv
  cases r with
  | error e => exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
  | ok a => exact EquivValid.mono (hf a) (fun s hs => hs a rfl)

/-- `constOnFailure c m`/`emptyOnFailure`: the handler is the constant `c`. -/
theorem ReadsRespects.catch {ε α : Type} (aag : PASA L) (l : L) {P : State Unit → Prop} {m : NonDetE (State Unit) ε α} (c : α)
    (hm : ReadsRespects aag l P (ExceptT.run m)) :
    ReadsRespects aag l (fun s => P s ∧ True) (NonDetE.catch m fun _ => NonDet.pure c) := by
  unfold NonDetE.catch
  refine EquivValid.bind (Q := fun _ => True) (Pg := fun _ _ => True) (fun r => ?_) hm (fun _ _ _ _ => trivial)
  cases r with
  | error e => exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
  | ok a => exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)

end

end Fl4ProofsA64.P4

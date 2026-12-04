/-
P3 (line mmuAD, Stage 3 Wave 2, IPC-transfer bridge): **the VT-x view of a derived cap**.

`vkeyF` and `NewOK` are moved here from P3/VmCnodeVtx (definitions unchanged) so the IPC grant's insert record
(P3/IpcGrantTr's `InsRec`) can carry **`VtOK`**: FL4's `derive_cap` (objects.rs l. 208-239) gives a cap with no VT-x
view, or the source's view and `NewOK` (an unmapped table cap is rejected, a frame comes out unmapped and non-EPT).
**`derive_vt`** proves it for `objects.derive_cap`. No named premise.
-/
import Fl4Proofs.P3.CnodeVsW
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical

noncomputable section

/-- **The VT-x / thread view of an FL4 cap** (module docstring). -/
def vkeyF : capability.Cap → Option (Nat × U64 × U64 × Option (U64 × U64))
  | .Thread t => some (0, t, 0#u64, none)
  | .Vcpu w => some (1, w, 0#u64, none)
  | .Ept p l m a v => some (2, p, l, if m then some (a, v) else none)
  | .Frame _ _ _ _ true true a v => some (3, 0#u64, 0#u64, some (a, v))
  | _ => none

/-- **A slot's cap made by a copy** (module docstring): neither an unmapped `Ept` cap nor an EPT-mapped frame cap. -/
def NewOK (c : capability.Cap) : Prop :=
  (∀ p l a v, c ≠ .Ept p l false a v) ∧ ∀ p sz r d a v, c ≠ .Frame p sz r d true true a v

/-- **A copy's cap** (`derive_cap`, `copy`): no VT-x view, or the source's view and `NewOK`. -/
def VtOK (cv c' : capability.Cap) : Prop := vkeyF c' = none ∨ (vkeyF c' = vkeyF cv ∧ NewOK c')

theorem derive_vt {S : Type} {st : machine.Store S} {s : S} {slot : obj.Slot} {c c' : capability.Cap}
    (h : objects.derive_cap st s slot c = ok (.Ok c')) : VtOK c c' := by
  unfold VtOK
  cases c
  case Untyped p sb fi dev =>
    unfold objects.derive_cap at h
    revert h; generalize cdt.ensure_no_children st s slot = r
    cases r with
    | ret v =>
      cases v <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      intro h; subst h; exact Or.inl rfl
    | _ => simp
  case Frame p sz r dv m ept a va =>
    simp only [objects.derive_cap] at h; simp at h; subst h
    exact Or.inl rfl
  case Ept p l m a v =>
    cases m <;> simp [objects.derive_cap] at h
    subst h
    exact Or.inr ⟨rfl, fun p' l' a' v' e => by simp at e, fun p' sz r d a' v' e => by simp at e⟩
  all_goals simp only [objects.derive_cap] at h
  all_goals (repeat' split at h) <;> (simp at h; try subst h; first | exact Or.inl rfl | exact Or.inr ⟨rfl, fun p' l' a' v' e => by simp at e, fun p' sz r d a' v' e => by simp at e⟩)

end

end Fl4Proofs.P3

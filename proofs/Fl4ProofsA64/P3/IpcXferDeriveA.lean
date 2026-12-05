/-
P3 (aarch64, Stage-3 `IpcExtraCapTransferA` R2 item 2): **`derive_cap` against l4v `derive_cap` at a related
spec cap** (`CapRelA`), and what a successful spec derivation tells `cap_insert_dBA`.

* `DeriveRelEqA`: `DeriveRelA` with `CapEqA` for the result (a mapped Stage-2 page-table cap's spec cap is
  related, not equal, to `absCapA`).
* **`derive_relEqA`**: `CnodeCapsA.derive_relA` (every kind; an untyped cap under `NoChildrenRelA`) at any
  `CapRelA`-related spec cap; the mapped page-table cap derives to itself on both sides.
* **`deriveOk_ofA`**: a non-null outcome of l4v `derive_cap` comes from no zombie, keeps a badge, and an untyped
  source is unchanged and has no `cdt` child (`CopyOkA`, as `copyOk_ofA` for the unmasked cap).

Case hypotheses only; no named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.IpcXferLoopSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

/-- `DeriveRelA` with the result's spec cap `CapEqA`-related (module docstring). -/
def DeriveRelEqA (c : capability.Cap) : core.result.Result capability.Cap error.Exc →
    Except SyscallError Cap → Prop
  | .Ok c', .ok a => CapWfA c' ∧ CapEqA c' a ∧ CapRt.EncWf c' ∧ (∀ th, CapValidA th c → CapValidA th c') ∧
      SameBadgeKindA c' c ∧ (c' ≠ .Null → shapeA c' = shapeA c)
  | .Err e, .error e' => SysErrRelA e e'
  | _, _ => False

theorem deriveRelEq_of_absA {c : capability.Cap} {r : core.result.Result capability.Cap error.Exc}
    {r' : Except SyscallError Cap} (h : DeriveRelA c r r') : DeriveRelEqA c r r' := by
  cases r <;> cases r' <;> simp only [DeriveRelA, DeriveRelEqA] at h ⊢
  · exact ⟨h.1, CapEqA.of_abs h.2.1, h.2.2⟩
  all_goals exact h

section
variable {S : Type} {st : machine.Store S}

/-- **`derive_cap` against l4v `derive_cap` at a related spec cap** (module docstring). -/
theorem derive_relEqA (s : S) (σ : State Unit) (slot : obj.Slot) (sl : CslotPtr) (c : capability.Cap) (a : Cap)
    (hca : CapRelA c a) (he : CapRt.EncWf c)
    (hnc : isUtA c = true → NoChildrenRelA (st := st) s σ slot sl) :
    ∃ r, objects.derive_cap st s slot c = ok r ∧ ∃ r',
      (deriveCap (Z := Unit) sl a).run σ = ({(r', σ)}, False) ∧ DeriveRelEqA c r r' := by
  obtain ⟨r, hr, r', hr', hrel⟩ := derive_relA s σ slot sl c hca.1 he (fun h => hnc (by
    revert h; cases c <;> simp [isUtA]))
  have hgen : absCapA c = a → ∃ r, objects.derive_cap st s slot c = ok r ∧ ∃ r',
      (deriveCap (Z := Unit) sl a).run σ = ({(r', σ)}, False) ∧ DeriveRelEqA c r r' := by
    rintro rfl
    exact ⟨r, hr, r', hr', deriveRelEq_of_absA hrel⟩
  cases c with
  | PageTable p m asid va =>
    cases m
    · exact hgen hca.2
    · obtain ⟨asid', va', rfl, -, -⟩ := CapEqA.pt_mapped_iff.mp hca.2
      exact ⟨_, rfl, _, rfl, hca.1, hca.2, he, fun _ h => h, trivial, fun _ => rfl⟩
  | _ => exact hgen hca.2

end

/-- **A non-null spec derivation** (module docstring). -/
theorem deriveOk_ofA {σ : State Unit} {sl : CslotPtr} {a an : Cap}
    (hd : (deriveCap (Z := Unit) sl a).run σ = ({(.ok an, σ)}, False)) (hn : an ≠ .nullCap) :
    CopyOkA σ sl a an := by
  refine ⟨fun p n z e => ?_, fun r b rs e _ => ?_, fun dv p b i e => ?_⟩
  · subst e
    exact hn (run_single_okA hd).symm
  · rcases e with rfl | rfl
    · rw [← run_single_okA hd]; rfl
    · rw [← run_single_okA hd]; rfl
  · subst e
    unfold Fl4SpecA64.deriveCap at hd
    rw [ExceptT.run_bind, nd_bind_singleA (ensureNoChildren_runA σ sl)] at hd
    by_cases hc : ∃ x, σ.cdt x = some sl
    · simp only [hc, ↓reduceIte] at hd
      exact (run_single_errA hd).elim
    · simp only [hc, ↓reduceIte] at hd
      exact ⟨(run_single_okA hd).symm, hc⟩

end
end Fl4ProofsA64.P3.Endp

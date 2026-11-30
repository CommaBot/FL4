-- GENERATED from Fl4Proofs/P2/E2EV.lean by port_p2_a64.py (do not edit; rerun the script)
/-
P2 (line lvm, gen 4): **end to end with rule 7 and the hardware step** (`serializable_e2eV`), beside
`E2E.serializable_e2e`.

`E2E.Paths` / `Fl4Step` / `Exec` are stated for `OwnMap.own`, under which every VCPU word is the gate's, so
#104's local VM paths (which write `v.PENDING` and other VCPU words under `lock v`) cannot be listed. This
module states the same chain for `OwnMapV.ownV` (rule 7) and adds the hardware's writes as steps:

* `PathsV` / `MapsV` / `Fl4StepV`: `E2E.Paths` / `Maps` / `Fl4Step` with `ownV K`, `RegionOKV`, `UserOKV`
  ([J], as before).
* `HwStepV K s v a x` [P]: the hardware's write `a := x` while `v`'s bound thread runs in the guest: the
  change is one `OwnMapV.VmRunFrame` allows (a non-binding word of `v`), of a kernel word, and no core holds
  `lock v`. `HwStepV.hwWr` turns it into `Serial.HwWr`, whose per-word content is `VmRunFrame.foreign`.
* `ExecV`: executions with core steps (`Fl4StepV`) and hardware steps (`HwStepV`).
* **`serializable_e2eV`**: where an `ExecV` reaches a state with no local path in progress, memory is the
  serial run of the completed entries (hardware writes included) in completion order. Same shape as
  `serializable_e2e`, which stays as it is.
* **Lifting the existing paths** (`LocalPath.liftV`, `PathsV.ofPaths`): every `LocalPath` for `own` is one
  for `ownV` once its `ReadSet` has no non-binding VCPU word (`NoVcpuRd` [W], per path, gen 5: `VData`; a
  binding word is the gate's under both maps; a word it writes, or reads under a held owner, is never a VCPU
  word, as `own` gives those to the gate). A maximal `own` read set fails `NoVcpuRd` (`E2EVTop`). `move` / `dec_alt`'s
  per-write checks lift for every step (`OwnMapV.stepOKV_of_stepOK`: rule 7's owners depend on no memory
  word), through `IsProgOn` (at `mguard st`, a narrowing of `st`) and `interp_mguard_mono`.

Premises beyond `serializable_e2e`'s: `RegionOKV` / `UserOKV` [J] in place of `RegionOK` / `UserOK`;
`HwStepV` [P] for each hardware step (`VmRunFrame`'s sources, and that no core holds `lock v` while the
guest runs, `SerialHw`'s module docstring); for a lifted path, `NoVcpuRd` [W].

AArch64 copy (P2-A64I gen 8, `xtask/scripts/port_p2_a64.py`): the section `mono` (`interp_mguard_mono`) only;
the `ownV` lifting and the hardware-step chain are not ported.
-/
import Fl4ProofsA64.P2.E2E
import Fl4ProofsA64.P2.OwnMapVcpu
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EV
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2E Fl4ProofsA64.P2.OwnMapV

noncomputable section
open Classical

/-! ## Lifting a run on `mguard` to a weaker check -/

section mono
variable {S A X : Type} {st : machine.Store S} {ar : machine.Arch A}

/-- A run that passes `mguard`'s check `Q` passes every weaker check `Q'`. -/
theorem interp_mguard_mono {Q Q' : S → S → Prop} (hQ : ∀ x y, Q x y → Q' x y) (p : SProg X) :
    ∀ (s : S) (a : A) (r : X × S × A), interp (mguard st Q) ar p s a = ok r →
      interp (mguard st Q') ar p s a = ok r := by
  have mw : ∀ {s s'' : S} {m : Result S},
      (do let s' ← m; if Q s s' then ok s' else fail .panic) = ok s'' →
      (do let s' ← m; if Q' s s' then ok s' else fail .panic) = ok s'' := by
    intro s s'' m h
    obtain ⟨hm, hq⟩ := mchk (st := st) h
    exact bok.mpr ⟨_, hm, by rw [if_pos (hQ _ _ hq)]⟩
  induction p with
  | ret x => intro s a r h; exact h
  | err e => intro s a r h; exact absurd h fail_not_ok
  | rd q k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, hv, ih v s a r hk⟩
  | rdp q k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, hv, ih v s a r hk⟩
  | wr q v k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨s', hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨s', mw hv, ih s' a r hk⟩
  | zero q n k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨s', hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨s', mw hv, ih s' a r hk⟩
  | clr q n k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨s', hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨s', mw hv, ih s' a r hk⟩
  | ksb k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, hv, ih v s a r hk⟩
  | cpu k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, hv, ih v s a r hk⟩
  | masks k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, hv, ih v s a r hk⟩
  | arch op k ih =>
    intro s a r h
    simp only [interp] at h ⊢
    obtain ⟨⟨v, a'⟩, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨(v, a'), hv, ih v s a' r hk⟩

end mono

end
end Fl4ProofsA64.P2.E2EV

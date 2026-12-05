/-
P3 (aarch64, A64-P3-MCS gen 12): **the MCS lemmas for IPC gen 13's two new `SchedOpsEA` operations** (ruling 02:39Z
gen-12 item 3; x86 `P3/IpcEpTail`'s `EpTailHyps.sporadicAssert` / `EpTailHyps.switchTo` instances from
`P3/ScNtfn`'s `unblock_sporadic_refines` and `P3/ScSwitch`'s `possible_switch_to_refines`, ported).

* **`unblock_sporadic_blockedA`** (for `SchedOpsEA.unblockSporadic`): FL4's `endpoint::unblock_sporadic t` of a TCB
  that is not runnable (so in no queue, `SchedSRA.notQueued`) against l4v
  `if_sporadic_cur_sc_assert_refill_unblock_check` of its SC: single outcome, `SchedSRA` after (same `Z`) and the frame
  `MFrA` (from gen 5's `unblock_sporadic_SRA` and gen 10's `UnbFrA.mfr`).
* **`switch_to_runA`** (for `SchedOpsEA.switchTo`): `sched::possible_switch_to t` of a TCB set `Running` on the current
  core against l4v `possible_switch_to`: single outcome, `SchedSRA` after with new ready lists `Q'`, and `MFrA` (from
  gen 4's `possible_switch_to_refinesA` and `MFrA.of_sw`).

IPC's `FootEq` / `KView` follow from `MFrA` at the join (`SchedSRN.not_mwr` + `SKeepA`, as for the other tails).

No named premise. Hypotheses: `ht`, `hkt` (the related TCB), `hnr` (not runnable) / `hrun` (`Running`), `hon` (the
local case), `hst` (`StEqA`, ruled 22:45Z).
-/
import Fl4ProofsA64.P3.ScFrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The sporadic unblock of a blocked thread** (module docstring). -/
theorem unblock_sporadic_blockedA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) (hnr : Fl4SpecA64.runnable x.tcbState = false) :
    endpoint.unblock_sporadic st s t ⦃ s' => ∃ σ',
      Fl4SpecA64.ifSporadicCurScAssertRefillUnblockCheck (Z := Unit) x.tcbSchedContext σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  obtain ⟨x', hk', hsct⟩ := H.sch.tcb t ht
  rw [hkt] at hk'; cases hk'
  have hnq := (H.notQueued hkt hnr).2
  rw [endpoint_unblock_sporadic_eqA]
  refine WP.spec_mono (unblock_sporadic_SRA H ht true (fun h => absurd h hnq)) ?_
  rintro s' ⟨σ', h1, H', F⟩
  exact ⟨σ', by rw [hsct]; exact h1, H', F.mfr H.toSchedSRN⟩

/-- **`possible_switch_to` of a thread set `Running`** (module docstring). -/
theorem switch_to_runA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) (hrun : x.tcbState = .running)
    (hon : L.mem s (affA t) = L.cpu s) (hst : StEqA Z.T (L.mem s) σ) :
    sched.possible_switch_to st s t ⦃ s' => ∃ σ' Q',
      Fl4SpecA64.possibleSwitchTo (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRA st { Z with Q := Q' } m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  refine WP.spec_mono (possible_switch_to_refinesA H t ht hon (fun y hy => by
    rw [hkt] at hy; cases hy; rw [hrun]; rfl) hst) ?_
  rintro s' ⟨σ', Q', h1, hk, hw, H'⟩
  exact ⟨σ', Q', h1, H', MFrA.of_sw hk hw⟩

end

end

end Fl4ProofsA64.P3.Sched

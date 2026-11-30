-- GENERATED from Fl4Proofs/P2/InvPmRoE.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line pte, generation 16): `roA` discharged — the PageMap slot with only [P] premises (`…Pm3`)

* **`pm_roAG`**: gen 12's [W] `PmRoAccW` at `PmPreG` under `RegionOKP K` (invj's `invURoTrW_of` route): `Once` of
  `R.invBodyPmG` at the entry (`pm_entOnce`, P2/InvPmRoD.lean), carried to every alternative `s'` by `once_agreeJ`
  over the accepted run on `guard st (PmRSU s) (PmWSU s)` (`pm_accU_of_blkG` with `pm_blkG`, turned into the tree
  by `pm_isProgOn` / `inv_hp`); the alternative agrees with `s` on `PmRSU s`, the kernel base, the core and the
  masks (`Alt`). (invj's `once_meetG` moves `Once` between read sets along a guarded run; here the read set is the
  path's own `PmRSU` from the start, so it is not needed.)
* `PmObl7` = [P] `cs`, [P] `lk`; `pmPathsK` (`pmPathsJ` with `roA := pm_roAG`), `StartPmK`, `pm_hSFQK`,
  **`serializable_fl4_localW11PRIPm3`**.

Premises of `serializable_fl4_localW11PRIPm3` beyond `serializable_fl4_localW11PR`'s (`B : PmObl7`): [P] `cs` (the
core set is below 64), [P] `lk` (the locks survive a user write). No [W], no [J].

No new named premise. New module; no existing statement changes.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.

AArch64 copy (P2-A64I gen 8, `xtask/scripts/port_p2_a64.py`): the decode is AArch64's (`dpm_runA2`, `P2/InvPmRunA.lean`);
rule 8: the walk reads the tagged `IoRSR (ptU K) s` (`pmRSU_ioRSR`, the `…R` `IoPre` lemmas, `invCM_hmidR`);
`pmFinG`'s buffer words are the [J] premise `hbuf : InvBufJ8` (x86_64: P3 `invBufJ8_of`). A line
`-- a64: not ported` marks a declaration left out; other deltas are marked `-- a64:`.
Gen 12 (Architect 05:53Z, in place): no `K.vcpus = ∅` (`GateEp` drops it, `PmPreG` carries the [J] `VcKsA` / `VcTabA`);
`pmAccN`, `pm_tailOnce`, `pm_decOnce`, `pm_entOnce` take [J] `hK`, `pm_replyOnce` [J] `hK` and `hks`
(`pmRSU_ioRSR`, `nsK_of hK.base`); `pm_roAG`'s statement is unchanged.
-/
import Fl4ProofsA64.P2.InvPmRoD
import Fl4ProofsA64.P2.InvPmMvC
import Fl4ProofsA64.P2.InvPmLPG7  -- a64: `pm_blkG`
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.E2EV
open Fl4ProofsA64.P2.E2E (Once ReadOnce StartAt SP)
open Fl4Proofs.P2.Serial (Cfg Init ArmInv NoLoc RunAll)
open Fl4ProofsA64.P2.OwnMap (KLayout own region TcbSlot NullOrFrame fld)

noncomputable section

section ro
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
variable {A : Type} {ar : machine.Arch A}

/-- **`roA` at `PmPreG`** (gen 12's [W] `PmRoAccW`, proved; module docstring). -/
theorem pm_roAG (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st) (hK : RegionOKP K) {number : I64} {m : U64 → U64}
    (hbuf : ∀ s, PmPreG st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s) :  -- a64: [J]
    PmRoAccW st ar number p K Locks m (R.invBodyPmG number p) (PmPreG st Cs Ω Sg Ac Locks p K m) := by
  intro s s' a r hE hac Al _
  obtain ⟨s1, a1, h0⟩ := hac
  have hg := pm_accU_of_blkG (number := number) hA hK (pm_blkG hA hK hbuf) s a s1 a1 hE h0
  have hp := pm_isProgOn (st := st) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (Locks := Locks) (p := p) (K := K)
    (μ := m) hA hK number
  rw [inv_hp hp (Narrow.guard _ _ _) (AltOf.pre hE.1) a] at hg
  have h0' : interp st ar (R.invBodyPmG number p) s a = ok (true, s1, a1) := by
    rw [← inv_hp hp (Narrow.self st) (AltOf.pre hE.1) a]; exact h0
  have hent := pm_entOnce (number := number) hA hK hbuf s a _ hE ⟨s1, a1, h0⟩ h0'
  exact once_agree hm  -- a64: P2-A64S `SlOnceL` (x86_64 `once_agreeJ`)
    (fun w hw => hw.1) (fun w hw => hw.1) _ (pm_noZero number p) s s' a _ ∅ ∅ Al.ksb Al.cpu
    Al.masks Al.read hg hent

end ro

-- a64: not ported section slot / top (`PmObl7`, chain state)

end
end Fl4ProofsA64.P2.E2EP

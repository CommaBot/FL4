/-
# P2 (AArch64, line P2-A64I gen 8): the PageMap local path with `blk`, `mv` and `roA` proved (no [W])

AArch64 only (hand-written). x86_64's user-word route (`pm_localPathU`, `P2/InvPmU.lean`) at the start fact `PmPreG`
(`P2/InvPmPdw.lean`), program `R.invBodyPmG`, every run-level obligation proved:

* `PmHufG` (the shape of the [J] premise `huf`: a user-word write keeps `PmPreG`, the locks, `PmRSU` / `PmWSU` and
  `IoDS`; gen 7's `huf` type, named);
* **`pm_localPathA`**: `pm_localPathU` at `Pre := PmPreG`, `RS / WS / DS = PmRSU / PmWSU / IoDS`, with
  - `hacc := pm_accU_of_blkG … (pm_blkG …)` (gen 7, `P2/InvPmLPG7.lean`);
  - `hmv := pm_mvG hA hK hU hbuf` (`P2/InvPmMvC.lean`, x86_64 pte gen 15's `move`: the accepted run on the checked
    store `gd st (PmRSU s) (PWs …)` by `inv_acc_genR`, the block from `pmAccG2` and `pmFinG`, then
    `OwnMap.run_gds_mguard` and `interp_mguard_mono` with `stepOKV_of_stepOK hK.base`);
  - `hroA := pm_roAG hA hm hK hbuf` (`P2/InvPmRoE.lean`, x86_64 pte gen 16's `roA`: `Once` of `R.invBodyPmG` at the
    entry over the rule-8-tagged `IoRSR (ptU K)` reads, `pm_entOnce`, carried to every alternative by `once_agree`
    along the accepted run on `guard st (PmRSU s) (PmWSU s)`);
  - gen 6's `pm_dec`, `pm_ra`, `pm_ro`, `pm_isProgOn` (`alt_pmU`) and `pm_noZero`, restricted to `PmPreG`.

(Gen 8 pruned the intermediate tops `pm_localPathG5` / `G6` / `G7` / `G8`, whose [W] premises this one discharges.)

Named premises of `pm_localPathA`: `hA`; [J] `hK : RegionOKP K`, [J] `hU : UserOKP K`; [P] `hm`; [J] `hbuf`
(`InvBufJ8` at every `PmPreG` state: the caller's 128 buffer words are aligned user words); [J] `huf`; inside
`PmPreG`: [P] `CurUnbound` (`GateEp`), [J] `PmVs` (`VsLayA`, no table at 0), [J] the start facts `PmEx`, `PmRoot`,
and (gen 12) [J] `VcKsA`, [J] `VcTabA` (the VCPU placements; `GateEp` no longer carries `K.vcpus = ∅`). No [W].
Gen 12: the statement of `pm_localPathA` is unchanged; its `Pre` (`PmPreG`) gained `VcKsA` / `VcTabA` and lost
`K.vcpus = ∅` (inside `GateEp`).
-/
import Fl4ProofsA64.P2.InvPmMvC
import Fl4ProofsA64.P2.InvPmLPG7
import Fl4ProofsA64.P2.InvPmRoE
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

variable (st) in
/-- [J] (shape) **A user-word write keeps the PageMap start fact and the path's sets** (the `huf` of
`pm_localPathA`). -/
def PmHufG (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayoutP) (μ : U64 → U64) :
    Prop :=
  ∀ s b v, PmPreG st Cs Ω Sg Ac Locks p K μ s → b ∈ K.user → Aligned b →
    PmPreG st Cs Ω Sg Ac Locks p K μ (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      PmRSU st K Locks (L.wr s b v) = PmRSU st K Locks s ∧ PmWSU st K Locks (L.wr s b v) = PmWSU st K Locks s ∧
      IoDS (st := st) (L.wr s b v) = IoDS (st := st) s

/-- **The AArch64 PageMap local path at `PmPreG`, no [W]** (module docstring). Premises: `hA`, [J] `hK`, [J] `hU`,
[P] `hm`, [J] `hbuf`, [J] `huf`. -/
noncomputable def pm_localPathA (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hU : UserOKP K)
    (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    (hbuf : ∀ s, PmPreG st Cs Ω Sg Ac Locks p K μ s → InvBufJ8 st K.toKLayout s)
    (huf : PmHufG st Cs Ω Sg Ac Locks p K μ) :
    E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout μ) (· ∈ K.user) :=
  pm_localPathU (K := K) (m0 := μ) (Locks := Locks) ar hA hK hU number p hm
    (P := PmPreG st Cs Ω Sg Ac Locks p K μ) (fun _ h => h.1.2.1.1.1.1) (fun _ h => h.1.2.2.ub)
    (pm_accU_of_blkG hA hK (pm_blkG hA hK hbuf)) (fun s a r hE => pm_dec hA hK hE.2.2.2.2.1 number s a r hE.1)
    (pm_mvG hA hK hU hbuf) (fun s s' a r0 r hE => pm_ra hA hK hE.2.2.2.2.1 number s s' a r0 r hE.1) huf (R.invBodyPmG number p)
    ((pm_isProgOn hA hK number).mono (fun _ hy => by
      obtain ⟨s0, hP, Al⟩ := hy
      exact ⟨s0, hP.1, alt_pmU Al⟩))
    (pm_noZero number p) (pm_roAG hA hm hK hbuf) (fun s s' a r hE => pm_ro hA hK hE.2.2.2.2.1 number s s' a r hE.1)

end

end Fl4ProofsA64.P2.E2EP

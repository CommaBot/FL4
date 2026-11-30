/-
# P2 (AArch64, line P2-A64I gen 8): the PageMap local path with `blk`, `mv` and `roA` proved (no [W])

AArch64 only (hand-written). Gen 7's `pm_localPathG7` (`P2/InvPmLPG7.lean`) with its [W] `hmv : PmMoveW` discharged by
`pm_mvG` (`P2/InvPmMvC.lean`, x86_64 pte gen 15's `move` at `PmPreG`: the accepted run on the checked store
`gd st (PmRSU s) (PWs …)` by `inv_acc_genR`, the block from `pmAccG2` and `pmFinG`, then `OwnMap.run_gds_mguard` and
`interp_mguard_mono` with `stepOKV_of_stepOK hK.base`):

* `PmHufG` (the shape of the [J] premise `huf`: a user-word write keeps `PmPreG`, the locks, `PmRSU` / `PmWSU` and
  `IoDS`; `pm_localPathG7`'s `huf` type, named);
* **`pm_localPathG8`**: `pm_localPathG7` with `hmv := pm_mvG hA hK hU hbuf`;
* **`pm_localPathA`**: `pm_localPathG8` with `hroA := pm_roAG hA hm hK hbuf` (`P2/InvPmRoE.lean`, x86_64 pte gen 16's
  `roA`: `Once` of `R.invBodyPmG` at the entry over the rule-8-tagged `IoRSR (ptU K)` reads, `pm_entOnce`, carried to
  every alternative by `once_agree` along the accepted run on `guard st (PmRSU s) (PmWSU s)`) — **no [W]**.

Named premises of `pm_localPathG8`: `hA`; [J] `hK : RegionOKP K`, [J] `hU : UserOKP K`; [P] `hm`; [J] `hbuf`
(`InvBufJ8` at every `PmPreG` state); **[W] `hroA`** (`PmRoAccW`: `ReadOnce` of accepting runs); [J] `huf`; inside
`PmPreG`: [P] `CurUnbound` (`GateEp`), [J] `PmVs`, the start facts `PmEx`, `PmRoot`.

Named premises of `pm_localPathA`: `hA`; [J] `hK : RegionOKP K`, [J] `hU : UserOKP K`; [P] `hm`; [J] `hbuf`; [J] `huf`;
inside `PmPreG`: [P] `CurUnbound`, [J] `PmVs`, [J] `PmEx`, [J] `PmRoot` (start facts). No [W]. No existing statement
changes.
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
`pm_localPathG7`). -/
def PmHufG (Cs Ω Sg Ac : Set U64) (Locks : S → U64 → Prop) (p : localinv.Plan) (K : KLayoutP) (μ : U64 → U64) :
    Prop :=
  ∀ s b v, PmPreG st Cs Ω Sg Ac Locks p K μ s → b ∈ K.user → Aligned b →
    PmPreG st Cs Ω Sg Ac Locks p K μ (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      PmRSU st K Locks (L.wr s b v) = PmRSU st K Locks s ∧ PmWSU st K Locks (L.wr s b v) = PmWSU st K Locks s ∧
      IoDS (st := st) (L.wr s b v) = IoDS (st := st) s

/-- **The AArch64 PageMap local path at `PmPreG`, `blk` and `mv` proved** (module docstring). Premises: `hA`, [J] `hK`,
[J] `hU`, [P] `hm`, [J] `hbuf`, [W] `hroA`, [J] `huf`. -/
noncomputable def pm_localPathG8 (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hU : UserOKP K)
    (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    (hbuf : ∀ s, PmPreG st Cs Ω Sg Ac Locks p K μ s → InvBufJ8 st K.toKLayout s)
    (hroA : PmRoAccW st ar number p K Locks μ (R.invBodyPmG number p) (PmPreG st Cs Ω Sg Ac Locks p K μ))
    (huf : PmHufG st Cs Ω Sg Ac Locks p K μ) :
    E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout μ) (· ∈ K.user) :=
  pm_localPathG7 ar hA hK hU number p hm hbuf (pm_mvG hA hK hU hbuf) hroA huf

/-- **The AArch64 PageMap local path at `PmPreG`, no [W]** (module docstring). Premises: `hA`, [J] `hK`, [J] `hU`,
[P] `hm`, [J] `hbuf`, [J] `huf`. -/
noncomputable def pm_localPathA (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hU : UserOKP K)
    (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    (hbuf : ∀ s, PmPreG st Cs Ω Sg Ac Locks p K μ s → InvBufJ8 st K.toKLayout s)
    (huf : PmHufG st Cs Ω Sg Ac Locks p K μ) :
    E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout μ) (· ∈ K.user) :=
  pm_localPathG8 ar hA hK hU number p hm hbuf (pm_roAG hA hm hK hbuf) huf

end

end Fl4ProofsA64.P2.E2EP

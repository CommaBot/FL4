/-
# P2 (line P2-A64I, generation 6): the AArch64 PageMap local path with `dec` / `ra` / `ro` discharged

AArch64 only (hand-written). `pm_localPath` (`P2/InvPmLP.lean`) at `Pre := PmPreF … K m0` as `pm_localPathG5`
(`P2/InvPmLPG5.lean`), with the decline obligations proved over the rule-8-tagged read set (`P2/InvPmDecR.lean`):
`hdec := pm_dec hA hK number`, `hra := pm_ra hA number`, `hro := pm_ro hA number`.

**`pm_localPathG6`** premises: `hA`, [J] `hK` (`RegionOKP`), [J] `hU` (`UserOKP`), [P] `hm` (`MasksWr`), [W] `hacc`
(`PmAccW`), [W] `hmv` (`PmMoveW`), [J] `huf` (user writes keep `PmPreF` and the sets), and inside `PmPreF`'s `GateEp`
the [P] `CurUnbound`. The [W]s are x86_64's at this point (pte gen 11: `hacc`, `hmv`). No existing statement changes.
-/
import Fl4ProofsA64.P2.InvPmLPG5
import Fl4ProofsA64.P2.InvPmDecR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {K : KLayoutP} {m0 : U64 → U64}
variable {A : Type}

/-- **The AArch64 PageMap local path at `PmPreF`, `dec` / `ra` / `ro` proved** (module docstring). Premises: `hA`,
[J] `hK`, [J] `hU`, [P] `hm`, [W] `hacc`, [W] `hmv`, [J] `huf`. -/
noncomputable def pm_localPathG6 (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hU : UserOKP K)
    (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    (hacc : PmAccW st ar number p K Locks (PmPreF st Cs Ω Sg Ac Locks p K m0))
    (hmv : PmMoveW st ar number p K Locks m0 (PmPreF st Cs Ω Sg Ac Locks p K m0))
    (huf : ∀ s b v, PmPreF st Cs Ω Sg Ac Locks p K m0 s → b ∈ K.user → Aligned b →
      PmPreF st Cs Ω Sg Ac Locks p K m0 (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        PmRS st K Locks (L.wr s b v) = PmRS st K Locks s ∧
        PmWS st K Locks (L.wr s b v) = PmWS st K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) :=
  pm_localPathG5 ar hA hK hU number p hm hacc (pm_dec hA hK number) hmv (pm_ra hA number) (pm_ro hA number) huf

end

end Fl4ProofsA64.P2.E2EP

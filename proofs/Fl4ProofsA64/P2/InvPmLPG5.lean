/-
# P2 (line P2-A64I, generation 5): the AArch64 PageMap local path at its narrowed start fact

AArch64 only (hand-written). `pm_localPath` (`P2/InvPmLP.lean`, x86_64 pte gen 10's statement with the AArch64 [P]
`hub`) at `Pre := PmPreF … K m0` (`InvJA K ∧ PmQF ∧ GateEp`, `P2/InvPmDec.lean`), with

* `hPE` from `PmQF`'s `IoQ` and `hub` from `GateEp.ub` (the start state's [P] `CurUnbound`, Architect 02:01Z);
* the program premise `hpz` from `pm_hpz` with `hpr := pm_prune hA number` (x86_64 pte gen 11's `pm_prune`, ported
  with the rule-8 read restriction): the tree `R.invBodyPmG` of `ProgGenPm*`.

**`pm_localPathG5`** premises: `hA`, [J] `hK` (`RegionOKP`), [J] `hU` (`UserOKP`), [P] `hm` (`MasksWr`), [W] `hacc`
(`PmAccW`), [W] `hdec` (`PmDecW`), [W] `hmv` (`PmMoveW`), [W] `hra` (`PmRaW`), [W] `hro` (`PmRoW` of `R.invBodyPmG`),
[J] `huf` (user writes keep `PmPreF` and the sets). x86_64's remaining [W]s at this point are `hacc` / `hmv`
(`P2/InvPmDec.lean` proves `dec` / `ra` / `ro` there through `alt_ptU`, which rule 8 breaks on AArch64: see
`P2/InvPmDec.lean`'s AArch64 note); `hpr` [J] is discharged. No existing statement changes.
-/
import Fl4ProofsA64.P2.InvPmDec
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV Fl4ProofsA64.P2.OwnMapP

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {K : KLayoutP} {m0 : U64 → U64}
variable {A : Type}

/-- **The AArch64 PageMap local path at `PmPreF`** (module docstring). Premises: `hA`, [J] `hK`, [J] `hU`, [P] `hm`,
[W] `hacc`, [W] `hdec`, [W] `hmv`, [W] `hra`, [W] `hro`, [J] `huf`. -/
noncomputable def pm_localPathG5 (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hU : UserOKP K)
    (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    (hacc : PmAccW st ar number p K Locks (PmPreF st Cs Ω Sg Ac Locks p K m0))
    (hdec : PmDecW st ar number p K Locks m0 (PmPreF st Cs Ω Sg Ac Locks p K m0))
    (hmv : PmMoveW st ar number p K Locks m0 (PmPreF st Cs Ω Sg Ac Locks p K m0))
    (hra : PmRaW st ar number p K Locks m0 (PmPreF st Cs Ω Sg Ac Locks p K m0))
    (hro : PmRoW st ar number p K Locks m0 (R.invBodyPmG number p) (PmPreF st Cs Ω Sg Ac Locks p K m0))
    (huf : ∀ s b v, PmPreF st Cs Ω Sg Ac Locks p K m0 s → b ∈ K.user → Aligned b →
      PmPreF st Cs Ω Sg Ac Locks p K m0 (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        PmRS st K Locks (L.wr s b v) = PmRS st K Locks s ∧
        PmWS st K Locks (L.wr s b v) = PmWS st K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) :=
  pm_localPath (K := K) (m0 := m0) (Locks := Locks) ar hA hK hU number p hm
    (P := PmPreF st Cs Ω Sg Ac Locks p K m0) (fun _ h => h.2.1.1.1.1) (fun _ h => h.2.2.ub)
    hacc hdec hmv hra huf (pm_hpz (pm_prune hA number) hro)

end

end Fl4ProofsA64.P2.E2EP

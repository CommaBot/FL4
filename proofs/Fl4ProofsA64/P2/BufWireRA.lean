/-
# P2 (sync, Track D-a): **`BufSH` along the weak executions `ExecPAR`** (DESIGN §9 item 4, Half 1 (e) on Half 2's model)

`P2/BufWireA.lean` proves `BufSH` of the memory along an `ExecPA` (hardware writes are `Step`s, racy reads read the
memory). `P2/GateExecA.lean`'s `ExecPAR` is the execution of the runtime's model: `StepR (· ∈ K.user)` per core step
(a racy read may return a stale value, `rdsW` / `rdsC`), `HwStepPA` per hardware step. This module does the same
induction on `ExecPAR`. A stale read changes only the reader's phase, never the memory, so `BufSH` of the memory is
untouched; every other core step is a `Step` and takes `bufSH_step`; a serial entry takes `hSerB` (as in
`BufWireA`); a hardware step takes `bufSH_hw`.

* **`bufSH_execR`**: `bufSH_exec` for `ExecPAR` (`exec_safeRunPAR` gives `Allowed`, `ROKP`, `MapsPA` and the epoch
  predicate at every point).
* **`serializable_fl4_localVP_bufR`**: `bufSH_execR` for `fl4LocPB` (`EpochAP`, as `serializable_fl4_localVP_buf`).

No premise beyond `hSerB` (serial entries keep `BufSH`), the same one as `BufWireA`: no [J], [P] or [W] is added. New
module; no existing statement changes.

Not here: `MdbSH` along `ExecPAR`. Its proof (`MdbWireA`) goes through `InvR`'s records (`LocRec`, `RecW`), which
have no weak counterpart: a stale read changes the continuation `k v` of a started path, so the replay record of
the path (`LocRec`) needs a weak version first.
-/
import Fl4ProofsA64.P2.BufWireA
import Fl4ProofsA64.P2.GateExecA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMapP (KLayoutP)
open Fl4ProofsA64.P2.E2EPA (ROKP MapsPA Fl4StepPA HwStepPA PathsPA)
open Fl4ProofsA64.P2.GateExecA (ExecPAR exec_safeRunPAR)
open Fl4Proofs.P2.Serial (Cfg Step StepR Init ArmInv hwCfg)

noncomputable section
open Classical

section wireR
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Q : KLayoutP → (U64 → U64) → Prop} {ι : Type} {LP : PathsPA ι}

/-- **`BufSH` of the memory along an `ExecPAR`** (module docstring), given it at the start and `hSerB` (serial
entries keep it). -/
theorem bufSH_execR (hV : ∀ K e, Q K e → VmLayA K.toKLayout) {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hK0 : ROKP K0) (hM0 : MapsPA K0 s0) (hQ0 : Q K0 s0.mem)
    (hB0 : BufSH st K0.toKLayout s0.mem)
    (hSerB : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPAR Q LP s0 K0 s K → Step s c s' → Fl4StepPA Q LP s K c s' K' → E2E.SerStep s c →
      BufSH st K.toKLayout s.mem → BufSH st K'.toKLayout s'.mem)
    (h : ExecPAR Q LP s0 K0 s K) : BufSH st K.toKLayout s.mem := by
  induction h with
  | refl => exact hB0
  | @step s s' K K' c hp hst hS ih =>
    obtain ⟨hr, hSI, hA, hK, hM, e, hq, -⟩ := exec_safeRunPAR h0 hA0 hK0 hM0 hQ0 hp
    cases hst with
    | step hst =>
      by_cases hs : E2E.SerStep s c
      · exact hSerB hp hst hS hs ih
      · have hKK := hS.keep hs
        subst hKK
        exact bufSH_step hK.1 (hV _ _ hq) hM (Fl4Proofs.P2.Serial.allowed_of_sinvW hSI c) hst hs ih
    | rdsW _ hc _ _ _ =>
      by_cases hs : E2E.SerStep s c
      · exact absurd (by rw [hc]; trivial) (Fl4Proofs.P2.Serial.no_overlapXR h0 hr hs.1 c)
      · rw [hS.keep hs]; exact ih
    | rdsC _ hc _ _ _ =>
      by_cases hs : E2E.SerStep s c
      · exact absurd (by rw [hc]; trivial) (Fl4Proofs.P2.Serial.no_overlapXR h0 hr hs.1 c)
      · rw [hS.keep hs]; exact ih
  | hw hp hh ih =>
    obtain ⟨-, -, -, hK, hM, e, hq, -⟩ := exec_safeRunPAR h0 hA0 hK0 hM0 hQ0 hp
    exact bufSH_hw hK (hV _ _ hq) hM hh ih

end wireR

section fl4R
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **`BufSH` of the memory along an `ExecPAR` of `fl4LocPB`** (module docstring; `hSerB` as `bufSH_execR`). -/
theorem serializable_fl4_localVP_bufR {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hBu0 : BufSH st K0.toKLayout s0.mem)
    (hSerB : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPAR (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPB st ar hA hm) s K c s' K' → E2E.SerStep s c →
      BufSH st K.toKLayout s.mem → BufSH st K'.toKLayout s'.mem)
    (h : ExecPAR (EpochAP st) (fl4LocPB st ar hA hm) s0 K0 s K) : BufSH st K.toKLayout s.mem :=
  bufSH_execR (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0 hBu0 hSerB h

end fl4R

end

end Fl4ProofsA64.P2.E2EVA

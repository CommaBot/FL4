/-
# P2 (sync, w10 S1): **the Delete-with-PTE start along the weak executions** (`ExecPAR`, `ExecPARSer`)

`delSlotPL_startExec` (`P2/DelLkA.lean`) is proved along `ExecPA`. This module proves it along the weak executions of
the runtime's model, through `WireIU.cdtAtL` (`P2/SerRefLkA.lean`):

* **`delSlotPL_startExecR`**: along an `ExecPAR` of `fl4LocPBL`; `hSer` as `serializable_fl4_localVPL_mdbR`
  (serial entries keep `MdbSH`), the [J] `bufU` at σ as `delSlotPL_startExec`.
* **`delSlotPL_startExecSer`**: along an `ExecPARSer`: `hSer` is the execution's own `SerKeep`, and `BufU` at σ is
  **discharged**: `wireIU_execSer` returns `BufSH` of the memory, `bufU_start` gives `BufU` at every σ agreeing with
  it. The only start fact beyond the execution's is `BufSH` of the first memory (`hBu0`, as `serializable_ser`).

No [J], [P] or [W] beyond `delSlotPL_startAt`'s start facts, `hSer` (`ExecPAR`) and `hBu0` (`ExecPARSer`).
-/
import Fl4ProofsA64.P2.SerRefLkA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.OwnMapP (KLayoutP)
open Fl4ProofsA64.P2.E2EP
open Fl4ProofsA64.P2.E2EPA (ROKP MapsPA Fl4StepPA StartAtEP PathsPA)
open Fl4ProofsA64.P2.GateExecA (ExecPAR exec_safeRunPAR)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv)

noncomputable section
open Classical

section fl4R
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {hA : P0.ArchTotal ar} {hm : E2E.MasksWr st}

/-- **The Delete-with-PTE start of `fl4LocPBL` along an `ExecPAR`** (module docstring). -/
theorem delSlotPL_startExecR {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPAR (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPBL st ar hA hm) s K c s' K' → E2E.SerStep s c →
      MdbSH st K.toKLayout s.mem → MdbSH st K'.toKLayout s'.mem)
    (h : ExecPAR (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) {c : U64} {p0 k : E2E.SP} {W : Set U64}
    (hc0 : s.ph c = .loc p0 (.start k) W) (hK : ROKP K) {i : InvArgP S} (hD : DelPremP st i K s.mem) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout s.mem σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hB : BufU st K.toKLayout.heap.tcbs K.toKLayout.user σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = fun l => s.lk l = some c)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = s.mem x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPBL st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K s.mem hK)
      c (fun l => s.lk l = some c) s.mem q := by
  obtain ⟨H, R, hW⟩ := wire_execR (fl4LocPBL_wire st ar hA hm) h0 hA0 hB0.rok hM0 hB0 hMd0 hSer h
  obtain ⟨-, -, -, hK', hM, e, hq, -⟩ := exec_safeRunPAR h0 hA0 hB0.rok hM0 hB0 h
  have hcd := hW.cdtAtL hK'.1 hq.vmLay hM hc0 hμ
  show ∃ q, StartAtEP (EpochAP st) (delSlotPL st ar hA hm i K s.mem hK) c (fun l => s.lk l = some c) s.mem q
  exact delSlotPL_startAt hD σ a hJ hQ hub (by rw [hl]; exact hcd) hB hc hl hμ

/-- **The Delete-with-PTE start of `fl4LocPBL` along an `ExecPARSer`** (module docstring): no `hSer` (the execution's
`SerKeep`), no `BufU` at σ (`BufSH` of the memory from the execution, `bufU_start`). -/
theorem delSlotPL_startExecSer {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem) (hBu0 : BufSH st K0.toKLayout s0.mem)
    (h : ExecPARSer st (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) {c : U64} {p0 k : E2E.SP} {W : Set U64}
    (hc0 : s.ph c = .loc p0 (.start k) W) (hK : ROKP K) {i : InvArgP S} (hD : DelPremP st i K s.mem) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout s.mem σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hc : L.cpu σ = c) (hl : i.Locks σ = fun l => s.lk l = some c)
    (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = s.mem x) :
    ∃ q, StartAtEP (EpochAP st)
      (fl4LocPBL st ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))))) K s.mem hK)
      c (fun l => s.lk l = some c) s.mem q := by
  obtain ⟨hB, H, R, hW⟩ := wireIU_execSer (fl4LocPBL_wire st ar hA hm) (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0
    hMd0 hBu0 h
  obtain ⟨-, -, -, hK', hM, e, hq, -⟩ := exec_safeRunPAR h0 hA0 hB0.rok hM0 hB0 h.toExec
  have hcd := hW.cdtAtL hK'.1 hq.vmLay hM hc0 hμ
  show ∃ q, StartAtEP (EpochAP st) (delSlotPL st ar hA hm i K s.mem hK) c (fun l => s.lk l = some c) s.mem q
  exact delSlotPL_startAt hD σ a hJ hQ hub (by rw [hl]; exact hcd) (bufU_start hq.vmLay hB hμ) hc hl hμ

end fl4R

end

end Fl4ProofsA64.P2.E2EVA

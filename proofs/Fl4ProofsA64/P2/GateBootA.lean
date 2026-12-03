/-
# P2 (sync, gate gen 4): **Half 1 and Half 2 on `fl4LocPBL`**, from the boot witnesses (DESIGN §9 item 4)

The Architect's ruling of 19:58Z, item 3: P2-Sync gen 5's top family `fl4LocPBL` (`P2/DelLkA.lean`: `fl4LocPB` with
the Delete-with-PTE slot started at its own locks' `CdtAtL`, no all-slot `MdbLk` / `NullLk`) is the AArch64 top family
of both halves. This module restates on it what gen 5 stated on `fl4LocPB`, and wires the runtime (`GateExecA`) onto
it:

* **`serializable_fl4_localVPL_buf`** (`serializable_fl4_localVP_buf` for `fl4LocPBL`: `BufSH` of the memory along an
  execution, `hSerB` as `bufSH_exec`) and **`delSlotPL_startAtB`** (`delSlotPL_startAt` with the [J] start fact `bufU`
  from `BufSH` of the memory the start agrees with, `bufU_start`).
* **`w0_serial_mdbL`** / **`w1_serial_mdbL`**: `w0_serial_mdb` / `w1_serial_mdb` (`P2/MdbBootP.lean`) for
  `fl4LocPBL` (`serializable_fl4_localVPL_mdb`; `hSer` as there).
* **`w0_serializable_impl`** / **`w1_serializable_impl`**: `GateExecA.serializable_implPA` for `fl4LocPBL` under
  `EpochAP` from a runtime booted at `w0` / `w1` (its memory the witness's, its ghost maps the witness layout's):
  `ROKP` and the epoch predicate at boot by `boot_epochAP` / `w1_epochAP`.

Hypotheses `hSer` / `hSerB` (serial entries keep `MdbSH` / `BufSH`: the serial kernel's P1 / S1A obligations, as
ruled); `BufSH` at `w0` / `w1` is S1A / Boot's (a hypothesis `hBu0` of `serializable_fl4_localVPL_buf`). No [J], [P]
or [W] beyond the restated theorems'. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.DelLkA
import Fl4ProofsA64.P2.MdbBootP
import Fl4ProofsA64.P2.GateExecA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.E2EA
open Fl4ProofsA64.P2.OwnMap (KLayout region own InW slotOwner)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP ownP)
open Fl4ProofsA64.P2.E2EPA (ROKP PathsPA MapsPA GateEpPA Fl4StepPA ExecPA StartAtEP exec_safeRunPA)
open Fl4ProofsA64.P2.E2EP Fl4ProofsA64.P2.AvoidWA
open Fl4ProofsA64.P2.S1b (KernDetA LkKernelReadsA)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv Perm Held held_disj)

noncomputable section
open Classical

section fl4
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **`BufU` of the memory along an execution of `fl4LocPBL`** (`serializable_fl4_localVP_buf` for `fl4LocPBL`;
`hSerB` as `bufSH_exec`). -/
theorem serializable_fl4_localVPL_buf {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hBu0 : BufSH st K0.toKLayout s0.mem)
    (hSerB : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
      ExecPA (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K → Step s c s' →
      Fl4StepPA (EpochAP st) (fl4LocPBL st ar hA hm) s K c s' K' → E2E.SerStep s c →
      BufSH st K.toKLayout s.mem → BufSH st K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) : BufSH st K.toKLayout s.mem :=
  bufSH_exec (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0 hBu0 hSerB h

variable {st ar hA hm} {K : KLayoutP} {m : U64 → U64} {hK : ROKP K} {c : U64} {hs : U64 → Prop} {μ : U64 → U64}

/-- **Starting the Delete-with-PTE slot of `fl4LocPBL` with `BufU` from `BufSH`** (`delSlotPL_startAt` with
`bufU_start`). Start facts: `InvJA`, `InvQFP`, [P] `CurUnbound`, `CdtAtL` (from the execution:
`delSlotPL_startExec`), and `BufSH` of the memory the start agrees with. -/
theorem delSlotPL_startAtB {i : InvArgP S} (h : DelPremP st i K m) {e : U64 → U64} (he : EpochAP st K e)
    (hBu : BufSH st K.toKLayout μ) (σ : S) (a : A)
    (hJ : InvJA (L := L) K.toKLayout σ) (hQ : InvQFP st i.Cs i.Ω i.Sg i.Ac i.Locks i.p K.toKLayout m σ)
    (hub : CurUnbound K.vcpuOf (L.curW σ)) (hcd : CdtAtL st K.toKLayout (i.Locks σ) σ)
    (hc : L.cpu σ = c) (hl : i.Locks σ = hs) (hμ : ∀ x, Aligned x → x ∉ K.user → L.mem σ x = μ x) :
    ∃ q, StartAtEP (EpochAP st) (delSlotPL st ar hA hm i K m hK) c hs μ q :=
  delSlotPL_startAt (ar := ar) (hA := hA) (hm := hm) (hK := hK) h σ a hJ hQ hub hcd
    (bufU_start he.vmLay hBu hμ) hc hl hμ

end fl4

end

end Fl4ProofsA64.P2.E2EVA

namespace Fl4ProofsA64.P2.GateBootA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEpP (bootKP w1KP boot_epochAP w1_epochAP)
open Fl4ProofsA64.P2.E2EVA (EpochAP fl4LocPBL MdbSH serializable_fl4_localVPL_mdb)
open Fl4ProofsA64.P2.E2EPA (MapsPA ExecPA Fl4StepPA)
open Fl4ProofsA64.P2.GateExecA (ExecPAR IExecPA ghP bootCfg serializable_implPA)
open Fl4Proofs.P2.GateImpl (ICfg IInit IPc Rel)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv NoLoc InvR RunAll)

noncomputable section

variable {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar} {hm : Fl4ProofsA64.P2.E2E.MasksWr bst}

section w0
variable {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
include P

/-- **`MdbS` of the history from `w0`, for `fl4LocPBL`** (`w0_serial_mdb` at `serializable_fl4_localVPL_mdb`). -/
theorem w0_serial_mdbL {s0 s : Cfg U64 U64 U64 U64} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hmem : s0.mem = (bootS kb ib nc r now mt).m) (hM0 : MapsPA (bootKP kb ib nc r now mt) s0)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : Fl4ProofsA64.P2.OwnMapP.KLayoutP} {c : U64},
      ExecPA (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K → Step s c s' →
      Fl4StepPA (EpochAP bst) (fl4LocPBL bst ar hA hm) s K c s' K' → Fl4ProofsA64.P2.E2E.SerStep s c →
      MdbSH bst K.toKLayout s.mem → MdbSH bst K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K) :
    ∃ H R, InvR s0.mem s H R ∧ MdbSH bst K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_fl4_localVPL_mdb bst ar hA hm h0 hA0 (hmem ▸ boot_epochAP P) hM0
    ⟨bootS kb ib nc r now mt, fun b _ _ => by rw [hmem]; rfl, (boot_mdbST (r := r) (now := now) (mt := mt) P).mdbS⟩
    hSer h

/-- **The runtime booted at `w0` is serializable** (`serializable_implPA` for `fl4LocPBL` under `EpochAP`): its
memory the witness's, its ghost maps `bootKP`'s. -/
theorem w0_serializable_impl {E : Type} [DecidableEq E] {idx : U64 → E} {maxHeld : ℕ}
    {ι0 ι : ICfg U64 U64 U64 U64 E} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP}
    (hι : IInit ι0) (htb : ∀ e, ι0.tbl e = none) (hmem : ι0.mem = (bootS kb ib nc r now mt).m)
    (hgh : ι0.gh = ghP (bootKP kb ib nc r now mt) ι0.mem)
    (h : IExecPA (EpochAP bst) (fl4LocPBL bst ar hA hm) idx maxHeld ι0 (bootKP kb ib nc r now mt) ι K)
    (hq : ∀ d, ¬ (ι.pc d).isLoc) (hpd : ∀ d, (ι.pc d).pend = none) :
    ∃ s : Cfg U64 U64 U64 U64, ExecPAR (EpochAP bst) (fl4LocPBL bst ar hA hm) (bootCfg ι0)
      (bootKP kb ib nc r now mt) s K ∧ Rel [] ι s ∧ RunAll s.log ι0.mem ι.mem :=
  serializable_implPA _ hι htb (boot_epochAP (r := r) (now := now) (mt := mt) P).rok hgh
    (hmem ▸ boot_epochAP P) h hq hpd

end w0

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- **`MdbS` of the history from `w1`, for `fl4LocPBL`** (`w1_serial_mdb` at `serializable_fl4_localVPL_mdb`). -/
theorem w1_serial_mdbL {s0 s : Cfg U64 U64 U64 U64} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hmem : s0.mem = (w1S kb ib nc r now mt sl uw).m)
    (hM0 : MapsPA (w1KP kb ib nc r now mt sl uw) s0)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : Fl4ProofsA64.P2.OwnMapP.KLayoutP} {c : U64},
      ExecPA (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K → Step s c s' →
      Fl4StepPA (EpochAP bst) (fl4LocPBL bst ar hA hm) s K c s' K' → Fl4ProofsA64.P2.E2E.SerStep s c →
      MdbSH bst K.toKLayout s.mem → MdbSH bst K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K) :
    ∃ H R, InvR s0.mem s H R ∧ MdbSH bst K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_fl4_localVPL_mdb bst ar hA hm h0 hA0 (hmem ▸ w1_epochAP P) hM0
    ⟨w1S kb ib nc r now mt sl uw, fun b _ _ => by rw [hmem]; rfl,
      (w1_mdbST (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).mdbS⟩
    hSer h

/-- **The runtime booted at `w1` is serializable** (`serializable_implPA` for `fl4LocPBL` under `EpochAP`): its
memory the witness's, its ghost maps `w1KP`'s. -/
theorem w1_serializable_impl {E : Type} [DecidableEq E] {idx : U64 → E} {maxHeld : ℕ}
    {ι0 ι : ICfg U64 U64 U64 U64 E} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP}
    (hι : IInit ι0) (htb : ∀ e, ι0.tbl e = none) (hmem : ι0.mem = (w1S kb ib nc r now mt sl uw).m)
    (hgh : ι0.gh = ghP (w1KP kb ib nc r now mt sl uw) ι0.mem)
    (h : IExecPA (EpochAP bst) (fl4LocPBL bst ar hA hm) idx maxHeld ι0 (w1KP kb ib nc r now mt sl uw) ι K)
    (hq : ∀ d, ¬ (ι.pc d).isLoc) (hpd : ∀ d, (ι.pc d).pend = none) :
    ∃ s : Cfg U64 U64 U64 U64, ExecPAR (EpochAP bst) (fl4LocPBL bst ar hA hm) (bootCfg ι0)
      (w1KP kb ib nc r now mt sl uw) s K ∧ Rel [] ι s ∧ RunAll s.log ι0.mem ι.mem :=
  serializable_implPA _ hι htb (w1_epochAP (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).rok hgh
    (hmem ▸ w1_epochAP P) h hq hpd

end w1

end

end Fl4ProofsA64.P2.GateBootA

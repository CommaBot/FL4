/-
# P2 (sync, Track D): **`BufSH` and `MdbSH` along the weak executions of the top family `fl4LocPBL`**

`BufWireRA` / `MdbWireRA` state their results for `fl4LocPB`; the runtime-level theorems of `GateBootA`
(`w0_serializable_impl`, `w1_serializable_impl`) give `ExecPAR` of **`fl4LocPBL`**. This module instantiates the generic
`bufSH_execR` and `serializable_mdbR_of` (at `fl4LocPBL_wire`) there, and at the boot witnesses.
Hypotheses `hSerB` / `hSer` as in those modules; no [J], [P] or [W] is added. Not restated along `ExecPAR`:
`delSlotPL_startExec` (the Delete-with-PTE start from the execution, proved along `ExecPA`).
-/
import Fl4ProofsA64.P2.GateBootA
import Fl4ProofsA64.P2.BufBootRA
import Fl4ProofsA64.P2.MdbWireRA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.OwnMapP (KLayoutP)
open Fl4ProofsA64.P2.E2EPA (MapsPA Fl4StepPA)
open Fl4ProofsA64.P2.GateExecA (ExecPAR)
open Fl4ProofsA64.P2.BootEpP (bootKP w1KP boot_epochAP w1_epochAP)
open Fl4ProofsA64.P2.BufBootRA (w0_bufSH w1_bufSH)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv NoLoc)

section fl4L
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- `hSerB` / `hSer` for `fl4LocPBL`: serial entries of a weak execution keep the field `F`. -/
def SerKeepsL (F : KLayoutP → (U64 → U64) → Prop) (s0 : Cfg U64 U64 U64 U64) (K0 : KLayoutP) : Prop :=
  ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : KLayoutP} {c : U64},
    ExecPAR (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K → Step s c s' →
    Fl4StepPA (EpochAP st) (fl4LocPBL st ar hA hm) s K c s' K' → E2E.SerStep s c → F K s.mem → F K' s'.mem

theorem serializable_fl4_localVPL_bufR {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hBu0 : BufSH st K0.toKLayout s0.mem)
    (hSerB : SerKeepsL st ar hA hm (fun K m => BufSH st K.toKLayout m) s0 K0)
    (h : ExecPAR (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) : BufSH st K.toKLayout s.mem :=
  bufSH_execR (fun _ _ he => he.vmLay) h0 hA0 hB0.rok hM0 hB0 hBu0 hSerB h

theorem serializable_fl4_localVPL_mdbR {s0 s : Cfg U64 U64 U64 U64} {K0 K : KLayoutP}
    (h0 : Init s0) (hA0 : ArmInv s0) (hB0 : EpochAP st K0 s0.mem) (hM0 : MapsPA K0 s0)
    (hMd0 : MdbSH st K0.toKLayout s0.mem)
    (hSer : SerKeepsL st ar hA hm (fun K m => MdbSH st K.toKLayout m) s0 K0)
    (h : ExecPAR (EpochAP st) (fl4LocPBL st ar hA hm) s0 K0 s K) :
    ∃ H R, SerialRU.InvRU (UK K) s0.mem s H R ∧ MdbSH st K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_mdbR_of (fl4LocPBL_wire st ar hA hm) h0 hA0 hB0.rok hM0 hB0 hMd0 hSer h

end fl4L
section boot
variable {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar} {hm : E2E.MasksWr bst}
variable {s0 s : Cfg U64 U64 U64 U64} {K : KLayoutP} (h0 : Init s0) (hA0 : ArmInv s0)
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}
include h0 hA0

theorem w0_serial_bufL (P : BootLay kb ib nc) (hmem : s0.mem = (bootS kb ib nc r now mt).m)
    (hM0 : MapsPA (bootKP kb ib nc r now mt) s0)
    (hSerB : SerKeepsL bst ar hA hm (fun K m => BufSH bst K.toKLayout m) s0 (bootKP kb ib nc r now mt))
    (h : ExecPAR (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K) :
    BufSH bst K.toKLayout s.mem :=
  serializable_fl4_localVPL_bufR bst ar hA hm h0 hA0 (hmem ▸ boot_epochAP P) hM0
    (by rw [hmem]; exact w0_bufSH P) hSerB h

theorem w1_serial_bufL (P : BootLay1 kb ib nc) (hmem : s0.mem = (w1S kb ib nc r now mt sl uw).m)
    (hM0 : MapsPA (w1KP kb ib nc r now mt sl uw) s0)
    (hSerB : SerKeepsL bst ar hA hm (fun K m => BufSH bst K.toKLayout m) s0 (w1KP kb ib nc r now mt sl uw))
    (h : ExecPAR (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K) :
    BufSH bst K.toKLayout s.mem :=
  serializable_fl4_localVPL_bufR bst ar hA hm h0 hA0 (hmem ▸ w1_epochAP P) hM0
    (by rw [hmem]; exact w1_bufSH P) hSerB h

theorem w0_serial_mdbRL (P : BootLay kb ib nc) (hmem : s0.mem = (bootS kb ib nc r now mt).m)
    (hM0 : MapsPA (bootKP kb ib nc r now mt) s0)
    (hSer : SerKeepsL bst ar hA hm (fun K m => MdbSH bst K.toKLayout m) s0 (bootKP kb ib nc r now mt))
    (h : ExecPAR (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K) :
    ∃ H R, SerialRU.InvRU (UK K) s0.mem s H R ∧ MdbSH bst K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_fl4_localVPL_mdbR bst ar hA hm h0 hA0 (hmem ▸ boot_epochAP P) hM0
    ⟨bootS kb ib nc r now mt, fun b _ _ => by rw [hmem]; rfl,
      (boot_mdbST (r := r) (now := now) (mt := mt) P).mdbS⟩ hSer h

theorem w1_serial_mdbRL (P : BootLay1 kb ib nc) (hmem : s0.mem = (w1S kb ib nc r now mt sl uw).m)
    (hM0 : MapsPA (w1KP kb ib nc r now mt sl uw) s0)
    (hSer : SerKeepsL bst ar hA hm (fun K m => MdbSH bst K.toKLayout m) s0 (w1KP kb ib nc r now mt sl uw))
    (h : ExecPAR (EpochAP bst) (fl4LocPBL bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K) :
    ∃ H R, SerialRU.InvRU (UK K) s0.mem s H R ∧ MdbSH bst K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_fl4_localVPL_mdbR bst ar hA hm h0 hA0 (hmem ▸ w1_epochAP P) hM0
    ⟨w1S kb ib nc r now mt sl uw, fun b _ _ => by rw [hmem]; rfl,
      (w1_mdbST (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).mdbS⟩ hSer h

end boot
end Fl4ProofsA64.P2.E2EVA

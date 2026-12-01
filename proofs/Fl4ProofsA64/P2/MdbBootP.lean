/-
# P2 (sync, gen 5): **`MdbS` of the history along an execution started at the boot witnesses** (DESIGN §9 item 4,
Half 1)

`P2/MdbWirePDA.lean`'s `serializable_fl4_localVP_mdb` takes the initial `MdbSH st K0.toKLayout s0.mem` and the epoch
premise `EpochAP st K0 s0.mem` [J]. At A64-Boot's witnesses both are proved:

* **`w0_serial_mdb`**: from `w0` (`bootS`, layout `bootKP`): `EpochAP` by `boot_epochAP`, `MdbSH` from Boot's
  `boot_mdbST` (`MdbST.mdbS`) at `bootS` itself (`bootKP`'s slot set is `bootOS`).
* **`w1_serial_mdb`**: from `w1` (`w1S`, layout `w1KP`): `EpochAP` by `w1_epochAP`, `MdbSH` from `w1_mdbST`.

Each concludes `serializable_fl4_localVP_mdb`'s `∃ H R, InvR s0.mem s H R ∧ MdbSH st K.toKLayout H ∧ (NoLoc s → H =
s.mem)` for any glue start `s0` whose memory is the witness's (as `P2/BootStartP.lean`'s `w0_serial` / `w1_serial`).

Hypothesis `hSer` (Architect 16:45Z / 18:13Z: serial entries keep `MdbSH`, the serial-kernel obligation); otherwise no
premise: no [J], [P] or [W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.BootStartP
import Fl4ProofsA64.P2.MdbWirePDA
import Fl4ProofsA64.P1.BootMdb1
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BootMdbP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEpP (bootKP w1KP boot_epochAP w1_epochAP)
open Fl4ProofsA64.P2.E2EVA (EpochAP fl4LocPB MdbSH serializable_fl4_localVP_mdb)
open Fl4ProofsA64.P2.E2EPA (MapsPA ExecPA Fl4StepPA)
open Fl4Proofs.P2.Serial (Cfg Step Init ArmInv NoLoc InvR)

noncomputable section

variable {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar} {hm : Fl4ProofsA64.P2.E2E.MasksWr bst}

section w0
variable {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
include P

/-- **`MdbS` of the history from `w0`** (module docstring). -/
theorem w0_serial_mdb {s0 s : Cfg U64 U64 U64 U64} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hmem : s0.mem = (bootS kb ib nc r now mt).m) (hM0 : MapsPA (bootKP kb ib nc r now mt) s0)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : Fl4ProofsA64.P2.OwnMapP.KLayoutP} {c : U64},
      ExecPA (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K → Step s c s' →
      Fl4StepPA (EpochAP bst) (fl4LocPB bst ar hA hm) s K c s' K' → Fl4ProofsA64.P2.E2E.SerStep s c →
      MdbSH bst K.toKLayout s.mem → MdbSH bst K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K) :
    ∃ H R, InvR s0.mem s H R ∧ MdbSH bst K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_fl4_localVP_mdb bst ar hA hm h0 hA0 (hmem ▸ boot_epochAP P) hM0
    ⟨bootS kb ib nc r now mt, fun b _ _ => by rw [hmem]; rfl, (boot_mdbST (r := r) (now := now) (mt := mt) P).mdbS⟩
    hSer h

end w0

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

/-- **`MdbS` of the history from `w1`** (module docstring). -/
theorem w1_serial_mdb {s0 s : Cfg U64 U64 U64 U64} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hmem : s0.mem = (w1S kb ib nc r now mt sl uw).m)
    (hM0 : MapsPA (w1KP kb ib nc r now mt sl uw) s0)
    (hSer : ∀ {s s' : Cfg U64 U64 U64 U64} {K K' : Fl4ProofsA64.P2.OwnMapP.KLayoutP} {c : U64},
      ExecPA (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K → Step s c s' →
      Fl4StepPA (EpochAP bst) (fl4LocPB bst ar hA hm) s K c s' K' → Fl4ProofsA64.P2.E2E.SerStep s c →
      MdbSH bst K.toKLayout s.mem → MdbSH bst K'.toKLayout s'.mem)
    (h : ExecPA (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K) :
    ∃ H R, InvR s0.mem s H R ∧ MdbSH bst K.toKLayout H ∧ (NoLoc s → H = s.mem) :=
  serializable_fl4_localVP_mdb bst ar hA hm h0 hA0 (hmem ▸ w1_epochAP P) hM0
    ⟨w1S kb ib nc r now mt sl uw, fun b _ _ => by rw [hmem]; rfl,
      (w1_mdbST (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P).mdbS⟩
    hSer h

end w1

end

end Fl4ProofsA64.P2.BootMdbP

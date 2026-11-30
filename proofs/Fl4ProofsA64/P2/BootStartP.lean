/-
P2 (aarch64, A64-Boot gen 6, Architect ruling 11:25Z item 2): **`serializable_fl4_localVP` started at the boot
witnesses** (P2-A64X gen 24's `E2EPTopA` / `E2EPStartA`), with the full 7-conjunct `EpochAP` of `BootEpP`.

* **`w0_serial`** / **`w1_serial`**: `serializable_fl4_localVP` with its epoch premise `EpochAP st K0 s0.mem` [J]
  discharged at the boot witness (`boot_epochAP` at `bootKP`, `w1_epochAP` at `w1KP`), for any glue start `s0` whose
  memory is the witness's.
* **`w0_vreStart`** / **`w1_vreStart`**: a start of the `arm_vm_entry_ready` slot of `fl4LocPB` (P2-A64X's
  `vreSlotP_startAt`) at the boot state, core 0: the slot premise `VrePremVB` from A64-Boot's `LayVb` (`boot_layVb`,
  `w1_layVb`) and P2's `LkKernelReadsA.ghost` (a lock map reading no memory word), the entry record `VBase` from
  `boot_vBase` / `w1_vBase`, the memory link `rfl`. **`w1_vreStart_ex`**: the concrete `w1` with the empty lock map:
  no premise left.

Named premises: none new (a start's [P] `LkKernelReadsA` is discharged for a ghost lock map, the `hL` argument).
Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P2.BootEpP
import Fl4ProofsA64.P2.BootVt
import Fl4ProofsA64.P2.E2EPStartA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BootStartP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEp (bootK)
open Fl4ProofsA64.P2.BootEpB (w1K bootLay1_ex)
open Fl4ProofsA64.P2.BootEpP (bootKP w1KP boot_epochAP w1_epochAP)
open Fl4ProofsA64.P2.BootVt (bootIx boot_layVb w1_layVb boot_vBase w1_vBase)
open Fl4ProofsA64.P2.E2EVA (EpochAP EpochAP.rok VxArgA VreArgA VrePremVB fl4LocPB serializable_fl4_localVP
  vreSlotP_startAt)
open Fl4ProofsA64.P2.E2EPA (MapsPA ExecPA StartAtEP)
open Fl4ProofsA64.P2.S1b (LkReadsA LkKernelReadsA LkKernelReadsA.ghost)
open Fl4Proofs.P2.Serial (Cfg Init ArmInv NoLoc RunAll)

noncomputable section

variable {A : Type} {ar : machine.Arch A} {hA : P0.ArchTotal ar} {hm : Fl4ProofsA64.P2.E2E.MasksWr bst}

/-! ## `w0` -/

section w0
variable {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
include P

set_option hygiene false in
local notation "S0" => bootS kb ib nc r now mt
set_option hygiene false in
local notation "H0" => bootH kb ib nc

/-- **`serializable_fl4_localVP` from `w0`**: the epoch premise discharged by `boot_epochAP`. -/
theorem w0_serial {s0 s : Cfg U64 U64 U64 U64} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hmem : s0.mem = (S0).m) (hM0 : MapsPA (bootKP kb ib nc r now mt) s0)
    (h : ExecPA (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (bootKP kb ib nc r now mt) s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_fl4_localVP bst ar hA hm h0 hA0 (hmem ▸ boot_epochAP P) hM0 h hq

/-- **The `arm_vm_entry_ready` slot started at `w0`**, core 0, for a ghost lock map (module docstring). -/
theorem w0_vreStart (x : VxArgA BS) (n : U64) (hL : LkReadsA (L := bL) ∅ x.Locks) (a : A) :
    ∃ q, StartAtEP (EpochAP bst)
      (fl4LocPB bst ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        (⟨bootIx H0 (bootCs nc) (bootOS kb ib nc) ∅ x, n⟩ : VreArgA BS)))))))))) (bootKP kb ib nc r now mt) (S0).m
        (boot_epochAP P).rok) 0#u64 (x.Locks S0) (S0).m q :=
  vreSlotP_startAt (j := ⟨bootIx H0 (bootCs nc) (bootOS kb ib nc) ∅ x, n⟩)
    ⟨boot_layVb P x, LkKernelReadsA.ghost hL⟩ S0 a (boot_vBase P) rfl rfl (fun _ _ _ => rfl)

end w0

/-! ## `w1` -/

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "H1" => w1H kb ib nc

/-- **`serializable_fl4_localVP` from `w1`**: the epoch premise discharged by `w1_epochAP` (its `ptes` the `l3`
entries, `= ptesR`). -/
theorem w1_serial {s0 s : Cfg U64 U64 U64 U64} {K : Fl4ProofsA64.P2.OwnMapP.KLayoutP} (h0 : Init s0)
    (hA0 : ArmInv s0) (hmem : s0.mem = (S1).m) (hM0 : MapsPA (w1KP kb ib nc r now mt sl uw) s0)
    (h : ExecPA (EpochAP bst) (fl4LocPB bst ar hA hm) s0 (w1KP kb ib nc r now mt sl uw) s K) (hq : NoLoc s) :
    RunAll s.log s0.mem s.mem :=
  serializable_fl4_localVP bst ar hA hm h0 hA0 (hmem ▸ w1_epochAP P) hM0 h hq

/-- **The `arm_vm_entry_ready` slot started at `w1`**, core 0, for a ghost lock map (module docstring). -/
theorem w1_vreStart (x : VxArgA BS) (n : U64) (hL : LkReadsA (L := bL) ∅ x.Locks) (a : A) :
    ∃ q, StartAtEP (EpochAP bst)
      (fl4LocPB bst ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        (⟨bootIx H1 (bootCs nc) (w1OS kb ib nc) w1Ub x, n⟩ : VreArgA BS)))))))))) (w1KP kb ib nc r now mt sl uw)
        (S1).m (w1_epochAP P).rok) 0#u64 (x.Locks S1) (S1).m q :=
  vreSlotP_startAt (j := ⟨bootIx H1 (bootCs nc) (w1OS kb ib nc) w1Ub x, n⟩)
    ⟨w1_layVb P x, LkKernelReadsA.ghost hL⟩ S1 a (w1_vBase P) rfl rfl (fun _ _ _ => rfl)

end w1

/-- **The concrete `w1`'s start with the empty lock map**: no premise left. -/
theorem w1_vreStart_ex (r now mt sl : U64) (uw : U64 → U64) (x : VxArgA BS) (n : U64)
    (hx : x.Locks = fun _ _ => False) (a : A) :
    ∃ q, StartAtEP (EpochAP bst)
      (fl4LocPB bst ar hA hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        (⟨bootIx (w1H 1073741824#u64 2147483648#u64 128) (bootCs 128) (w1OS 1073741824#u64 2147483648#u64 128) w1Ub x,
          n⟩ : VreArgA BS)))))))))) (w1KP 1073741824#u64 2147483648#u64 128 r now mt sl uw)
        (w1S 1073741824#u64 2147483648#u64 128 r now mt sl uw).m (w1_epochAP bootLay1_ex).rok) 0#u64
        (x.Locks (w1S 1073741824#u64 2147483648#u64 128 r now mt sl uw))
        (w1S 1073741824#u64 2147483648#u64 128 r now mt sl uw).m q :=
  w1_vreStart bootLay1_ex x n (fun _ _ _ _ _ => by rw [hx]) a

end

end Fl4ProofsA64.P2.BootStartP

/-
P2 (aarch64, A64-Boot gen 2): **the epoch contract at the idle-only boot witness `w0`** (Architect ruling 05:13Z,
item 3). `w0` (P1 `BootWit` / `BootBxi`) is the minimal idle-only witness: it proves that the A64 P1 + P2 stack's
hypotheses are jointly satisfiable. It is not the output of `create_root_task` (that is gen 3's `w1`).

* **`boot_entryInvA`**: `EntryInvA` (S1b's S1a interface: `HeapOK`, `BXI`, `OSOK`, `UserOK` at `U = ∅`, `VsTy` at
  `Pp = Tb = ∅`, `ksw`) at `bootS`, with cores `bootCs nc` and active SCs `H.scs`.
* **`boot_placeA`**: `PlaceA` [J] (`ks` / `ksIn` from `HeapKsOff`, `slotKs` = `SlotKs`, `slot` = `SlotPlaced`, `tslot` =
  `TcbSlotsOS`; the user and pool fields at `U = Pp = ∅`).
* **`boot_ubA`**: `UbA` [J] at `Vc = Pp = Ub = ∅` (`vty` = `VcTy.boot`, `vc` = `VcOK.boot`).
* **`boot_epochA`**: **`EpochA bst K0 (bootS …).m`** at `K0 = layoutVA H kb nc OS ∅ ∅ (bootS …).m`: P2-A64X gen 14's
  boot premise `hB0` of `serializable_fl4_localVXb` (it replaced gen 6's `BootVb`; `BootVb`'s body is `EpochA`'s
  first seven conjuncts, the last one holds by `rfl` at `e = σ.mem`). **`boot_rok`**: `RegionOKV K0 ∧ UserOKV K0`
  through `EpochA.rok`.
* **`boot_w0`**: the concrete instance (`kb = 2^30`, `ib = 2^31`, 128 cores): `BXI`, `EntryInvA ∧ PlaceA ∧ UbA`,
  `EpochA`, and a nonempty TCB set.

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootBxi
import Fl4ProofsA64.P2.E2EFl4VXS
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BootEp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.S1b (EntryInvA PlaceA UbA layoutVA)
open Fl4ProofsA64.P2.E2EVA (EpochA)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV RegionOKV UserOKV)

noncomputable section

variable {kb ib r now mt : U64} {nc : Nat}

/-- **`EntryInvA` at `w0`.** -/
theorem boot_entryInvA (P : BootLay kb ib nc) (Lv : U64 → Nat) :
    EntryInvA bst (bootH kb ib nc) (bootCs nc) (bootOS kb ib nc) ∅ (bootH kb ib nc).scs ∅ ∅ Lv
      (bootS kb ib nc r now mt) where
  heap := bootH_ok P
  bxi := boot_bxi P
  os := boot_osOK P
  user := fun b hb => absurd hb (Set.notMem_empty b)
  vs := VsTy.boot (boot_asZero P) Lv
  ksw := P.kbw

/-- **`PlaceA` at `w0`.** -/
theorem boot_placeA (P : BootLay kb ib nc) :
    PlaceA bst (bootH kb ib nc) (bootOS kb ib nc) ∅ ∅ (bootS kb ib nc r now mt) where
  ks := (bootH_ksOff P).1
  ksIn := (bootH_ksOff P).2
  slotKs := boot_slotKs P
  slot := boot_slotPlaced P
  tslot := fun t ht i hi => boot_tcbSlots t ht i hi
  userKs := fun b hb => absurd hb (Set.notMem_empty b)
  userNt := fun b hb => absurd hb (Set.notMem_empty b)
  pool := fun p hp => absurd hp (Set.notMem_empty p)
  poolNS := fun p hp => absurd hp (Set.notMem_empty p)
  poolU := fun p hp => absurd hp (Set.notMem_empty p)

/-- **`UbA` at `w0`** (no VCPU, pool or user frame). -/
theorem boot_ubA (P : BootLay kb ib nc) :
    UbA bst (bootH kb ib nc) (bootCs nc) (bootOS kb ib nc) ∅ ∅ ∅ (bootS kb ib nc r now mt) where
  vty := VcTy.boot (fun t ht => (boot_vcW P t ht).1) (fun t ht => (boot_vcW P t ht).2)
  vc := VcOK.boot boot_sbW
  ub := fun b hb => absurd hb (Set.notMem_empty b)
  nt := fun b hb => absurd hb (Set.notMem_empty b)
  pool := fun p hp => absurd hp (Set.notMem_empty p)
  ksU := fun b hb => absurd hb (Set.notMem_empty b)

/-- The boot layout `K0`. -/
abbrev bootK (kb ib : U64) (nc : Nat) (r now mt : U64) : KLayoutV :=
  layoutVA (bootH kb ib nc) kb nc (bootOS kb ib nc) ∅ ∅ (bootS kb ib nc r now mt).m

/-- **`EpochA K0 s0.mem` at `w0`** (module docstring). -/
theorem boot_epochA (P : BootLay kb ib nc) :
    EpochA bst (bootK kb ib nc r now mt) (bootS kb ib nc r now mt).m :=
  ⟨bootS kb ib nc r now mt, bootH kb ib nc, bootCs nc, bootOS kb ib nc, ∅, (bootH kb ib nc).scs, ∅, ∅, ∅, ∅,
    fun _ => 0, nc, (bootS kb ib nc r now mt).m, rfl, boot_entryInvA P _, boot_placeA P, boot_ubA P,
    fun _ => Iff.rfl, P.nc128, fun v hv => absurd hv (Set.notMem_empty v), fun _ _ _ => rfl⟩

/-- **`RegionOKV K0 ∧ UserOKV K0`** (the top's `hB0.rok`). -/
theorem boot_rok (P : BootLay kb ib nc) :
    RegionOKV (bootK kb ib nc r now mt) ∧ UserOKV (bootK kb ib nc r now mt) :=
  Fl4ProofsA64.P2.E2EVA.EpochA.rok (boot_epochA P)

/-- **The concrete `w0`** (module docstring). -/
theorem boot_w0 :
    BXI bst (bootH 1073741824#u64 2147483648#u64 128).tcbs (bootCs 128)
      (bootH 1073741824#u64 2147483648#u64 128).omega (bootH 1073741824#u64 2147483648#u64 128)
      (bootH 1073741824#u64 2147483648#u64 128).frame (bootH 1073741824#u64 2147483648#u64 128).replies
      (bootH 1073741824#u64 2147483648#u64 128).scs (bootH 1073741824#u64 2147483648#u64 128).ntfns
      (bootH 1073741824#u64 2147483648#u64 128).scBits (bootH 1073741824#u64 2147483648#u64 128).scs
      (bootS 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64) ∧
    PlaceA bst (bootH 1073741824#u64 2147483648#u64 128) (bootOS 1073741824#u64 2147483648#u64 128) ∅ ∅
      (bootS 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64) ∧
    UbA bst (bootH 1073741824#u64 2147483648#u64 128) (bootCs 128) (bootOS 1073741824#u64 2147483648#u64 128) ∅ ∅ ∅
      (bootS 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64) ∧
    EpochA bst (bootK 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64)
      (bootS 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64).m ∧
    2147483648#u64 ∈ (bootH 1073741824#u64 2147483648#u64 128).tcbs :=
  ⟨boot_bxi bootLay_ex, boot_placeA bootLay_ex, boot_ubA bootLay_ex, boot_epochA bootLay_ex,
    bootH_idle0 (by omega)⟩

end

end Fl4ProofsA64.P2.BootEp

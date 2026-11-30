/-
P2 (aarch64, A64-Boot gen 8, Architect ruling 12:30Z item 2): **the boot facts A64-P3's `SysInvA` / `JEntA` /
`SlotApA` read, packaged at both boot witnesses** — at `w1` the same set A64-P3's `boot_sysInvA` / `boot_jEntA` /
`boot_irqStApartA` (`P3/JEntW0A`) take at `w0`, with the cores `bootCs nc`.

* **`boot_sysParts`** / **`w1_sysParts`**: `EntryInvA ∧ SysL` (the two fields of A64-P3's `SysInvA`), at the idle
  area `[ib, ib + nc·8192)`:
  - `w0`: `bootH`, `bootOS`, `U = Pp = Tb = ∅`, `Ac = H.scs`, any `Lv` (`boot_entryInvA`, `boot_sysL`);
  - `w1`: `w1H`, `w1OS`, `U = w1U` (the RAM untyped's words), `Ac = H.scs`, `Pp = w1Pp` (the root pool),
    `Tb = w1Tb`, `Lv = w1Lv` (BootEpB `w1_entryInvA`, BootSysL1 `w1_sysL`).
* **`boot_slotAp`** / **`w1_slotAp`**: the fields of A64-P3's `SlotApA` at the witnesses' (empty) VCPU set:
  `ScApart`, `IrqStApart` at the state's `ksb`, the VCPU-word facts (P1 `BootScAp`).
* **`w1_bxiQ`**: `BXI` and `SchedQueuesInv` (all queues empty) at `w1` (`JEntA.sq`'s source; BootW1Bxi `w1_bxi`,
  `w1_sqi`).
* **`w1_sys_ex`**: all of the above at the concrete `w1` (`kb = 2^30`, `ib = 2^31`, 128 cores).

Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P1.BootScAp
import Fl4ProofsA64.P1.BootSysL0
import Fl4ProofsA64.P1.BootSysL1
import Fl4ProofsA64.P2.BootEpA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BootSysA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.S1b (EntryInvA)
open Fl4ProofsA64.P2.BootEp (boot_entryInvA)
open Fl4ProofsA64.P2.BootEpB (w1Pp w1_entryInvA bootLay1_ex)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- **The fields of `SlotApA` at a witness**, for an empty VCPU set (module docstring). -/
def SlotApW (H : Heap) (OS : Set U64) (k : U64) : Prop :=
  ScApart H.scs H.scBits OS ∧ IrqStApart OS k ∧ (∀ v ∈ (∅ : Set U64), Aligned v) ∧
    ∀ v ∈ (∅ : Set U64), ∀ b, (b = v ∨ b = wa v 24#u64) → ¬ InOS OS b ∧ ¬ W7.TLow H.tcbs b

/-- **`EntryInvA ∧ SysL` at `w0`.** -/
theorem boot_sysParts (P : BootLay kb ib nc) (Lv : U64 → Nat) :
    EntryInvA bst (bootH kb ib nc) (bootCs nc) (bootOS kb ib nc) ∅ (bootH kb ib nc).scs ∅ ∅ Lv
      (bootS kb ib nc r now mt) ∧
    SysL bst (bootH kb ib nc) (bootCs nc) (bootOS kb ib nc) ib.val (ib.val + nc * 8192) (bootS kb ib nc r now mt) :=
  ⟨boot_entryInvA P Lv, boot_sysL P (bootCs nc)⟩

/-- **`SlotApA`'s fields at `w0`.** -/
theorem boot_slotAp (P : BootLay kb ib nc) :
    SlotApW (bootH kb ib nc) (bootOS kb ib nc) (LawfulStore.ksb (st := bst) (bootS kb ib nc r now mt)) :=
  ⟨boot_scApart P, boot_irqStApartK P, (boot_vcApart (kb := kb) (ib := ib) (nc := nc)).1,
    (boot_vcApart (kb := kb) (ib := ib) (nc := nc)).2⟩

/-- **`EntryInvA ∧ SysL` at `w1`** (module docstring). -/
theorem w1_sysParts (P : BootLay1 kb ib nc) :
    EntryInvA bst (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) w1U (w1H kb ib nc).scs (w1Pp kb ib nc r now mt sl uw)
      w1Tb w1Lv (w1S kb ib nc r now mt sl uw) ∧
    SysL bst (w1H kb ib nc) (bootCs nc) (w1OS kb ib nc) ib.val (ib.val + nc * 8192) (w1S kb ib nc r now mt sl uw) :=
  ⟨w1_entryInvA P, w1_sysL P⟩

/-- **`SlotApA`'s fields at `w1`.** -/
theorem w1_slotAp (P : BootLay1 kb ib nc) :
    SlotApW (w1H kb ib nc) (w1OS kb ib nc) (LawfulStore.ksb (st := bst) (w1S kb ib nc r now mt sl uw)) :=
  ⟨w1_scApart P, w1_irqStApartK P, (w1_vcApart (kb := kb) (ib := ib) (nc := nc)).1,
    (w1_vcApart (kb := kb) (ib := ib) (nc := nc)).2⟩

/-- **`BXI` and the empty-queue `SchedQueuesInv` at `w1`.** -/
theorem w1_bxiQ (P : BootLay1 kb ib nc) :
    BXI bst (w1H kb ib nc).tcbs (bootCs nc) (w1H kb ib nc).omega (w1H kb ib nc) (w1H kb ib nc).frame
      (w1H kb ib nc).replies (w1H kb ib nc).scs (w1H kb ib nc).ntfns (w1H kb ib nc).scBits (w1H kb ib nc).scs
      (w1S kb ib nc r now mt sl uw) ∧
    SchedQueuesInv bst (w1H kb ib nc).tcbs (bootCs nc) (w1H kb ib nc).omega (w1H kb ib nc)
      (w1S kb ib nc r now mt sl uw) (fun _ _ => []) (fun _ => []) :=
  ⟨w1_bxi P, w1_sqi P⟩

/-- **The concrete `w1`** (`kb = 2^30`, `ib = 2^31`, 128 cores): `EntryInvA ∧ SysL`, `SlotApA`'s fields, `BXI` and
`SchedQueuesInv`. -/
theorem w1_sys_ex :
    (EntryInvA bst (w1H 1073741824#u64 2147483648#u64 128) (bootCs 128) (w1OS 1073741824#u64 2147483648#u64 128) w1U
      (w1H 1073741824#u64 2147483648#u64 128).scs (w1Pp 1073741824#u64 2147483648#u64 128 r now mt sl uw) w1Tb w1Lv
      (w1S 1073741824#u64 2147483648#u64 128 r now mt sl uw) ∧
    SysL bst (w1H 1073741824#u64 2147483648#u64 128) (bootCs 128) (w1OS 1073741824#u64 2147483648#u64 128)
      (2147483648#u64 : U64).val ((2147483648#u64 : U64).val + 128 * 8192)
      (w1S 1073741824#u64 2147483648#u64 128 r now mt sl uw)) ∧
    SlotApW (w1H 1073741824#u64 2147483648#u64 128) (w1OS 1073741824#u64 2147483648#u64 128)
      (LawfulStore.ksb (st := bst) (w1S 1073741824#u64 2147483648#u64 128 r now mt sl uw)) ∧
    SchedQueuesInv bst (w1H 1073741824#u64 2147483648#u64 128).tcbs (bootCs 128)
      (w1H 1073741824#u64 2147483648#u64 128).omega (w1H 1073741824#u64 2147483648#u64 128)
      (w1S 1073741824#u64 2147483648#u64 128 r now mt sl uw) (fun _ _ => []) (fun _ => []) :=
  ⟨w1_sysParts bootLay1_ex, w1_slotAp bootLay1_ex, (w1_bxiQ bootLay1_ex).2⟩

end

end Fl4ProofsA64.P2.BootSysA

/-
P1 (aarch64, A64-Boot gen 3): **the boot witness `w1`, the state after `create_root_task`** (Architect ruling for
gen 3: the post-`create_root_task` state is authoritative; notes of 06:17Z: the root CNode and the page tables
piecewise, never enumerated). It extends `w0` (`BootWit`): the kernel-state block, the idle threads and the idle SCs
are `w0`'s, with the words `create_root_task` writes there changed, and the root task's objects are added.

**What `w1` holds** (crates/fl4-core/src/boot.rs `create_root_task` l.490–515, read write by write):
* `rootserver_objects` / `alloc_root_objects` (l.566–620): one root-server block at `RR = PPTR_BASE + 2^40` (gen 9:
  inside the kernel window `[PPTR_BASE, PPTR_TOP)`, aligned to `max_bits = 18`), allocated in order: the root CNode (`2^18` bytes, 8192 slots; an `other 18` object), the extra
  BootInfo (`2^17` bytes: `extra_bi_size_bits` of the l4h 0047 reserve, `ebits = 17 < cnode_bits = 18`), the VSpace
  root (`pml4`), the ASID pool, the IPC buffer, the BootInfo frame, the TCB (4 KiB each), the three page tables
  `create_it_address_space` takes from the allocator (levels 1–3), and last the 128-byte SC (`MIN_SCHED_CONTEXT`).
* `init_root_cnode` (aarch64 boot.rs): slot 2 `CNode (RR, 13, 51, 0)`, slot 11 `Domain`, slot 4 `IrqControl`;
  `init_irq_states`: the IRQ-state words `ks::IRQ_STATE + 8 i` (`i ≤ irq::MAX`) as the code chooses them
  (`irqW`). `init_bootinfo`: slots 16 … `16 + nc - 1` `SchedControl c`.
* `init_address_space` / `create_it_address_space`: slot 3 `Pml4 (pml4, true, IT_ASID)`; slots `16 + nc …
  18 + nc` `PageTable (l_k, true, IT_ASID, v)`; the table entries `it_table_entry (paddr l_k)` (`pml4[0]`, `l1[0]`,
  `l2[2]`); slot 9 the BootInfo frame, slot 10 the IPC buffer, slots `19 + nc …` the 32 extra-BootInfo frames,
  slot `51 + nc` the image frame, all `Frame (f, Small, RW, false, mapped, …, IT_ASID, v)`, with their level-3 entries
  `it_page_entry (paddr f)`.
* `init_asid_pool`: slot 6 `AsidPool (pool, 0)`, slot 5 `AsidControl`, ASID-table entry 0 = the pool, pool word 1
  (`IT_ASID & 511`) = the VSpace root.
* `create_idle_threads`: `w0`'s idle threads (unchanged).
* `init_root_thread`: the TCB's registers (`init_context`: `SPSR_EL1 = PSTATE_USER`; `CAP = bi_frame_vptr`,
  `NEXT_IP = FAULT_IP = v_entry`), its slots 0 / 1 / 2 (`CTABLE` = the CNode cap, `VTABLE` = the VSpace cap,
  `BUFFER` = the IPC-buffer cap as `derive_cap` makes it: unmapped, ASID 0, vaddr 0), `IPC_BUFFER`, `SC`,
  `configure_sched_context` with the time slice `sl` (`refill_new`: head 0, tail 1, refills `(now, sl), (now, 0)`;
  the SC's `TCB`; its `CORE` stays 0), `PRIO = MCP = 255`, `DOMAIN = 0`, `STATE = TS_RUNNING`, the name
  `"rootserver"`; slot 1 `Thread`, slot 14 `SchedContext (sc, 7)`.
* `init_core_state`: the root TCB, then every idle thread, on its core's debug list (head insertion: core 0's list is
  `idle₀ → root`, so `idle₀.DEBUG_NEXT = root`, `root.DEBUG_PREV = idle₀`), core 0's `SCHED_ACTION` = the root TCB,
  the domain words as `w0`.
* `create_untypeds`: no device region; the free regions are `[UT, UT + 2^20)` (`UT = PPTR_BASE + 2^41`) and the root-server block
  (which `take_rootserver_mem` takes whole), so one RAM untyped `Untyped (UT, 20, 0, false)` in slot `52 + nc`, its
  memory cleared (`clear_dirty`).
* (gen 4) **the slots' CDT (MDB) words** (`mdbR`, `rtW` at 16 / 48 / 80): every root CNode slot `write_slot` fills
  (boot.rs l.127–132: `clear`, `set_cap`, `set_revocable`, `set_first_badged`) has `PREV = 0`, `NEXT =
  REVOCABLE | FIRST_BADGED`; `init_root_thread`'s three `cdt::insert`s (l.714–716; `is_cap_revocable` false for a
  CNode / PML4 / frame cap, `src.next` null) set the TCB slots' `PREV` to the source slots 2 / 3 / 10, their `NEXT`
  to 0, and the sources' `NEXT` link to the TCB slots (flags kept).

**Fixed small counts** (what this witness fixes): one image page (at `IM = PPTR_BASE + 2^42`, virtual `V0 = 2^22`), so one
table per level; one RAM untyped; no device untyped; `v_entry = V0`. The cores `nc ≤ 128`, the block `kb`, the idle
area `ib`, `now`, the idle period `mt`, the time slice `sl` and `KERNEL_ROOT = r` stay parameters.

**Idealised** (no fact this line closes reads them):
* the user frames' contents (the image, the IPC buffer, the BootInfo and extra BootInfo records) are an arbitrary
  function `uw`;
* the `EL2` re-labelling of IRQ states after `create_root_task` (aarch64 lib.rs:756–767) is not applied (the EL1
  case);
* memory outside the objects is zero, as in `w0`.

(gen 9, Architect ruling 16:38Z) **Window placement.** The root task's objects are kernel-window pointers, as FL4's
allocator hands them out: `RR`, `UT`, `IM` at `PPTR_BASE + 2^40 / 2^41 / 2^42` (all relative offsets kept). So
`paddr p = p - PPTR_BASE` (`layout::paddr`) is the small physical address `2^40 …` with no 64-bit wrap, the table and
page entries (`tabE`, `pgE`) carry address bits `< 2^44`, and the cap and MDB words store a pointer's low 48 bits
(`pack_ptr`, `MDB_PTR_MASK`: `p % 2^48`), which `unpack_ptr` / `sext48` sign-extend back to `p` (bit 47 set).

This module: the definitions, the layout `BootLay1`, the memory readings, the heap facts (`HeapOK`, `HeapKsOff`),
the slot facts and every slot's cap (`cap_root`, `cap_rt`, `cap_idle`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.BootBxi
import Fl4ProofsA64.P1.S1aBootU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

/-! ## The root task's addresses (module docstring) -/

/-- The root-server block `RR = PPTR_BASE + 2^40` (gen 9: inside the kernel window). -/
scoped notation "RRb" => (18446604435732824064 : Nat)
/-- The extra BootInfo, `RR + 2^18`. -/
scoped notation "EFb" => (18446604435733086208 : Nat)
/-- The VSpace root. -/
scoped notation "VSb" => (18446604435733217280 : Nat)
/-- The ASID pool. -/
scoped notation "PLb" => (18446604435733221376 : Nat)
/-- The IPC buffer. -/
scoped notation "IPb" => (18446604435733225472 : Nat)
/-- The BootInfo frame. -/
scoped notation "BIb" => (18446604435733229568 : Nat)
/-- The root TCB. -/
scoped notation "RTb" => (18446604435733233664 : Nat)
/-- The three page tables. -/
scoped notation "L1b" => (18446604435733237760 : Nat)
scoped notation "L2b" => (18446604435733241856 : Nat)
scoped notation "L3b" => (18446604435733245952 : Nat)
/-- The root SC. -/
scoped notation "SCb" => (18446604435733250048 : Nat)
/-- The RAM untyped `UT = PPTR_BASE + 2^41`. -/
scoped notation "UTb" => (18446605535244451840 : Nat)
/-- The image page `IM = PPTR_BASE + 2^42`. -/
scoped notation "IMb" => (18446607734267707392 : Nat)
/-- `2^59`, a cap's tag unit. -/
scoped notation "TGb" => (576460752303423488 : Nat)
/-- `2^48`. -/
scoped notation "P48b" => (281474976710656 : Nat)
/-- `PPTR_BASE = 0xffff_8000_0000_0000` (aarch64 layout.rs). -/
scoped notation "PPb" => (18446603336221196288 : Nat)

noncomputable section

/-! ## The words -/

/-- **The IRQ state of IRQ `i`** (aarch64 boot.rs `init_irq_states`; `irq::id`, `TIMER_ID` 27, `REMOTE_CALL_ID` 0,
`RESCHEDULE_ID` 1, `SPI_MIN` 32, `BANKED_BASE` 1024, `LPI_BASE` 5120; `IRQ_INACTIVE` 0, `IRQ_TIMER` 2, `IRQ_IPI` 3,
`IRQ_RESERVED` 4). -/
def irqW (i : Nat) : U64 :=
  if i < 32 then 4#u64 else if i < 1024 then 0#u64 else if i < 5120 then
    (if (i - 1024) % 32 = 27 then 2#u64 else if (i - 1024) % 32 < 2 then 3#u64
     else if 16 ≤ (i - 1024) % 32 then 0#u64 else 4#u64)
  else 0#u64

/-- Word `o` of the kernel-state block after `create_root_task`: `w0`'s, with core 0's `SCHED_ACTION` the root TCB,
ASID-table entry 0 the pool and the IRQ states. -/
def ksW1 (ib : U64) (nc : Nat) (r now : U64) (o : Nat) : U64 :=
  if o = 223504 then bwv RTb else if o = 772352 then bwv PLb else
  if 224 ≤ o ∧ o < 43232 then irqW ((o - 224) / 8) else ksW ib nc r now o

/-- A mapped `Small` read-write frame cap's first word (`Cap::encode`, `IT_ASID` = 1: `asid_high` 0). -/
def frW0 (p : Nat) : Nat := 13 * TGb + 3 * 1125899906842624 + 9007199254740992 + p % P48b

/-- A mapped root frame cap. -/
def frC (p v : Nat) : capability.Cap := .Frame (bwv p) .Small 3#u64 false true false 1#u64 (bwv v)

/-- **The fixed root CNode slots `i < 16`** (`seL4_RootCNodeCapSlots`): cap and the two cap words (`Cap::encode`). -/
def fixC (i : Nat) : capability.Cap × Nat × Nat :=
  if i = 1 then (.Thread (bwv RTb), 6 * TGb + RTb % P48b, 0) else
  if i = 2 then (.CNode (bwv RRb) 13#u64 51#u64 0#u64, 5 * TGb + 13 * P48b + RRb % P48b, 51 * 288230376151711744) else
  if i = 3 then (.Pml4 (bwv VSb) true 1#u64, 17 * TGb + P48b + VSb % P48b, 1) else
  if i = 4 then (.IrqControl, 7 * TGb, 0) else if i = 5 then (.AsidControl, 18 * TGb, 0) else
  if i = 6 then (.AsidPool (bwv PLb) 0#u64, 19 * TGb + PLb % P48b, 0) else
  if i = 9 then (frC BIb 4202496, frW0 BIb, P48b + 4202496) else
  if i = 10 then (frC IPb 4198400, frW0 IPb, P48b + 4198400) else
  if i = 11 then (.Domain, 10 * TGb, 0) else
  if i = 14 then (.SchedContext (bwv SCb) 7#u64, 11 * TGb + 7 * P48b + SCb % P48b, 0) else (.Null, 0, 0)

/-- **The root CNode slots after the `SchedControl` caps**, by `k = i - (16 + nc)`: the three page tables, the 32
extra-BootInfo frames, the image frame, the RAM untyped. -/
def tailC (k : Nat) : capability.Cap × Nat × Nat :=
  if k = 0 then (.PageTable (bwv L1b) true 1#u64 0#u64, 14 * TGb + P48b + L1b % P48b, P48b) else
  if k = 1 then (.PageTable (bwv L2b) true 1#u64 0#u64, 14 * TGb + P48b + L2b % P48b, P48b) else
  if k = 2 then (.PageTable (bwv L3b) true 1#u64 (bwv 4194304), 14 * TGb + P48b + L3b % P48b, P48b + 4194304) else
  if 3 ≤ k ∧ k < 35 then
    (frC (EFb + 4096 * (k - 3)) (4206592 + 4096 * (k - 3)), frW0 (EFb + 4096 * (k - 3)), P48b + 4206592 + 4096 * (k - 3))
  else if k = 35 then (frC IMb 4194304, frW0 IMb, P48b + 4194304) else
  if k = 36 then (.Untyped (bwv UTb) 20#u64 0#u64 false, TGb + 20 * P48b + UTb % P48b, 0) else (.Null, 0, 0)

/-- **Root CNode slot `i`** (module docstring): its cap and its two cap words. -/
def slotC (nc i : Nat) : capability.Cap × Nat × Nat :=
  if i < 16 then fixC i else if i < 16 + nc then (.SchedControl (bwv (i - 16)), 12 * TGb, i - 16)
  else tailC (i - (16 + nc))

/-- Root CNode slot `i`'s cap. -/
def capOf (nc i : Nat) : capability.Cap := (slotC nc i).1
/-- Root CNode slot `i`'s first cap word. -/
def cw0 (nc i : Nat) : Nat := (slotC nc i).2.1
/-- Root CNode slot `i`'s second cap word. -/
def cw1 (nc i : Nat) : Nat := (slotC nc i).2.2

theorem tailC_big {k : Nat} (h : 37 ≤ k) : tailC k = (.Null, 0, 0) := by
  unfold tailC
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

theorem slotC_lo {nc i : Nat} (h : i < 16) : slotC nc i = fixC i := by unfold slotC; rw [if_pos h]
theorem slotC_sch {nc i : Nat} (h1 : 16 ≤ i) (h2 : i < 16 + nc) :
    slotC nc i = (.SchedControl (bwv (i - 16)), 12 * TGb, i - 16) := by
  unfold slotC; rw [if_neg (by omega), if_pos h2]
theorem slotC_hi {nc i : Nat} (h : 16 + nc ≤ i) : slotC nc i = tailC (i - (16 + nc)) := by
  unfold slotC; rw [if_neg (by omega), if_neg (by omega)]

theorem dec_sch (w : U64) : CapRt.decodeF (BitVec.ofNat 64 (12 * TGb)) w.bv = .SchedControl w := rfl

/-- **The slot words decode to `capOf`.** -/
theorem cap_dec (nc i : Nat) :
    CapRt.decodeF (BitVec.ofNat 64 (cw0 nc i)) (BitVec.ofNat 64 (cw1 nc i)) = capOf nc i := by
  unfold cw0 cw1 capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; interval_cases i <;> rfl
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]
    show CapRt.decodeF (BitVec.ofNat 64 (12 * TGb)) (bwv (i - 16)).bv = .SchedControl (bwv (i - 16))
    exact dec_sch _
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> rfl
  · rw [tailC_big (by omega)]; rfl

/-- `it_table_entry (paddr t)` for a table at `t` in the kernel window (`paddr t = t - PPTR_BASE`). -/
def tabE (t : Nat) : Nat := t - PPb + 576460752303423488 + 3

/-- `it_page_entry (paddr f)` for a page at `f` in the kernel window. -/
def pgE (f : Nat) : Nat := f - PPb + 3907 + 9007199254740992

/-- The root TCB's word `o` (module docstring). -/
def rtW (ib : U64) (o : Nat) : U64 :=
  if o = 0 then bwv (5 * TGb + 13 * P48b + RRb % P48b) else if o = 8 then bwv (51 * 288230376151711744) else
  if o = 32 then bwv (17 * TGb + P48b + VSb % P48b) else if o = 40 then 1#u64 else
  if o = 64 then bwv (13 * TGb + 3 * 1125899906842624 + IPb % P48b) else if o = 256 then bwv 4202496 else
  if o = 512 ∨ o = 528 then bwv 4194304 else if o = 520 then 320#u64 else if o = 3328 then 1#u64 else
  if o = 3440 ∨ o = 3448 then 255#u64 else if o = 3464 then bwv SCb else if o = 3512 then bwv 4198400 else
  if o = 3584 then ib else if o = 3600 then 8534995790369615730#u64 else if o = 3608 then 29285#u64 else
  if o = 16 then bwv (RRb + 64) else if o = 48 then bwv (RRb + 96) else if o = 80 then bwv (RRb + 320) else 0#u64

/-- The root SC's word `o`: `TCB`, `REFILL_MAX` 2, tail 1, refills `(now, sl), (now, 0)`. -/
def rscW (now sl : U64) (o : Nat) : U64 :=
  if o = 24 then bwv RTb else if o = 72 then 2#u64 else if o = 88 then 1#u64 else
  if o = 96 ∨ o = 112 then now else if o = 104 then sl else 0#u64

/-- The level-3 table's word `o`: the image, IPC-buffer, BootInfo and extra-BootInfo pages. -/
def l3W (o : Nat) : U64 :=
  if o = 0 then bwv (pgE IMb) else if o = 8 then bwv (pgE IPb) else if o = 16 then bwv (pgE BIb) else
  if 24 ≤ o ∧ o < 280 then bwv (pgE (EFb + 4096 * ((o - 24) / 8))) else 0#u64

/-- **Root CNode slot `i`'s MDB word at `o ∈ [16, 32)`** (gen 4): `PREV` (16) zero; `NEXT` (24) of a written slot
(`write_slot`: `set_revocable` / `set_first_badged`) `REVOCABLE | FIRST_BADGED` (`3 · 2^48`), and for slots 2 / 3 / 10
(`InitThreadCNode` / `InitThreadVSpace` / `InitThreadIPCBuffer`) also the link `cdt::insert` sets to the root TCB's
`CTABLE` / `VTABLE` / `BUFFER` slot (`src.set_next(dest)`); a `Null` slot (first cap word 0) is never written. -/
def mdbR (nc i o : Nat) : U64 :=
  if o < 24 ∨ cw0 nc i = 0 then 0#u64 else if i = 2 then bwv (3 * P48b + RTb % P48b) else
  if i = 3 then bwv (3 * P48b + RTb % P48b + 32) else if i = 10 then bwv (3 * P48b + RTb % P48b + 64) else bwv (3 * P48b)

/-- **Word `o` of the root-server block** (module docstring); `b` its address, for the user frames' `uw`. -/
def rootW (ib : U64) (nc : Nat) (now sl : U64) (uw : U64 → U64) (o : Nat) (b : U64) : U64 :=
  if o < 262144 then
    (if o % 32 < 8 then bwv (cw0 nc (o / 32)) else if o % 32 < 16 then bwv (cw1 nc (o / 32)) else
      mdbR nc (o / 32) (o % 32))
  else if o < 393216 then uw b
  else if o = 393216 then bwv (tabE L1b)
  else if o = 397320 then bwv VSb
  else if 401408 ≤ o ∧ o < 409600 then uw b
  else if 409600 ≤ o ∧ o < 413696 then rtW ib (o - 409600)
  else if o = 413696 then bwv (tabE L2b)
  else if o = 417808 then bwv (tabE L3b)
  else if 421888 ≤ o ∧ o < 425984 then l3W (o - 421888)
  else if 425984 ≤ o ∧ o < 426112 then rscW now sl (o - 425984)
  else 0#u64

/-- **The memory after `create_root_task`** (module docstring). `w1M` is not the store's memory: the store `w1S` keeps only the
8-aligned words, and at an aligned address `(w1S ..).m = w1M` (`w1S_m`). -/
def w1M (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) (b : U64) : U64 :=
  if kb.val ≤ b.val ∧ b.val < kb.val + 788736 then ksW1 ib nc r now (b.val - kb.val)
  else if b.val = ib.val + 3576 then bwv RTb
  else if RRb ≤ b.val ∧ b.val < RRb + 688256 then rootW ib nc now sl uw (b.val - RRb) b
  else if IMb ≤ b.val ∧ b.val < IMb + 4096 then uw b
  else bootM kb ib nc r now mt b

/-- **The state `w1`**: the memory `w1M`, the block at `kb`, core 0. -/
def w1S (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : BS := BS.of (w1M kb ib nc r now mt sl uw) kb 0#u64

open Classical in
/-- **The heap after `create_root_task`**: `w0`'s, the root CNode (`other 18`), the 4 KiB root objects (pages 64–103
of the block: the extra-BootInfo frames, the VSpace root, the pool, the IPC buffer, the BootInfo frame, the TCB,
the three page tables), the root SC (`sc 7`) and the image page. -/
def w1H (kb ib : U64) (nc : Nat) : Heap := fun q =>
  if q.val = RRb then some (.other 18)
  else if q.val = RTb then some .tcb
  else if ∃ j, 64 ≤ j ∧ j < 104 ∧ q.val = RRb + 4096 * j then some (.other 12)
  else if q.val = SCb then some (.sc 7)
  else if q.val = IMb then some (.other 12)
  else bootH kb ib nc q

/-- **The slots after `create_root_task`**: the idle threads' and (gen 5) the IRQ node's (`bootOS`), the root TCB's
seven, the root CNode's 8192. -/
def w1OS (kb ib : U64) (nc : Nat) : Set U64 :=
  bootOS kb ib nc ∪ {x | ∃ i : U64, i.val < 7 ∧ x = slotIdx (bwv RTb) i} ∪ {x | ∃ i, i < 8192 ∧ x.val = RRb + 32 * i}

/-- **The user-frame words `Ub`**: the extra BootInfo, the IPC buffer, the BootInfo frame and the image page. -/
def w1Ub : Set U64 := {b | Aligned b ∧ ((EFb ≤ b.val ∧ b.val < EFb + 131072) ∨ (IPb ≤ b.val ∧ b.val < BIb + 4096) ∨
  (IMb ≤ b.val ∧ b.val < IMb + 4096))}

/-- **The user words `U`** (`EntryInvA.user`): the RAM untyped's words (memory no object holds). -/
def w1U : Set U64 := {b | Aligned b ∧ UTb ≤ b.val ∧ b.val < UTb + 1048576}

/-- The VSpace objects' pages `Pt`: the VSpace root, the pool and the three tables. -/
def w1Pt : Set U64 := {p | p.val = VSb ∨ p.val = PLb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b}

/-- The VSpace tables `Tb`. -/
def w1Tb : Set U64 := {p | p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b}

/-- The pools `Pp`. -/
def w1Pp : Set U64 := {p | p.val = PLb}

/-- The tables' levels. -/
def w1Lv (p : U64) : Nat := if p.val = L1b then 1 else if p.val = L2b then 2 else if p.val = L3b then 3 else 0

/-- **The layout facts of `w1`**: `w0`'s, with the block and the idle area below the root task's objects. -/
structure BootLay1 (kb ib : U64) (nc : Nat) : Prop where
  w0 : BootLay kb ib nc
  kbR : kb.val + 788736 ≤ RRb
  ibR : ib.val + nc * 8192 ≤ RRb

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

theorem w1S_m {a : U64} (ha : Aligned a) :
    (w1S kb ib nc r now mt sl uw).m a = w1M kb ib nc r now mt sl uw a := BS.of_m _ _ _ ha

/-- A word of `w1`: its value at an aligned address, and 0 at an unaligned one. -/
theorem w1S_m_of {a v : U64} (hA : Aligned a → w1M kb ib nc r now mt sl uw a = v) (hU : ¬ Aligned a → v = 0#u64) :
    (w1S kb ib nc r now mt sl uw).m a = v := by
  by_cases ha : Aligned a
  · exact (w1S_m ha).trans (hA ha)
  · exact (BS.m_un _ ha).trans (hU ha).symm

theorem w1S_m_val {a : U64} {n : Nat} (hv : a.val = n) (h8 : n % 8 = 0) :
    (w1S kb ib nc r now mt sl uw).m a = w1M kb ib nc r now mt sl uw a :=
  w1S_m (by show a.val % 8 = 0; rw [hv]; exact h8)

theorem rtW_un {ib : U64} {o : Nat} (h : o % 8 ≠ 0) : rtW ib o = 0#u64 := by
  unfold rtW
  repeat rw [if_neg (by omega)]

theorem rscW_un {now sl : U64} {o : Nat} (h : o % 8 ≠ 0) : rscW now sl o = 0#u64 := by
  unfold rscW
  repeat rw [if_neg (by omega)]

/-! ## Reading the memory -/

theorem wv {n : Nat} (h : n < 2 ^ 64) : (bwv n).val = n := bwv_val h

theorem vRR : (bwv RRb).val = RRb := wv (by norm_num)
theorem vRT : (bwv RTb).val = RTb := wv (by norm_num)
theorem vSC : (bwv SCb).val = SCb := wv (by norm_num)
theorem vVS : (bwv VSb).val = VSb := wv (by norm_num)
theorem vPL : (bwv PLb).val = PLb := wv (by norm_num)
theorem vIP : (bwv IPb).val = IPb := wv (by norm_num)


section read
variable (P : BootLay1 kb ib nc)
include P

theorem w1M_ks {b : U64} {o : Nat} (ho : o < 788736) (hb : b.val = kb.val + o) :
    w1M kb ib nc r now mt sl uw b = ksW1 ib nc r now o := by
  unfold w1M; rw [if_pos (by omega), show b.val - kb.val = o by omega]

theorem w1M_root {b : U64} {o : Nat} (ho : o < 688256) (hb : b.val = RRb + o) :
    w1M kb ib nc r now mt sl uw b = rootW ib nc now sl uw o b := by
  have := P.kbR; have := P.ibR; have := P.w0.nc0
  unfold w1M; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show b.val - RRb = o by omega]

theorem w1M_im {b : U64} (h1 : IMb ≤ b.val) (h2 : b.val < IMb + 4096) : w1M kb ib nc r now mt sl uw b = uw b := by
  have := P.kbR; have := P.ibR; have := P.w0.nc0
  unfold w1M; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]

/-- Off the block, the root-task regions and `idle₀.DEBUG_NEXT`, `w1` is `w0`. -/
theorem w1M_old {b : U64} (h1 : b.val < kb.val ∨ kb.val + 788736 ≤ b.val) (h2 : b.val ≠ ib.val + 3576)
    (h3 : b.val < RRb) : w1M kb ib nc r now mt sl uw b = bootM kb ib nc r now mt b := by
  unfold w1M; rw [if_neg (by omega), if_neg h2, if_neg (by omega), if_neg (by omega)]

theorem w1M_dn0 {b : U64} (h : b.val = ib.val + 3576) : w1M kb ib nc r now mt sl uw b = bwv RTb := by
  have := P.w0.apart; have := P.w0.nc0
  unfold w1M; rw [if_neg (by omega), if_pos h]

/-- **An idle object's word** (off `idle₀.DEBUG_NEXT`) is `w0`'s. -/
theorem w1M_idle {b : U64} (h1 : ib.val ≤ b.val) (h2 : b.val < ib.val + nc * 8192) (h3 : b.val ≠ ib.val + 3576) :
    w1M kb ib nc r now mt sl uw b = bootM kb ib nc r now mt b := by
  have := P.w0.apart; have := P.ibR
  exact w1M_old P (by omega) h3 (by omega)

/-- A block word off core 0's `SCHED_ACTION`, the ASID table's entry 0 and the IRQ states is `w0`'s. -/
theorem w1M_ksOld {b : U64} {o : Nat} (ho : o < 788736) (hb : b.val = kb.val + o) (h1 : o ≠ 223504)
    (h2 : o ≠ 772352) (h3 : o < 224 ∨ 43232 ≤ o) :
    w1M kb ib nc r now mt sl uw b = bootM kb ib nc r now mt b := by
  rw [w1M_ks P ho hb, bootM_ks P.w0.kbw ho hb]
  unfold ksW1; rw [if_neg h1, if_neg h2, if_neg (by omega)]

/-- A node word of `w1` (off core 0's `SCHED_ACTION`) is `w0`'s. -/
theorem w1_node {c K : U64} (hc : c.val < nc) (hK : K.val < 4288) (h0 : ¬ (c.val = 0 ∧ K.val = 16)) :
    bL.mem (w1S kb ib nc r now mt sl uw) (bL.nodeAt (w1S kb ib nc r now mt sl uw) c K) =
      bL.mem (bootS kb ib nc r now mt) (bL.nodeAt (bootS kb ib nc r now mt) c K) := by
  have h128 := P.w0.nc128
  have hv := nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := c) (by omega) hK
  refine BS.of_m_congr _ (fun _ => ?_)
  show w1M kb ib nc r now mt sl uw (bL.nodeAt (bootS kb ib nc r now mt) c K) = bootM kb ib nc r now mt (bL.nodeAt (bootS kb ib nc r now mt) c K)
  exact w1M_ksOld P (o := 223488 + c.val * 4288 + K.val) (by omega) (by rw [hv]; omega) (by omega) (by omega)
    (by omega)

/-- Core 0's `SCHED_ACTION` is the root TCB. -/
theorem w1_act : bL.actionW (w1S kb ib nc r now mt sl uw) = bwv RTb := by
  have hv := nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := 0#u64) (o := layout.node.SCHED_ACTION)
    (by simp) (by simp [layout.node.SCHED_ACTION])
  have hk := P.w0.kbw
  have h64 := P.w0.kb64
  have hal : Aligned (bL.nodeAt (bootS kb ib nc r now mt) 0#u64 layout.node.SCHED_ACTION) := by
    show (bL.nodeAt (bootS kb ib nc r now mt) 0#u64 layout.node.SCHED_ACTION).val % 8 = 0
    rw [hv]; simp [layout.node.SCHED_ACTION]; omega
  show (w1S kb ib nc r now mt sl uw).m (bL.nodeAt (bootS kb ib nc r now mt) 0#u64 layout.node.SCHED_ACTION) = _
  rw [w1S_m hal]
  rw [w1M_ks P (o := 223504) (by omega) (by rw [hv]; simp [layout.node.SCHED_ACTION] <;> omega)]
  unfold ksW1; rw [if_pos rfl]

end read

/-! ## The heap -/

/-- **Where a `w1` object lies** (module docstring). -/
theorem w1H_some {q : U64} {k : HKind} (h : w1H kb ib nc q = some k) :
    (q.val = RRb ∧ k = .other 18) ∨ (q.val = RTb ∧ k = .tcb) ∨
    (∃ j, 64 ≤ j ∧ j < 104 ∧ j ≠ 100 ∧ q.val = RRb + 4096 * j ∧ k = .other 12) ∨
    (q.val = SCb ∧ k = .sc 7) ∨ (q.val = IMb ∧ k = .other 12) ∨
    (q.val ≠ RRb ∧ q.val ≠ RTb ∧ q.val ≠ SCb ∧ q.val ≠ IMb ∧ bootH kb ib nc q = some k) := by
  unfold w1H at h
  by_cases h1 : q.val = RRb
  · rw [if_pos h1] at h; cases h; exact Or.inl ⟨h1, rfl⟩
  rw [if_neg h1] at h
  by_cases h2 : q.val = RTb
  · rw [if_pos h2] at h; cases h; exact Or.inr (Or.inl ⟨h2, rfl⟩)
  rw [if_neg h2] at h
  by_cases h3 : ∃ j, 64 ≤ j ∧ j < 104 ∧ q.val = RRb + 4096 * j
  · rw [if_pos h3] at h; cases h
    obtain ⟨j, j1, j2, e⟩ := h3
    exact Or.inr (Or.inr (Or.inl ⟨j, j1, j2, by omega, e, rfl⟩))
  rw [if_neg h3] at h
  by_cases h4 : q.val = SCb
  · rw [if_pos h4] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩)))
  rw [if_neg h4] at h
  by_cases h5 : q.val = IMb
  · rw [if_pos h5] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))))
  rw [if_neg h5] at h
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h4, h5, h⟩))))

theorem w1H_rt : w1H kb ib nc (bwv RTb) = some .tcb := by
  unfold w1H; rw [if_neg (by rw [vRT]; omega), if_pos vRT]

theorem w1H_sc : w1H kb ib nc (bwv SCb) = some (.sc 7) := by
  have hv := wv (n := SCb) (by norm_num)
  unfold w1H
  rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨j, -, hj, e⟩; omega), if_pos hv]

theorem w1H_pg {q : U64} {j : Nat} (j1 : 64 ≤ j) (j2 : j < 104) (j3 : j ≠ 100) (e : q.val = RRb + 4096 * j) :
    w1H kb ib nc q = some (.other 12) := by
  unfold w1H; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨j, j1, j2, e⟩]

theorem w1H_cn {q : U64} (e : q.val = RRb) : w1H kb ib nc q = some (.other 18) := by
  unfold w1H; rw [if_pos e]

theorem w1H_im {q : U64} (e : q.val = IMb) : w1H kb ib nc q = some (.other 12) := by
  unfold w1H
  rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨j, -, hj, e'⟩; omega), if_neg (by omega), if_pos e]

/-- An old object is `w0`'s. -/
theorem w1H_old {q : U64} (h : q.val < RRb) : w1H kb ib nc q = bootH kb ib nc q := by
  unfold w1H
  rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨j, -, -, e⟩; omega), if_neg (by omega),
    if_neg (by omega)]

/-- `w0`'s objects lie below the root task's. -/
theorem bootH_lt (P : BootLay1 kb ib nc) {q : U64} {k : HKind} (h : bootH kb ib nc q = some k) :
    q.val + 2 ^ k.bits ≤ RRb := by
  have := P.kbR; have := P.ibR
  rcases bootH_pos P.w0 h with ⟨-, rfl, -, -, c1⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
  · simp only [HKind.bits, bw_two6]; omega
  · simp only [HKind.bits, bw_two12]; omega
  · simp only [HKind.bits, bw_two8]; omega

/-- **`w1`'s objects, placed**: each an old one (below `RR`) or a new one, with its size. -/
theorem w1H_pos (P : BootLay1 kb ib nc) {q : U64} {k : HKind} (h : w1H kb ib nc q = some k) :
    (bootH kb ib nc q = some k ∧ q.val + 2 ^ k.bits ≤ RRb) ∨
    (q.val = RRb ∧ k = .other 18) ∨ (q.val = RTb ∧ k = .tcb) ∨
    (∃ j, 64 ≤ j ∧ j < 104 ∧ j ≠ 100 ∧ q.val = RRb + 4096 * j ∧ k = .other 12) ∨
    (q.val = SCb ∧ k = .sc 7) ∨ (q.val = IMb ∧ k = .other 12) := by
  rcases w1H_some h with g | g | g | g | g | ⟨-, -, -, -, g⟩
  · exact Or.inr (Or.inl g)
  · exact Or.inr (Or.inr (Or.inl g))
  · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr g))))
  · exact Or.inl ⟨g, bootH_lt P g⟩

theorem bw_two18 : (2 : Nat) ^ 18 = 262144 := by norm_num
theorem bw_two7 : (2 : Nat) ^ 7 = 128 := by norm_num

/-- **`HeapOK` of `w1`.** -/
theorem w1H_ok (P : BootLay1 kb ib nc) : HeapOK (w1H kb ib nc) := by
  have W := bootH_ok P.w0
  refine ⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_,
    fun q k q' k' hq hq' hne => ?_⟩
  · rcases w1H_pos P hq with ⟨g, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact W.align q k g
    all_goals (simp only [HKind.bits, bw_two18, bw_two12, bw_two7]; omega)
  · rcases w1H_pos P hq with ⟨g, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact W.fits q k g
    all_goals (simp only [HKind.bits, bw_two18, bw_two12, bw_two7]; omega)
  · rcases w1H_pos P hq with ⟨g, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, -, -, -, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact W.lt64 q k g
    all_goals (simp only [HKind.bits]; omega)
  · rcases w1H_pos P hq with ⟨g, -⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨j, -, -, -, e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
    · exact W.scmin q z g
    all_goals (cases h; try omega)
  · have hv : q.val ≠ q'.val := fun e => hne (UScalar.eq_of_val_eq e)
    rcases w1H_pos P hq with ⟨g, b1⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
      rcases w1H_pos P hq' with ⟨g', b2⟩ | ⟨e', rfl⟩ | ⟨e', rfl⟩ | ⟨j', j1', j2', j3', e', rfl⟩ | ⟨e', rfl⟩ |
        ⟨e', rfl⟩
    · exact W.disj q k q' k' g g' hne
    all_goals (simp only [HKind.bits, bw_two18, bw_two12, bw_two7] at *; omega)

/-- **`HeapKsOff` of `w1`.** -/
theorem w1H_ksOff (P : BootLay1 kb ib nc) : HeapKsOff (w1H kb ib nc) kb := by
  have W := bootH_ksOff P.w0
  have := P.kbR
  refine ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩
  · rcases w1H_pos P hq with ⟨g, -⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨j, j1, j2, j3, e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact W.1 q k g hk
    all_goals first | exact absurd rfl (hk _) | (simp only [HKind.bits, bw_two12, bw_two7]; omega)
  · rcases w1H_pos P hq with ⟨g, -⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨j, j1, j2, j3, e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
    · exact W.2 q z g
    all_goals (cases h <;> (simp only [bw_two18, bw_two12]; omega))

theorem w1H_zero (P : BootLay1 kb ib nc) : w1H kb ib nc 0#u64 = none := by
  rw [w1H_old (by rw [w0c]; omega)]; exact bootH_zero P.w0

/-- `w1`'s TCBs: the idle ones and the root TCB. -/
theorem w1H_tcbs (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (w1H kb ib nc).tcbs) :
    IdleT ib nc t ∨ t.val = RTb := by
  rcases w1H_pos P (show w1H kb ib nc t = some .tcb from ht) with ⟨g, -⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨j, -, -, -, -, e⟩ |
    ⟨-, e⟩ | ⟨-, e⟩
  · exact Or.inl (bootH_tcbs g)
  all_goals first | exact Or.inr e | cases e

theorem w1_idleT (P : BootLay1 kb ib nc) {t : U64} (h : IdleT ib nc t) : t ∈ (w1H kb ib nc).tcbs := by
  obtain ⟨c, hc, e⟩ := h
  have := P.ibR
  show w1H kb ib nc t = some .tcb
  rw [w1H_old (by omega)]; exact bootH_tcb ⟨c, hc, e⟩

theorem w1_rtT : bwv RTb ∈ (w1H kb ib nc).tcbs := w1H_rt

/-- `w1`'s SCs: the idle ones (`sc 8`) and the root SC (`sc 7`). -/
theorem w1H_scs (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (w1H kb ib nc).scs) :
    (p ∈ (bootH kb ib nc).scs ∧ (w1H kb ib nc) p = some (.sc 8)) ∨ (p.val = SCb ∧ w1H kb ib nc p = some (.sc 7)) := by
  obtain ⟨z, hz⟩ := hp
  rcases w1H_pos P hz with ⟨g, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨j, -, -, -, -, e⟩ | ⟨e1, e⟩ | ⟨-, e⟩
  · refine Or.inl ⟨⟨z, g⟩, ?_⟩
    obtain ⟨-, -, -, h8⟩ := memS P.w0 ⟨z, g⟩
    rw [g] at h8; rw [hz]; exact h8
  all_goals first | (cases e; exact Or.inr ⟨e1, hz⟩) | cases e

theorem w1_scBits (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (w1H kb ib nc).scs) :
    (w1H kb ib nc).scBits p = 8 ∧ p ∈ (bootH kb ib nc).scs ∨ ((w1H kb ib nc).scBits p = 7 ∧ p.val = SCb) := by
  rcases w1H_scs P hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Heap.scBits_eq h2, h1⟩
  · exact Or.inr ⟨Heap.scBits_eq h2, h1⟩

theorem w1_idleS (P : BootLay1 kb ib nc) {p : U64} (hp : p ∈ (bootH kb ib nc).scs) :
    p ∈ (w1H kb ib nc).scs ∧ w1H kb ib nc p = some (.sc 8) := by
  obtain ⟨c, hc, e, h⟩ := memS P.w0 hp
  have := P.ibR
  have g : w1H kb ib nc p = some (.sc 8) := by rw [w1H_old (by omega)]; exact h
  exact ⟨⟨8, g⟩, g⟩

/-! ## The slots -/

theorem slotRT {i : U64} (hi : i.val < 7) : (slotIdx (bwv RTb) i).val = RTb + i.val * 32 := by
  rw [slotIdx_val (by rw [vRT]; norm_num) hi, vRT]

/-- The slots of `w1OS`, by kind (gen 5: and the IRQ node's, last). -/
theorem w1OS_val (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ w1OS kb ib nc) :
    (∃ t c i, IdleT ib nc t ∧ c < nc ∧ t.val = ib.val + c * 8192 ∧ i.val < 7 ∧ x = slotIdx t i ∧
      x.val = t.val + i.val * 32) ∨
    (∃ i : U64, i.val < 7 ∧ x = slotIdx (bwv RTb) i ∧ x.val = RTb + i.val * 32) ∨
    (∃ i, i < 8192 ∧ x.val = RRb + 32 * i) ∨
    (∃ j : U64, j.val < 5376 ∧ x = irqSlotA kb j ∧ x.val = kb.val + 43232 + 32 * j.val) := by
  rcases hx with (hx | ⟨i, hi, rfl⟩) | hx
  · rcases bootOS_val P.w0 hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl ⟨i, hi, rfl, slotRT hi⟩)
  · exact Or.inr (Or.inr (Or.inl hx))

/-- **`SlotPlaced` of `w1`.** -/
theorem w1_slotPlaced (P : BootLay1 kb ib nc) : SlotPlaced (w1H kb ib nc) (w1OS kb ib nc) := by
  intro x hx
  have hb := P.w0.ib4k
  have := P.ibR
  have := P.kbR
  have h64 := P.w0.kb64
  have hk := P.w0.kbw
  rcases w1OS_val P hx with ⟨t, c, i, hT, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩
  · refine ⟨by omega, t, .tcb, w1_idleT P hT, by omega, ?_, fun _ => by omega, Or.inl rfl⟩
    show x.val + 32 ≤ t.val + 2 ^ 12
    rw [bw_two12]; omega
  · refine ⟨by omega, bwv RTb, .tcb, w1H_rt, by rw [vRT]; omega, ?_,
      fun _ => by rw [vRT]; omega, Or.inl rfl⟩
    show x.val + 32 ≤ (bwv RTb).val + 2 ^ 12
    rw [vRT, bw_two12]; omega
  · refine ⟨by omega, bwv RRb, HKind.other 18, w1H_cn vRR, by rw [vRR]; omega, ?_, ?_, Or.inr ⟨18, rfl⟩⟩
    · show x.val + 32 ≤ (bwv RRb).val + 2 ^ 18
      rw [vRR, bw_two18]; omega
    · intro h; cases h
  · obtain ⟨hq, hp, -⟩ := boot_irqTile P.w0 (b := x) (by omega) (by omega) (by omega)
    refine ⟨by omega, bwv (x.val / 64 * 64), .other 6, by rw [w1H_old (by rw [hp]; omega)]; exact hq,
      by rw [hp]; omega, ?_,
      (fun h => by cases h), Or.inr ⟨6, rfl⟩⟩
    show x.val + 32 ≤ (bwv (x.val / 64 * 64)).val + 2 ^ 6
    rw [hp, bw_two6]; omega

/-- **`TcbSlotsOS` of `w1`.** -/
theorem w1_tcbSlots (P : BootLay1 kb ib nc) : TcbSlotsOS (w1H kb ib nc).tcbs (w1OS kb ib nc) := by
  intro t ht i hi
  rcases w1H_tcbs P ht with hT | e
  · exact Or.inl (Or.inl (Or.inl ⟨t, hT, i, hi, rfl⟩))
  · have : t = bwv RTb := UScalar.eq_of_val_eq (by rw [e, vRT])
    subst this
    exact Or.inl (Or.inr ⟨i, hi, rfl⟩)

/-- **`SlotKs` of `w1`.** -/
theorem w1_slotKs (P : BootLay1 kb ib nc) : SlotKs (w1OS kb ib nc) kb := by
  intro x hx
  have hA := P.w0.apart
  have := P.kbR
  rcases w1OS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
    (constructor <;> omega)

/-- **Each TCB's buffer slot is in `w1OS`.** -/
theorem w1_sbW (P : BootLay1 kb ib nc) : ∀ t ∈ (w1H kb ib nc).tcbs, sbWordA t ∈ w1OS kb ib nc := by
  intro t ht
  have e2 : sbWordA t = slotIdx t 2#u64 := by
    rw [sbWordA_eq]; apply UScalar.eq_of_val_eq
    unfold slotIdx
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  rw [e2]
  exact w1_tcbSlots P t ht 2#u64 (by simp)

/-- **`OSOK` of `w1`.** -/
theorem w1_osOK (P : BootLay1 kb ib nc) :
    OSOK (w1H kb ib nc).tcbs (w1H kb ib nc).omega (w1H kb ib nc).frame (w1OS kb ib nc) := by
  have hb := P.w0.ib4k
  have hw := P.w0.ibw
  have h0 := P.w0.ib0
  have := P.ibR
  have := P.kbR
  have hk := P.w0.kbw
  have h64 := P.w0.kb64
  have hA := P.w0.apart
  have hk0 := P.w0.kb0
  have hH := w1H_ok P
  have z0 : (0#u64 : U64).val = 0 := by first | rfl | simp
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne => ?_, fun x hx => ?_⟩
  · rcases w1OS_val P hx with ⟨t, c, i, hT, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩
    · refine ⟨show x.val % 8 = 0 by omega, fun o ho h8 => Or.inl ⟨t, w1_idleT P hT,
        ⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩, ?_⟩⟩
      have hK : (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val = i.val * 32 + o.val := wv (by omega)
      refine ⟨by rw [hK]; omega, ?_⟩
      apply UScalar.eq_of_val_eq
      have e1 : (wa x o).val = x.val + o.val := wadd_val (by omega)
      have e2 : (wa t ⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩).val =
          t.val + (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val := wadd_val (by rw [hK]; omega)
      rw [e1, e2, hK]; omega
    · refine ⟨show x.val % 8 = 0 by omega, fun o ho h8 => Or.inl ⟨bwv RTb, w1_rtT,
        ⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩, ?_⟩⟩
      have hK : (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val = i.val * 32 + o.val := wv (by omega)
      refine ⟨by rw [hK]; omega, ?_⟩
      apply UScalar.eq_of_val_eq
      have e1 : (wa x o).val = x.val + o.val := wadd_val (by omega)
      have e2 : (wa (bwv RTb) ⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩).val =
          (bwv RTb).val + (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val := wadd_val (by rw [hK, vRT]; omega)
      rw [e1, e2, hK, vRT]; omega
    · refine ⟨show x.val % 8 = 0 by omega, fun o ho h8 => Or.inr ?_⟩
      have hv : (wa x o).val = x.val + o.val := wadd_val (by omega)
      exact HeapOK.otherW hH (w1H_cn (q := bwv RRb) vRR)
        (show (wa x o).val % 8 = 0 by rw [hv]; omega) (by rw [hv, vRR]; omega)
        (by rw [hv, vRR, bw_two18]; omega)
    · refine ⟨show x.val % 8 = 0 by omega, fun o ho h8 => Or.inr ?_⟩
      have hv : (wa x o).val = x.val + o.val := wadd_val (by omega)
      obtain ⟨hq, hp, -⟩ := boot_irqTile P.w0 (b := wa x o) (by rw [hv]; omega) (by rw [hv]; omega)
        (by rw [hv]; omega)
      exact HeapOK.otherW (p := bwv ((wa x o).val / 64 * 64)) (z := 6) hH
        (by rw [w1H_old (by rw [hp]; omega)]; exact hq)
        (show (wa x o).val % 8 = 0 by rw [hv]; omega) (by rw [hp]; omega) (by rw [hp, bw_two6]; omega)
  · rcases w1OS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
      omega
  · have hv : x.val ≠ y.val := fun e => hne (UScalar.eq_of_val_eq e)
    rcases w1OS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
      rcases w1OS_val P hy with ⟨t', c', i', -, hc', et', hi', -, ey⟩ | ⟨i', hi', -, ey⟩ | ⟨i', hi', ey⟩ |
        ⟨j', hj', -, ey⟩ <;> omega
  · intro e
    rcases w1OS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨i, hi, -, ex⟩ | ⟨i, hi, ex⟩ | ⟨j, hj, -, ex⟩ <;>
      (rw [e, z0] at ex; omega)

/-! ## Every slot's cap -/

theorem capA_w {s : BS} {x : U64} : capA bst s x = CapRt.decodeF (s.m x).bv (s.m (wa x 8#u64)).bv := rfl

theorem rootW_c0 {i : Nat} (hi : i < 8192) (b : U64) : rootW ib nc now sl uw (32 * i) b = bwv (cw0 nc i) := by
  unfold rootW; rw [if_pos (by omega), if_pos (by omega), show 32 * i / 32 = i by omega]

theorem rootW_c1 {i : Nat} (hi : i < 8192) (b : U64) : rootW ib nc now sl uw (32 * i + 8) b = bwv (cw1 nc i) := by
  unfold rootW; rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), show (32 * i + 8) / 32 = i by omega]

/-- **A root CNode slot holds `capOf`.** -/
theorem cap_root (P : BootLay1 kb ib nc) {x : U64} {i : Nat} (hi : i < 8192) (hx : x.val = RRb + 32 * i) :
    capA bst (w1S kb ib nc r now mt sl uw) x = capOf nc i := by
  rw [capA_w]
  have e8 : (8#u64 : U64).val = 8 := by simp
  have h8' : (wa x 8#u64).val = x.val + (8#u64 : U64).val := wadd_val (by rw [e8]; omega)
  have h8 : (wa x 8#u64).val = RRb + (32 * i + 8) := by rw [h8', e8]; omega
  show CapRt.decodeF ((w1S kb ib nc r now mt sl uw).m x).bv ((w1S kb ib nc r now mt sl uw).m (wa x 8#u64)).bv = _
  rw [w1S_m (by show x.val % 8 = 0; omega), w1S_m (by show (wa x 8#u64).val % 8 = 0; omega)]
  rw [w1M_root P (o := 32 * i) (by omega) hx, w1M_root P (o := 32 * i + 8) (by omega) h8, rootW_c0 hi,
    rootW_c1 hi]
  exact cap_dec nc i

/-- The root TCB's slot `i`'s words, through the TCB. -/
theorem w1M_rt (P : BootLay1 kb ib nc) {b : U64} {o : Nat} (ho : o < 4096) (hb : b.val = RTb + o) :
    w1M kb ib nc r now mt sl uw b = rtW ib o := by
  rw [w1M_root P (o := 409600 + o) (by omega) (by omega)]
  unfold rootW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), show 409600 + o - 409600 = o by omega]

/-- **The root TCB's slots**: `CTABLE` the CNode cap, `VTABLE` the VSpace cap, `BUFFER` the derived IPC-buffer cap,
the others `Null`. -/
theorem cap_rt (P : BootLay1 kb ib nc) {i : U64} (hi : i.val < 7) :
    capA bst (w1S kb ib nc r now mt sl uw) (slotIdx (bwv RTb) i) =
      if i.val = 0 then .CNode (bwv RRb) 13#u64 51#u64 0#u64 else if i.val = 1 then .Pml4 (bwv VSb) true 1#u64 else
      if i.val = 2 then .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) else .Null := by
  rw [capA_w]
  have hx := slotRT hi
  have e8 : (8#u64 : U64).val = 8 := by simp
  have h8' : (wa (slotIdx (bwv RTb) i) 8#u64).val = (slotIdx (bwv RTb) i).val + (8#u64 : U64).val :=
    wadd_val (by rw [e8]; omega)
  have h8 : (wa (slotIdx (bwv RTb) i) 8#u64).val = RTb + (i.val * 32 + 8) := by rw [h8', e8]; omega
  show CapRt.decodeF ((w1S kb ib nc r now mt sl uw).m (slotIdx (bwv RTb) i)).bv
    ((w1S kb ib nc r now mt sl uw).m (wa (slotIdx (bwv RTb) i) 8#u64)).bv = _
  rw [w1S_m (by show (slotIdx (bwv RTb) i).val % 8 = 0; omega),
    w1S_m (by show (wa (slotIdx (bwv RTb) i) 8#u64).val % 8 = 0; omega)]
  rw [w1M_rt P (o := i.val * 32) (by omega) hx, w1M_rt P (o := i.val * 32 + 8) (by omega) h8]
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases this with e | e | e | e | e | e | e <;> (simp [e, rtW] <;> rfl)

/-- **An idle TCB's slots and (gen 5) the IRQ node's are `Null`.** -/
theorem cap_idle (P : BootLay1 kb ib nc) {x : U64} (hx : x ∈ bootOS kb ib nc) :
    capA bst (w1S kb ib nc r now mt sl uw) x = .Null := by
  refine capA_null ?_
  have hw := P.w0.ibw
  have h0 := P.w0.ib4k
  have h1 := P.w0.kb64
  rw [w1S_m (a := x) (by rcases bootOS_val P.w0 hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩ <;>
    (show x.val % 8 = 0; omega))]
  rcases bootOS_val P.w0 hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩
  · rw [w1M_idle P (by omega) (by omega) (by omega), tcbV P.w0 hc (o := i.val * 32) (by omega) (by omega)]
    exact tcbW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [w1M_ksOld P (o := 43232 + 32 * j.val) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact bootM_irqZ P.w0 (o := 43232 + 32 * j.val) (by omega) (by omega) (by omega)

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1

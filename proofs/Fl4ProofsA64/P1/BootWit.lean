/-
P1 (aarch64, A64-Boot gens 1–2): **the minimal idle-only boot witness `w0`** (Architect rulings 04:19Z, 05:13Z).

`w0` proves that the A64 P1 + P2 hypotheses are jointly consistent (not vacuous). It is **not** the output of
`create_root_task`: it is the kernel state after the steps of boot that build the idle threads, with no root task
(gen 3's `w1` is the post-`create_root_task` state). `BootBxi` proves `BXI` at it, `P2/BootEpA` the epoch contract.

S1aBoot (A64-S1A gen 3) proves the S1a boot column from nine boot-state facts taken as hypotheses (A64-S1A gen 3
handoff, items 1–9). This module bundles them as **`BootItems st H OS s`** (a record of exactly those nine facts, no
new invariant) and builds one state that satisfies all nine, over a concrete store.

* **`BootItems.column`** (generic over any `LawfulStore`): `BootItems` gives S1aBoot's whole column:
  `S1aCase`, `PlaceNU`, `PoolNamed`, `PoolIdx`, `VsTy`, `VcOK`, `VcTy`, `KsBridge`.
* **The store `bst` / `bL`**: memory a function from words to words, `write` as `Function.update`, `zero` /
  `clear_free` as the range clear. **`bL : LawfulStore bst`** holds every law, so the class is satisfiable.
* **The boot state `bootS kb ib nc r now mt`** (memory `bootM`, core 0), word for word what boot writes:
  * crates/fl4-kernel-aarch64/src/lib.rs:734–738: the block at `kb` cleared (`s.zero(ks_base, ks::SIZE)`), then
    `KERNEL_ROOT` (`kb + 48`) `= r`;
  * `create_idle_threads` / `create_idle_thread` (crates/fl4-core/src/boot.rs:677–704), per core `c < nc`, at
    `now = a.now()` and `mt = us_to_ticks(max_period_us)`: node `CUR_TIME = now`; the idle TCB (`idle_base +
    8192·c`) and SC (`+ 4096`) zeroed; `regs::init_context` (every register 0, `SPSR_EL1 = PSTATE_USER`); `FLAGS =
    FPU_DISABLED`; `STATE = TS_IDLE`; `AFFINITY = c`; the name `"idle_thread"`; node `IDLE_THREAD`;
    `configure_sched_context` (TCB `SC`, `refill_new` at period 0 with `MIN_REFILLS`: head 0, tail 1, refills
    `(now, mt), (now, 0)`, SC `TCB`); SC `CORE = c`; node `IDLE_SC`, `CUR_THREAD`, `CUR_SC`, `REPROGRAM = 1`,
    `SCHED_ACTION = ACTION_RESUME_CURRENT`;
  * `init_core_state` (boot.rs:733–750) without the root task: each idle thread on its own core's debug list
    (`DEBUG_BUILD`, `debug_append` by affinity: `DEBUG_TCBS` = the idle TCB, links null), `CUR_DOMAIN = 0`,
    `DOMAIN_TIME = 2^56 - 1`, the domain schedule's entry 0 `(0, 2^56 - 1)`, `NUM_NODES = nc`.
* **The heap `bootH kb ib nc`**:
  * `nc` idle TCBs (`.tcb`) at `ib + 8192·c` and their SCs (`.sc 8`) at `+ 4096`, the IdleArea layout (lib.rs:55–63);
  * **`ks64H kb`**: 64-byte `other 6` tiles of the globals and the ASID table (S1aKsGlob's `HeapKsOff` model at
    `KsArea`'s `align(64)`).
* **The slot set `bootOS kb ib nc`**: the seven slots of every idle TCB and (gen 5, Architect ruling 10:33Z) the
  5376 IRQ-node slots `kb + 43232 + 32·i` (A64 P1's `OS` convention, `IrqOK OS D kb`); they lie in the globals
  tiles of `ks64H` and hold `Null` (the block is cleared, boot writes no IRQ-node word).
* **`BootLay kb ib nc`**, the layout facts:
  * `kb` is 64-aligned and nonzero and the block does not wrap;
  * `ib` is 4096-aligned and nonzero, `0 < nc ≤ 128`, and the idle area does not wrap;
  * the idle area lies apart from the block.
* **`bootItems`**: `BootLay` gives `BootItems bst (bootH …) (bootOS …) (bootS …)`, every item proved
  (`boot_asZero`, `boot_slotPlaced`, `boot_tcbSlots`, `bootH_ksOff`, `boot_slotKs`, `boot_vrOK`, `boot_sbW`,
  `boot_vcW`, `boot_null`). Item 6 is stated at `Sg = H.frame`, `Scs = H.scs`, `Z = H.scBits` (`EntryInvA.bxi`'s
  instantiation), with `Vc = Pt = ∅`.
* **`bootEpochP1`** gives the EpochA conjuncts that P1 can state at the same witness:
  * `HeapOK`, `OSOK` (`EntryInvA.os`), `UserOK` at `U = ∅` (`EntryInvA.user`), and `ksw`;
  * `ScAff` (the source of `VtEntB.aff`: each idle SC's `CORE` is its thread's affinity);
  * the ASID table off `K0.vcpus` (`Vc = ∅`);
  * `KsU`, `UserKsOff` and `NtOffU` at `Ub = U = ∅`.
* **`boot_witness`**: one concrete instance, with `kb = 2^30`, `ib = 2^31`, 128 cores, nonempty.

**Idealised** (what `w0` does not model):
* No root task (`rootserver_objects` … `init_root_thread`, `init_asid_pool`, `create_untypeds`, the root thread
  as `SCHED_ACTION`, the IRQ states of `init_root_cnode` and of lib.rs:756–767): items 1 and 9 hold because of it.
* Memory outside the block and the idle area is zero, where the real kernel holds the image, the root task and
  the modules. Nothing reads it.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aBoot
import Fl4ProofsA64.P1.ScAff
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

/-! ## The nine boot facts, and S1aBoot's column from them -/

section items
variable {S : Type _}

/-- **The S1a boot list** (A64-S1A gen 3 handoff, items 1–9, verbatim; a record of the hypotheses S1aBoot's lemmas
take, not a new invariant). Item 6 is at `EntryInvA`'s `Sg = H.frame`, `Scs = H.scs`, `Z = H.scBits`, with no
VCPUs and no page tables. -/
structure BootItems (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop where
  /-- (1) The ASID table is zero. -/
  zt : ∀ b, AsW (L.ksb s) b → L.mem s b = 0#u64
  /-- (2) -/
  sp : SlotPlaced H OS
  /-- (3) -/
  ts : TcbSlotsOS H.tcbs OS
  /-- (4) -/
  hk : HeapKsOff H (L.ksb s)
  /-- (5) -/
  sk : SlotKs OS (L.ksb s)
  /-- (6) -/
  vr : VrOK H.omega H.frame H.scs H.scBits OS ∅ ∅ (L.ksb s) ∅
  /-- (7) -/
  sb : ∀ t ∈ H.tcbs, sbWordA t ∈ OS
  /-- (8) The bound-VCPU (3664) and `RUN_VCPU` words are zero. -/
  vw : ∀ t ∈ H.tcbs, L.mem s (wa t 3664#u64) = 0#u64 ∧ L.mem s (runVcpuA t) = 0#u64
  /-- (9) -/
  nl : ∀ x ∈ OS, capA st s x = .Null

/-- **S1aBoot's column from `BootItems`.** -/
theorem BootItems.column {st : machine.Store S} [L : LawfulStore st] {H : Heap} {OS : Set U64} {s : S}
    (B : BootItems st H OS s) (Cs Pp : Set U64) (Lv : U64 → Nat) :
    S1aCase st H Cs OS s ∧ PlaceNU H OS (PoolSet st Pp s) s ∧ PoolNamed st OS s ∧ PoolIdx st OS s ∧
      VsTy st (L.ksb s) ∅ ∅ Lv s ∧ VcOK H.tcbs H.scs H.scBits OS ∅ ∅ ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits ∅ ∅ s ∧ KsBridge st H OS ∅ s :=
  ⟨S1aCase.boot B.zt B.sp B.ts, placeNU_boot B.zt B.sp B.ts Pp, PoolNamed.boot B.zt, PoolIdx.boot B.nl,
    VsTy.boot B.zt Lv, VcOK.boot B.sb, VcTy.boot (fun t ht => (B.vw t ht).1) (fun t ht => (B.vw t ht).2),
    KsBridge.boot B.hk B.sk B.vr⟩

end items

noncomputable section

/-! ## A word-addressed store -/

/-- The store state: the aligned words (0 at every unaligned address), the kernel-state base, the current core
(a subtype, so two states with the same aligned words are equal: `bs_ext`; x86_64 `BootStore.BS`). -/
def BS : Type := { p : (U64 → U64) × U64 × U64 // ∀ a : U64, ¬ Aligned a → p.1 a = 0#u64 }

/-- The word map. -/
def BS.m (s : BS) : U64 → U64 := s.1.1

/-- The kernel-state base. -/
def BS.kb (s : BS) : U64 := s.1.2.1

/-- The current core. -/
def BS.cpu (s : BS) : U64 := s.1.2.2

/-- **The smart constructor**: the state with aligned words `m`, base `kb` and core `c` (unaligned words are 0). -/
def BS.of (m : U64 → U64) (kb c : U64) : BS :=
  ⟨(fun a => if Aligned a then m a else 0#u64, kb, c), fun a ha => by
    show (if Aligned a then m a else 0#u64) = 0#u64
    rw [if_neg ha]⟩

@[simp] theorem BS.of_kb (m : U64 → U64) (kb c : U64) : (BS.of m kb c).kb = kb := rfl
@[simp] theorem BS.of_cpu (m : U64 → U64) (kb c : U64) : (BS.of m kb c).cpu = c := rfl

/-- The word at an aligned address of `BS.of m kb c` is `m` there. -/
theorem BS.of_m (m : U64 → U64) (kb c : U64) {a : U64} (ha : Aligned a) : (BS.of m kb c).m a = m a := by
  show (if Aligned a then m a else 0#u64) = m a
  rw [if_pos ha]

/-- The word at an unaligned address is 0. -/
theorem BS.m_un (s : BS) {a : U64} (ha : ¬ Aligned a) : s.m a = 0#u64 := s.2 a ha

/-- Two `BS.of` states agree at `a` when their maps agree there, if `a` is aligned. -/
theorem BS.of_m_congr {f g : U64 → U64} {kb c kb' c' : U64} (a : U64) (h : Aligned a → f a = g a) :
    (BS.of f kb c).m a = (BS.of g kb' c').m a := by
  by_cases ha : Aligned a
  · rw [BS.of_m _ _ _ ha, BS.of_m _ _ _ ha]; exact h ha
  · exact (BS.m_un _ ha).trans (BS.m_un _ ha).symm

/-- A state is `BS.of` of its own parts. -/
theorem BS.of_eta (s : BS) : BS.of s.m s.kb s.cpu = s := by
  apply Subtype.ext
  obtain ⟨⟨m, k, c⟩, hz⟩ := s
  show ((fun a => if Aligned a then m a else 0#u64), k, c) = (m, k, c)
  congr 1
  funext a
  by_cases ha : Aligned a
  · rw [if_pos ha]
  · rw [if_neg ha]; exact (hz a ha).symm

/-- `zero a n`: the words of `[a, a + n)` cleared. -/
def zm (m : U64 → U64) (a n : U64) : U64 → U64 := fun b =>
  if a.val ≤ b.val ∧ b.val < a.val + n.val then 0#u64 else m b

/-- Write an aligned word (an unaligned address leaves the state). -/
def BS.wr (s : BS) (a v : U64) : BS := BS.of (Function.update s.m a v) s.kb s.cpu

/-- Clear the aligned words of `[a, a + n)`. -/
def BS.zr (s : BS) (a n : U64) : BS := BS.of (zm s.m a n) s.kb s.cpu

/-- A write leaves every other word. -/
theorem BS.wr_m_ne (s : BS) (a v : U64) {b : U64} (h : b ≠ a) : (s.wr a v).m b = s.m b := by
  by_cases hb : Aligned b
  · show (BS.of (Function.update s.m a v) s.kb s.cpu).m b = _
    rw [BS.of_m _ _ _ hb, Function.update_of_ne h]
  · exact (BS.m_un _ hb).trans (BS.m_un s hb).symm

/-- A write to an aligned address sets the word. -/
theorem BS.wr_m_self (s : BS) {a : U64} (v : U64) (ha : Aligned a) : (s.wr a v).m a = v := by
  show (BS.of (Function.update s.m a v) s.kb s.cpu).m a = v
  rw [BS.of_m _ _ _ ha, Function.update_self]

@[simp] theorem BS.wr_kb (s : BS) (a v : U64) : (s.wr a v).kb = s.kb := rfl
@[simp] theorem BS.wr_cpu (s : BS) (a v : U64) : (s.wr a v).cpu = s.cpu := rfl

/-- **The store.** -/
def bst : machine.Store BS where
  frame_masks _ := ok (0#u64, 0#u64)
  read s a := ok (s.m a)
  read_pair s a := ok (s.m a, s.m (wa a 8#u64))
  write s a v := ok (s.wr a v)
  fetch_and s a k := ok (s.m a, s.wr a (s.m a &&& k))
  zero s a n := ok (s.zr a n)
  clear_free s a n := ok (s.zr a n)
  ks_base s := ok s.kb
  cur_cpu s := ok s.cpu

/-- **`bst` is a lawful store.** -/
instance bL : LawfulStore bst where
  frame_masks_total _ := (WP.spec_ok _).2 trivial
  mem s := s.m
  wr := BS.wr
  zr := BS.zr
  ksb s := s.kb
  cpu s := s.cpu
  read_eq _ _ := rfl
  read_pair_eq _ _ := rfl
  write_eq _ _ _ := rfl
  zero_eq _ _ _ := rfl
  clear_free_eq _ _ _ := rfl
  ks_base_eq _ := rfl
  cur_cpu_eq _ := rfl
  fetch_and_eq _ _ _ := rfl
  mem_wr s a v b _ hb := by
    show (BS.of (Function.update s.m a v) s.kb s.cpu).m b = _
    rw [BS.of_m _ _ _ hb, Function.update_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  mem_zr s a n b _ _ _ hb := by
    show (BS.of (zm s.m a n) s.kb s.cpu).m b = _
    rw [BS.of_m _ _ _ hb]; rfl
  ksb_wr _ _ _ := rfl
  cpu_wr _ _ _ := rfl
  ksb_zr _ _ _ := rfl
  cpu_zr _ _ _ := rfl

/-- **`bst` is extensional** (`StoreExt`): equal aligned words, base and core give the same state. -/
theorem bs_ext : StoreExt (L := bL) bst := by
  intro s s' hm hk hc
  rw [← BS.of_eta s, ← BS.of_eta s']
  have hmm : s.m = s'.m := by
    funext x
    by_cases hx : Aligned x
    · exact hm x hx
    · exact (s.m_un hx).trans (s'.m_un hx).symm
  have hk' : s.kb = s'.kb := hk
  have hc' : s.cpu = s'.cpu := hc
  rw [hmm, hk', hc']

/-- The aligned word of a state built with `BS.of`, in the store's view `bL.mem`. -/
theorem bL_mem_of (m : U64 → U64) (kb c : U64) {a : U64} (ha : Aligned a) :
    bL.mem (BS.of m kb c) a = m a := BS.of_m m kb c ha

/-! ## The boot state, heap and slot set -/

/-- A number as a word. -/
def bwv (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

theorem bwv_val {n : Nat} (h : n < 2 ^ 64) : (bwv n).val = n := by
  show (BitVec.ofNat 64 n).toNat = n
  simp only [BitVec.toNat_ofNat]; omega

/-- The idle TCB of core `c < nc`. -/
def IdleT (ib : U64) (nc : Nat) (t : U64) : Prop := ∃ c, c < nc ∧ t.val = ib.val + c * 8192

/-- The idle SC of core `c < nc`. -/
def IdleS (ib : U64) (nc : Nat) (p : U64) : Prop := ∃ c, c < nc ∧ p.val = ib.val + c * 8192 + 4096

/-- **The kernel-state block's static objects** (gen 2): 64-byte `other 6` tiles over the globals
`[kb, kb + 223488)` and the ASID table `[kb + 772352, kb + 773376)`, the 128 nodes in between object-free
(S1aKsGlob's `ksWitH` model at `KsArea`'s `align(64)`, lib.rs:59). -/
def ks64H (kb : U64) : Heap := fun q =>
  if q.val % 64 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376)) then some (.other 6)
  else none

theorem ks64H_eq {kb q : U64} {k : HKind} (h : ks64H kb q = some k) :
    k = .other 6 ∧ q.val % 64 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376)) := by
  unfold ks64H at h
  by_cases hc : q.val % 64 = 0 ∧ kb.val ≤ q.val ∧
      (q.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val < kb.val + 773376))
  · rw [if_pos hc] at h
    cases h
    exact ⟨rfl, hc⟩
  · rw [if_neg hc] at h
    cases h

theorem bw_two6 : (2 : Nat) ^ 6 = 64 := by norm_num

/-- An aligned word of the two static regions is a word of a tile. -/
theorem ks64H_omega {kb b : U64} (hb8 : b.val % 8 = 0) (h1 : kb.val ≤ b.val)
    (h2 : b.val < kb.val + 223488 ∨ (kb.val + 772352 ≤ b.val ∧ b.val < kb.val + 773376)) (h64 : kb.val % 64 = 0) :
    b ∈ (ks64H kb).omega := by
  have hbb : b.val < 2 ^ 64 := by have := b.hBounds; simpa [U64.size_def, U64.numBits] using this
  have hp : (bwv (b.val / 64 * 64)).val = b.val / 64 * 64 := bwv_val (by omega)
  refine ⟨hb8, bwv (b.val / 64 * 64), .other 6, ?_, Or.inr (Or.inr (Or.inl ⟨6, rfl⟩)), ?_⟩
  · unfold ks64H
    rw [if_pos (by rw [hp]; omega)]
  · unfold InObj
    simp only [HKind.bits, bw_two6]
    rw [hp]; omega

/-- **The tiles' heap facts**: `HeapOK`, `HeapKsOff`, every aligned global word and every ASID-table word a tile word
(S1aKsGlob's `heapKsOff_witness` at 64-byte tiles). -/
theorem ks64H_ok (kb : U64) (h64 : kb.val % 64 = 0) (hkw : kb.val + 788736 ≤ 2 ^ 64) :
    HeapOK (ks64H kb) ∧ HeapKsOff (ks64H kb) kb ∧
      (∀ o : U64, o.val < 223488 → o.val % 8 = 0 → wa kb o ∈ (ks64H kb).omega) ∧
      (∀ b, AsW kb b → b ∈ (ks64H kb).omega) := by
  refine ⟨⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_, fun q k q' k' hq hq' hne => ?_⟩,
    ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩, fun o ho h8 => ?_, fun b hb => ?_⟩
  · obtain ⟨rfl, h⟩ := ks64H_eq hq
    simp only [HKind.bits, bw_two6]; omega
  · obtain ⟨rfl, h⟩ := ks64H_eq hq
    simp only [HKind.bits, bw_two6]; omega
  · obtain ⟨rfl, -⟩ := ks64H_eq hq
    simp only [HKind.bits]; omega
  · cases (ks64H_eq hq).1
  · obtain ⟨rfl, h⟩ := ks64H_eq hq
    obtain ⟨rfl, h'⟩ := ks64H_eq hq'
    have hv : q.val ≠ q'.val := fun e => hne (UScalar.eq_of_val_eq e)
    simp only [HKind.bits, bw_two6]; omega
  · obtain ⟨rfl, -⟩ := ks64H_eq hq
    exact absurd rfl (hk 6)
  · obtain ⟨e, h⟩ := ks64H_eq hq
    cases e
    rw [bw_two6]
    rcases h.2.2 with g | g
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨g.1, by omega⟩))
  · have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    exact ks64H_omega (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega) h64
  · obtain ⟨o, h1, h2, h8, rfl⟩ := hb
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    exact ks64H_omega (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega) h64

open Classical in
/-- **The boot heap** (module docstring). -/
def bootH (kb ib : U64) (nc : Nat) : Heap := fun q =>
  if IdleT ib nc q then some .tcb else if IdleS ib nc q then some (.sc 8) else ks64H kb q

/-- **The boot slot set**: the seven slots of every idle TCB, and (gen 5) the 5376 IRQ-node slots. -/
def bootOS (kb ib : U64) (nc : Nat) : Set U64 :=
  {x | (∃ t, IdleT ib nc t ∧ ∃ i : U64, i.val < 7 ∧ x = slotIdx t i) ∨ ∃ i : U64, i.val < 5376 ∧ x = irqSlotA kb i}

/-! ### The memory `create_idle_threads` leaves (module docstring), by object and byte offset -/

/-- Word `o` of core `c`'s idle TCB: `SPSR_EL1` (register 33, `REGS + 264`) = `PSTATE_USER`, `STATE` = `TS_IDLE`,
`FLAGS` = `FPU_DISABLED`, `SC` = the idle SC, `AFFINITY` = `c`, the name `"idle_thread"` (two words). -/
def tcbW (ib : U64) (c o : Nat) : U64 :=
  if o = 520 then 320#u64 else if o = 3328 then 7#u64 else if o = 3456 then 1#u64 else
  if o = 3464 then bwv (ib.val + c * 8192 + 4096) else if o = 3520 then bwv c else
  if o = 3600 then 8243967070974010473#u64 else if o = 3608 then 6578533#u64 else 0#u64

/-- Word `o` of core `c`'s idle SC: `CORE` = `c`, `TCB` = the idle TCB, `REFILL_MAX` = 2, head 0, tail 1, refills
`(now, mt), (now, 0)` (`refill_new` at period 0, `maybe_add_empty_tail`). -/
def scW (ib : U64) (c : Nat) (now mt : U64) (o : Nat) : U64 :=
  if o = 16 then bwv c else if o = 24 then bwv (ib.val + c * 8192) else if o = 72 then 2#u64 else
  if o = 88 then 1#u64 else if o = 96 then now else if o = 104 then mt else if o = 112 then now else 0#u64

/-- Word `o` of core `c`'s node: `CUR_THREAD`, `IDLE_THREAD`, `DEBUG_TCBS` = the idle TCB, `CUR_SC`, `IDLE_SC` = the
idle SC, `CUR_TIME` = `now`, `REPROGRAM` = 1, `SCHED_ACTION` = 0 (resume). -/
def nodeW (ib : U64) (c : Nat) (now : U64) (o : Nat) : U64 :=
  if o = 0 ∨ o = 8 ∨ o = 88 then bwv (ib.val + c * 8192) else
  if o = 24 ∨ o = 32 then bwv (ib.val + c * 8192 + 4096) else
  if o = 48 then now else if o = 56 then 1#u64 else 0#u64

/-- Word `o` of the kernel-state block: the nodes of the `nc` cores, `NUM_NODES` = `nc`, `CUR_DOMAIN` = 0,
`DOMAIN_TIME` = `2^56 - 1`, `KERNEL_ROOT` = `r`, the domain schedule's entry 0 = `(0, 2^56 - 1)`. -/
def ksW (ib : U64) (nc : Nat) (r now : U64) (o : Nat) : U64 :=
  if 223488 ≤ o ∧ o < 223488 + nc * 4288 then nodeW ib ((o - 223488) / 4288) now ((o - 223488) % 4288) else
  if o = 0 then bwv nc else if o = 16 then 72057594037927935#u64 else if o = 48 then r else
  if o = 200 then 72057594037927935#u64 else 0#u64

/-- **The boot memory** (module docstring). -/
def bootM (kb ib : U64) (nc : Nat) (r now mt : U64) (b : U64) : U64 :=
  if kb.val ≤ b.val ∧ b.val < kb.val + 788736 then ksW ib nc r now (b.val - kb.val) else
  if ib.val ≤ b.val ∧ b.val < ib.val + nc * 8192 then
    (if (b.val - ib.val) % 8192 < 4096 then tcbW ib ((b.val - ib.val) / 8192) ((b.val - ib.val) % 8192)
     else if (b.val - ib.val) % 8192 < 4352 then
       scW ib ((b.val - ib.val) / 8192) now mt ((b.val - ib.val) % 8192 - 4096)
     else 0#u64)
  else 0#u64

/-- **The boot state** (module docstring): the memory `bootM`, the block at `kb`, core 0. -/
def bootS (kb ib : U64) (nc : Nat) (r now mt : U64) : BS := BS.of (bootM kb ib nc r now mt) kb 0#u64

theorem bootS_m {kb ib : U64} {nc : Nat} {r now mt a : U64} (ha : Aligned a) :
    (bootS kb ib nc r now mt).m a = bootM kb ib nc r now mt a := BS.of_m _ _ _ ha

/-- **The boot layout facts** (module docstring). -/
structure BootLay (kb ib : U64) (nc : Nat) : Prop where
  kb64 : kb.val % 64 = 0
  kb0 : 0 < kb.val
  kbw : kb.val + 788736 ≤ 2 ^ 64
  ib4k : ib.val % 4096 = 0
  ib0 : 0 < ib.val
  nc0 : 0 < nc
  nc128 : nc ≤ 128
  ibw : ib.val + nc * 8192 ≤ 2 ^ 64
  apart : ib.val + nc * 8192 ≤ kb.val ∨ kb.val + 788736 ≤ ib.val

variable {kb ib r now mt : U64} {nc : Nat}


theorem tcbW_un {ib : U64} {c o : Nat} (h : o % 8 ≠ 0) : tcbW ib c o = 0#u64 := by
  unfold tcbW; split_ifs <;> first | omega | rfl

theorem scW_un {ib : U64} {c : Nat} {now mt : U64} {o : Nat} (h : o % 8 ≠ 0) : scW ib c now mt o = 0#u64 := by
  unfold scW; split_ifs <;> first | omega | rfl

theorem nodeW_un {ib : U64} {c : Nat} {now : U64} {o : Nat} (h : o % 8 ≠ 0) : nodeW ib c now o = 0#u64 := by
  unfold nodeW; split_ifs <;> first | omega | rfl

theorem ksW_un {ib : U64} {nc : Nat} {r now : U64} {o : Nat} (h : o % 8 ≠ 0) : ksW ib nc r now o = 0#u64 := by
  unfold ksW; split_ifs <;> first | omega | exact nodeW_un (by omega) | rfl

/-- **The boot memory is zero at an unaligned address.** -/
theorem bootM_un (P : BootLay kb ib nc) {b : U64} (hb : ¬ Aligned b) : bootM kb ib nc r now mt b = 0#u64 := by
  have h1 := P.kb64
  have h0 := P.ib4k
  have hb' : b.val % 8 ≠ 0 := hb
  unfold bootM
  by_cases c1 : kb.val ≤ b.val ∧ b.val < kb.val + 788736
  · rw [if_pos c1]; exact ksW_un (by omega)
  by_cases c2 : ib.val ≤ b.val ∧ b.val < ib.val + nc * 8192
  · rw [if_neg c1, if_pos c2]
    by_cases c3 : (b.val - ib.val) % 8192 < 4096
    · rw [if_pos c3]; exact tcbW_un (by omega)
    · rw [if_neg c3]
      by_cases c4 : (b.val - ib.val) % 8192 < 4352
      · rw [if_pos c4]; exact scW_un (by omega)
      · rw [if_neg c4]
  · rw [if_neg c1, if_neg c2]

/-- **The boot state's memory is `bootM` at every address** (aligned words by `BS.of_m`, the rest are 0 on both sides). -/
theorem bootS_mem (P : BootLay kb ib nc) (a : U64) :
    bL.mem (bootS kb ib nc r now mt) a = bootM kb ib nc r now mt a := by
  by_cases ha : Aligned a
  · exact BS.of_m _ _ _ ha
  · exact (BS.m_un _ ha).trans (bootM_un P ha).symm

theorem bw_two12 : (2 : Nat) ^ 12 = 4096 := by norm_num
theorem bw_two8 : (2 : Nat) ^ 8 = 256 := by norm_num

theorem wa_lit {t y : U64} {n : Nat} (hy : y.val = n) (h : t.val + n < 2 ^ 64) : (wa t y).val = t.val + n := by
  have e : (wa t y).val = t.val + y.val := wadd_val (by omega)
  omega

/-! ### Reading the memory -/

/-- The offsets of the idle TCB's nonzero words. -/
def TZ (o : Nat) : Prop := o ≠ 520 ∧ o ≠ 3328 ∧ o ≠ 3456 ∧ o ≠ 3464 ∧ o ≠ 3520 ∧ o ≠ 3600 ∧ o ≠ 3608
/-- The offsets of the idle SC's nonzero words. -/
def SZ (o : Nat) : Prop := o ≠ 16 ∧ o ≠ 24 ∧ o ≠ 72 ∧ o ≠ 88 ∧ o ≠ 96 ∧ o ≠ 104 ∧ o ≠ 112
/-- The offsets of a node's nonzero words. -/
def NZ (o : Nat) : Prop := o ≠ 0 ∧ o ≠ 8 ∧ o ≠ 88 ∧ o ≠ 24 ∧ o ≠ 32 ∧ o ≠ 48 ∧ o ≠ 56

theorem tcbW_zero {c o : Nat} (h : TZ o) : tcbW ib c o = 0#u64 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold tcbW; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]

theorem scW_zero {c o : Nat} (h : SZ o) : scW ib c now mt o = 0#u64 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold scW; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]

theorem nodeW_zero {c o : Nat} (h : NZ o) : nodeW ib c now o = 0#u64 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold nodeW
  rw [if_neg (by omega), if_neg (by omega), if_neg h6, if_neg h7]

/-- A word of the block, by offset. -/
theorem bootM_ks (hk : kb.val + 788736 ≤ 2 ^ 64) {b : U64} {o : Nat} (ho : o < 788736) (hb : b.val = kb.val + o) :
    bootM kb ib nc r now mt b = ksW ib nc r now o := by
  unfold bootM
  rw [if_pos (by omega), show b.val - kb.val = o by omega]

/-- A word of the idle area, by core and offset. -/
theorem bootM_idle (P : BootLay kb ib nc) {b : U64} {c o : Nat} (hc : c < nc) (ho : o < 8192)
    (hb : b.val = ib.val + c * 8192 + o) :
    bootM kb ib nc r now mt b =
      if o < 4096 then tcbW ib c o else if o < 4352 then scW ib c now mt (o - 4096) else 0#u64 := by
  have hA := P.apart
  have e1 : (b.val - ib.val) / 8192 = c := by omega
  have e2 : (b.val - ib.val) % 8192 = o := by omega
  unfold bootM
  rw [if_neg (by omega), if_pos (by omega), e1, e2]

/-- A word of core `c`'s idle TCB, by value. -/
theorem tcbV (P : BootLay kb ib nc) {b : U64} {c o : Nat} (hc : c < nc) (ho : o < 4096)
    (hb : b.val = ib.val + c * 8192 + o) : bootM kb ib nc r now mt b = tcbW ib c o := by
  rw [bootM_idle P hc (by omega) hb, if_pos ho]

/-- A word of core `c`'s idle TCB `t`, by offset. -/
theorem tcbM (P : BootLay kb ib nc) {t K : U64} {c : Nat} (hc : c < nc) (ht : t.val = ib.val + c * 8192)
    (hK : K.val < 4096) : bootM kb ib nc r now mt (wa t K) = tcbW ib c K.val := by
  have hw := P.ibw
  have hv : (wa t K).val = ib.val + c * 8192 + K.val := by rw [wa_lit rfl (by omega), ht]
  exact tcbV P hc hK hv

/-- A word of core `c`'s idle TCB `t`, at an aligned offset, is at an aligned address. -/
theorem alT (P : BootLay kb ib nc) {t K : U64} {c : Nat} (hc : c < nc) (e : t.val = ib.val + c * 8192)
    (h8 : K.val % 8 = 0) (h4 : K.val < 4096) : Aligned (wa t K) := by
  have h0 := P.ib4k
  have hw := P.ibw
  show (wa t K).val % 8 = 0
  rw [wadd_val (by omega)]; omega

/-- A word of core `c`'s idle SC `p`, by offset. -/
theorem scM (P : BootLay kb ib nc) {p K : U64} {c : Nat} (hc : c < nc) (hp : p.val = ib.val + c * 8192 + 4096)
    (hK : K.val < 256) : bootM kb ib nc r now mt (wa p K) = scW ib c now mt K.val := by
  have hw := P.ibw
  have hv : (wa p K).val = ib.val + c * 8192 + (4096 + K.val) := by rw [wa_lit rfl (by omega), hp]; omega
  rw [bootM_idle P hc (by omega) hv, if_neg (by omega), if_pos (by omega), show 4096 + K.val - 4096 = K.val by omega]

/-- The address of a node word. -/
theorem nodeAt_bv (P : BootLay kb ib nc) {c o : U64} (hc : c.val ≤ 128) (ho : o.val < 4288) :
    (bL.nodeAt (bootS kb ib nc r now mt) c o).val = kb.val + 223488 + c.val * 4288 + o.val := by
  have hk := P.kbw
  have hkb := kb.hBounds
  have hcb := c.hBounds
  show (wa (wa (wa kb 223488#u64) (core.num.U64.wrapping_mul c 4288#u64)) o).val = _
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
    UScalar.size] at hkb hcb ⊢
  omega

/-- **A word of core `c`'s node**, by offset. -/
theorem nodeM (P : BootLay kb ib nc) {c o : U64} (hc : c.val < nc) (ho : o.val < 4288) :
    bootM kb ib nc r now mt (bL.nodeAt (bootS kb ib nc r now mt) c o) = nodeW ib c.val now o.val := by
  have h128 := P.nc128
  have hv := nodeAt_bv (r := r) (now := now) (mt := mt) P (c := c) (by omega) ho
  have hk := P.kbw
  rw [bootM_ks (o := 223488 + c.val * 4288 + o.val) hk (by omega) (by rw [hv]; omega)]
  unfold ksW
  rw [if_pos (by omega), show (223488 + c.val * 4288 + o.val - 223488) / 4288 = c.val by omega,
    show (223488 + c.val * 4288 + o.val - 223488) % 4288 = o.val by omega]

/-- (gen 5) The IRQ node's words are zero at `w0` (the block is cleared; boot writes no word there). -/
theorem bootM_irqZ (P : BootLay kb ib nc) {b : U64} {o : Nat} (h1 : 43232 ≤ o) (h2 : o < 223488)
    (hb : b.val = kb.val + o) : bootM kb ib nc r now mt b = 0#u64 := by
  rw [bootM_ks P.kbw (o := o) (by omega) hb]
  unfold ksW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- A slot word `0` decodes to `Null`. -/
theorem capA_null {s : BS} {x : U64} (h : s.m x = 0#u64) : capA bst s x = .Null := by
  have e := (CapRt.decode_eq 0#u64 (s.m (wa x 8#u64))).symm.trans (decode_zero _)
  show CapRt.decodeF (s.m x).bv (s.m (wa x 8#u64)).bv = _
  rw [h]; exact okinj e

theorem bootH_some {q : U64} {k : HKind} (h : bootH kb ib nc q = some k) :
    (IdleT ib nc q ∧ k = .tcb) ∨ (IdleS ib nc q ∧ k = .sc 8) ∨ (k = .other 6 ∧ ks64H kb q = some k) := by
  by_cases h1 : IdleT ib nc q
  · simp only [bootH, h1, ↓reduceIte] at h
    cases h
    exact Or.inl ⟨h1, rfl⟩
  · by_cases h2 : IdleS ib nc q
    · simp only [bootH, h1, h2, ↓reduceIte] at h
      cases h
      exact Or.inr (Or.inl ⟨h2, rfl⟩)
    · simp only [bootH, h1, h2, ↓reduceIte] at h
      exact Or.inr (Or.inr ⟨(ks64H_eq h).1, h⟩)

theorem bootH_tcb {t : U64} (hT : IdleT ib nc t) : bootH kb ib nc t = some .tcb := by
  simp only [bootH, hT, ↓reduceIte]

theorem bootH_tcbs {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) : IdleT ib nc t := by
  rcases bootH_some (show bootH kb ib nc t = some .tcb from ht) with ⟨hT, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
  · exact hT
  · cases e
  · cases e

/-- On the block the boot heap is the tiles'. -/
theorem bootH_tile (P : BootLay kb ib nc) {q : U64} (hq1 : kb.val ≤ q.val) (hq2 : q.val < kb.val + 788736) :
    bootH kb ib nc q = ks64H kb q := by
  have := P.apart
  have h1 : ¬ IdleT ib nc q := fun ⟨c, hc, e⟩ => by omega
  have h2 : ¬ IdleS ib nc q := fun ⟨c, hc, e⟩ => by omega
  simp only [bootH, h1, h2, ↓reduceIte]

/-- Where a boot-heap object lies: a tile in one of the block's two static regions, or an idle TCB / SC. -/
theorem bootH_pos (P : BootLay kb ib nc) {q : U64} {k : HKind} (h : bootH kb ib nc q = some k) :
    (ks64H kb q = some k ∧ k = .other 6 ∧ q.val % 64 = 0 ∧ kb.val ≤ q.val ∧
      (q.val + 64 ≤ kb.val + 223488 ∨ (kb.val + 772352 ≤ q.val ∧ q.val + 64 ≤ kb.val + 773376))) ∨
    ∃ c, c < nc ∧ ((q.val = ib.val + c * 8192 ∧ k = .tcb) ∨ (q.val = ib.val + c * 8192 + 4096 ∧ k = .sc 8)) := by
  rcases bootH_some h with ⟨⟨c, hc, e⟩, rfl⟩ | ⟨⟨c, hc, e⟩, rfl⟩ | ⟨rfl, h3⟩
  · exact Or.inr ⟨c, hc, Or.inl ⟨e, rfl⟩⟩
  · exact Or.inr ⟨c, hc, Or.inr ⟨e, rfl⟩⟩
  · have := P.kb64
    obtain ⟨-, h1, h2, h4⟩ := ks64H_eq h3
    exact Or.inl ⟨h3, rfl, h1, h2, by omega⟩

/-- A tile word is a boot-heap word. -/
theorem ks_omega (P : BootLay kb ib nc) {b : U64} (h : b ∈ (ks64H kb).omega) : b ∈ (bootH kb ib nc).omega := by
  obtain ⟨ha, p, k, hp, hk, hin⟩ := h
  obtain ⟨-, -, h1, h2⟩ := ks64H_eq hp
  exact ⟨ha, p, k, by rw [bootH_tile P h1 (by omega)]; exact hp, hk, hin⟩

/-- (gen 5) The address of IRQ-node slot `i`. -/
theorem irqSlot_val (hk : kb.val + 788736 ≤ 2 ^ 64) {i : U64} (hi : i.val < 5376) :
    (irqSlotA kb i).val = kb.val + 43232 + 32 * i.val := by
  have hkb := kb.hBounds
  have hib := i.hBounds
  unfold irqSlotA
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
    UScalar.size] at hkb hib ⊢
  omega

/-- The slots of `bootOS`: an idle TCB's, or (gen 5) an IRQ-node slot. -/
theorem bootOS_val (P : BootLay kb ib nc) {x : U64} (hx : x ∈ bootOS kb ib nc) :
    (∃ t c i, IdleT ib nc t ∧ c < nc ∧ t.val = ib.val + c * 8192 ∧ i.val < 7 ∧ x = slotIdx t i ∧
      x.val = t.val + i.val * 32) ∨
    ∃ j : U64, j.val < 5376 ∧ x = irqSlotA kb j ∧ x.val = kb.val + 43232 + 32 * j.val := by
  rcases hx with ⟨t, ⟨c, hc, e⟩, i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · have hw := P.ibw
    exact Or.inl ⟨t, c, i, ⟨c, hc, e⟩, hc, e, hi, rfl, slotIdx_val (by omega) hi⟩
  · exact Or.inr ⟨j, hj, rfl, irqSlot_val P.kbw hj⟩

/-! ## The heap facts -/

/-- **`HeapOK`** of the boot heap. -/
theorem bootH_ok (P : BootLay kb ib nc) : HeapOK (bootH kb ib nc) := by
  have W := (ks64H_ok kb P.kb64 P.kbw).1
  have hA := P.apart
  have hb := P.ib4k
  have hw := P.ibw
  have hk := P.kbw
  have h64 := P.kb64
  refine ⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_,
    fun q k q' k' hq hq' hne => ?_⟩
  · rcases bootH_pos P hq with ⟨t1, -⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact W.align q k t1
    · simp only [HKind.bits, bw_two12]; omega
    · simp only [HKind.bits, bw_two8]; omega
  · rcases bootH_pos P hq with ⟨t1, -⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact W.fits q k t1
    · simp only [HKind.bits, bw_two12]; omega
    · simp only [HKind.bits, bw_two8]; omega
  · rcases bootH_pos P hq with ⟨t1, -⟩ | ⟨c, hc, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact W.lt64 q k t1
    · simp only [HKind.bits]; omega
    · simp only [HKind.bits]; omega
  · rcases bootH_some hq with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · cases e
    · cases e
      omega
    · cases e
  · have hv : q.val ≠ q'.val := fun e => hne (UScalar.eq_of_val_eq e)
    rcases bootH_pos P hq with ⟨t1, rfl, a1, b1, c1⟩ | ⟨c, hc, ⟨e1, rfl⟩ | ⟨e1, rfl⟩⟩ <;>
      rcases bootH_pos P hq' with ⟨t2, rfl, a2, b2, c2⟩ | ⟨c', hc', ⟨e2, rfl⟩ | ⟨e2, rfl⟩⟩
    · exact W.disj q _ q' _ t1 t2 hne
    all_goals (simp only [HKind.bits, bw_two12, bw_two8, bw_two6]; omega)

/-- **Item 4: `HeapKsOff`** of the boot heap. -/
theorem bootH_ksOff (P : BootLay kb ib nc) : HeapKsOff (bootH kb ib nc) kb := by
  have W := (ks64H_ok kb P.kb64 P.kbw).2.1
  have hA := P.apart
  refine ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩
  · rcases bootH_pos P hq with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e1, rfl⟩ | ⟨e1, rfl⟩⟩
    · exact absurd rfl (hk 6)
    · simp only [HKind.bits, bw_two12]; omega
    · simp only [HKind.bits, bw_two8]; omega
  · rcases bootH_some hq with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, h⟩
    · cases e
    · cases e
    · exact W.2 q z h

/-! ## The slot facts -/

/-- (gen 5) A word of the IRQ node lies in a globals tile: a boot-heap `other 6` word, no frame word. -/
theorem boot_irqTile (P : BootLay kb ib nc) {b : U64} (h8 : b.val % 8 = 0) (h1 : kb.val + 43232 ≤ b.val)
    (h2 : b.val < kb.val + 215264) :
    bootH kb ib nc (bwv (b.val / 64 * 64)) = some (.other 6) ∧ (bwv (b.val / 64 * 64)).val = b.val / 64 * 64 ∧
      b ∈ (bootH kb ib nc).omega ∧ b ∉ (bootH kb ib nc).frame := by
  have h64 := P.kb64
  have hk := P.kbw
  have hp : (bwv (b.val / 64 * 64)).val = b.val / 64 * 64 := bwv_val (by omega)
  have hq : bootH kb ib nc (bwv (b.val / 64 * 64)) = some (.other 6) := by
    rw [bootH_tile P (by rw [hp]; omega) (by rw [hp]; omega)]
    unfold ks64H
    rw [if_pos (by rw [hp]; omega)]
  have hA := P.apart
  have hw := P.ibw
  refine ⟨hq, hp, ks_omega P (ks64H_omega h8 (by omega) (Or.inl (by omega)) h64), ?_⟩
  rintro ⟨-, q, k, hq', hk, g1, g2⟩
  rcases bootH_pos P hq' with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e1, rfl⟩ | ⟨e1, rfl⟩⟩
  · rcases hk with e | ⟨z, e⟩ | ⟨e, -⟩ <;> cases e
  · rcases hk with e | ⟨z, e⟩ | ⟨e, -⟩ <;> cases e
  · simp only [HKind.bits, bw_two8] at g2; omega

/-- **Item 2: `SlotPlaced`.** -/
theorem boot_slotPlaced (P : BootLay kb ib nc) : SlotPlaced (bootH kb ib nc) (bootOS kb ib nc) := by
  intro x hx
  have hb := P.ib4k
  have h64 := P.kb64
  have hk := P.kbw
  rcases bootOS_val P hx with ⟨t, c, i, hT, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩
  · refine ⟨by omega, t, .tcb, bootH_tcb hT, by omega, ?_, fun _ => by omega, Or.inl rfl⟩
    show x.val + 32 ≤ t.val + 2 ^ 12
    rw [bw_two12]; omega
  · obtain ⟨hq, hp, -⟩ := boot_irqTile P (b := x) (by omega) (by omega) (by omega)
    refine ⟨by omega, _, .other 6, hq, by rw [hp]; omega, ?_, (fun h => by cases h), Or.inr ⟨6, rfl⟩⟩
    show x.val + 32 ≤ (bwv (x.val / 64 * 64)).val + 2 ^ 6
    rw [hp, bw_two6]; omega

/-- **Item 3: `TcbSlotsOS`.** -/
theorem boot_tcbSlots : TcbSlotsOS (bootH kb ib nc).tcbs (bootOS kb ib nc) :=
  fun t ht i hi => Or.inl ⟨t, bootH_tcbs ht, i, hi, rfl⟩

/-- **Item 5: `SlotKs`.** -/
theorem boot_slotKs (P : BootLay kb ib nc) : SlotKs (bootOS kb ib nc) kb := by
  intro x hx
  have hA := P.apart
  rcases bootOS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩ <;> (constructor <;> omega)

/-- **Item 7: each TCB's buffer slot is in `OS`.** -/
theorem boot_sbW : ∀ t ∈ (bootH kb ib nc).tcbs, sbWordA t ∈ bootOS kb ib nc := by
  intro t ht
  refine Or.inl ⟨t, bootH_tcbs ht, 2#u64, by simp, ?_⟩
  rw [sbWordA_eq]; apply UScalar.eq_of_val_eq
  unfold slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]

/-- **`OSOK`** (`EntryInvA.os`) of the boot slots. -/
theorem boot_osOK (P : BootLay kb ib nc) :
    OSOK (bootH kb ib nc).tcbs (bootH kb ib nc).omega (bootH kb ib nc).frame (bootOS kb ib nc) := by
  have hb := P.ib4k
  have hw := P.ibw
  have h0 := P.ib0
  have hk := P.kbw
  have h64 := P.kb64
  have hA := P.apart
  have hk0 := P.kb0
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne => ?_, fun x hx => ?_⟩
  · rcases bootOS_val P hx with ⟨t, c, i, hT, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩
    swap
    · refine ⟨show x.val % 8 = 0 by omega, fun o ho h8 => Or.inr ?_⟩
      have hv : (wa x o).val = x.val + o.val := wadd_val (by omega)
      exact (boot_irqTile P (by rw [hv]; omega) (by rw [hv]; omega) (by rw [hv]; omega)).2.2
    refine ⟨show x.val % 8 = 0 by omega, fun o ho h8 => Or.inl ⟨t, bootH_tcb hT, ⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩, ?_⟩⟩
    have hK : (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val = i.val * 32 + o.val := by
      show (BitVec.ofNat 64 (i.val * 32 + o.val)).toNat = _
      simp only [BitVec.toNat_ofNat]; omega
    refine ⟨by rw [hK]; omega, ?_⟩
    have e1 : (wa x o).val = x.val + o.val := wadd_val (by omega)
    have e2 : (wa t ⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩).val =
        t.val + (⟨BitVec.ofNat 64 (i.val * 32 + o.val)⟩ : U64).val := wadd_val (by rw [hK]; omega)
    apply UScalar.eq_of_val_eq
    rw [e1, e2, hK]; omega
  · rcases bootOS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩ <;> omega
  · have hv : x.val ≠ y.val := fun e => hne (UScalar.eq_of_val_eq e)
    rcases bootOS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩ <;>
      rcases bootOS_val P hy with ⟨t', c', i', -, hc', et', hi', -, ey⟩ | ⟨j', hj', -, ey⟩ <;> omega
  · have z0 : (0#u64 : U64).val = 0 := by first | rfl | simp
    intro e
    rcases bootOS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩ <;> (rw [e, z0] at ex; omega)

/-- **Item 9: the boot slots are `Null`** (a slot's first word is below the registers, so zero). -/
theorem boot_null (P : BootLay kb ib nc) : ∀ x ∈ bootOS kb ib nc, capA bst (bootS kb ib nc r now mt) x = .Null := by
  intro x hx
  refine capA_null ?_
  have h0 := P.ib4k
  have h1 := P.kb64
  rcases bootOS_val P hx with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩
  · rw [bootS_m (by show x.val % 8 = 0; omega)]
    rw [tcbV P hc (o := i.val * 32) (by omega) (by omega)]
    exact tcbW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [bootS_m (by show x.val % 8 = 0; omega)]
    exact bootM_irqZ P (o := 43232 + 32 * j.val) (by omega) (by omega) (by omega)

/-! ## The memory facts -/

/-- **Item 1: the ASID table is zero.** -/
theorem boot_asZero (P : BootLay kb ib nc) : ∀ b, AsW kb b → (bootS kb ib nc r now mt).m b = 0#u64 := by
  rintro b ⟨o, h1, h2, h8, rfl⟩
  have hk := P.kbw
  have h128 := P.nc128
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  have h64 := P.kb64
  rw [bootS_m (by show (wa kb o).val % 8 = 0; omega)]
  rw [bootM_ks hk (o := o.val) (by omega) hv]
  unfold ksW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **Item 8: the bound-VCPU and `RUN_VCPU` words are zero.** -/
theorem boot_vcW (P : BootLay kb ib nc) : ∀ t ∈ (bootH kb ib nc).tcbs,
    (bootS kb ib nc r now mt).m (wa t 3664#u64) = 0#u64 ∧ (bootS kb ib nc r now mt).m (runVcpuA t) = 0#u64 := by
  intro t ht
  obtain ⟨c, hc, e⟩ := bootH_tcbs ht
  have h0 := P.ib4k
  have hw := P.ibw
  have al : ∀ K : U64, K.val % 8 = 0 → K.val < 4096 → Aligned (wa t K) := fun K h8 h4 => alT P hc e h8 h4
  exact ⟨(bootS_m (al 3664#u64 (by simp) (by simp))).trans ((tcbM (K := 3664#u64) P hc e (by simp)).trans (tcbW_zero (by simp [TZ]))),
    (bootS_m (al 3672#u64 (by simp) (by simp))).trans ((tcbM (K := 3672#u64) P hc e (by simp)).trans (tcbW_zero (by simp [TZ])))⟩

/-- The idle TCB `t` of core `c` holds its idle SC and the affinity `c`. -/
theorem boot_tcbSc (P : BootLay kb ib nc) {t : U64} {c : Nat} (hc : c < nc) (e : t.val = ib.val + c * 8192) :
    bootM kb ib nc r now mt (scA t) = bwv (ib.val + c * 8192 + 4096) ∧ bootM kb ib nc r now mt (affA t) = bwv c :=
  ⟨(tcbM (K := 3464#u64) P hc e (by simp)).trans (by simp [tcbW]),
    (tcbM (K := 3520#u64) P hc e (by simp)).trans (by simp [tcbW])⟩

/-- **`ScAff`** at the boot state (an idle thread's SC is on its core). -/
theorem boot_scAff (P : BootLay kb ib nc) : ScAff bst (bootH kb ib nc).tcbs (bootS kb ib nc r now mt) := by
  intro t ht _
  obtain ⟨c, hc, e⟩ := bootH_tcbs ht
  obtain ⟨h1, h2⟩ := boot_tcbSc (r := r) (now := now) (mt := mt) P hc e
  have hw := P.ibw
  have h0 := P.ib4k
  have a1 : Aligned (scA t) := alT (K := 3464#u64) P hc e (by simp) (by simp)
  have a2 : Aligned (affA t) := alT (K := 3520#u64) P hc e (by simp) (by simp)
  have a3 : Aligned (scCoreA (bwv (ib.val + c * 8192 + 4096))) := by
    have hbw := P.ibw
    show (wa (bwv (ib.val + c * 8192 + 4096)) layout.sc.CORE).val % 8 = 0
    have hc8 : layout.sc.CORE.val % 8 = 0 := by simp [layout.sc.CORE]
    have hc9 : layout.sc.CORE.val < 256 := by simp [layout.sc.CORE]
    rw [wadd_val (by rw [bwv_val (by omega)]; omega), bwv_val (by omega)]; omega
  show (bootS kb ib nc r now mt).m (scCoreA ((bootS kb ib nc r now mt).m (scA t))) = (bootS kb ib nc r now mt).m (affA t)
  rw [bootS_m a1, h1, bootS_m a3, bootS_m a2, h2]
  unfold scCoreA
  rw [scM (K := layout.sc.CORE) (p := bwv (ib.val + c * 8192 + 4096)) P hc (bwv_val (by omega))
    (by simp [layout.sc.CORE])]
  simp [scW, layout.sc.CORE]

/-- **Item 6: `VrOK`** at the boot slots, with no VCPUs, user frames or page tables. -/
theorem boot_vrOK (P : BootLay kb ib nc) :
    VrOK (bootH kb ib nc).omega (bootH kb ib nc).frame (bootH kb ib nc).scs (bootH kb ib nc).scBits
      (bootOS kb ib nc) ∅ ∅ kb ∅ := by
  have hA := P.apart
  have hk := P.kbw
  have h64 := P.kb64
  have hR : ∀ b, VsR kb ∅ b → ∃ o : U64, 772352 ≤ o.val ∧ o.val < 773376 ∧ o.val % 8 = 0 ∧ b = wa kb o ∧
      b.val = kb.val + o.val := by
    rintro b (⟨p, hp, -⟩ | ⟨o, h1, h2, h8, rfl⟩)
    · exact absurd hp (Set.notMem_empty p)
    · exact ⟨o, h1, h2, h8, rfl, wadd_val (by omega)⟩
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb c hc => ?_, fun b hb => ?_, fun b hb => ?_,
    fun b hb => ?_, fun b hb o ho => ?_⟩
  · obtain ⟨o, -, -, h8, -, hv⟩ := hR b hb
    show b.val % 8 = 0
    omega
  · obtain ⟨o, h1, h2, h8, e, -⟩ := hR b hb
    exact ks_omega P ((ks64H_ok kb h64 hk).2.2.2 b ⟨o, h1, h2, h8, e⟩)
  · rintro ⟨-, p, k, hp, hk', h1', h2'⟩
    obtain ⟨o, -, h2, -, -, hv⟩ := hR b hb
    rcases bootH_pos P hp with ⟨-, rfl, -⟩ | ⟨c, hc, ⟨e1, rfl⟩ | ⟨e1, rfl⟩⟩
    · rcases hk' with e | ⟨z, e⟩ | ⟨e, -⟩ <;> cases e
    · rcases hk' with e | ⟨z, e⟩ | ⟨e, -⟩ <;> cases e
    · simp only [HKind.bits, bw_two8] at h2'; omega
  · rintro ⟨h1', h2'⟩
    obtain ⟨z, hz⟩ := hc
    obtain ⟨o, -, h2, -, -, hv⟩ := hR b hb
    have hsb : (bootH kb ib nc).scBits c = z := by simp only [Heap.scBits, hz]
    rw [hsb] at h2'
    rcases bootH_pos P hz with ⟨-, e, -⟩ | ⟨c', hc', ⟨e1, e⟩ | ⟨e1, e⟩⟩
    · cases e
    · cases e
    · cases e
      rw [bw_two8] at h2'; omega
  · rintro ⟨y, hy, h1', h2'⟩
    obtain ⟨o, h1o, h2, -, -, hv⟩ := hR b hb
    rcases bootOS_val P hy with ⟨t, c, i, -, hc, et, hi, -, ex⟩ | ⟨j, hj, -, ex⟩ <;> omega
  · rintro ⟨v, hv, -⟩
    exact absurd hv (Set.notMem_empty v)
  · exact Set.notMem_empty b
  · intro e
    obtain ⟨o', h1, -, -, -, hv⟩ := hR b hb
    have h3 : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    rw [e] at h3
    omega

/-! ## The witness -/

/-- **The nine boot facts at the boot state** (module docstring). -/
theorem bootItems (P : BootLay kb ib nc) :
    BootItems bst (bootH kb ib nc) (bootOS kb ib nc) (bootS kb ib nc r now mt) :=
  { zt := boot_asZero P
    sp := boot_slotPlaced P
    ts := boot_tcbSlots
    hk := bootH_ksOff P
    sk := boot_slotKs P
    vr := boot_vrOK P
    sb := boot_sbW
    vw := boot_vcW P
    nl := boot_null P }

/-- **The EpochA / `BootVb` conjuncts P1 states at the same witness** (module docstring). -/
theorem bootEpochP1 (P : BootLay kb ib nc) (Cs : Set U64) :
    HeapOK (bootH kb ib nc) ∧ OSOK (bootH kb ib nc).tcbs (bootH kb ib nc).omega (bootH kb ib nc).frame (bootOS kb ib nc) ∧
      Fl4ProofsA64.P1.UserOK bst (bootH kb ib nc).tcbs Cs (bootH kb ib nc).omega (bootH kb ib nc) ∅
        (bootS kb ib nc r now mt) ∧
      (LawfulStore.ksb (st := bst) (bootS kb ib nc r now mt)).val + 788736 ≤ 2 ^ 64 ∧
      ScAff bst (bootH kb ib nc).tcbs (bootS kb ib nc r now mt) ∧ (∀ b, AsW kb b → ¬ VcW ∅ b) ∧
      KsU ∅ kb ∧ UserKsOff ∅ kb ∧ NtOffU (bootH kb ib nc) ∅ :=
  ⟨bootH_ok P, boot_osOK P, fun b hb => absurd hb (Set.notMem_empty b), P.kbw, boot_scAff P,
    fun _ _ hw => by obtain ⟨v, hv, -⟩ := hw; exact absurd hv (Set.notMem_empty v), KsU.empty kb, UserKsOff.empty kb, NtOffU.empty _⟩

/-- The core-0 idle TCB is in the boot heap (the witness is not empty). -/
theorem bootH_idle0 (h : 0 < nc) : bootH kb ib nc ib = some .tcb := bootH_tcb ⟨0, h, by omega⟩

/-- **A concrete layout**: `kb = 2^30`, `ib = 2^31`, 128 cores (`percpu::MAX_CPUS`). -/
theorem bootLay_ex : BootLay (1073741824#u64) (2147483648#u64) 128 := by
  have hk : (1073741824#u64 : U64).val = 1073741824 := by simp
  have hi : (2147483648#u64 : U64).val = 2147483648 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [hk, hi]) <;> omega

/-- **One concrete boot witness** (module docstring): the nine facts, the P1 EpochA conjuncts, and a nonempty set of
TCBs, at `KERNEL_ROOT` = 4096 and `now` = 0, `mt` = `2^20`. -/
theorem boot_witness (Cs : Set U64) :
    BootItems bst (bootH 1073741824#u64 2147483648#u64 128) (bootOS 1073741824#u64 2147483648#u64 128)
      (bootS 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64) ∧
    HeapOK (bootH 1073741824#u64 2147483648#u64 128) ∧
    OSOK (bootH 1073741824#u64 2147483648#u64 128).tcbs (bootH 1073741824#u64 2147483648#u64 128).omega
      (bootH 1073741824#u64 2147483648#u64 128).frame (bootOS 1073741824#u64 2147483648#u64 128) ∧
    Fl4ProofsA64.P1.UserOK bst (bootH 1073741824#u64 2147483648#u64 128).tcbs Cs
      (bootH 1073741824#u64 2147483648#u64 128).omega (bootH 1073741824#u64 2147483648#u64 128) ∅
      (bootS 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64) ∧
    ScAff bst (bootH 1073741824#u64 2147483648#u64 128).tcbs
      (bootS 1073741824#u64 2147483648#u64 128 4096#u64 0#u64 1048576#u64) ∧
    2147483648#u64 ∈ (bootH 1073741824#u64 2147483648#u64 128).tcbs :=
  have E := bootEpochP1 (r := 4096#u64) (now := 0#u64) (mt := 1048576#u64) bootLay_ex Cs
  ⟨bootItems bootLay_ex, E.1, E.2.1, E.2.2.1, E.2.2.2.2.1, bootH_idle0 (by omega)⟩

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1

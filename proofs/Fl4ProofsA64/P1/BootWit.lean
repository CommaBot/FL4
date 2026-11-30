/-
P1 (aarch64, A64-Boot gen 1): **a concrete boot-state witness for the S1a boot column** (Architect ruling 04:19Z).

S1aBoot (A64-S1A gen 3) proves the S1a boot column from nine boot-state facts taken as hypotheses (A64-S1A gen 3
handoff, items 1–9). This module bundles them as **`BootItems st H OS s`** (a record of exactly those nine facts, no
new invariant) and builds one state that satisfies all nine, over a concrete store.

* **`BootItems.column`** (generic over any `LawfulStore`): `BootItems` gives S1aBoot's whole column:
  `S1aCase`, `PlaceNU`, `PoolNamed`, `PoolIdx`, `VsTy`, `VcOK`, `VcTy`, `KsBridge`.
* **The store `bst` / `bL`**: memory a function from words to words, `write` as `Function.update`, `zero` /
  `clear_free` as the range clear. **`bL : LawfulStore bst`** holds every law, so the class is satisfiable.
* **The boot state** (crates/fl4-kernel-aarch64/src/lib.rs:734–738): the kernel-state block at `kb`, cleared by
  `s.zero(ks_base, ks::SIZE)`, then `ks_set(KERNEL_ROOT, empty_root)`. **`bootS kb r`** is the zero memory with `r` at
  `kb + 48` (`ks::KERNEL_ROOT` = 48).
* **The heap `bootH kb ib nc`**:
  * the idle area (boot.rs:65–66, lib.rs:55–63: per core a 4 KiB TCB and then a 256-byte SC, stride 8192, from
    `idle_base` = `ib`): `nc` idle TCBs (`.tcb`) at `ib + 8192·c` and their SCs (`.sc 8`) at `+ 4096`;
  * S1aKsGlob's `ksWitH kb`, the static `other` tiles of the globals and the ASID table (the `HeapKsOff`
    model).
* **The slot set `bootOS ib nc`**: the seven slots of every idle TCB.
* **`BootLay kb ib nc`**, the layout facts:
  * `kb` is 256-aligned and the block does not wrap;
  * `ib` is 4096-aligned and nonzero, and the idle area does not wrap;
  * the idle area lies apart from the block.
* **`bootItems`**: `BootLay` gives `BootItems bst (bootH …) (bootOS …) (bootS …)`, every item proved
  (`boot_asZero`, `boot_slotPlaced`, `boot_tcbSlots`, `bootH_ksOff`, `boot_slotKs`, `boot_vrOK`, `boot_sbW`,
  `boot_vcW`, `boot_null`). Item 6 is stated at `Sg = H.frame`, `Scs = H.scs`, `Z = H.scBits` (`EntryInvA.bxi`'s
  instantiation), with `Vc = Pt = ∅`.
* **`bootEpochP1`** gives the EpochA / `BootVb` conjuncts that P1 can state at the same witness:
  * `HeapOK`, `OSOK` (`EntryInvA.os`), `UserOK` at `U = ∅` (`EntryInvA.user`), and `ksw`;
  * `ScAff` (the source of `VtEntB.aff`);
  * the ASID table off `K0.vcpus` (`Vc = ∅`);
  * `KsU`, `UserKsOff` and `NtOffU` at `Ub = U = ∅`.
* **`boot_witness`**: one concrete instance, with `kb = 2^30`, `ib = 2^31`, 128 cores, nonempty (the core-0 idle
  TCB is in the heap).

**Idealised** (what the witness does not model faithfully):
* The state is the one **before `create_root_task`** (lib.rs:742). Items 1 and 9 are false after it:
  `init_asid_pool` writes the ASID-table entry of the root pool (boot.rs:668–673), and the root CNode / root TCB
  slots hold caps.
* The idle TCBs are typed but still zero; `create_idle_threads` runs inside `create_root_task`.
* `kb` is taken 256-aligned to reuse `ksWitH`. The real `KsArea` is only `align(64)` (lib.rs:59); 64-byte tiles
  would cover it.
* Memory outside the block and the idle area is zero, where the real kernel holds the image, the root task and
  the modules. No item reads it.
* `BXI` (`EntryInvA.bxi`) is not proved here, so `EntryInvA` / `BootVb` / `EpochA` are not built in full (handoff
  gen-2 plan).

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

/-- The store state: memory, the kernel-state base, the current core. -/
structure BS where
  m : U64 → U64
  kb : U64
  cpu : U64

/-- `zero a n`: the words of `[a, a + n)` cleared. -/
def zm (m : U64 → U64) (a n : U64) : U64 → U64 := fun b =>
  if a.val ≤ b.val ∧ b.val < a.val + n.val then 0#u64 else m b

/-- **The store.** -/
def bst : machine.Store BS where
  frame_masks _ := ok (0#u64, 0#u64)
  read s a := ok (s.m a)
  read_pair s a := ok (s.m a, s.m (wa a 8#u64))
  write s a v := ok { s with m := Function.update s.m a v }
  fetch_and s a k := ok (s.m a, { s with m := Function.update s.m a (s.m a &&& k) })
  zero s a n := ok { s with m := zm s.m a n }
  clear_free s a n := ok { s with m := zm s.m a n }
  ks_base s := ok s.kb
  cur_cpu s := ok s.cpu

/-- **`bst` is a lawful store.** -/
instance bL : LawfulStore bst where
  frame_masks_total _ := (WP.spec_ok _).2 trivial
  mem s := s.m
  wr s a v := { s with m := Function.update s.m a v }
  zr s a n := { s with m := zm s.m a n }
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
  mem_wr s a v b _ _ := by
    show Function.update s.m a v b = _
    rw [Function.update_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  mem_zr _ _ _ _ _ _ _ _ := rfl
  ksb_wr _ _ _ := rfl
  cpu_wr _ _ _ := rfl
  ksb_zr _ _ _ := rfl
  cpu_zr _ _ _ := rfl

/-! ## The boot state, heap and slot set -/

/-- The idle TCB of core `c < nc`. -/
def IdleT (ib : U64) (nc : Nat) (t : U64) : Prop := ∃ c, c < nc ∧ t.val = ib.val + c * 8192

/-- The idle SC of core `c < nc`. -/
def IdleS (ib : U64) (nc : Nat) (p : U64) : Prop := ∃ c, c < nc ∧ p.val = ib.val + c * 8192 + 4096

open Classical in
/-- **The boot heap** (module docstring). -/
def bootH (kb ib : U64) (nc : Nat) : Heap := fun q =>
  if IdleT ib nc q then some .tcb else if IdleS ib nc q then some (.sc 8) else ksWitH kb q

/-- **The boot slot set**: the seven slots of every idle TCB. -/
def bootOS (ib : U64) (nc : Nat) : Set U64 := {x | ∃ t, IdleT ib nc t ∧ ∃ i : U64, i.val < 7 ∧ x = slotIdx t i}

/-- **The boot memory**: zero but `KERNEL_ROOT` (`kb + 48`). -/
def bootS (kb r : U64) : BS := ⟨fun b => if b.val = kb.val + 48 then r else 0#u64, kb, 0#u64⟩

/-- **The boot layout facts** (module docstring). -/
structure BootLay (kb ib : U64) (nc : Nat) : Prop where
  kb256 : kb.val % 256 = 0
  kbw : kb.val + 788736 ≤ 2 ^ 64
  ib4k : ib.val % 4096 = 0
  ib0 : 0 < ib.val
  ibw : ib.val + nc * 8192 ≤ 2 ^ 64
  apart : ib.val + nc * 8192 ≤ kb.val ∨ kb.val + 788736 ≤ ib.val

variable {kb ib r : U64} {nc : Nat}

theorem bw_two12 : (2 : Nat) ^ 12 = 4096 := by norm_num
theorem bw_two8 : (2 : Nat) ^ 8 = 256 := by norm_num

theorem wa_lit {t y : U64} {n : Nat} (hy : y.val = n) (h : t.val + n < 2 ^ 64) : (wa t y).val = t.val + n := by
  have e : (wa t y).val = t.val + y.val := wadd_val (by omega)
  omega

theorem bootS_zero {b : U64} (h : b.val ≠ kb.val + 48) : (bootS kb r).m b = 0#u64 := by
  show (if b.val = kb.val + 48 then r else 0#u64) = 0#u64
  rw [if_neg h]

/-- A slot word `0` decodes to `Null`. -/
theorem capA_null {s : BS} {x : U64} (h : s.m x = 0#u64) : capA bst s x = .Null := by
  have e := (CapRt.decode_eq 0#u64 (s.m (wa x 8#u64))).symm.trans (decode_zero _)
  show CapRt.decodeF (s.m x).bv (s.m (wa x 8#u64)).bv = _
  rw [h]; exact okinj e

theorem bootH_some {q : U64} {k : HKind} (h : bootH kb ib nc q = some k) :
    (IdleT ib nc q ∧ k = .tcb) ∨ (IdleS ib nc q ∧ k = .sc 8) ∨
      (k = .other 8 ∧ kb.val ≤ q.val ∧ q.val < kb.val + 773376 ∧ ksWitH kb q = some k) := by
  by_cases h1 : IdleT ib nc q
  · simp only [bootH, h1, ↓reduceIte] at h
    cases h
    exact Or.inl ⟨h1, rfl⟩
  · by_cases h2 : IdleS ib nc q
    · simp only [bootH, h1, h2, ↓reduceIte] at h
      cases h
      exact Or.inr (Or.inl ⟨h2, rfl⟩)
    · simp only [bootH, h1, h2, ↓reduceIte] at h
      obtain ⟨e, -, h3, h4⟩ := ksWitH_eq h
      exact Or.inr (Or.inr ⟨e, h3, by omega, h⟩)

theorem bootH_tcb {t : U64} (hT : IdleT ib nc t) : bootH kb ib nc t = some .tcb := by
  simp only [bootH, hT, ↓reduceIte]

theorem bootH_tcbs {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) : IdleT ib nc t := by
  rcases bootH_some (show bootH kb ib nc t = some .tcb from ht) with ⟨hT, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
  · exact hT
  · cases e
  · cases e

/-- On the block the boot heap is `ksWitH`. -/
theorem bootH_tile (P : BootLay kb ib nc) {q : U64} (hq1 : kb.val ≤ q.val) (hq2 : q.val < kb.val + 788736) :
    bootH kb ib nc q = ksWitH kb q := by
  have := P.apart
  have h1 : ¬ IdleT ib nc q := fun ⟨c, hc, e⟩ => by omega
  have h2 : ¬ IdleS ib nc q := fun ⟨c, hc, e⟩ => by omega
  simp only [bootH, h1, h2, ↓reduceIte]

/-- Where a boot-heap object lies: a tile in the block, or an idle TCB / SC. -/
theorem bootH_pos (P : BootLay kb ib nc) {q : U64} {k : HKind} (h : bootH kb ib nc q = some k) :
    (ksWitH kb q = some k ∧ kb.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ kb.val + 773376) ∨
    ∃ c, c < nc ∧ ((q.val = ib.val + c * 8192 ∧ 2 ^ k.bits = 4096) ∨
      (q.val = ib.val + c * 8192 + 4096 ∧ 2 ^ k.bits = 256)) := by
  rcases bootH_some h with ⟨⟨c, hc, e⟩, rfl⟩ | ⟨⟨c, hc, e⟩, rfl⟩ | ⟨rfl, h1, h2, h3⟩
  · exact Or.inr ⟨c, hc, Or.inl ⟨e, bw_two12⟩⟩
  · exact Or.inr ⟨c, hc, Or.inr ⟨e, bw_two8⟩⟩
  · have := P.kb256
    have h4 := (ksWitH_eq h3).2
    refine Or.inl ⟨h3, h1, ?_⟩
    show q.val + 2 ^ 8 ≤ _
    rw [bw_two8]; omega

/-- The slots of `bootOS`. -/
theorem bootOS_val (P : BootLay kb ib nc) {x : U64} (hx : x ∈ bootOS ib nc) :
    ∃ t c i, IdleT ib nc t ∧ c < nc ∧ t.val = ib.val + c * 8192 ∧ i.val < 7 ∧ x = slotIdx t i ∧
      x.val = t.val + i.val * 32 := by
  obtain ⟨t, ⟨c, hc, e⟩, i, hi, rfl⟩ := hx
  have hw := P.ibw
  exact ⟨t, c, i, ⟨c, hc, e⟩, hc, e, hi, rfl, slotIdx_val (by omega) hi⟩

/-! ## The heap facts -/

/-- **`HeapOK`** of the boot heap. -/
theorem bootH_ok (P : BootLay kb ib nc) : HeapOK (bootH kb ib nc) := by
  have W := (heapKsOff_witness kb P.kb256 P.kbw).1
  have hA := P.apart
  have hb := P.ib4k
  have hw := P.ibw
  have hk := P.kbw
  refine ⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_,
    fun q k q' k' hq hq' hne => ?_⟩
  · rcases bootH_some hq with ⟨⟨c, hc, e⟩, rfl⟩ | ⟨⟨c, hc, e⟩, rfl⟩ | ⟨-, -, -, h⟩
    · show q.val % 2 ^ 12 = 0
      rw [bw_two12]; omega
    · show q.val % 2 ^ 8 = 0
      rw [bw_two8]; omega
    · exact W.align q k h
  · rcases bootH_some hq with ⟨⟨c, hc, e⟩, rfl⟩ | ⟨⟨c, hc, e⟩, rfl⟩ | ⟨-, -, -, h⟩
    · show q.val + 2 ^ 12 ≤ 2 ^ 64
      rw [bw_two12]; omega
    · show q.val + 2 ^ 8 ≤ 2 ^ 64
      rw [bw_two8]; omega
    · exact W.fits q k h
  · rcases bootH_some hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, -, h⟩
    · show 12 < 64
      omega
    · show 8 < 64
      omega
    · exact W.lt64 q k h
  · rcases bootH_some hq with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · cases e
    · cases e
      omega
    · cases e
  · have hv : q.val ≠ q'.val := fun e => hne (UScalar.eq_of_val_eq e)
    rcases bootH_pos P hq with ⟨t1, a1, b1⟩ | ⟨c, hc, ⟨e1, s1⟩ | ⟨e1, s1⟩⟩ <;>
      rcases bootH_pos P hq' with ⟨t2, a2, b2⟩ | ⟨c', hc', ⟨e2, s2⟩ | ⟨e2, s2⟩⟩
    · exact W.disj q k q' k' t1 t2 hne
    all_goals first | (rw [s1, s2]; omega) | (rw [s1]; omega) | (rw [s2]; omega)

/-- **Item 4: `HeapKsOff`** of the boot heap. -/
theorem bootH_ksOff (P : BootLay kb ib nc) : HeapKsOff (bootH kb ib nc) kb := by
  have W := (heapKsOff_witness kb P.kb256 P.kbw).2.1
  have hA := P.apart
  refine ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩
  · rcases bootH_pos P hq with ⟨t1, -, -⟩ | ⟨c, hc, ⟨e1, s1⟩ | ⟨e1, s1⟩⟩
    · exact W.1 q k t1 hk
    · rw [s1]; omega
    · rw [s1]; omega
  · rcases bootH_some hq with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, h⟩
    · cases e
    · cases e
    · exact W.2 q z h

/-! ## The slot facts -/

/-- **Item 2: `SlotPlaced`.** -/
theorem boot_slotPlaced (P : BootLay kb ib nc) : SlotPlaced (bootH kb ib nc) (bootOS ib nc) := by
  intro x hx
  obtain ⟨t, c, i, hT, hc, et, hi, -, ex⟩ := bootOS_val P hx
  have hb := P.ib4k
  refine ⟨by omega, t, .tcb, bootH_tcb hT, by omega, ?_, fun _ => by omega, Or.inl rfl⟩
  show x.val + 32 ≤ t.val + 2 ^ 12
  rw [bw_two12]; omega

/-- **Item 3: `TcbSlotsOS`.** -/
theorem boot_tcbSlots : TcbSlotsOS (bootH kb ib nc).tcbs (bootOS ib nc) :=
  fun t ht i hi => ⟨t, bootH_tcbs ht, i, hi, rfl⟩

/-- **Item 5: `SlotKs`.** -/
theorem boot_slotKs (P : BootLay kb ib nc) : SlotKs (bootOS ib nc) kb := by
  intro x hx
  obtain ⟨t, c, i, -, hc, et, hi, -, ex⟩ := bootOS_val P hx
  have hA := P.apart
  constructor <;> omega

/-- **Item 7: each TCB's buffer slot is in `OS`.** -/
theorem boot_sbW : ∀ t ∈ (bootH kb ib nc).tcbs, sbWordA t ∈ bootOS ib nc := by
  intro t ht
  refine ⟨t, bootH_tcbs ht, 2#u64, by simp, ?_⟩
  rw [sbWordA_eq]; apply UScalar.eq_of_val_eq
  unfold slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]

/-- **`OSOK`** (`EntryInvA.os`) of the boot slots. -/
theorem boot_osOK (P : BootLay kb ib nc) :
    OSOK (bootH kb ib nc).tcbs (bootH kb ib nc).omega (bootH kb ib nc).frame (bootOS ib nc) := by
  have hb := P.ib4k
  have hw := P.ibw
  have h0 := P.ib0
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne => ?_, fun x hx => ?_⟩
  · obtain ⟨t, c, i, hT, hc, et, hi, -, ex⟩ := bootOS_val P hx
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
  · obtain ⟨t, c, i, -, hc, et, hi, -, ex⟩ := bootOS_val P hx
    omega
  · obtain ⟨t, c, i, -, hc, et, hi, -, ex⟩ := bootOS_val P hx
    obtain ⟨t', c', i', -, hc', et', hi', -, ey⟩ := bootOS_val P hy
    have hv : x.val ≠ y.val := fun e => hne (UScalar.eq_of_val_eq e)
    omega
  · obtain ⟨t, c, i, -, hc, et, hi, -, ex⟩ := bootOS_val P hx
    have z0 : (0#u64 : U64).val = 0 := by first | rfl | simp
    intro e
    rw [e, z0] at ex
    omega

/-- **Item 9: the boot slots are `Null`.** -/
theorem boot_null (P : BootLay kb ib nc) : ∀ x ∈ bootOS ib nc, capA bst (bootS kb r) x = .Null := by
  intro x hx
  obtain ⟨t, c, i, -, hc, et, hi, -, ex⟩ := bootOS_val P hx
  have hA := P.apart
  exact capA_null (bootS_zero (by omega))

/-! ## The memory facts -/

/-- **Item 1: the ASID table is zero.** -/
theorem boot_asZero (hk : kb.val + 788736 ≤ 2 ^ 64) : ∀ b, AsW kb b → (bootS kb r).m b = 0#u64 := by
  rintro b ⟨o, h1, h2, h8, rfl⟩
  have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  apply bootS_zero
  rw [hv]; omega

/-- **Item 8: the bound-VCPU and `RUN_VCPU` words are zero.** -/
theorem boot_vcW (P : BootLay kb ib nc) : ∀ t ∈ (bootH kb ib nc).tcbs,
    (bootS kb r).m (wa t 3664#u64) = 0#u64 ∧ (bootS kb r).m (runVcpuA t) = 0#u64 := by
  intro t ht
  obtain ⟨c, hc, e⟩ := bootH_tcbs ht
  have hA := P.apart
  have hw := P.ibw
  have e1 : (wa t 3664#u64).val = t.val + 3664 := wa_lit (by simp) (by omega)
  have e2 : (runVcpuA t).val = t.val + 3672 := by
    unfold runVcpuA; exact wa_lit (by simp) (by omega)
  exact ⟨bootS_zero (by omega), bootS_zero (by omega)⟩

/-- **`ScAff`** at the boot state (every TCB's `SC` word is zero). -/
theorem boot_scAff (P : BootLay kb ib nc) : ScAff bst (bootH kb ib nc).tcbs (bootS kb r) := by
  intro t ht h0
  obtain ⟨c, hc, e⟩ := bootH_tcbs ht
  have hA := P.apart
  have hw := P.ibw
  have e1 : (scA t).val = t.val + 3464 := by
    unfold scA; exact wa_lit (by simp) (by omega)
  exact (h0 (bootS_zero (by omega))).elim

/-- **Item 6: `VrOK`** at the boot slots, with no VCPUs, user frames or page tables. -/
theorem boot_vrOK (P : BootLay kb ib nc) :
    VrOK (bootH kb ib nc).omega (bootH kb ib nc).frame (bootH kb ib nc).scs (bootH kb ib nc).scBits
      (bootOS ib nc) ∅ ∅ kb ∅ := by
  have hA := P.apart
  have hk := P.kbw
  have h256 := P.kb256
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
    obtain ⟨ha, p, k, hp, hk', hin⟩ := (heapKsOff_witness kb h256 hk).2.2.2 b ⟨o, h1, h2, h8, e⟩
    obtain ⟨-, -, hp1, hp2⟩ := ksWitH_eq hp
    exact ⟨ha, p, k, by rw [bootH_tile P hp1 (by omega)]; exact hp, hk', hin⟩
  · rintro ⟨-, p, k, hp, hk', h1', h2'⟩
    obtain ⟨o, -, h2, -, -, hv⟩ := hR b hb
    rcases bootH_pos P hp with ⟨t1, -, -⟩ | ⟨c, hc, ⟨e1, s1⟩ | ⟨e1, s1⟩⟩
    · obtain ⟨e, -⟩ := ksWitH_eq t1
      subst e
      rcases hk' with e | ⟨z, e⟩ | ⟨e, -⟩ <;> cases e
    · rw [s1] at h2'; omega
    · rw [s1] at h2'; omega
  · rintro ⟨h1', h2'⟩
    obtain ⟨z, hz⟩ := hc
    obtain ⟨o, -, h2, -, -, hv⟩ := hR b hb
    have hsb : (bootH kb ib nc).scBits c = z := by simp only [Heap.scBits, hz]
    rw [hsb] at h2'
    rcases bootH_pos P hz with ⟨t1, -, -⟩ | ⟨c', hc', ⟨e1, s1⟩ | ⟨e1, s1⟩⟩
    · cases (ksWitH_eq t1).1
    · rw [show (2 : Nat) ^ z = 4096 from s1] at h2'; omega
    · rw [show (2 : Nat) ^ z = 256 from s1] at h2'; omega
  · rintro ⟨y, hy, h1', h2'⟩
    obtain ⟨o, -, h2, -, -, hv⟩ := hR b hb
    obtain ⟨t, c, i, -, hc, et, hi, -, ex⟩ := bootOS_val P hy
    omega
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
theorem bootItems (P : BootLay kb ib nc) : BootItems bst (bootH kb ib nc) (bootOS ib nc) (bootS kb r) :=
  { zt := boot_asZero P.kbw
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
    HeapOK (bootH kb ib nc) ∧ OSOK (bootH kb ib nc).tcbs (bootH kb ib nc).omega (bootH kb ib nc).frame (bootOS ib nc) ∧
      Fl4ProofsA64.P1.UserOK bst (bootH kb ib nc).tcbs Cs (bootH kb ib nc).omega (bootH kb ib nc) ∅ (bootS kb r) ∧
      (LawfulStore.ksb (st := bst) (bootS kb r)).val + 788736 ≤ 2 ^ 64 ∧
      ScAff bst (bootH kb ib nc).tcbs (bootS kb r) ∧ (∀ b, AsW kb b → ¬ VcW ∅ b) ∧
      KsU ∅ kb ∧ UserKsOff ∅ kb ∧ NtOffU (bootH kb ib nc) ∅ :=
  ⟨bootH_ok P, boot_osOK P, fun b hb => absurd hb (Set.notMem_empty b), P.kbw, boot_scAff P,
    fun _ _ hw => by obtain ⟨v, hv, -⟩ := hw; exact absurd hv (Set.notMem_empty v), KsU.empty kb, UserKsOff.empty kb, NtOffU.empty _⟩

/-- The core-0 idle TCB is in the boot heap (the witness is not empty). -/
theorem bootH_idle0 (h : 0 < nc) : bootH kb ib nc ib = some .tcb := bootH_tcb ⟨0, h, by omega⟩

/-- **A concrete layout**: `kb = 2^30`, `ib = 2^31`, 128 cores (`percpu::MAX_CPUS`). -/
theorem bootLay_ex : BootLay (1073741824#u64) (2147483648#u64) 128 := by
  have hk : (1073741824#u64 : U64).val = 1073741824 := by simp
  have hi : (2147483648#u64 : U64).val = 2147483648 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hk, hi] <;> omega

/-- **One concrete boot witness** (module docstring): the nine facts, the P1 EpochA conjuncts, and a nonempty set of
TCBs. -/
theorem boot_witness (Cs : Set U64) :
    BootItems bst (bootH 1073741824#u64 2147483648#u64 128) (bootOS 2147483648#u64 128)
      (bootS 1073741824#u64 4096#u64) ∧
    HeapOK (bootH 1073741824#u64 2147483648#u64 128) ∧
    OSOK (bootH 1073741824#u64 2147483648#u64 128).tcbs (bootH 1073741824#u64 2147483648#u64 128).omega
      (bootH 1073741824#u64 2147483648#u64 128).frame (bootOS 2147483648#u64 128) ∧
    Fl4ProofsA64.P1.UserOK bst (bootH 1073741824#u64 2147483648#u64 128).tcbs Cs
      (bootH 1073741824#u64 2147483648#u64 128).omega (bootH 1073741824#u64 2147483648#u64 128) ∅
      (bootS 1073741824#u64 4096#u64) ∧
    ScAff bst (bootH 1073741824#u64 2147483648#u64 128).tcbs (bootS 1073741824#u64 4096#u64) ∧
    2147483648#u64 ∈ (bootH 1073741824#u64 2147483648#u64 128).tcbs :=
  have E := bootEpochP1 (r := 4096#u64) bootLay_ex Cs
  ⟨bootItems bootLay_ex, E.1, E.2.1, E.2.2.1, E.2.2.2.2.1, bootH_idle0 (by omega)⟩

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1

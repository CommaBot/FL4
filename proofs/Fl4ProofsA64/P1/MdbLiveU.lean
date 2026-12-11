/-
P1 (aarch64, gen 75): **`untyped::decode` keeps `SysL`** (Architect ruling of 2026-11-28 13:39Z, §78's plan (a)–(e)):
`SysZ`, `LiveNamed`, `ValidReplies` and `A64Layout` over the same `∃ H' OS'`, for `reset = false` and `reset = true`,
RAM and device untypeds.

* **The debug links along the creation** (`DbgV`, from the creation's start `s1`, `j` objects created): node 0's
  debug head is the old head or a new TCB (`NewT`: a base `bjA base z i`, `i < j`, of a type-1 retype); a heap TCB's
  `debug_prev` is its old value or a new TCB; a new TCB's `debug_next` is the old head or a new TCB, its
  `debug_prev` null or a new TCB, its `YIELD_TO` null. **`create_object.dbgS`** steps it for all 15 kinds: a `Tcb` by
  MdbUZ's `create_object.tcbV` (the affinity word and the uncreated window zero, `ZTc`; the old head's
  `DEBUG_PREV` apart from the new TCB and from the head word: a heap TCB off the source's free part and off node 0,
  or an earlier new TCB), `ArmVcpu` / `ArmHighVSpace` inside their own 4 KiB (`vcpuW` / `highW`, ¬ `Live` objects),
  the rest writing nothing. With MdbUZR's `lvRG`: **`untyped.retype.liveR`** (RAM, from MdbUtR's `CrtP`); with
  `lvDC`: **`untyped.retype.liveD`** (device: cap-slot words only). Both end in the record **`CrtE`** (the
  creation's frame `RFw`, the caps, `DbgV`, the window zero for the non-writing kinds).
* **`LiveQ.grow`**: an old object live after the creation (over the grown heap) was live at the decode's start,
  from MdbLiveC's `LiveAgN` (every liveness word but the debug links agrees, `LiveAgN.uw` over the decode's words
  `UW`) and `DbgV` (a debug link to an old TCB after was one before, or is the old head; the new TCBs' and SCs' yield
  links are null).
* **`live_end`**: `LiveNamed ∧ ValidReplies ∧ A64Layout` at the end, over the grown heap (`UtAr`'s exactness: old
  objects or the new objects at the creation bases) and the kept slots, from the facts at the decode's start, the
  decode's words up to the creation (`CnW`, a hole, `PPW`) and `CrtE`: new objects are named by their destination
  caps (`newCapA_key`; only TCBs, endpoints, notifications, replies and SCs are live, `newKind_kind`), old live
  objects keep their naming caps; the reply links read the same old replies (`RTgt`), new SCs / replies read zero
  (`retype_size`'s `MIN_SCHED_CONTEXT`, `untyped.retype_size.sc7`); new RAM untypeds lie in their parent's region,
  off the idle area and the null address (`A64Layout.ut0`). The reset's preempted exit is its instance with no
  object created (`CrtE.none`).
* Tops: **`untyped.decode.sysL`** (`DecPre` + `SysPlace` over `Sg = H.frame` + `SysL` + `A64FrameMasks` ⇒
  `∃ H' OS', SysL`), through MdbUtR's `stZFCRUG` / `stZFCRdUG` (the reset tops with a further fact) and `stZFCA`.

* (gen 77) **The debug links exactly**: `DbgX` (after `j` objects: node 0's head the last new TCB, the old head's
  `debug_prev` the first, the new TCBs chained, their affinity / `YIELD_TO` null), stepped by `create_object.dbgX`
  (MdbUZ's `tcbV`, with its affinity word), kept by cap-slot writes (`DbgX.capw`); `liveR` / `liveD` end in
  `CrtE ∧ DbgX` (`liveR` with the base nonzero, from `A64Layout.ut0`). `live_end`'s opening and its zero-word facts
  are lemmas (`uw_agree`, `crt_nn`, `crt_zw`, `crt_sc0`), `live_end`'s premises a record `UtEnd` (with `DbgX` and the
  kept heap's link targets `KTgt`, `KTgt.drop` over a reset's drop), and the glue takes a further invariant `I` from
  `UtEnd`: **`untyped.retype.live0I`**, **`untyped.decode.sysLI`** (`live0` / `sysL` their instances; MdbLiveS's
  `untyped.decode.symL` the `SymL` one).

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`). Case facts: MdbLive's `SysPlace` and `A64Layout` (with
gen 75's `ut0`).

(gen 80) With MdbLive's strengthened `ValidReplies`: `uw_agree` also gives the kept heap's `STATE` words but the
current thread's; `live_end` / `UtEnd.live` take that every thread blocked on reply is in the kept heap (`H1 = H`
without a reset; a RAM reset drops only dead, hence `INACTIVE`, TCBs: `DropOK.dead`).

(gen 82) `live_end`'s `ValidReplies` through MdbLive's `ValidReplies.tr` over the kept heap (`Ks = H1.scs`,
`Kr = H1.replies`; new SCs / replies read null link words; proof only).

(gen 101) For MdbLive's `A64Layout.idleScIn`: `UtEnd` gains `idl` (the idle thread a TCB of the kept heap: a RAM
reset drops dead objects only, and `DeadQ` excludes the idle thread) and `live_end` takes it (`hIT`; the word kept by
`uw_agree`'s `LiveAgN.tcb`).

(gen 104, Architect ruling of 2026-11-29 05:03Z, G2) **`UtEnd.ct`** (MdbCtOff's `CtOff` at every creation end: a new
CNode in the RAM source region, which `KsOffA` keeps off the state block holding the IRQ node; radix `< 64` by
**`UtArgs.us64`**), threaded through `sysLI`'s four creation ends (no heap dependence, so the reset needs nothing).

(gen 112, Architect ruling of 2026-11-29 10:27Z, item 1) `DbgX` (def body, in place) also records each new TCB's
`IPC_BUFFER` word 0 (from the zero window, MdbUZ's `tcbV`); **`ib_uw`** (a kept TCB's word across a `UW` step) and
**`UtEnd.ipc`** give MdbIpcAl's `IpcAl` at every creation end, threaded through `sysLI`'s four creation ends.

(gen 133) **`UtX`** (the user size bound and the kept heap's relation to the decode's: kept or inside the hole) at each
creation end: `sysLI`'s body moved to **`untyped.decode.sysLX`**, whose `hI` also receives `UtX` (`UtX.refl` without a
reset and at a device reset, `UtX.drop` at a RAM reset); `sysLI` is its projection (statement byte-identical).

(gen 134) **`untyped.decode.sysLY`**: `sysLX`'s body moved, its `hI` also receives the creation's arguments (`UtArgs`
of the decode, or `win = 0` at the reset's preempted exit; S1aUser's `NtOffU` reads where the new objects lie); `sysLX`
is its projection (statement byte-identical).
(gen 136) **`CrtP.of0`** (the no-reset creation's start record after the restart, moved out of `live0I`) and
**`untyped.decode.sysLZ`** (`sysLY`'s body, moved; `hI` also receives the kept heap's provenance: the decode's heap,
or a RAM reset's dropped region of a childless source); `sysLY` is now its projection (statements unchanged).

(gen 138, Architect ruling R2 of 2026-11-30 03:36Z) `DbgX` (def body, in place) also records each new TCB's words
below offset 224 as 0 (its seven cap slots; MdbUZ's `create_object.tcbVL`, the zero window); `UtEnd` +2 fields
**`whR`** (a RAM creation's window in the hole) and **`fr1`** (with a nonempty window, `FrameOK` over the kept heap at
the creation's start, `CrtP.fr`), for MdbGrowN's `UtEnd.freshN`. Proof bodies only elsewhere (the five `UtEnd`
constructor sites, `DbgX.capw`, `create_object.dbgX`, `UtEnd.ipc`).

(gen 142, retype `BlkOK`) **`WinT`** (a `Tcb` window's created part: zero or `TcbInitK` words), `WinT.zero`,
`WinT.capw`; **`create_object.dbgXW`** (`dbgX`'s body, moved, stepping `WinT` by MdbUZ's `tcbVK`), **`liveRW`**
(`liveR`'s, moved, with `WinT` at the end); the record **`UtEndB`** (`BlkOK` over the kept heap at the creation's start,
`WinT` at its end), **`UtDecP.blk2`**, **`untyped.retype.live0IB`** and **`untyped.decode.sysLB`** (`live0I`'s / `sysLZ`'s
bodies, moved; their `hI` also receives `UtEndB`; MdbUtR's `stZFCRUGB` at the RAM reset, `blk_of_capw` at the device
reset). `dbgX`, `liveR`, `live0I`, `sysLZ` are projections, statements unchanged.
-/
import Fl4ProofsA64.P1.MdbLiveC
import Fl4ProofsA64.P1.S1aHiInit
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Sg Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## The debug links along the creation -/

/-- **The new TCBs among the first `j` objects** of a type-1 retype at `base` (object size `2^z`). -/
def NewT (nt base z : U64) (j : Nat) (x : U64) : Prop := nt.val = 1 ∧ ∃ i, i < j ∧ x = bjA base z i

theorem NewT.mono {nt base z : U64} {j : Nat} {x : U64} (h : NewT nt base z j x) : NewT nt base z (j + 1) x := by
  obtain ⟨h1, i, hi, e⟩ := h
  exact ⟨h1, i, by omega, e⟩

/-- **The debug-link values after `j` objects** (module docstring), from the creation's start `s1`. -/
def DbgV (st : machine.Store S) [L : LawfulStore st] (H1 : Heap) (s1 : S) (nt base z : U64) (s : S) (j : Nat) :
    Prop :=
  (L.mem s (nwA st s1) = L.mem s1 (nwA st s1) ∨ NewT nt base z j (L.mem s (nwA st s1))) ∧
  (∀ y, H1 y = some .tcb → L.mem s (dpA y) = L.mem s1 (dpA y) ∨ NewT nt base z j (L.mem s (dpA y))) ∧
  (∀ i, i < j → nt.val = 1 →
    (L.mem s (dnA (bjA base z i)) = L.mem s1 (nwA st s1) ∨ NewT nt base z j (L.mem s (dnA (bjA base z i)))) ∧
    (L.mem s (dpA (bjA base z i)) = 0#u64 ∨ NewT nt base z j (L.mem s (dpA (bjA base z i)))) ∧
    L.mem s (yieldA (bjA base z i)) = 0#u64)

theorem DbgV.start (H1 : Heap) (s1 : S) (nt base z : U64) : DbgV st H1 s1 nt base z s1 0 :=
  ⟨Or.inl rfl, fun _ _ => Or.inl rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- `DbgV` along steps keeping its words. -/
theorem DbgV.keep {H1 : Heap} {s1 s s'' : S} {nt base z : U64} {j : Nat} (h : DbgV st H1 s1 nt base z s j)
    (hn : L.mem s'' (nwA st s1) = L.mem s (nwA st s1))
    (hp : ∀ y, H1 y = some .tcb → L.mem s'' (dpA y) = L.mem s (dpA y))
    (hb : ∀ i, i < j → nt.val = 1 → L.mem s'' (dnA (bjA base z i)) = L.mem s (dnA (bjA base z i)) ∧
      L.mem s'' (dpA (bjA base z i)) = L.mem s (dpA (bjA base z i)) ∧
      L.mem s'' (yieldA (bjA base z i)) = L.mem s (yieldA (bjA base z i))) :
    DbgV st H1 s1 nt base z s'' j := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [hn]; exact h1, fun y hy => by rw [hp y hy]; exact h2 y hy, fun i hi h1' => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hb i hi h1'
  rw [e1, e2, e3]; exact h3 i hi h1'

/-- No new TCB for a type other than 1. -/
theorem DbgV.succ {H1 : Heap} {s1 s : S} {nt base z : U64} {j : Nat} (h : DbgV st H1 s1 nt base z s j)
    (hn1 : nt.val ≠ 1) : DbgV st H1 s1 nt base z s (j + 1) := by
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨h1.imp_right NewT.mono, fun y hy => (h2 y hy).imp_right NewT.mono, fun _ _ e => absurd e hn1⟩

/-- A TCB word's value (no wrap). -/
theorem tw_val {y K : U64} (hy : y.val + 4096 ≤ 2 ^ 64) (hK : K.val < 4096) : (wa y K).val = y.val + K.val :=
  wadd_val (by omega)

theorem al_add {x k : Nat} (h : x % 8 = 0) (hk : k % 8 = 0) : (x + k) % 8 = 0 := by omega

theorem dpA_val' {y : U64} (hy : y.val + 4096 ≤ 2 ^ 64) : (dpA y).val = y.val + 3584 := by
  show (wa y 3584#u64).val = _; rw [tw_val hy (by simp)]; simp
theorem dnA_val' {y : U64} (hy : y.val + 4096 ≤ 2 ^ 64) : (dnA y).val = y.val + 3576 := by
  show (wa y 3576#u64).val = _; rw [tw_val hy (by simp)]; simp
theorem yieldA_val' {y : U64} (hy : y.val + 4096 ≤ 2 ^ 64) : (yieldA y).val = y.val + 3472 := by
  show (wa y 3472#u64).val = _; rw [tw_val hy (by simp)]; simp

section arch
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **`create_object` steps `DbgV`** for all 15 kinds (module docstring). -/
theorem create_object.dbgS (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} (hH : HeapOK H1) {s1 : S}
    (hV : ValidUntypedA st H1 OS1 s1) {src p sb fi : U64} (hsrc : src ∈ OS1)
    (hcs : capA st s1 src = .Untyped p sb fi false) (nt us len base : U64) (device : Bool) (hn : nt.val < 15)
    (hal : base.val % 8 = 0) (hA0 : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val) (hpf : p.val + 2 ^ sb.val ≤ 2 ^ 64)
    (hnA : Aligned (nwA st s1)) (hnF : NodeOffA st OS1 s1 (nwA st s1)) (hN0 : NodePlaced st H1.tcbs s1 0#u64) :
    ∀ (s' : S) (a' : A) (j : Nat), j < len.val → ZTc st H1 s1 base (zA nt.val us) len.val s' j →
      DbgV st H1 s1 nt base (zA nt.val us) s' j →
      objects.create_object st ar s' a' nt (bjA base (zA nt.val us) j) us device ⦃ r =>
        DbgV st H1 s1 nt base (zA nt.val us) r.2.1 (j + 1) ⦄ := by
  intro s' a' j hj hZ hD
  obtain ⟨hk, hzero, hhd⟩ := hZ
  have hnw : nwA st s' = nwA st s1 := nodeAt_of_ksb hk _ _
  have hnf := hnF src hsrc p sb fi hcs
  have hnv : (nwA st s1).val = L.nodeBase s1 0#u64 + 88 := by
    rw [nodeAt_val hN0 (by rw [debug_val]; omega), debug_val]
  have hjk : (j + 1) * 2 ^ (zA nt.val us).val ≤ len.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hjk
  -- old TCBs: off the source's free part and off node 0
  have hold : ∀ y, H1 y = some .tcb → y.val + 4096 ≤ 2 ^ 64 ∧ y.val % 8 = 0 ∧
      (y.val + 4096 ≤ p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ y.val) ∧
      (y.val + 4096 ≤ L.nodeBase s1 0#u64 ∨ L.nodeBase s1 0#u64 + 4288 ≤ y.val) := fun y hy => by
    have hf := hH.fits y _ hy
    have ha := hH.align y _ hy
    have g := hV src hsrc p sb fi hcs y .tcb hy
    have g' := hN0.disj y hy
    simp only [HKind.bits] at hf ha g
    exact ⟨by omega, by omega, by omega, by omega⟩
  have dpO : ∀ y, H1 y = some .tcb → Aligned (dpA y) := fun y hy => dpA_al (hold y hy).2.1
  by_cases h1 : nt.val = 1
  · -- `Tcb`
    have hz12 : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
    have hX : 2 ^ (zA nt.val us).val = 4096 := by rw [hz12]; norm_num
    rw [hX] at hAw hjk hzero
    have hbw : ∀ j', j' < len.val → (bjA base (zA nt.val us) j').val = base.val + j' * 4096 ∧
        (bjA base (zA nt.val us) j').val % 8 = 0 ∧
        (bjA base (zA nt.val us) j').val + 4096 ≤ base.val + len.val * 4096 := fun j' hj' => by
      have := bj_win (z := zA nt.val us) hj' (by rw [hX]; omega) hal (by omega)
      rw [hX] at this; exact this
    obtain ⟨hv, h8, hle⟩ := hbw j hj
    -- the head's `DEBUG_PREV`
    have hdh : L.mem s' (nwA st s1) ≠ 0#u64 → (dpA (L.mem s' (nwA st s1))).val = (L.mem s' (nwA st s1)).val + 3584 ∧
        (((L.mem s' (nwA st s1)).val + 4096 ≤ p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ (L.mem s' (nwA st s1)).val) ∧
          ((L.mem s' (nwA st s1)).val + 4096 ≤ L.nodeBase s1 0#u64 ∨
            L.nodeBase s1 0#u64 + 4288 ≤ (L.mem s' (nwA st s1)).val) ∨
          ∃ j', j' < j ∧ L.mem s' (nwA st s1) = bjA base (zA nt.val us) j') := fun hne => by
      rcases hhd with g | g | ⟨j', hj', g⟩
      · exact absurd g hne
      · obtain ⟨hf, -, ho, hn0⟩ := hold _ g
        exact ⟨dpA_val' hf, Or.inl ⟨ho, hn0⟩⟩
      · obtain ⟨hv', -, hle'⟩ := hbw j' (by omega)
        rw [g]
        exact ⟨dpA_val' (by omega), Or.inr ⟨j', hj', rfl⟩⟩
    generalize hb0 : bjA base (zA nt.val us) j = b0 at hv h8 hle ⊢
    have hav : (affA b0).val = b0.val + 3520 := by
      unfold affA; rw [wa_val]; have : (3520#u64 : U64).val = 3520 := by simp
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have haf : L.mem s' (affA b0) = 0#u64 := by
      have g1 : base.val + j * 4096 ≤ (affA b0).val := by rw [hav, hv]; exact Nat.le_add_right _ _
      have g2 : (affA b0).val < base.val + len.val * 4096 := by
        rw [hav]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by norm_num) _) hle
      exact hzero _ (by show _ % 8 = 0; rw [hav]; omega) g1 g2
    have hnW : ¬ InWin b0 4096 (nwA st s') := fun h => by
      rw [hnw] at h; unfold InWin at h; rcases hnf with g | g <;> omega
    have hh8 : L.mem s' (nwA st s') ≠ 0#u64 → (L.mem s' (nwA st s')).val % 8 = 0 := fun h0 => by
      rw [hnw] at h0 ⊢
      rcases hhd with e | e | ⟨j', hj', e⟩
      · exact absurd e h0
      · exact (hold _ e).2.1
      · rw [e]; exact (hbw j' (by omega)).2.1
    have hsep : DbgSep st s' b0 := by
      unfold DbgSep; rw [hnw]; intro hne
      obtain ⟨e, hc⟩ := hdh hne
      constructor
      · intro hw
        unfold InWin at hw
        rw [e] at hw
        rcases hc with ⟨g | g, -⟩ | ⟨j', hj', g⟩
        · omega
        · omega
        · have hv' := (hbw j' (by omega)).1
          rw [g] at hw
          have : (j' + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ hj'
          omega
      · intro e'
        have e2 := congrArg UScalar.val e'
        rw [e, hnv] at e2
        rcases hc with ⟨-, g | g⟩ | ⟨j', hj', g⟩
        · omega
        · omega
        · have hv' := (hbw j' (by omega)).1
          rw [g] at e2
          have hle' := (hbw j' (by omega)).2.2
          rcases hnf with g' | g' <;> rw [hnv] at g' <;> omega
    refine WP.spec_mono (create_object.tcbV (ar := ar) s' a' nt b0 us device h1 h8 (by omega) haf
      (by rw [hnw]; exact hnA) hnW hh8) ?_
    rintro r ⟨-, hw, hm, hval⟩
    obtain ⟨vdn, vdp, vhp, vy, -⟩ := hval hsep
    rw [hnw] at hm vdn vhp
    have hw' : WritesIn st s' r.2.1 (fun b => InWin b0 4096 b ∨ b = nwA st s1 ∨
        (L.mem s' (nwA st s1) ≠ 0#u64 ∧ b = dpA (L.mem s' (nwA st s1)))) :=
      hw.mono fun b hb => by unfold TcbWA at hb; rw [hnw] at hb; exact hb
    obtain ⟨D1, D2, D3⟩ := hD
    -- a word off the new TCB, the head word and the old head's `DEBUG_PREV` keeps its value
    have keepW : ∀ w : U64, Aligned w → ¬ InWin b0 4096 w → w ≠ nwA st s1 →
        (L.mem s' (nwA st s1) ≠ 0#u64 → w ≠ dpA (L.mem s' (nwA st s1))) → L.mem r.2.1 w = L.mem s' w :=
      fun w ha h1' h2' h3' => hw'.mem_eq ha fun hb => by
        rcases hb with hb | hb | ⟨hn0, hb⟩
        · exact h1' hb
        · exact h2' hb
        · exact h3' hn0 hb
    refine ⟨Or.inr ⟨h1, j, by omega, hm.trans hb0.symm⟩, fun y hy => ?_, fun i hi _ => ?_⟩
    · -- an old TCB's `debug_prev`
      obtain ⟨hf, hy8, hoff, hn0⟩ := hold y hy
      have ey := dpA_val' hf
      by_cases hyh : L.mem s' (nwA st s1) ≠ 0#u64 ∧ y = L.mem s' (nwA st s1)
      · right
        refine ⟨h1, j, by omega, ?_⟩
        rw [hyh.2]; exact (vhp hyh.1).trans hb0.symm
      · rw [keepW _ (dpO y hy) (fun h => by unfold InWin at h; rw [ey] at h; rcases hoff with g | g <;> omega)
          (fun e' => by
            have e2 := congrArg UScalar.val e'
            rw [ey, hnv] at e2; rcases hn0 with g | g <;> omega)
          (fun hne e' => hyh ⟨hne, by
            obtain ⟨e, hc⟩ := hdh hne
            have e2 := congrArg UScalar.val e'
            rw [ey, e] at e2
            exact UScalar.eq_of_val_eq (by omega)⟩)]
        exact (D2 y hy).imp_right NewT.mono
    · -- a new TCB's links and `YIELD_TO`
      by_cases hij : i = j
      · subst hij
        rw [hb0]
        refine ⟨?_, Or.inl vdp, ?_⟩
        · rw [vdn]; exact D1.imp_right NewT.mono
        · rw [vy]
          have ey := yieldA_val' (y := b0) (by omega)
          have g1 : base.val + i * 4096 ≤ (yieldA b0).val := by rw [ey, hv]; exact Nat.le_add_right _ _
          have g2 : (yieldA b0).val < base.val + len.val * 4096 := by
            rw [ey]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by norm_num) _) hle
          exact hzero _ (by show _ % 8 = 0; rw [ey]; exact al_add h8 (by norm_num)) g1 g2
      · have hi' : i < j := by omega
        obtain ⟨hvi, h8i, hlei⟩ := hbw i (by omega)
        have hij' : (i + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ hi'
        obtain ⟨Dn, Dp, Dy⟩ := D3 i hi' h1
        have edn := dnA_val' (y := bjA base (zA nt.val us) i) (by omega)
        have edp := dpA_val' (y := bjA base (zA nt.val us) i) (by omega)
        have eyl := yieldA_val' (y := bjA base (zA nt.val us) i) (by omega)
        -- a word `b_i + K` of an earlier new TCB is off the new TCB and the head word
        have offW : ∀ w : U64, w.val = (bjA base (zA nt.val us) i).val + 3576 ∨
            w.val = (bjA base (zA nt.val us) i).val + 3584 ∨ w.val = (bjA base (zA nt.val us) i).val + 3472 →
            ¬ InWin b0 4096 w ∧ w ≠ nwA st s1 := fun w hw => by
          refine ⟨fun h => by unfold InWin at h; rcases hw with e | e | e <;> omega, fun e' => ?_⟩
          have e2 := congrArg UScalar.val e'
          rw [hnv] at e2
          rcases hnf with g | g <;> rw [hnv] at g <;> rcases hw with e | e | e <;> omega
        -- off the old head's `DEBUG_PREV` unless it is this TCB's own
        have offH : ∀ w : U64, (w.val = (bjA base (zA nt.val us) i).val + 3576 ∨
            w.val = (bjA base (zA nt.val us) i).val + 3472) → L.mem s' (nwA st s1) ≠ 0#u64 →
            w ≠ dpA (L.mem s' (nwA st s1)) := fun w hw hne e' => by
          obtain ⟨e, hc⟩ := hdh hne
          have e2 := congrArg UScalar.val e'
          rw [e] at e2
          rcases hc with ⟨g | g, -⟩ | ⟨j', hj', g⟩
          · rcases hw with e3 | e3 <;> omega
          · rcases hw with e3 | e3 <;> omega
          · have hv' := (hbw j' (by omega)).1
            rw [g, hv'] at e2
            rcases hw with e3 | e3 <;> omega
        refine ⟨?_, ?_, ?_⟩
        · have o := offW _ (Or.inl edn)
          rw [keepW _ (by show _ % 8 = 0; rw [edn]; omega) o.1 o.2 (offH _ (Or.inl edn))]
          exact Dn.imp_right NewT.mono
        · by_cases hpi : L.mem s' (nwA st s1) ≠ 0#u64 ∧ bjA base (zA nt.val us) i = L.mem s' (nwA st s1)
          · right
            refine ⟨h1, j, by omega, ?_⟩
            rw [hpi.2]; exact (vhp hpi.1).trans hb0.symm
          · have o := offW _ (Or.inr (Or.inl edp))
            rw [keepW _ (by show _ % 8 = 0; rw [edp]; omega) o.1 o.2 (fun hne e' => hpi ⟨hne, by
              obtain ⟨e, -⟩ := hdh hne
              have e2 := congrArg UScalar.val e'
              rw [edp, e] at e2
              exact UScalar.eq_of_val_eq (by omega)⟩)]
            exact Dp.imp_right NewT.mono
        · have o := offW _ (Or.inr (Or.inr eyl))
          rw [keepW _ (by show _ % 8 = 0; rw [eyl]; omega) o.1 o.2 (offH _ (Or.inr eyl))]
          exact Dy
  by_cases h1214 : nt.val = 12 ∨ nt.val = 14
  · -- `ArmVcpu` / `ArmHighVSpace`: the first 4 KiB of the new object
    have hz' : 12 ≤ (zA nt.val us).val := by
      rcases h1214 with e | e
      · rw [e, zA_12]
      · rw [e, zA_14]; omega
    have hX : 4096 ≤ 2 ^ (zA nt.val us).val :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hz')
    obtain ⟨hv, h8, hle⟩ := bj_win (z := zA nt.val us) hj (by omega) hal (by omega)
    have W : objects.create_object st ar s' a' nt (bjA base (zA nt.val us) j) us device ⦃ r =>
        r.1 = newCapA nt.val (bjA base (zA nt.val us) j) us device ∧
        WritesIn st s' r.2.1 (InWin (bjA base (zA nt.val us) j) 4096) ⦄ := by
      rcases h1214 with e | e
      · exact create_object.vcpuW hA s' a' nt _ us device e h8 (by omega)
      · exact create_object.highW hA s' a' nt _ us device e h8 (by omega)
    refine WP.spec_mono W fun r ⟨_, hw⟩ => (DbgV.keep hD ?_ ?_ (fun _ _ e => absurd e h1)).succ h1
    · exact hw.mem_eq hnA fun h => by unfold InWin at h; rcases hnf with g | g <;> omega
    · intro y hy
      obtain ⟨hf, -, hoff, -⟩ := hold y hy
      have ey := dpA_val' hf
      exact hw.mem_eq (dpO y hy) fun h => by unfold InWin at h; rw [ey] at h; rcases hoff with g | g <;> omega
  · rw [create_object.pureA ar s' a' nt _ us device hn h1 (fun e => h1214 (Or.inl e))
      (fun e => h1214 (Or.inr e)), WP.spec_ok]
    exact hD.succ h1

end arch

/-- `DbgV` along cap-slot writes (the bundle's `hZW`, and its start). -/
theorem DbgV.capw {H1 : Heap} {OS1 : Set U64} (hH : HeapOK H1) {s1 : S} (hV : ValidUntypedA st H1 OS1 s1)
    {src p sb fi : U64} (hsrc : src ∈ OS1) (hcs : capA st s1 src = .Untyped p sb fi false) {nt us len base : U64}
    (hal : base.val % 8 = 0) (hA0 : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val) (hpf : p.val + 2 ^ sb.val ≤ 2 ^ 64)
    (hnA : Aligned (nwA st s1)) (hnC : ¬ W7.CapW H1.tcbs H1.omega Sg (nwA st s1)) {s s'' : S} {j : Nat}
    (hj : j ≤ len.val) (h : DbgV st H1 s1 nt base (zA nt.val us) s j)
    (hw : WritesIn st s s'' (W7.CapW H1.tcbs H1.omega Sg)) : DbgV st H1 s1 nt base (zA nt.val us) s'' j := by
  refine h.keep (hw.mem_eq hnA hnC) (fun y hy => ?_) fun i hi h1 => ?_
  · have ha := hH.align y _ hy
    simp only [HKind.bits] at ha
    exact hw.mem_eq (dpA_al (by omega)) (field_not_capw hH hy (by simp) (by simp))
  · have hz12 : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
    have hX : 2 ^ (zA nt.val us).val = 4096 := by rw [hz12]; norm_num
    rw [hX] at hAw
    obtain ⟨hv, h8, hle⟩ := bj_win (z := zA nt.val us) (show i < len.val by omega) (by rw [hX]; omega) hal
      (by omega)
    rw [hX] at hv hle
    have edn := dnA_val' (y := bjA base (zA nt.val us) i) (by omega)
    have edp := dpA_val' (y := bjA base (zA nt.val us) i) (by omega)
    have eyl := yieldA_val' (y := bjA base (zA nt.val us) i) (by omega)
    refine ⟨hw.mem_eq (by show _ % 8 = 0; rw [edn]; omega)
        (in_free_not_capw hH hV hsrc hcs (by rw [edn]; omega) (by rw [edn]; omega)),
      hw.mem_eq (by show _ % 8 = 0; rw [edp]; omega)
        (in_free_not_capw hH hV hsrc hcs (by rw [edp]; omega) (by rw [edp]; omega)),
      hw.mem_eq (by show _ % 8 = 0; rw [eyl]; omega)
        (in_free_not_capw hH hV hsrc hcs (by rw [eyl]; omega) (by rw [eyl]; omega))⟩

/-! ## (gen 77) The debug-link values along the creation, exactly -/

theorem affA_val' {y : U64} (hy : y.val + 4096 ≤ 2 ^ 64) : (affA y).val = y.val + 3520 := by
  show (wa y 3520#u64).val = _; rw [tw_val hy (by simp)]; simp

/-- (gen 77) An old TCB lies off the source's free part and off node 0. -/
theorem old_tcb_off {H1 : Heap} {OS1 : Set U64} (hH : HeapOK H1) {s1 : S} (hV : ValidUntypedA st H1 OS1 s1)
    {src p sb fi : U64} (hsrc : src ∈ OS1) (hcs : capA st s1 src = .Untyped p sb fi false)
    (hN0 : NodePlaced st H1.tcbs s1 0#u64) {y : U64} (hy : H1 y = some .tcb) :
    y.val + 4096 ≤ 2 ^ 64 ∧ y.val % 8 = 0 ∧ (y.val + 4096 ≤ p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ y.val) ∧
      (y.val + 4096 ≤ L.nodeBase s1 0#u64 ∨ L.nodeBase s1 0#u64 + 4288 ≤ y.val) := by
  have g1 := hH.fits y _ hy
  have g2 := hH.align y _ hy
  have g3 := hV src hsrc p sb fi hcs y .tcb hy
  have g4 := hN0.disj y hy
  simp only [HKind.bits] at g1 g2 g3
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- (gen 77) Node 0's debug head after `j` objects: the last new TCB, or the old head `h`. -/
def hdX (h nt base z : U64) (j : Nat) : U64 := if nt.val = 1 ∧ 0 < j then bjA base z (j - 1) else h

/-- (gen 77) **The debug-link values after `j` objects, exactly** (module docstring), from the creation's start
`s1` with old head `h`: node 0's head is the last new TCB (`hdX`); the old head's `debug_prev` is the first new TCB,
every other old TCB's is kept; the `i`-th new TCB's `debug_next` is the one before (the old head for `i = 0`), its
`debug_prev` the one after (null for the last), its affinity and `YIELD_TO` null. -/
def DbgX (st : machine.Store S) [L : LawfulStore st] (H1 : Heap) (s1 : S) (nt base z : U64) (s : S) (j : Nat) :
    Prop :=
  L.mem s (nwA st s1) = hdX (L.mem s1 (nwA st s1)) nt base z j ∧
  (∀ y, H1 y = some .tcb → L.mem s (dpA y) =
    if nt.val = 1 ∧ 0 < j ∧ L.mem s1 (nwA st s1) ≠ 0#u64 ∧ y = L.mem s1 (nwA st s1) then bjA base z 0
    else L.mem s1 (dpA y)) ∧
  (∀ i, i < j → nt.val = 1 →
    L.mem s (dnA (bjA base z i)) = (if i = 0 then L.mem s1 (nwA st s1) else bjA base z (i - 1)) ∧
    L.mem s (dpA (bjA base z i)) = (if i + 1 < j then bjA base z (i + 1) else 0#u64) ∧
    L.mem s (affA (bjA base z i)) = 0#u64 ∧ L.mem s (yieldA (bjA base z i)) = 0#u64 ∧
    L.mem s (wa (bjA base z i) 3512#u64) = 0#u64 ∧
    ∀ K : U64, K.val < 224 → K.val % 8 = 0 → L.mem s (wa (bjA base z i) K) = 0#u64)

theorem DbgX.start (H1 : Heap) (s1 : S) (nt base z : U64) : DbgX st H1 s1 nt base z s1 0 :=
  ⟨by unfold hdX; rw [if_neg (fun h => absurd h.2 (lt_irrefl 0))],
    fun _ _ => by rw [if_neg (fun h => absurd h.2.1 (lt_irrefl 0))], fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- (gen 77) A type other than 1: the head and the old `debug_prev` words as at the start. -/
theorem DbgX.other {H1 : Heap} {s1 s : S} {nt base z : U64} {j : Nat} (hn1 : nt.val ≠ 1)
    (hh : L.mem s (nwA st s1) = L.mem s1 (nwA st s1))
    (hp : ∀ y, H1 y = some .tcb → L.mem s (dpA y) = L.mem s1 (dpA y)) : DbgX st H1 s1 nt base z s j :=
  ⟨by unfold hdX; rw [if_neg (fun h => hn1 h.1)]; exact hh, fun y hy => by rw [if_neg (fun h => hn1 h.1)]; exact hp y hy,
    fun _ _ e => absurd e hn1⟩

/-- (gen 77) A type other than 1: the start's values. -/
theorem DbgX.otherE {H1 : Heap} {s1 s : S} {nt base z : U64} {j : Nat} (hn1 : nt.val ≠ 1)
    (h : DbgX st H1 s1 nt base z s j) : L.mem s (nwA st s1) = L.mem s1 (nwA st s1) ∧
      ∀ y, H1 y = some .tcb → L.mem s (dpA y) = L.mem s1 (dpA y) :=
  ⟨by rw [h.1]; unfold hdX; rw [if_neg (fun g => hn1 g.1)], fun y hy => by rw [h.2.1 y hy, if_neg (fun g => hn1 g.1)]⟩

/-- (gen 77) `DbgX` along cap-slot writes (the bundle's `hZW`, and its start). -/
theorem DbgX.capw {H1 : Heap} {OS1 : Set U64} {s1 : S} {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) (hpf : p.val + 2 ^ sb.val ≤ 2 ^ 64)
    {s s'' : S} {j : Nat} (hj : j ≤ win.val) (h : DbgX st H1 s1 nt aligned (zA nt.val us) s j)
    (hw : WritesIn st s s'' (W7.CapW H1.tcbs H1.omega Sg)) : DbgX st H1 s1 nt aligned (zA nt.val us) s'' j := by
  obtain ⟨-, hal, -, hA0, hAw, -⟩ := C.ar
  obtain ⟨⟨-, -, hV1, -, -⟩, -, -⟩ := C.stz
  have hnA : Aligned (nwA st s1) := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  obtain ⟨X1, X2, X3⟩ := h
  refine ⟨by rw [hw.mem_eq hnA C.nc]; exact X1, fun y hy => ?_, fun i hi h1 => ?_⟩
  · have ha := C.heap.align y _ hy
    simp only [HKind.bits] at ha
    rw [hw.mem_eq (dpA_al (by omega)) (field_not_capw C.heap hy (by simp) (by simp))]
    exact X2 y hy
  · have hz12 : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
    have hX : 2 ^ (zA nt.val us).val = 4096 := by rw [hz12]; norm_num
    rw [hX] at hAw
    have hlt : (i + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ (by omega)
    have hv := bjA_val (base := aligned) (z := zA nt.val us) (j := i) (by rw [hX]; omega)
    rw [hX] at hv
    have fr : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        L.mem s'' (wa (bjA aligned (zA nt.val us) i) K) = L.mem s (wa (bjA aligned (zA nt.val us) i) K) :=
      fun K hK hK8 => by
        have e : (wa (bjA aligned (zA nt.val us) i) K).val = aligned.val + i * 4096 + K.val := by
          rw [wadd_val (by omega), hv]
        exact hw.mem_eq (by show _ % 8 = 0; rw [e]; omega)
          (in_free_not_capw C.heap hV1 C.src C.cap (by rw [e]; omega) (by rw [e]; omega))
    have e1 : L.mem s'' (dnA (bjA aligned (zA nt.val us) i)) = L.mem s (dnA (bjA aligned (zA nt.val us) i)) :=
      fr 3576#u64 (by simp) (by simp)
    have e2 : L.mem s'' (dpA (bjA aligned (zA nt.val us) i)) = L.mem s (dpA (bjA aligned (zA nt.val us) i)) :=
      fr 3584#u64 (by simp) (by simp)
    have e3 : L.mem s'' (affA (bjA aligned (zA nt.val us) i)) = L.mem s (affA (bjA aligned (zA nt.val us) i)) :=
      fr 3520#u64 (by simp) (by simp)
    have e4 : L.mem s'' (yieldA (bjA aligned (zA nt.val us) i)) =
        L.mem s (yieldA (bjA aligned (zA nt.val us) i)) := fr 3472#u64 (by simp) (by simp)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := X3 i hi h1
    exact ⟨by rw [e1]; exact a1, by rw [e2]; exact a2, by rw [e3]; exact a3, by rw [e4]; exact a4,
      by rw [fr 3512#u64 (by simp) (by simp)]; exact a5, fun K hK hK8 => by rw [fr K (by omega) hK8]; exact a6 K hK hK8⟩

section arch
variable {A : Type _} {ar : machine.Arch A}

/-- (gen 77) `ArmVcpu` / `ArmHighVSpace` write inside the retype's window (`vcpuW` / `highW`). -/
theorem create_object.w1214 (hA : P0.ArchTotal ar) (s' : S) (a' : A) (nt us : U64) (device : Bool) {aligned : U64}
    {win j : Nat} (h1214 : nt.val = 12 ∨ nt.val = 14) (hj : j < win) (hal : aligned.val % 8 = 0)
    (hfit : aligned.val + win * 2 ^ (zA nt.val us).val ≤ 2 ^ 64) :
    objects.create_object st ar s' a' nt (bjA aligned (zA nt.val us) j) us device ⦃ r =>
      WritesIn st s' r.2.1 (fun w => aligned.val ≤ w.val ∧ w.val < aligned.val + win * 2 ^ (zA nt.val us).val) ⦄ := by
  have hz' : 12 ≤ (zA nt.val us).val := by
    rcases h1214 with e | e
    · rw [e, zA_12]
    · rw [e, zA_14]; omega
  have hX : 4096 ≤ 2 ^ (zA nt.val us).val := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hz')
  obtain ⟨hv, h8, hle⟩ := bj_win (z := zA nt.val us) hj hfit hal (by omega)
  have W : objects.create_object st ar s' a' nt (bjA aligned (zA nt.val us) j) us device ⦃ r =>
      r.1 = newCapA nt.val (bjA aligned (zA nt.val us) j) us device ∧
      WritesIn st s' r.2.1 (InWin (bjA aligned (zA nt.val us) j) 4096) ⦄ := by
    rcases h1214 with e | e
    · exact create_object.vcpuW hA s' a' nt _ us device e h8 (by omega)
    · exact create_object.highW hA s' a' nt _ us device e h8 (by omega)
  exact WP.spec_mono W fun r ⟨_, hw⟩ => hw.mono fun b hb => by unfold InWin at hb; omega

/-- (gen 142) **The created part of a `Tcb` window after `j` objects** (QueueRetype's `WinInit`): every aligned word
of `[aligned, aligned + j·2^z)` reads 0 or is a `TcbInitK` word of a created TCB. -/
def WinT (st : machine.Store S) [L : LawfulStore st] (s : S) (aligned z : U64) (j : Nat) : Prop :=
  ∀ w : U64, Aligned w → aligned.val ≤ w.val → w.val < aligned.val + j * 2 ^ z.val →
    L.mem s w = 0#u64 ∨ ∃ i, i < j ∧ ∃ K, TcbInitK K ∧ w.val = aligned.val + i * 2 ^ z.val + K

theorem WinT.zero (s : S) (aligned z : U64) : WinT st s aligned z 0 := fun w _ h1 h2 => by
  rw [Nat.zero_mul, Nat.add_zero] at h2; omega

set_option maxHeartbeats 4000000 in
/-- (gen 142) **`dbgX` with the created part of a `Tcb` window** (`WinT`; `dbgX`'s body, moved, over MdbUZ's
`create_object.tcbVK`); `dbgX` is its projection. -/
theorem create_object.dbgXW (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} {s1 : S}
    {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) (hb0 : 0 < aligned.val) :
    ∀ (s' : S) (a' : A) (j : Nat), j < win.val → ZTc st H1 s1 aligned (zA nt.val us) win.val s' j →
      DbgX st H1 s1 nt aligned (zA nt.val us) s' j →
      objects.create_object st ar s' a' nt (bjA aligned (zA nt.val us) j) us false ⦃ r =>
        DbgX st H1 s1 nt aligned (zA nt.val us) r.2.1 (j + 1) ∧ ((nt.val = 1 → WinT st s' aligned (zA nt.val us) j) →
          nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) (j + 1)) ⦄ := by
  obtain ⟨-, hal, -, hA0, hAw, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨hS1', -, hV1, -, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, -, -, hTr1, hUi1⟩ := id hS1'
  have hT : TreeA st OS1 G1 par1 s1 := ⟨hM1, hTr1, hUi1⟩
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  have hnA : Aligned (nwA st s1) := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnf : (nwA st s1).val < p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ (nwA st s1).val :=
    KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega) slot C.src p sb fi1 C.cap
  have hnv : (nwA st s1).val = L.nodeBase s1 0#u64 + 88 := by
    rw [nodeAt_val C.n0 (by rw [debug_val]; omega), debug_val]
  have hold := fun y (hy : H1 y = some .tcb) => old_tcb_off C.heap hV1 C.src C.cap C.n0 hy
  have hhd0 := C.hd
  intro s' a' j hj hZ hX
  obtain ⟨hk, hzero, -⟩ := hZ
  have hnw : nwA st s' = nwA st s1 := nodeAt_of_ksb hk _ _
  by_cases h1 : nt.val = 1
  swap
  · -- no new TCB: the head and the old `debug_prev` words kept
    obtain ⟨hd0, hp0⟩ := DbgX.otherE h1 hX
    have hpw := fun y (hy : H1 y = some .tcb) => dpA_val' (hold y hy).1
    by_cases h1214 : nt.val = 12 ∨ nt.val = 14
    · refine WP.spec_mono (create_object.w1214 hA s' a' nt us false h1214 hj hal (by omega)) fun r hw => ?_
      refine ⟨DbgX.other h1 ((hw.mem_eq hnA fun hb => by rcases hnf with g | g <;> omega).trans hd0)
        (fun y hy => (hw.mem_eq (dpA_al (hold y hy).2.1) fun hb => ?_).trans (hp0 y hy)), fun _ h => absurd h h1⟩
      rw [hpw y hy] at hb
      rcases (hold y hy).2.2.1 with g | g <;> omega
    · rw [create_object.pureA ar s' a' nt _ us false (by have := C.hn; omega) h1 (fun e => h1214 (Or.inl e))
        (fun e => h1214 (Or.inr e)), WP.spec_ok]
      exact ⟨DbgX.other h1 hd0 hp0, fun _ h => absurd h h1⟩
  -- `Tcb`
  have hz12 : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
  have hX4 : 2 ^ (zA nt.val us).val = 4096 := by rw [hz12]; norm_num
  rw [hX4] at hAw hzero
  have hlt : (j + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ hj
  have bv : ∀ i, i < win.val → (bjA aligned (zA nt.val us) i).val = aligned.val + i * 4096 := fun i hi => by
    have hle : (i + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ hi
    have := bjA_val (base := aligned) (z := zA nt.val us) (j := i) (by rw [hX4]; omega)
    rw [hX4] at this; exact this
  have hbj := bv j hj
  unfold DbgX at hX ⊢
  obtain ⟨X1, X2, X3⟩ := hX
  generalize hh : L.mem s1 (nwA st s1) = h at X1 X2 X3 hhd0 ⊢
  generalize hb : bjA aligned (zA nt.val us) j = b at hbj ⊢
  -- the head at `s'`
  have hdv : L.mem s' (nwA st s') = if 0 < j then bjA aligned (zA nt.val us) (j - 1) else h := by
    rw [hnw, X1]; unfold hdX
    by_cases e : 0 < j
    · rw [if_pos ⟨h1, e⟩, if_pos e]
    · rw [if_neg (fun g => e g.2), if_neg e]
  generalize hdd : (if 0 < j then bjA aligned (zA nt.val us) (j - 1) else h) = hd at hdv
  have hdc : (j = 0 ∧ hd = h) ∨ (0 < j ∧ hd = bjA aligned (zA nt.val us) (j - 1)) := by
    rw [← hdd]
    by_cases e : 0 < j
    · exact Or.inr ⟨e, by rw [if_pos e]⟩
    · exact Or.inl ⟨by omega, by rw [if_neg e]⟩
  have hdN : hd ≠ 0#u64 → hd.val + 4096 ≤ 2 ^ 64 ∧ hd.val % 8 = 0 ∧
      ((j = 0 ∧ hd = h ∧ (hd.val + 4096 ≤ p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ hd.val) ∧
        (hd.val + 4096 ≤ L.nodeBase s1 0#u64 ∨ L.nodeBase s1 0#u64 + 4288 ≤ hd.val)) ∨
       (0 < j ∧ hd.val = aligned.val + (j - 1) * 4096)) := fun hne => by
    rcases hdc with ⟨hj0, e⟩ | ⟨hj0, e⟩
    · subst e
      rcases hhd0 with g | g
      · exact absurd g hne
      · obtain ⟨a1, a2, a3, a4⟩ := hold _ g
        exact ⟨a1, a2, Or.inl ⟨hj0, rfl, a3, a4⟩⟩
    · have := bv (j - 1) (by omega)
      rw [e, this]
      have : (j - 1 + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ (by omega)
      exact ⟨by omega, by omega, Or.inr ⟨hj0, rfl⟩⟩
  have hdp : hd ≠ 0#u64 → (dpA hd).val = hd.val + 3584 := fun hne => dpA_val' (hdN hne).1
  -- the new TCB's affinity word, the head word off its window, `DbgSep`
  have hle : b.val + 4096 ≤ aligned.val + win.val * 4096 := by omega
  have haf : L.mem s' (affA b) = 0#u64 := by
    have e := affA_val' (y := b) (by omega)
    have g1 : aligned.val + j * 4096 ≤ (affA b).val := by rw [e, hbj]; exact Nat.le_add_right _ _
    have g2 : (affA b).val < aligned.val + win.val * 4096 := by rw [e]; omega
    exact hzero (affA b) (by show _ % 8 = 0; rw [e]; omega) g1 g2
  have hyz : L.mem s' (yieldA b) = 0#u64 := by
    have e := yieldA_val' (y := b) (by omega)
    have g1 : aligned.val + j * 4096 ≤ (yieldA b).val := by rw [e, hbj]; exact Nat.le_add_right _ _
    have g2 : (yieldA b).val < aligned.val + win.val * 4096 := by rw [e]; omega
    exact hzero (yieldA b) (by show _ % 8 = 0; rw [e]; omega) g1 g2
  have hibz : L.mem s' (wa b 3512#u64) = 0#u64 := by
    have e : (wa b 3512#u64).val = b.val + 3512 := by rw [tw_val (by omega) (by simp)]; simp
    have g1 : aligned.val + j * 4096 ≤ (wa b 3512#u64).val := by rw [e, hbj]; exact Nat.le_add_right _ _
    have g2 : (wa b 3512#u64).val < aligned.val + win.val * 4096 := by rw [e]; omega
    exact hzero _ (by show _ % 8 = 0; rw [e]; omega) g1 g2
  have hlz : ∀ K : U64, K.val < 224 → K.val % 8 = 0 → L.mem s' (wa b K) = 0#u64 := fun K hK hK8 => by
    have e : (wa b K).val = b.val + K.val := tw_val (by omega) (Nat.lt_of_lt_of_le hK (by norm_num))
    have g1 : aligned.val + j * 4096 ≤ (wa b K).val := by rw [e, hbj]; exact Nat.le_add_right _ _
    have g2 : (wa b K).val < aligned.val + win.val * 4096 := by rw [e]; omega
    exact hzero _ (by show _ % 8 = 0; rw [e]; omega) g1 g2
  have hnW : ¬ InWin b 4096 (nwA st s') := fun g => by
    rw [hnw] at g; unfold InWin at g; rcases hnf with g' | g' <;> omega
  have hh8 : L.mem s' (nwA st s') ≠ 0#u64 → (L.mem s' (nwA st s')).val % 8 = 0 := fun g => by
    rw [hdv] at g ⊢; exact (hdN g).2.1
  have hsep : DbgSep st s' b := by
    unfold DbgSep; rw [hdv, hnw]; intro hne
    have e := hdp hne
    obtain ⟨-, -, hc⟩ := hdN hne
    refine ⟨fun g => ?_, fun g => ?_⟩
    · unfold InWin at g; rw [e] at g
      rcases hc with ⟨-, -, g1 | g1, -⟩ | ⟨hj0, g1⟩ <;> omega
    · have g2 := congrArg UScalar.val g
      rw [e, hnv] at g2
      rcases hc with ⟨-, -, -, g1 | g1⟩ | ⟨-, g1⟩
      · omega
      · omega
      · rw [hnv] at hnf; rcases hnf with g3 | g3 <;> omega
  refine WP.spec_mono (create_object.tcbVK (ar := ar) s' a' nt b us false h1 (by omega) (by omega) haf
    (by rw [hnw]; exact hnA) hnW hh8) ?_
  rintro r ⟨⟨-, hw, hm, hval⟩, hK⟩
  obtain ⟨vdn, vdp, vhp, vy, va, vib, vlo⟩ := hval hsep
  rw [hdv] at vdn vhp
  rw [hnw] at hm
  -- a word off the new TCB, the head word and the head's `DEBUG_PREV` keeps its value
  have keepV : ∀ w : U64, w.val % 8 = 0 → ¬ (b.val ≤ w.val ∧ w.val < b.val + 4096) → w.val ≠ (nwA st s1).val →
      (hd ≠ 0#u64 → w.val ≠ hd.val + 3584) → L.mem r.2.1 w = L.mem s' w := fun w ha g1 g2 g3 =>
    hw.mem_eq ha fun hb' => by
      unfold TcbWA at hb'
      rw [hdv, hnw] at hb'
      rcases hb' with g | g | ⟨hn0, g⟩
      · exact g1 g
      · exact g2 (congrArg UScalar.val g)
      · exact g3 hn0 (by rw [g]; exact hdp hn0)
  refine ⟨⟨?_, fun y hy => ?_, fun i hi _ => ?_⟩, fun hW _ => ?_⟩
  · unfold hdX; rw [if_pos ⟨h1, Nat.succ_pos j⟩, Nat.add_sub_cancel, hb]; exact hm
  · -- an old TCB's `debug_prev`
    obtain ⟨hf, hy8, hoff, hn0⟩ := hold y hy
    have ey := dpA_val' hf
    have kp : (hd ≠ 0#u64 → (dpA y).val ≠ hd.val + 3584) → L.mem r.2.1 (dpA y) = L.mem s' (dpA y) := fun g3 =>
      keepV _ (by omega) (by rcases hoff with g | g <;> omega)
        (by rw [ey, hnv]; rcases hn0 with g | g <;> omega) g3
    have knew : 0 < j → L.mem r.2.1 (dpA y) = L.mem s' (dpA y) := fun hj0 => kp fun hne => by
      rw [ey]
      rcases (hdN hne).2.2 with ⟨g, -⟩ | ⟨-, g⟩
      · omega
      · rw [g]; rcases hoff with g' | g' <;> omega
    by_cases e : h ≠ 0#u64 ∧ y = h
    · rw [if_pos ⟨h1, Nat.succ_pos j, e⟩]
      rcases hdc with ⟨hj0, hdh⟩ | ⟨hj0, -⟩
      · subst hj0
        have := vhp (by rw [hdh]; exact e.1)
        rw [hdh, ← e.2] at this
        rw [this, ← hb]
      · rw [knew hj0, X2 y hy, if_pos ⟨h1, hj0, e⟩]
    · rw [if_neg (fun g => e g.2.2)]
      rcases hdc with ⟨hj0, hdh⟩ | ⟨hj0, -⟩
      · rw [kp (fun hne g => e ⟨by rw [← hdh]; exact hne, by
            rw [ey, hdh] at g; exact UScalar.eq_of_val_eq (by omega)⟩), X2 y hy, if_neg (fun g => e g.2.2)]
      · rw [knew hj0, X2 y hy, if_neg (fun g => e g.2.2)]
  · -- the new TCBs' links
    by_cases hij : i = j
    · subst hij
      rw [hb]
      refine ⟨?_, by rw [vdp, if_neg (lt_irrefl _)], va, by rw [vy]; exact hyz, ?_,
        fun K hK hK8 => by rw [vlo K hK hK8]; exact hlz K hK hK8⟩
      · rw [vdn]
        rcases hdc with ⟨hj0, hdh⟩ | ⟨hj0, hdh⟩
        · rw [hdh, if_pos hj0]
        · rw [hdh, if_neg (Nat.pos_iff_ne_zero.1 hj0)]
      · rw [vib]; exact hibz
    have hi' : i < j := by omega
    have hvi := bv i (by omega)
    obtain ⟨Dn, Dp, Da, Dy, Di, DK⟩ := X3 i hi' h1
    have hlti : (i + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ hi'
    -- a word `b_i + K` of an earlier new TCB
    have keepB : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (hd ≠ 0#u64 → (bjA aligned (zA nt.val us) i).val + K.val ≠ hd.val + 3584) →
        L.mem r.2.1 (wa (bjA aligned (zA nt.val us) i) K) = L.mem s' (wa (bjA aligned (zA nt.val us) i) K) :=
      fun K hK hK8 g3 => by
        have e : (wa (bjA aligned (zA nt.val us) i) K).val = (bjA aligned (zA nt.val us) i).val + K.val :=
          wadd_val (by omega)
        refine keepV _ (by omega) (by omega) (fun g => ?_) (by rw [e]; exact g3)
        rw [e, hvi, hnv] at g
        rw [hnv] at hnf
        rcases hnf with g' | g' <;> omega
    have offK : ∀ K : U64, K.val < 4096 → K.val ≠ 3584 → hd ≠ 0#u64 →
        (bjA aligned (zA nt.val us) i).val + K.val ≠ hd.val + 3584 := fun K hK hK' hne g => by
      rcases (hdN hne).2.2 with ⟨g1, -⟩ | ⟨-, g1⟩
      · omega
      · rw [g1, hvi] at g
        rcases Nat.lt_or_ge i (j - 1) with g2 | g2
        · have : (i + 1) * 4096 ≤ (j - 1) * 4096 := Nat.mul_le_mul_right _ g2
          omega
        · omega
    have e1 : L.mem r.2.1 (dnA (bjA aligned (zA nt.val us) i)) = L.mem s' (dnA (bjA aligned (zA nt.val us) i)) :=
      keepB 3576#u64 (by simp) (by simp) (offK _ (by simp) (by simp))
    have e3 : L.mem r.2.1 (affA (bjA aligned (zA nt.val us) i)) =
        L.mem s' (affA (bjA aligned (zA nt.val us) i)) := keepB 3520#u64 (by simp) (by simp) (offK _ (by simp) (by simp))
    have e4 : L.mem r.2.1 (yieldA (bjA aligned (zA nt.val us) i)) =
        L.mem s' (yieldA (bjA aligned (zA nt.val us) i)) :=
      keepB 3472#u64 (by simp) (by simp) (offK _ (by simp) (by simp))
    have e5 : L.mem r.2.1 (wa (bjA aligned (zA nt.val us) i) 3512#u64) =
        L.mem s' (wa (bjA aligned (zA nt.val us) i) 3512#u64) :=
      keepB 3512#u64 (by simp) (by simp) (offK _ (by simp) (by simp))
    refine ⟨by rw [e1, Dn], ?_, by rw [e3, Da], by rw [e4, Dy], by rw [e5, Di], fun K hK hK8 => by
      rw [keepB K (by omega) hK8 (offK K (by omega) (by omega)), DK K hK hK8]⟩
    by_cases hij1 : i + 1 = j
    · -- the previous head: its `debug_prev` is the new TCB
      have hdi : hd = bjA aligned (zA nt.val us) i := by
        rcases hdc with ⟨g, -⟩ | ⟨-, g⟩
        · omega
        · rw [g]; congr 1; omega
      have hne : hd ≠ 0#u64 := fun g => by
        have := congrArg UScalar.val (hdi.symm.trans g)
        rw [hvi, show (0#u64 : U64).val = 0 from rfl] at this; omega
      rw [if_pos (show i + 1 < j + 1 by omega), ← hdi, vhp hne, ← hb, ← hij1]
    · have e2 : L.mem r.2.1 (dpA (bjA aligned (zA nt.val us) i)) =
          L.mem s' (dpA (bjA aligned (zA nt.val us) i)) := keepB 3584#u64 (by simp) (by simp) fun hne g => by
        have hk : (3584#u64 : U64).val = 3584 := by simp
        rcases (hdN hne).2.2 with ⟨g1, -⟩ | ⟨-, g1⟩
        · omega
        · rw [g1, hvi] at g
          rcases Nat.lt_or_ge i (j - 1) with g2 | g2
          · have : (i + 1) * 4096 ≤ (j - 1) * 4096 := Nat.mul_le_mul_right _ g2
            omega
          · omega
      rw [e2, Dp, if_pos (by omega : i + 1 < j), if_pos (by omega : i + 1 < j + 1)]
  · -- (gen 142) the window words: a `TcbInitK` word of the new TCB, the old head's `DEBUG_PREV` (the previous new
    -- TCB's word 3584) or kept (zero above the created part, `WinT` below it)
    have hW' := hW h1
    unfold WinT at hW' ⊢
    rw [hX4] at hW' ⊢
    intro w hwa h1w h2w
    by_cases hwK : TcbKA st s' b w
    · rcases hwK with ⟨K, hK', e⟩ | e | ⟨hn0, e⟩
      · exact Or.inr ⟨j, Nat.lt_succ_self j, K, hK', by rw [e, hbj]⟩
      · exfalso; rw [e, hnw] at h1w h2w; rcases hnf with g | g <;> omega
      · rw [hdv] at hn0 e
        have g := hdp hn0
        rcases (hdN hn0).2.2 with ⟨-, -, g1 | g1, -⟩ | ⟨hj0, g1⟩
        · exfalso; rw [e, g] at h1w h2w; omega
        · exfalso; rw [e, g] at h1w h2w; omega
        · exact Or.inr ⟨j - 1, by omega, 3584, ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by norm_num⟩,
            by rw [e, g, g1]⟩
    · rw [hK.mem_eq hwa hwK]
      by_cases hlw : w.val < aligned.val + j * 4096
      · exact (hW' w hwa h1w hlw).imp id fun ⟨i, hi, K, hK', e⟩ => ⟨i, by omega, K, hK', e⟩
      · exact Or.inl (hzero w hwa (Nat.le_of_not_lt hlw) (lt_of_lt_of_le h2w (Nat.add_le_add_left hlt _)))

set_option maxHeartbeats 4000000 in
/-- (gen 77) **`create_object` steps `DbgX`** (module docstring): a `Tcb` by MdbUZ's `create_object.tcbV` (the new
TCB in front of the head, its affinity word 0 from the zero window), `ArmVcpu` / `ArmHighVSpace` inside the window,
the rest writing nothing. -/
theorem create_object.dbgX (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} {s1 : S}
    {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) (hb0 : 0 < aligned.val) :
    ∀ (s' : S) (a' : A) (j : Nat), j < win.val → ZTc st H1 s1 aligned (zA nt.val us) win.val s' j →
      DbgX st H1 s1 nt aligned (zA nt.val us) s' j →
      objects.create_object st ar s' a' nt (bjA aligned (zA nt.val us) j) us false ⦃ r =>
        DbgX st H1 s1 nt aligned (zA nt.val us) r.2.1 (j + 1) ⦄ :=
  fun s' a' j hj hZ hX => WP.spec_mono (create_object.dbgXW hA C hb0 s' a' j hj hZ hX) fun _ h => h.1

end arch

/-- **The creation's end** (module docstring), from its start `s1`: the write frame `RFw` over the kept heap `H1`,
every other kept slot's cap kept, the source still untyped, the destination caps, the debug-link values `DbgV`, and
for a RAM source and a kind writing nothing the window still zero. -/
structure CrtE (st : machine.Store S) [L : LawfulStore st] (H1 : Heap) (Sg OS1 : Set U64) (s1 s' : S)
    (slot p sb : U64) (dev : Bool) (aligned nt us dest off win : U64) : Prop where
  fr : WritesIn st s1 s' (RFw st H1 Sg s1 (WKA nt) aligned (zA nt.val us) win.val)
  keep : ∀ x ∈ OS1, x ≠ slot → (∀ j, j < win.val → x ≠ djA dest off j) → capA st s' x = capA st s1 x
  src : ∃ nfi, capA st s' slot = .Untyped p sb nfi dev
  new : ∀ j, j < win.val → capA st s' (djA dest off j) = newCapA nt.val (bjA aligned (zA nt.val us) j) us dev
  dbg : DbgV st H1 s1 nt aligned (zA nt.val us) s' win.val
  zero : dev = false → ¬ WKA nt → ∀ b : U64, Aligned b → aligned.val ≤ b.val →
    b.val < aligned.val + win.val * 2 ^ (zA nt.val us).val → L.mem s' b = 0#u64

/-- **No object created** (the reset's preempted exit). -/
theorem CrtE.none {H1 : Heap} {Sg OS1 : Set U64} {s1 : S} {slot p sb i : U64} {dev : Bool}
    (hc : capA st s1 slot = .Untyped p sb i dev) (us dest off : U64) :
    CrtE st H1 Sg OS1 s1 s1 slot p sb dev p 0#u64 us dest off 0#u64 where
  fr := WritesIn.refl _ _
  keep _ _ _ _ := rfl
  src := ⟨i, hc⟩
  new j hj := absurd hj (by simp)
  dbg := ⟨Or.inl rfl, fun _ _ => Or.inl rfl, fun i hi => absurd hi (by simp)⟩
  zero _ _ b _ h1 h2 := absurd h2 (by simp; omega)

section arch
variable {A : Type _} {ar : machine.Arch A}

/-- (gen 142) `WinT` across cap-slot words (the window lies in the source's free part, `in_free_not_capw`). -/
theorem WinT.capw {H1 : Heap} {OS1 : Set U64} {s1 : S} {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win)
    {s s'' : S} {j : Nat} (hj : j ≤ win.val) (h : WinT st s aligned (zA nt.val us) j)
    (hw : WritesIn st s s'' (W7.CapW H1.tcbs H1.omega Sg)) : WinT st s'' aligned (zA nt.val us) j := by
  obtain ⟨-, -, -, hA0, hAw, -⟩ := C.ar
  obtain ⟨⟨-, -, hV1, -, -⟩, -, -⟩ := C.stz
  intro w hwa h1 h2
  have hk : j * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
  rw [hw.mem_eq hwa (in_free_not_capw C.heap hV1 C.src C.cap (by omega) (by omega))]
  exact h w hwa h1 h2

/-- Writes to cap slots miss every newly allocated HighVSpace descriptor. -/
theorem WinHi.capw {H1 : Heap} {OS1 : Set U64} {s1 s s' : S} {slot p sb fi base nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi false base nt us dest off win)
    (hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64) {j : Nat} (hj : j ≤ win.val)
    (h : WinHi st s base nt us j) (w : WritesIn st s s' (W7.CapW H1.tcbs H1.omega Sg)) :
    WinHi st s' base nt us j := by
  intro hn i hi
  obtain ⟨-, ha, -, hbase, hwin, -⟩ := C.ar
  have hz : (zA nt.val us).val = 13 := by rw [hn]; exact zA_14 us
  have hwfit := hwin.trans hfit
  obtain ⟨-, -, -, hv, hal⟩ := WinHi.addr hn (lt_of_lt_of_le hi hj) ha hwfit
  obtain ⟨⟨-, -, hV, -, -⟩, -, -⟩ := C.stz
  have hoff : ¬ W7.CapW H1.tcbs H1.omega Sg (wa (bjA base (zA nt.val us) i) 4088#u64) :=
    in_free_not_capw C.heap hV C.src C.cap (by rw [hv]; omega)
    (by rw [hv]; rw [hz] at hwin; norm_num at hwin; omega)
  rw [w.mem_eq hal hoff]
  exact h hn i hi

/-- Initialization sets this object's tag and frames the earlier objects in the window. -/
theorem create_object.winHi (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} {s1 s : S}
    {slot p sb fi base nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi false base nt us dest off win)
    (hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64) (a : A) {j : Nat} (hj : j < win.val)
    (h : WinHi st s base nt us j) :
    objects.create_object st ar s a nt (bjA base (zA nt.val us) j) us false
      ⦃ r => WinHi st r.2.1 base nt us (j + 1) ⦄ := by
  by_cases hn : nt.val = 14
  · obtain ⟨-, ha, -, -, hwin, -⟩ := C.ar
    have hwfit := hwin.trans hfit
    obtain ⟨hv, hf, h8, -, -⟩ := WinHi.addr hn hj ha hwfit
    refine WP.spec_mono (WP.spec_and (create_object.highW hA s a nt _ us false hn h8 (by omega))
      (create_object.highInit hA s a nt _ us hn h8 (by omega))) ?_
    rintro r ⟨⟨-, w⟩, init⟩ _ i hi
    by_cases hEq : i = j
    · simpa only [hEq] using init
    have hlt : i < j := by omega
    obtain ⟨-, -, -, hw, hwa⟩ := WinHi.addr hn (lt_trans hlt hj) ha hwfit
    rw [w.mem_eq hwa (by intro hc; have hC := hc.1; rw [hv, hw] at hC; omega)]
    exact h hn i hlt
  · exact WP.spec_mono (P0.objects.create_object.p0 st ar s a nt _ us false L.total hA)
      fun _ _ hn' => (hn hn').elim

set_option maxHeartbeats 1000000 in
/-- (gen 142) **`liveR` with the created `Tcb` window** (`WinT`, stepped by `create_object.dbgXW`), and (W36) the
word-level write frame `RFw'` and the source's new free index (the end of the window, as an offset from `p`);
`liveRWH` and `liveR` are its projections. -/
theorem untyped.retype.liveRF (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} {s1 : S}
    {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) (hb0 : 0 < aligned.val) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      CrtE st H1 Sg OS1 s1 r.2.1 slot p sb false aligned nt us dest off win ∧
      DbgX st H1 s1 nt aligned (zA nt.val us) r.2.1 win.val ∧
      (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧ WinHi st r.2.1 aligned nt us win.val ∧
      WritesIn st s1 r.2.1 (RFw' st H1 s1 (WKA nt) slot (nxA st s1 slot) aligned (zA nt.val us) (djA dest off) win.val) ∧
      (∃ nfi : U64, nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val ∧
        capA st r.2.1 slot = .Untyped p sb nfi false) ⦄ := by
  obtain ⟨-, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨hS1', -, hV1, hUZ1, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, hNl1, -, hTr1, hUi1⟩ := id hS1'
  have hT : TreeA st OS1 G1 par1 s1 := ⟨hM1, hTr1, hUi1⟩
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  have hnx : nxA st s1 slot ∈ OS1 ∨ nxA st s1 slot = 0#u64 := by
    by_cases h0 : nxA st s1 slot = 0#u64
    · exact Or.inr h0
    · exact Or.inl ((hS1'.mdbS.lnk C.os C.src).2 h0)
  refine WP.spec_mono (untyped.retype.lvRF hA C.heap C.os hT hNl1 hV1 hUZ1 a1 C.src C.cap nt us dest off win aligned
    false rfl C.hn C.hz hal hfi hA0 hAw hnA C.nc hnF C.hd C.dO C.dn C.dc hinj hcan C.hus
    (Z2 := fun s j => j ≤ win.val ∧ DbgV st H1 s1 nt aligned (zA nt.val us) s j ∧
      DbgX st H1 s1 nt aligned (zA nt.val us) s j ∧ (nt.val = 1 → WinT st s aligned (zA nt.val us) j) ∧ WinHi st s aligned nt us j)
    (fun s' a' j hj hq _ hd => WP.spec_mono (WP.spec_and (WP.spec_and (create_object.dbgS hA C.heap hV1 C.src C.cap nt us win
      aligned false C.hn hal hA0 hAw hpf hnA hnF C.n0 s' a' j hj hq hd.2.1)
      (create_object.dbgXW hA C hb0 s' a' j hj hq hd.2.2.1))
      (create_object.winHi hA C hpf a' hj hd.2.2.2.2)) fun _ h =>
        ⟨by omega, h.1.1, h.1.2.1, h.1.2.2 hd.2.2.2.1, h.2⟩)
    (fun s2 s3 j hd w => ⟨hd.1, DbgV.capw C.heap hV1 C.src C.cap hal hA0 hAw hpf hnA C.nc hd.1 hd.2.1 w,
      DbgX.capw C hpf hd.1 hd.2.2.1 w, (fun h1 => WinT.capw C hd.1 (hd.2.2.2.1 h1) w),
      WinHi.capw C hpf hd.1 hd.2.2.2.2 w⟩)
    (fun s2 w => by
      have w' : WritesIn st s1 s2 (W7.CapW H1.tcbs H1.omega Sg) := w.mono fun b hb => by
        rcases hb with e | e
        · subst e; exact C.os.cw0 C.src
        · subst e; exact C.os.cw C.src (by simp) (by simp)
      exact ⟨Nat.zero_le _, DbgV.capw C.heap hV1 C.src C.cap hal hA0 hAw hpf hnA C.nc (Nat.zero_le _)
        (DbgV.start H1 s1 nt aligned (zA nt.val us)) w',
        DbgX.capw C hpf (Nat.zero_le _) (DbgX.start H1 s1 nt aligned (zA nt.val us)) w',
        (fun _ => WinT.zero s2 aligned (zA nt.val us)), fun _ _ h => (Nat.not_lt_zero _ h).elim⟩)) ?_
  rintro r ⟨-, ⟨⟨G', -, -, -, hold, -, hnew⟩, nf, hnv, hsr⟩, hF, -, hD, hX, hWT, hHi⟩
  have hW : WritesIn st s1 r.2.1 (RFw st H1 Sg s1 (WKA nt) aligned (zA nt.val us) win.val) :=
    hF.mono fun b hb => RFw'.toRFw C.os C.src C.dO hnx hb
  refine ⟨⟨hW, hold, ⟨nf, hsr⟩, hnew, hD, fun _ hwk b hb h1 h2 => ?_⟩, hX, hWT, hHi, hF, ⟨nf, hnv, hsr⟩⟩
  have hnf : (nwA st s1).val < p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ (nwA st s1).val :=
    hnF slot C.src p sb fi1 C.cap
  have hne : ¬ RFw st H1 Sg s1 (WKA nt) aligned (zA nt.val us) win.val b := fun hr => by
    rcases hr with hc | ⟨hk, -⟩ | e | ⟨t, ht, e⟩
    · exact in_free_not_capw C.heap hV1 C.src C.cap (by omega) (by omega) hc
    · exact hwk hk
    · rw [e] at h1 h2; rcases hnf with g | g <;> omega
    · have hf := C.heap.fits t _ ht
      have g := hV1 slot C.src p sb fi1 C.cap t .tcb ht
      simp only [HKind.bits] at hf g
      rw [e, dpA_val' (by omega)] at h1 h2
      rcases g with g | g <;> omega
  rw [hW.mem_eq hb hne]
  exact hUZ1 slot C.src p sb fi1 C.cap b hb (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- (gen 142) **`liveR` with the created `Tcb` window**: `liveRF` without the word-level frame. -/
theorem untyped.retype.liveRWH (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} {s1 : S}
    {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) (hb0 : 0 < aligned.val) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      CrtE st H1 Sg OS1 s1 r.2.1 slot p sb false aligned nt us dest off win ∧
      DbgX st H1 s1 nt aligned (zA nt.val us) r.2.1 win.val ∧
      (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ∧ WinHi st r.2.1 aligned nt us win.val ⦄ :=
  WP.spec_mono (untyped.retype.liveRF hA C hb0 a1) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

set_option maxHeartbeats 1000000 in
/-- The original RAM creation post is the projection of the shared HighVSpace-aware loop. -/
theorem untyped.retype.liveRW (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} {s1 : S}
    {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) (hb0 : 0 < aligned.val) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      CrtE st H1 Sg OS1 s1 r.2.1 slot p sb false aligned nt us dest off win ∧
      DbgX st H1 s1 nt aligned (zA nt.val us) r.2.1 win.val ∧
      (nt.val = 1 → WinT st r.2.1 aligned (zA nt.val us) win.val) ⦄ :=
  WP.spec_mono (untyped.retype.liveRWH hA C hb0 a1) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

set_option maxHeartbeats 1000000 in
/-- **The RAM creation ends in `CrtE`** (module docstring): MdbUZR's `lvRG` with `DbgV`; (gen 77) and `DbgX` (the base
nonzero: no TCB at the null address). -/
theorem untyped.retype.liveR (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} {s1 : S}
    {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) (hb0 : 0 < aligned.val) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      CrtE st H1 Sg OS1 s1 r.2.1 slot p sb false aligned nt us dest off win ∧
      DbgX st H1 s1 nt aligned (zA nt.val us) r.2.1 win.val ⦄ :=
  WP.spec_mono (untyped.retype.liveRW hA C hb0 a1) fun _ h => ⟨h.1, h.2.1⟩

set_option maxHeartbeats 1000000 in
/-- **The device creation ends in `CrtE`** (module docstring): MdbUZR's `lvDC`, cap-slot words only; (gen 77) and
`DbgX` (no TCB). -/
theorem untyped.retype.liveD {H1 : Heap} {OS1 : Set U64} {s1 : S} {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 true aligned nt us dest off win) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win true ⦃ r =>
      CrtE st H1 Sg OS1 s1 r.2.1 slot p sb true aligned nt us dest off win ∧
      DbgX st H1 s1 nt aligned (zA nt.val us) r.2.1 win.val ⦄ := by
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨hS1', -, hV1, hUZ1, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, hNl1, -, hTr1, hUi1⟩ := id hS1'
  have hT : TreeA st OS1 G1 par1 s1 := ⟨hM1, hTr1, hUi1⟩
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  have hd := hdev rfl
  refine WP.spec_mono (untyped.retype.lvDC C.heap C.os hT hNl1 hV1 hUZ1 a1 C.src C.cap nt us dest off win aligned
    true rfl C.hn C.hz hd hfi hA0 hAw hnF C.dO C.dn C.dc hinj hcan C.hus) ?_
  rintro r ⟨-, ⟨⟨G', -, -, -, hold, -, hnew⟩, nf, -, hsr⟩, hW⟩
  have hdp : ∀ y, H1 y = some .tcb → L.mem r.2.1 (dpA y) = L.mem s1 (dpA y) := fun y hy => by
    have ha := C.heap.align y _ hy
    simp only [HKind.bits] at ha
    exact hW.mem_eq (dpA_al (by omega)) (field_not_capw C.heap hy (by simp) (by simp))
  exact ⟨⟨hW.mono fun b hb => Or.inl hb, hold, ⟨nf, hsr⟩, hnew,
    ⟨Or.inl (hW.mem_eq hnA C.nc), fun y hy => Or.inl (hdp y hy), fun _ _ e => absurd e hd.1⟩,
    fun h => absurd h (by simp)⟩, DbgX.other hd.1 (hW.mem_eq hnA C.nc) hdp⟩

end arch

/-! ## Liveness over the grown heap -/

/-- The kinds of the new objects (QueueRetype's `newKind`). -/
theorem newKind_kind {n us : Nat} {k : HKind} (h : newKind n us = some k) :
    (k = .tcb → n = 1) ∧ (k = .ep → n = 2) ∧ (k = .ntfn → n = 3) ∧ (k = .reply → n = 6) ∧
      (∀ z, k = .sc z → n = 5) := by
  unfold newKind at h
  split_ifs at h <;> cases h <;> simp_all

/-- A live object's kind. -/
theorem LiveQ.kind {H' : Heap} {s : S} {q : U64} {k : HKind} (hl : LiveQ st H' Cs s q) (hq : H' q = some k) :
    k = .tcb ∨ k = .ep ∨ k = .ntfn ∨ k = .reply ∨ ∃ z, k = .sc z := by
  rcases hl with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨⟨z, h⟩, -⟩ <;> rw [hq] at h <;> injection h with h <;>
    subst h <;> simp

/-- **A new key object's cap names it.** -/
theorem NamesA.newCap {n : Nat} {b us : U64} {dev : Bool} {k : HKind}
    (h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6)
    (hk : (k = .tcb → n = 1) ∧ (k = .ep → n = 2) ∧ (k = .ntfn → n = 3) ∧ (k = .reply → n = 6) ∧
      (∀ z, k = .sc z → n = 5)) : NamesA (newCapA n b us dev) b k := by
  refine ⟨⟨newCapA_phys _ _ _ _, ?_, ?_⟩, by rw [newCapA_ptr], ?_, ?_, ?_⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [newCapA_ptr]; have := Nat.one_le_two_pow (n := k.bits); omega
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [newCapA, kindA]
  · obtain ⟨k1, k2, k3, k6, k5⟩ := hk
    cases k with
    | tcb => obtain rfl := k1 rfl; simp [KMatchA, newCapA, kindA]
    | ep => obtain rfl := k2 rfl; simp [KMatchA, newCapA, kindA]
    | ntfn => obtain rfl := k3 rfl; simp [KMatchA, newCapA, kindA]
    | reply => obtain rfl := k6 rfl; simp [KMatchA, newCapA, kindA]
    | sc z => obtain rfl := k5 z rfl; simp [KMatchA, newCapA, kindA]
    | other z => exact True.intro

/-- **The kept heap's reply links read kept replies** (`ValidReplies`' targets in `H1`). -/
def RTgt (st : machine.Store S) [L : LawfulStore st] (H1 : Heap) (s : S) : Prop :=
  (∀ c ∈ H1.scs, L.mem s (scReplyA c) ≠ 0#u64 → L.mem s (scReplyA c) ∈ H1.replies) ∧
  (∀ r ∈ H1.replies, L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 → headBit (L.mem s (rNextA r)) = false →
    (L.mem s (rNextA r) &&& ~~~1#u64) ∈ H1.replies) ∧
  (∀ r ∈ H1.replies, L.mem s (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 → (L.mem s (rPrevA r) &&& ~~~1#u64) ∈ H1.replies)

theorem RTgt.of_inv {s : S} (hRI : ReplyInv st H.tcbs H.replies H.scs s) : RTgt st H s :=
  ⟨fun c hc h0 => hRI.screp c hc h0, fun r hr h0 hb => (hRI.next r hr h0).2 hb, fun r hr h0 => hRI.prev r hr h0⟩

/-- Over a reset's drop: the links of kept objects are kept (`DropOK`). -/
theorem RTgt.drop {D : U64 → Prop} {s : S} (hRI : ReplyInv st H.tcbs H.replies H.scs s) (P : DropOK st H D Cs s) :
    RTgt st (H.drop D) s := by
  have kr : ∀ x, x ∈ H.replies → KeptRef H D x → x ∈ (H.drop D).replies := fun x hx k =>
    Heap.mem_replies_drop.2 ⟨hx, k (by rw [show H x = some .reply from hx]; simp)⟩
  refine ⟨fun c hc h0 => ?_, fun r hr h0 hb => ?_, fun r hr h0 => ?_⟩
  · obtain ⟨z, hz⟩ := hc
    obtain ⟨hnd, hz'⟩ := Heap.drop_eq_some.1 hz
    exact kr _ (hRI.screp c ⟨z, hz'⟩ h0) (P.screp c ⟨z, hz'⟩ hnd)
  · obtain ⟨hr', hnd⟩ := Heap.mem_replies_drop.1 hr
    exact kr _ ((hRI.next r hr' h0).2 hb) (P.rnext r hr' hnd hb)
  · obtain ⟨hr', hnd⟩ := Heap.mem_replies_drop.1 hr
    exact kr _ (hRI.prev r hr' h0) (P.rprev r hr' hnd)

/-- (gen 77) **The kept heap's debug and yield links read kept objects** (MdbLiveD's `SymL` targets in `H1`, as
`RTgt`). -/
def KTgt (st : machine.Store S) [L : LawfulStore st] (H1 : Heap) (Cs : Set U64) (s : S) : Prop :=
  DbgTz st H1.tcbs Cs s ∧ (∀ t ∈ H1.tcbs, L.mem s (yieldA t) ≠ 0#u64 → L.mem s (yieldA t) ∈ H1.scs) ∧
  (∀ c ∈ H1.scs, L.mem s (scYieldFromA c) ≠ 0#u64 → L.mem s (scYieldFromA c) ∈ H1.tcbs)

theorem KTgt.of_inv {s : S} (hz : DbgTz st H.tcbs Cs s) (hy : YT st H.tcbs H.scs s) : KTgt st H Cs s :=
  ⟨hz, hy.2.1, hy.2.2⟩

/-- Over a reset's drop: the links of kept objects are kept (`DropOK`). -/
theorem KTgt.drop {D : U64 → Prop} {s : S} (hz : DbgTz st H.tcbs Cs s) (hy : YT st H.tcbs H.scs s)
    (P : DropOK st H D Cs s) : KTgt st (H.drop D) Cs s := by
  refine ⟨⟨fun y hy' => ?_, fun y hy' => ?_, fun c hc => (P.node c hc).2.2.tz (hz.dh c hc)⟩, fun t ht h0 => ?_,
    fun c hc h0 => ?_⟩
  · obtain ⟨hy1, hnd⟩ := Heap.mem_tcbs_drop.1 hy'
    exact (P.tl y hy1 hnd).2.2.2.1.tz (hz.dn y hy1)
  · obtain ⟨hy1, hnd⟩ := Heap.mem_tcbs_drop.1 hy'
    exact (P.tl y hy1 hnd).2.2.2.2.tz (hz.dp y hy1)
  · obtain ⟨ht1, hnd⟩ := Heap.mem_tcbs_drop.1 ht
    exact (P.yto t ht1 hnd).mem_scs (hy.2.1 t ht1 h0)
  · obtain ⟨hc1, hnd⟩ := Heap.mem_scs_drop.1 hc
    exact (P.yfrom c hc1 hnd).mem_tcbs (hy.2.2 c hc1 h0)

/-- An object of a bigger heap with the same kind. -/
theorem heap_kind {H1 H' : Heap} (hHH' : ∀ q k, H1 q = some k → H' q = some k) {x : U64} {kx k : HKind}
    (h1 : H1 x = some kx) (h2 : H' x = some k) : H1 x = some k := by
  have e := (hHH' x kx h1).symm.trans h2
  injection e with e
  rw [h1, e]

set_option maxHeartbeats 1000000 in
/-- **An old object live over the grown heap was live at the start** (module docstring). -/
theorem LiveQ.grow {H1 H' : Heap} {N : U64 → Prop} {s s' : S} {q : U64} {k : HKind}
    (hA : LiveAgN st H1 Cs s s') (hH1 : ∀ q k, H1 q = some k → H q = some k)
    (hHH' : ∀ q k, H1 q = some k → H' q = some k) (hN : ∀ x, N x → H1 x = none)
    (hT' : ∀ t, H' t = some .tcb → H1 t = none →
      (L.mem s' (dnA t) = L.mem s (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS) ∨ N (L.mem s' (dnA t))) ∧
      (L.mem s' (dpA t) = 0#u64 ∨ N (L.mem s' (dpA t))) ∧ L.mem s' (yieldA t) = 0#u64)
    (hS' : ∀ c z, H' c = some (.sc z) → H1 c = none → L.mem s' (scYieldFromA c) = 0#u64)
    (hdp : ∀ y, H1 y = some .tcb → L.mem s' (dpA y) = L.mem s (dpA y) ∨ N (L.mem s' (dpA y)))
    (hhd : L.mem s' (L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS) ∨
      N (L.mem s' (L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS)))
    (h0 : 0#u64 ∈ Cs) (hq : H1 q = some k) (hq0 : q ≠ 0#u64) (hl : LiveQ st H' Cs s' q) :
    LiveQ st H Cs s q := by
  have hqN : ¬ N q := fun h => by rw [hN q h] at hq; cases hq
  have dbg : DbgIn st H' Cs s' q → DbgIn st H Cs s q := by
    rintro (⟨y, hy, e⟩ | ⟨c, hc, e⟩)
    · cases hy1 : H1 y with
      | none =>
        obtain ⟨d1, d2, -⟩ := hT' y hy hy1
        rcases e with e | e
        · rcases d1 with d | d
          · exact Or.inr ⟨0#u64, h0, by rw [← d, e]⟩
          · rw [e] at d; exact absurd d hqN
        · rcases d2 with d | d
          · rw [e] at d; exact absurd d hq0
          · rw [e] at d; exact absurd d hqN
      | some ky =>
        have hyt : H1 y = some .tcb := heap_kind hHH' hy1 hy
        rcases e with e | e
        · exact Or.inl ⟨y, hH1 y _ hyt, Or.inl (by rw [← (hA.tcb y hyt).2.2.2.2, e])⟩
        · rcases hdp y hyt with d | d
          · exact Or.inl ⟨y, hH1 y _ hyt, Or.inr (by rw [← d, e])⟩
          · rw [e] at d; exact absurd d hqN
    · by_cases hc0 : c = 0#u64
      · subst hc0
        rcases hhd with d | d
        · exact Or.inr ⟨0#u64, h0, by rw [← d, e]⟩
        · rw [e] at d; exact absurd d hqN
      · exact Or.inr ⟨c, hc, by rw [← hA.dbgO c hc hc0, e]⟩
  rcases hl with ⟨hk, hT⟩ | ⟨hk, he⟩ | ⟨hk, hn⟩ | ⟨hk, hr⟩ | ⟨⟨z, hk⟩, hS⟩
  · have hk1 := heap_kind hHH' hq hk
    obtain ⟨e1, e2, e3, e4, -⟩ := hA.tcb q hk1
    refine LiveQ.tcb (hH1 _ _ hk1) ?_
    rcases hT with a | a | a | a | a | a | ⟨c, ⟨z, hz⟩, a⟩
    · exact Or.inl (hA.st q hk1 a)
    · rw [e1] at a; exact Or.inr (Or.inl a)
    · rw [e2] at a; exact Or.inr (Or.inr (Or.inl a))
    · rw [e3] at a; exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · rw [e4] at a; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dbg a))))))
    · cases hc1 : H1 c with
      | none => rw [hS' c z hz hc1] at a; exact absurd a.symm hq0
      | some kc =>
        have hcs : H1 c = some (.sc z) := heap_kind hHH' hc1 hz
        rw [(hA.sc c ⟨z, hcs⟩).2.2.2.1] at a
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, ⟨z, hH1 _ _ hcs⟩, a⟩)))))
  · have hk1 := heap_kind hHH' hq hk
    unfold LawfulStore.epState at he
    rw [hA.ep q (Or.inl hk1)] at he
    exact Or.inr (Or.inl ⟨hH1 _ _ hk1, he⟩)
  · have hk1 := heap_kind hHH' hq hk
    unfold LawfulStore.epState at hn
    obtain ⟨e1, e2⟩ := hA.ntfn q hk1
    rw [hA.ep q (Or.inr hk1), e1, e2] at hn
    exact LiveQ.ntfn (hH1 _ _ hk1) hn
  · have hk1 := heap_kind hHH' hq hk
    rw [(hA.reply q hk1).1] at hr
    exact LiveQ.reply (hH1 _ _ hk1) hr
  · have hk1 := heap_kind hHH' hq hk
    obtain ⟨e1, e2, e3, e4, e5⟩ := hA.sc q ⟨z, hk1⟩
    refine LiveQ.sc ⟨z, hH1 _ _ hk1⟩ ?_
    unfold LiveS LawfulStore.rmax at hS
    rw [e1, e2, e3, e4, e5] at hS
    rcases hS with a | a | a | a | a | ⟨t, ht, a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · cases ht1 : H1 t with
      | none => rw [(hT' t ht ht1).2.2] at a; exact absurd a.symm hq0
      | some kt =>
        have htt : H1 t = some .tcb := heap_kind hHH' ht1 ht
        rw [(hA.tcb t htt).2.2.1] at a
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hH1 _ _ htt, a⟩))))

theorem Heap.omega_mono {H1 : Heap} (hH1 : ∀ q k, H1 q = some k → H q = some k) {b : U64} (hb : b ∈ H1.omega) :
    b ∈ H.omega := by
  obtain ⟨ha, p, k, hp, hk, hin⟩ := hb
  exact ⟨ha, p, k, hH1 p k hp, hk, hin⟩

theorem capw_sub {H1 : Heap} (hH1 : ∀ q k, H1 q = some k → H q = some k) {Sg : Set U64} {b : U64}
    (h : W7.CapW H1.tcbs H1.omega Sg b) : W7.CapW H.tcbs H.omega Sg b := by
  rcases h with ⟨t, ht, K, hK, e⟩ | ⟨hm, hn⟩
  · exact Or.inl ⟨t, hH1 t _ ht, K, hK, e⟩
  · exact Or.inr ⟨Heap.omega_mono hH1 hm, hn⟩

/-- A creation base and its object's words. -/
theorem bj_facts {aligned z : U64} {win j : Nat} (hj : j < win) (hfit : aligned.val + win * 2 ^ z.val ≤ 2 ^ 64) :
    (bjA aligned z j).val = aligned.val + j * 2 ^ z.val ∧
      (bjA aligned z j).val + 2 ^ z.val ≤ aligned.val + win * 2 ^ z.val := by
  have hk : (j + 1) * 2 ^ z.val ≤ win * 2 ^ z.val := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hk
  have h1 : 1 ≤ 2 ^ z.val := Nat.one_le_two_pow
  exact ⟨bjA_val (by omega), by rw [bjA_val (by omega)]; omega⟩

/-- **The creation's arithmetic** (from the decode's checks, `CrtA.of_args`; none for the reset's exit,
`CrtA.none`): the base aligned, inside the source's region, which does not wrap, the type and size bounds, the
destination slots null at the decode's start. -/
structure CrtA (st : machine.Store S) [L : LawfulStore st] (s0 : S) (p sb aligned nt us dest off win : U64) : Prop
    where
  al : aligned.val % 8 = 0
  pa : p.val ≤ aligned.val
  aw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val
  pf : p.val + 2 ^ sb.val ≤ 2 ^ 64
  hn : nt.val < 15
  z4 : 4 ≤ (zA nt.val us).val
  sc : nt.val = 5 → 7 ≤ us.val
  dn0 : ∀ j, j < win.val → capA st s0 (djA dest off j) = .Null

theorem CrtA.of_args {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev reset : Bool}
    {aligned nt us dest off win : U64} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev)
    (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    CrtA st s0 p sb aligned nt us dest off win := by
  obtain ⟨-, hal, -, hA0, hAw, -, -, hpf⟩ := UtArgs.arithA R.ty R.ext R.cap R.utv hU
  obtain ⟨x0, -, -, -, -, val0, ers, -⟩ := id hU
  obtain ⟨hn, -, hval⟩ := untyped.retype_size.okA ers
  have h4 := untyped.retype_size.ge4 ers
  rw [hval] at h4
  exact ⟨hal, le_trans (Nat.le_add_right _ _) hA0, hAw, hpf, hn, h4, untyped.retype_size.sc7 ers,
    UtArgs.hdn R.ty R.ext hU⟩

theorem CrtA.none {s0 : S} {p sb : U64} (hal : p.val % 8 = 0) (hpf : p.val + 2 ^ sb.val ≤ 2 ^ 64) :
    CrtA st s0 p sb p 0#u64 4#u64 0#u64 0#u64 0#u64 :=
  ⟨hal, le_refl _, by simp, hpf, by simp, by simp [zA], fun h => absurd h (by simp),
    fun j hj => absurd hj (by simp)⟩

/-- (gen 77) **The decode's words keep the kept heap's liveness words to the creation's end** (`LiveAgN`) and its debug
links to the creation's start (`live_end`'s and MdbLiveS's `sym_end`'s opening, MdbLiveC's `LiveAgN.uw` twice). -/
theorem uw_agree {Ac : Set U64} {H1 : Heap} {s0 s1 s' : S} {lo hi : Nat} {aligned nt us : U64} {win : Nat}
    (hH : HeapOK H) (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0)
    (hcur : L.mem s0 (stA (L.curW s0)) ≠ sched.TS_INACTIVE) (h0 : 0#u64 ∈ Cs)
    (hH1 : ∀ q k, H1 q = some k → H q = some k)
    (hhole : ∀ q k, H1 q = some k → q.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q.val) (hR : RegionOffNodes st Cs s0 lo hi)
    (hw1 : WritesIn st s0 s1 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨ (lo ≤ b.val ∧ b.val < hi) ∨
      PPW st s0 b))
    (hfr : WritesIn st s1 s' (RFw st H1 H.frame s1 (WKA nt) aligned (zA nt.val us) win))
    (hwh : WKA nt → lo ≤ aligned.val ∧ aligned.val + win * 2 ^ (zA nt.val us).val ≤ hi) :
    LiveAgN st H1 Cs s0 s' ∧ (∀ t ∈ H1.tcbs, L.mem s1 (dpA t) = L.mem s0 (dpA t)) ∧
      L.mem s1 (L.nodeAt s1 0#u64 layout.node.DEBUG_TCBS) = L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) ∧
      (∀ t ∈ H1.tcbs, t ≠ L.curW s0 → L.mem s' (stA t) = L.mem s0 (stA t)) := by
  have hk01 : L.ksb s1 = L.ksb s0 := hw1.1
  have hnw : nwA st s1 = nwA st s0 := nodeAt_of_ksb hk01 _ _
  have hoff : ∀ q k (K : U64), H1 q = some k → K.val < 2 ^ k.bits →
      ¬ (lo ≤ (wa q K).val ∧ (wa q K).val < hi) := fun q k K hq hK ⟨a, b⟩ => by
    have hf := hH.fits q k (hH1 q k hq)
    rw [wadd_val (by omega)] at a b
    rcases hhole q k hq with g | g <;> omega
  -- from the start to the creation: no debug word
  obtain ⟨-, hd1, -⟩ := LiveAgN.uw (dbg := False) hB hcur (fun h => h.elim) hH1 hoff hR
    (hw1.mono fun b hb => by
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
  obtain ⟨hdp1, hhd1⟩ := hd1 id
  -- from the start to the end
  have hwT : WritesIn st s0 s' (UW st H s0 lo hi True) := (hw1.trans hfr).mono fun b hb => by
    rcases hb with (h | h | h) | (h | ⟨hwk, h1, h2⟩ | h | ⟨t, ht, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl (capw_sub hH1 h))
    · exact Or.inr (Or.inl ⟨by have := (hwh hwk).1; omega, by have := (hwh hwk).2; omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨trivial, Or.inl (h.trans hnw)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨trivial, Or.inr ⟨t, hH1 t _ ht, h⟩⟩))
  obtain ⟨hN, -, hsT⟩ := LiveAgN.uw (dbg := True) hB hcur (fun _ => h0) hH1 hoff hR hwT
  exact ⟨hN, hdp1, hhd1 h0, hsT⟩

/-- (gen 77) The new bases are off the kept heap (`live_end`'s and `sym_end`'s). -/
theorem crt_nn {H1 : Heap} {lo hi : Nat} {aligned nt us : U64} {win : Nat}
    (hfitA : aligned.val + win * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hhole : ∀ q k, H1 q = some k → q.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q.val)
    (hwh : WKA nt → lo ≤ aligned.val ∧ aligned.val + win * 2 ^ (zA nt.val us).val ≤ hi) :
    ∀ x, NewT nt aligned (zA nt.val us) win x → H1 x = none := by
  have hbj : ∀ j, j < win → (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ aligned.val + win * 2 ^ (zA nt.val us).val :=
    fun j hj => bj_facts hj hfitA
  rintro x ⟨h1, j, hj, rfl⟩
  cases hx : H1 (bjA aligned (zA nt.val us) j) with
  | none => rfl
  | some k =>
    exfalso
    obtain ⟨hv, hle⟩ := hbj j hj
    obtain ⟨hlo, hhi⟩ := hwh (Or.inl h1)
    have := Nat.one_le_two_pow (n := k.bits)
    have := Nat.one_le_two_pow (n := (zA nt.val us).val)
    rcases hhole _ k hx with g | g <;> omega

/-- (gen 77) **A new object's word in its window reads 0** (RAM, a kind writing nothing; `live_end`'s and
`sym_end`'s). -/
theorem crt_zw {H1 : Heap} {OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {aligned nt us dest off win : U64} (A : CrtA st s0 p sb aligned nt us dest off win)
    (E : CrtE st H1 Sg OS1 s1 s' slot p sb dev aligned nt us dest off win) :
    ∀ j, j < win.val → dev = false → ¬ WKA nt → ∀ K : U64, K.val % 8 = 0 →
      K.val < 2 ^ (zA nt.val us).val → L.mem s' (wa (bjA aligned (zA nt.val us) j) K) = 0#u64 := by
  have hal := A.al
  have hfitA : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by have := A.aw; have := A.pf; omega
  have hbj : ∀ j, j < win.val → (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val :=
    fun j hj => bj_facts hj hfitA
  intro j hj hd hw K hK8 hK
  obtain ⟨hv, hle⟩ := hbj j hj
  have hz3 : 3 ≤ (zA nt.val us).val := by have := A.z4; omega
  have h8 : (bjA aligned (zA nt.val us) j).val % 8 = 0 := (bj_win hj hfitA hal hz3).2.1
  have hw' : (wa (bjA aligned (zA nt.val us) j) K).val = (bjA aligned (zA nt.val us) j).val + K.val :=
    wadd_val (by omega)
  exact E.zero hd hw _ (by show _ % 8 = 0; rw [hw']; omega) (by rw [hw']; omega) (by rw [hw']; omega)

/-- (gen 77) **A new SC's `YIELD_FROM` reads 0** (`live_end`'s and `sym_end`'s). -/
theorem crt_sc0 {H1 H' : Heap} {OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {aligned nt us dest off win : U64} (A : CrtA st s0 p sb aligned nt us dest off win)
    (E : CrtE st H1 Sg OS1 s1 s' slot p sb dev aligned nt us dest off win)
    (hEx : ∀ q k, H' q = some k → H1 q = some k ∨
      (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)) :
    ∀ c z, H' c = some (.sc z) → H1 c = none → L.mem s' (scYieldFromA c) = 0#u64 := by
  have zw := crt_zw A E
  have hsc := A.sc
  intro c z hc hc1
  rcases hEx c _ hc with h | ⟨hd, j, hj, rfl, hk⟩
  · rw [hc1] at h; cases h
  · obtain ⟨h5, -⟩ := newKind_sc hk
    have hz : (zA nt.val us).val = us.val := by rw [h5]; simp [zA]
    have h128 : 128 ≤ 2 ^ (zA nt.val us).val := by
      rw [hz]; exact le_trans (by norm_num : (128 : Nat) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (hsc h5))
    exact zw j hj hd (by unfold WKA; omega) layout.sc.YIELD_FROM (by simp [layout.sc.YIELD_FROM])
      (lt_of_lt_of_le (by simp [layout.sc.YIELD_FROM]) h128)

set_option maxHeartbeats 4000000 in
/-- **`LiveNamed ∧ ValidReplies ∧ A64Layout` at the creation's end** (module docstring). -/
theorem live_end {H1 H' : Heap} {OS1 : Set U64} {ia ie lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {aligned nt us dest off win : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev)
    (LN : LiveNamed st H Cs OS ia ie s0) (VR : ValidReplies st H s0) (LY : A64Layout st H OS ia ie s0)
    (A : CrtA st s0 p sb aligned nt us dest off win)
    (hH1 : ∀ q k, H1 q = some k → H q = some k)
    (hhole : ∀ q k, H1 q = some k → q.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q.val)
    (hR : RegionOffNodes st Cs s0 lo hi) (hRT : RTgt st H1 s0)
    (hOS : ∀ x ∈ OS1, x ∈ OS) (hnn : ∀ x ∈ OS, capA st s0 x ≠ .Null → x ∈ OS1) (hsrc : slot ∈ OS1)
    (hw1 : WritesIn st s0 s1 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨ (lo ≤ b.val ∧ b.val < hi) ∨
      PPW st s0 b))
    (hk1 : ∀ y ∈ OS1, y ≠ slot → capA st s1 y = capA st s0 y)
    (hdO : ∀ j, j < win.val → djA dest off j ∈ OS1)
    (E : CrtE st H1 H.frame OS1 s1 s' slot p sb dev aligned nt us dest off win)
    (hwh : WKA nt → lo ≤ aligned.val ∧ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ hi)
    (hHH' : ∀ q k, H1 q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H1 q = some k ∨
      (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hBT : ∀ t ∈ H.tcbs, L.mem s0 (stA t) = sched.TS_BLOCKED_ON_REPLY → t ∈ H1.tcbs)
    (hIT : L.idleW s0 ∈ H1.tcbs) :
    LiveNamed st H' Cs OS1 ia ie s' ∧ ValidReplies st H' s' ∧ A64Layout st H' OS1 ia ie s' := by
  obtain ⟨Ac, hB⟩ := R.bxi
  have hcur := runnable_ne_inactive R.run
  have h0 := R.core0
  have hH := R.heap
  have hc0 := R.cap
  have hal := A.al
  have hAw := A.aw
  have hpf := A.pf
  have hdn0 := A.dn0
  have hsc := A.sc
  have hpA := A.pa
  have hfitA : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
  have hk1' : L.ksb s' = L.ksb s1 := E.fr.1
  obtain ⟨hN, hdp1, hhd1, hsT⟩ := uw_agree hH hB hcur h0 hH1 hhole hR hw1 E.fr hwh
  have hRI := hB.2.2.1.2.1
  have hBK : BorK st H.tcbs s0 s' := fun t ht e => by
    have hc : t ≠ L.curW s0 := fun h => by subst h; exact runnable_ne_reply R.run e
    rw [hsT t (hBT t ht e) hc]; exact e
  obtain ⟨D1, D2, D3⟩ := E.dbg
  -- the new objects
  have hbj : ∀ j, j < win.val → (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val :=
    fun j hj => bj_facts hj hfitA
  have hNn := crt_nn hfitA hhole hwh
  -- a new object's word in its window reads 0 (RAM, a kind writing nothing)
  have zw := crt_zw A E
  have hhd : L.mem s' (L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS) =
      L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) ∨
      NewT nt aligned (zA nt.val us) win.val (L.mem s' (L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS)) := by
    have e1 : L.nodeAt s' 0#u64 layout.node.DEBUG_TCBS = nwA st s1 := nodeAt_of_ksb hk1' _ _
    rw [e1]
    rcases D1 with d | d
    · left; rw [d]; exact hhd1
    · exact Or.inr d
  have hT' : ∀ t, H' t = some .tcb → H1 t = none →
      (L.mem s' (dnA t) = L.mem s0 (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS) ∨
        NewT nt aligned (zA nt.val us) win.val (L.mem s' (dnA t))) ∧
      (L.mem s' (dpA t) = 0#u64 ∨ NewT nt aligned (zA nt.val us) win.val (L.mem s' (dpA t))) ∧
      L.mem s' (yieldA t) = 0#u64 := by
    intro t ht ht1
    rcases hEx t _ ht with h | ⟨-, j, hj, rfl, hk⟩
    · rw [ht1] at h; cases h
    · obtain ⟨d1, d2, d3⟩ := D3 j hj ((newKind_kind hk).1 rfl)
      refine ⟨?_, d2, d3⟩
      rcases d1 with d | d
      · left; rw [d]; exact hhd1
      · exact Or.inr d
  have hS' := crt_sc0 A E hEx
  have hdp' : ∀ y, H1 y = some .tcb → L.mem s' (dpA y) = L.mem s0 (dpA y) ∨
      NewT nt aligned (zA nt.val us) win.val (L.mem s' (dpA y)) := fun y hy => by
    rcases D2 y hy with d | d
    · left; rw [d]; exact hdp1 y hy
    · exact Or.inr d
  -- the slots
  have hut : isUtA (capA st s0 slot) = true := by rw [hc0]; rfl
  refine ⟨fun q k hq hl hia => ?_, VR.tr (Ks := H1.scs) (Kr := H1.replies)
    ⟨fun c hc => by obtain ⟨z, hz⟩ := hc; exact ⟨z, hH1 _ _ hz⟩, fun r hr => hH1 _ _ hr, fun c hc => ?_,
      fun r hr => ?_, fun c hc => (hN.sc c hc).2.1, fun r hr => (hN.reply r hr).2.1,
      fun r hr => (hN.reply r hr).2.2, hRT.1, hRT.2.1, hRT.2.2,
      fun r hr _ hb => hb.keep hRI.toReplyInv0 (hH1 _ _ hr) (hN.reply _ hr).1 hBK⟩, ?_⟩
  · -- `LiveNamed`
    rcases hEx q k hq with h1q | ⟨-, j, hj, rfl, hk⟩
    · have hq0 : q ≠ 0#u64 := ne0_of_heap LY.h0 (hH1 q k h1q)
      obtain ⟨x, hx, hnx⟩ := LN q k (hH1 q k h1q)
        (LiveQ.grow hN hH1 hHH' hNn hT' hS' hdp' hhd h0 h1q hq0 hl) hia
      have hx0 : capA st s0 x ≠ .Null := fun e => RngKeyA.not_null (e ▸ hnx.1)
      have hx1 := hnn x hx hx0
      have hxs : x ≠ slot := fun e => by
        have := hnx.1.2.1; rw [e, hut] at this; cases this
      have hxd : ∀ j, j < win.val → x ≠ djA dest off j := fun j hj e => hx0 (by rw [e]; exact hdn0 j hj)
      refine ⟨x, hx1, ?_⟩
      rw [E.keep x hx1 hxs hxd, hk1 x hx1 hxs]
      exact hnx
    · refine ⟨djA dest off j, hdO j hj, ?_⟩
      rw [E.new j hj]
      obtain ⟨k1, k2, k3, k6, k5⟩ := newKind_kind hk
      refine NamesA.newCap ?_ ⟨k1, k2, k3, k6, k5⟩
      rcases LiveQ.kind hl hq with e | e | e | e | ⟨z, e⟩
      · exact Or.inl (k1 e)
      · exact Or.inr (Or.inl (k2 e))
      · exact Or.inr (Or.inr (Or.inl (k3 e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (k6 e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (k5 z e))))
  · -- `ValidReplies` (gen 82, `ValidReplies.tr`): an SC of the grown heap is kept or new (`REPLY` null)
    obtain ⟨z, hz⟩ := hc
    rcases hEx c _ hz with h1c | ⟨hd, j, hj, rfl, hk⟩
    · exact Or.inl ⟨z, h1c⟩
    · right
      obtain ⟨h5, -⟩ := newKind_sc hk
      have hz' : (zA nt.val us).val = us.val := by rw [h5]; simp [zA]
      have h128 : 128 ≤ 2 ^ (zA nt.val us).val := by
        rw [hz']; exact le_trans (by norm_num : (128 : Nat) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (hsc h5))
      exact zw j hj hd (by unfold WKA; omega) layout.sc.REPLY (by simp [layout.sc.REPLY])
        (lt_of_lt_of_le (by simp [layout.sc.REPLY]) h128)
  · -- a reply of the grown heap is kept or new (`NEXT` / `PREV` null)
    rcases hEx r _ hr with h1r | ⟨hd, j, hj, rfl, hk⟩
    · exact Or.inl h1r
    · right
      have h6 := (newKind_kind hk).2.2.2.1 rfl
      have hz' : (zA nt.val us).val = 5 := by rw [h6]; simp [zA]
      refine ⟨?_, ?_⟩
      · have hzw := zw j hj hd (by unfold WKA; omega) layout.reply.NEXT (by simp [layout.reply.NEXT])
          (by rw [hz']; simp [layout.reply.NEXT])
        unfold rNextA
        rw [hzw]
        rfl
      · have hzw := zw j hj hd (by unfold WKA; omega) layout.reply.PREV (by simp [layout.reply.PREV])
          (by rw [hz']; simp [layout.reply.PREV])
        unfold rPrevA
        rw [hzw]
        rfl
  · -- `A64Layout`
    have utS : ∀ u ∈ OS1, ∀ p' b' i', capA st s' u = .Untyped p' b' i' false →
        (∃ u0 ∈ OS, ∃ i0, capA st s0 u0 = .Untyped p' b' i0 false) ∨
        (p.val ≤ p'.val ∧ p'.val + 2 ^ b'.val ≤ p.val + 2 ^ sb.val ∧ dev = false) := by
      intro u hu p' b' i' hcu
      by_cases hus' : u = slot
      · subst hus'
        obtain ⟨nfi, e⟩ := E.src
        rw [e] at hcu
        injection hcu with a1 a2 a3 a4
        subst a1 a2 a4
        exact Or.inl ⟨u, hOS u hu, fi, hc0⟩
      · by_cases hud : ∃ j, j < win.val ∧ u = djA dest off j
        · obtain ⟨j, hj, rfl⟩ := hud
          rw [E.new j hj] at hcu
          obtain ⟨n0, a1, a2, a4⟩ := newCapA_utE hcu
          obtain ⟨hv, hle⟩ := hbj j hj
          have hz0 : (zA nt.val us).val = us.val := by rw [n0]; simp [zA]
          rw [hz0] at hv hle hAw
          subst a1 a2
          exact Or.inr ⟨by omega, by omega, a4.symm⟩
        · simp only [not_exists, not_and] at hud
          rw [E.keep u hu hus' (fun j hj e => hud j hj e), hk1 u hu hus'] at hcu
          exact Or.inl ⟨u, hOS u hu, i', hcu⟩
    have hp0 : dev = false → 0 < p.val := fun hd => by
      subst hd; exact LY.ut0 slot (hOS _ hsrc) p sb fi hc0
    refine ⟨?_, by rw [hN.ksb]; exact LY.ksw, by rw [hN.idle]; exact LY.idleIn,
      by rw [hN.idle, (hN.tcb _ hIT).1]; exact LY.idleScIn, fun u hu p' b' i' hcu => ?_,
      fun u hu p' b' i' hcu => ?_, fun o ho y hy => by rw [hN.ksb]; exact LY.kslo o ho y (hOS y hy)⟩
    · cases h : H' 0#u64 with
      | none => rfl
      | some k =>
        exfalso
        rcases hEx _ _ h with h1 | ⟨hd, j, hj, e, -⟩
        · have := hH1 _ _ h1; rw [LY.h0] at this; cases this
        · have h1 := (hbj j hj).1
          rw [← e, show (0#u64 : U64).val = 0 from rfl] at h1
          have := hp0 hd
          omega
    · rcases utS u hu p' b' i' hcu with ⟨u0, hu0, i0, h⟩ | ⟨a1, a2, hd⟩
      · exact LY.idleOff u0 hu0 p' b' i0 h
      · subst hd
        rcases LY.idleOff slot (hOS _ hsrc) p sb fi hc0 with g | g
        · left; omega
        · right; omega
    · rcases utS u hu p' b' i' hcu with ⟨u0, hu0, i0, h⟩ | ⟨a1, -, hd⟩
      · exact LY.ut0 u0 hu0 p' b' i0 h
      · have := hp0 hd; omega

/-- (gen 77) **The creation's end facts** (`live_end`'s premises as one record, with `DbgX` and `KTgt`): from the
decode's start `s0` over `H` / `OS`, the kept heap `H1` / slots `OS1` at the creation's start `s1`, the grown heap
`H'` at its end `s'`, the hole `[lo, hi)`. -/
structure UtEnd (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s0 : S) (slot p sb : U64)
    (dev : Bool) (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64) :
    Prop where
  A : CrtA st s0 p sb aligned nt us dest off win
  sub : ∀ q k, H1 q = some k → H q = some k
  hole : ∀ q k, H1 q = some k → q.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q.val
  reg : RegionOffNodes st Cs s0 lo hi
  rt : RTgt st H1 s0
  kt : KTgt st H1 Cs s0
  os : ∀ x ∈ OS1, x ∈ OS
  nn : ∀ x ∈ OS, capA st s0 x ≠ .Null → x ∈ OS1
  src : slot ∈ OS1
  w1 : WritesIn st s0 s1 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨ (lo ≤ b.val ∧ b.val < hi) ∨ PPW st s0 b)
  k1 : ∀ y ∈ OS1, y ≠ slot → capA st s1 y = capA st s0 y
  dO : ∀ j, j < win.val → djA dest off j ∈ OS1
  E : CrtE st H1 H.frame OS1 s1 s' slot p sb dev aligned nt us dest off win
  X : DbgX st H1 s1 nt aligned (zA nt.val us) s' win.val
  wh : WKA nt → lo ≤ aligned.val ∧ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ hi
  grow : ∀ q k, H1 q = some k → H' q = some k
  ex : ∀ q k, H' q = some k → H1 q = some k ∨
    (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
  /-- (gen 99) The destination slots are slots of a CNode cap held at the decode's start (`SlotCov`). -/
  dcv : ∀ j, j < win.val → SlotCov st OS s0 (djA dest off j)
  /-- (gen 99) A new CNode is a RAM retype's `other` object of the radix's size. -/
  newo : ∀ j, j < win.val → nt.val = 4 → dev = false ∧ H' (bjA aligned (zA nt.val us) j) = some (.other (us.val + 5))
  /-- (gen 99) The kept slots lie off the hole. -/
  off : ∀ x ∈ OS1, ¬ (lo ≤ x.val ∧ x.val < hi)
  /-- (gen 99) A kept slot's `CnOP` survives the kept heap (the reset's drop, MdbBufH's `CnOP.reset`). -/
  kp : ∀ x ∈ OS1, x ≠ slot → CnOP H (capA st s0 x) → CnOP H1 (capA st s0 x)
  /-- (gen 101) The idle thread is a TCB of the kept heap (a reset drops dead objects only, `DeadQ`). -/
  idl : L.idleW s0 ∈ H1.tcbs
  /-- (gen 137, Architect ruling R3 of 03:36Z) **Every new object is in the grown heap** at its kind (a RAM retype;
  `newo` is its CNode case). -/
  hn : dev = false → ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k
  /-- (gen 138, Architect ruling R2 of 03:36Z) A RAM creation's window lies in the hole. -/
  whR : dev = false → lo ≤ aligned.val ∧ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ hi
  /-- (gen 138, R2) With a nonempty window, the live frames at the creation's start are kept-heap objects (`CrtP.fr`). -/
  fr1 : 0 < win.val → FrameOK st H1 OS1 s1
  /-- (gen 139, item 3) The kept slots are placed over the kept heap at the creation's start (`CrtP.os`; the reset's
  preempted exit: `OSOK.dropR`). -/
  os1 : OSOK H1.tcbs H1.omega H.frame OS1
  /-- (gen 139, item 3) The kept heap is well formed (`CrtP.heap`; the reset's preempted exit: `HeapOK.drop`). -/
  hp1 : HeapOK H1
  /-- (gen 140, Architect ruling of 05:38Z) **Every decode slot off the hole is kept** (null or not: `nn` covers
  non-null slots only). `OS1 = OS` without a RAM reset; `OffR` at the RAM reset and its preempted exit. -/
  kin : ∀ x ∈ OS, (x.val + 32 ≤ lo ∨ hi ≤ x.val) → x ∈ OS1

/-- (gen 142) **The creation's end facts for `BlkOK`** (beside `UtEnd`, for MdbRtBlk's `UtEnd.blk`): `BlkOK` over the
kept heap's sets at the creation's start (after the restart, `UtDecP.blk2`; after a RAM reset, QueueReset's
`resetP1Step_holds`; after a device reset, its cap write), and a RAM `Tcb` creation's window words zero or
`TcbInitK` words of the new TCBs (`WinT`, `untyped.retype.liveRW`). -/
structure UtEndB (st : machine.Store S) [L : LawfulStore st] (Cs : Set U64) (H1 : Heap) (s1 s' : S) (dev : Bool)
    (aligned nt us win : U64) : Prop where
  blk : ∃ Ac, BlkOK st H1.tcbs Cs H1.omega H1 H1.frame H1.replies H1.scs H1.ntfns H1.scBits Ac s1
  wt : dev = false → nt.val = 1 → WinT st s' aligned (zA nt.val us) win.val

/-- (gen 77) `live_end` over `UtEnd`, with a further invariant `I` from the same record. -/
theorem UtEnd.live {H1 H' : Heap} {OS1 : Set U64} {ia ie lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev)
    (LN : LiveNamed st H Cs OS ia ie s0) (VR : ValidReplies st H s0) (LY : A64Layout st H OS ia ie s0)
    {I : Heap → Set U64 → S → Prop}
    (hI : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → I H' OS1 s')
    (hBT : ∀ t ∈ H.tcbs, L.mem s0 (stA t) = sched.TS_BLOCKED_ON_REPLY → t ∈ H1.tcbs)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    (LiveNamed st H' Cs OS1 ia ie s' ∧ ValidReplies st H' s' ∧ A64Layout st H' OS1 ia ie s') ∧ I H' OS1 s' :=
  ⟨live_end R LN VR LY U.A U.sub U.hole U.reg U.rt U.os U.nn U.src U.w1 U.k1 U.dO U.E U.wh U.grow U.ex hBT U.idl,
    hI U⟩

/-! ## The untyped decode -/

/-! ## (gen 99) `BufInv` at the creation's end -/

theorem CnOP.of_not {H0 : Heap} {c : capability.Cap} (h1 : ∀ p r g b, c ≠ .CNode p r g b)
    (h2 : ∀ p t n, c ≠ .Zombie p t n) : CnOP H0 c :=
  ⟨fun p r g b e => absurd e (h1 p r g b), fun p t n e => absurd e (h2 p t n)⟩

/-- `CnOP` along a heap that grows. -/
theorem CnOP.grow {H1 H' : Heap} (hg : ∀ q k, H1 q = some k → H' q = some k) {c : capability.Cap}
    (h : CnOP H1 c) : CnOP H' c := by
  refine ⟨fun p r g b e => hg _ _ (h.1 p r g b e), fun p t n e => ?_⟩
  rcases h.2 p t n e with ⟨ha, q, k, hq, hk, hin⟩ | ht
  · exact Or.inl ⟨ha, q, k, hg q k hq, hk, hin⟩
  · exact Or.inr (hg _ _ ht)

theorem newCapA_cnode {n : Nat} (hn : n < 15) {base us p r g b : U64} {dev : Bool}
    (h : newCapA n base us dev = .CNode p r g b) : n = 4 ∧ p = base ∧ r = us := by
  interval_cases n <;> simp [newCapA] at h ⊢
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨h1.symm, h2.symm⟩

theorem newCapA_zombie {n : Nat} (hn : n < 15) {base us p t m : U64} {dev : Bool} :
    newCapA n base us dev ≠ .Zombie p t m := by
  interval_cases n <;> simp [newCapA]

/-- **The slots of `OS` lie off a hole of the heap** (every `OS` slot word lies in a heap object: a TCB's low words
or an `Ω` word). -/
theorem OSOK.off_hole (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {lo hi : Nat}
    (hole : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ lo ∨ hi ≤ q.val) :
    ∀ x ∈ OS, ¬ (lo ≤ x.val ∧ x.val < hi) := by
  intro x hx hin
  rcases hO.cw0 hx with ⟨t, ht, K, hK, e⟩ | ⟨⟨-, q, k, hq, -, h1, h2⟩, -⟩
  · have ht' : H t = some .tcb := ht
    have hf := hH.fits t _ ht'
    have hh := hole t _ ht'
    have h4 : (2 : Nat) ^ HKind.tcb.bits = 4096 := rfl
    rw [h4] at hf hh
    have ev : x.val = t.val + K.val := by
      rw [e]; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    omega
  · have := hole q k hq; omega

/-- **The destination slots are `SlotCov`** (`retype_dest.cnode`: the window's slots of the held node cap). -/
theorem UtArgs.dcv {Sg Rp Nt : Set U64} {s0 : S} (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {slot p sb fi : U64} {dev reset : Bool} {aligned nt us dest off win : U64}
    (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    ∀ j, j < win.val → SlotCov st OS s0 (djA dest off j) := by
  obtain ⟨x, hxm, hx0, idx, dep, val, -, -, erd, -⟩ := id hU
  have h := untyped.retype_dest.cnode (idx := idx) (dep := dep) (off := off) (win := win) hT (hext x hxm hx0)
  rw [erd, WP.spec_ok] at h
  obtain ⟨y, hy, rd, g, b, hc, hle⟩ := h dest rfl
  intro j hj
  have hr : rd.val < 64 := (RootOK.of_slot hT hy (by rw [capA_eq, hc])).2 dest rd g b rfl
  have h63 : 2 ^ rd.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hjv : (⟨BitVec.ofNat 64 j⟩ : U64).val = j := by
    show (BitVec.ofNat 64 j).toNat = j
    simp only [BitVec.toNat_ofNat]; omega
  have hi : (wa off ⟨BitVec.ofNat 64 j⟩).val < 2 ^ (rd.val % 64) := by
    rw [wa_val, hjv, Nat.mod_eq_of_lt (show off.val + j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hr]; omega
  exact ⟨y, hy, dest, rd, g, b, hc, _, hi, rfl⟩

/-- (gen 102) **A device retype makes only frames / untypeds** (`UtArgs`' device clause): type numbers 9, 10, 7
(`ArmSmallPage` / `ArmLargePage` / `ArmHugePage`) or 0 (`Untyped`). -/
theorem UtArgs.devK {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {reset : Bool}
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi true reset aligned nt us dest off win) :
    nt.val = 9 ∨ nt.val = 10 ∨ nt.val = 7 ∨ nt.val = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ := id hU
  rcases hd rfl with h | h
  · unfold objects.is_frame_type at h
    split_ifs at h with h1 h2
    · subst h1; left; simp [fl4_abi.consts.object.ArmSmallPage]
    · subst h2; right; left; simp [fl4_abi.consts.object.ArmLargePage]
    · have e := okinj h
      simp only [decide_eq_true_eq] at e
      subst e; right; right; left; simp [fl4_abi.consts.object.ArmHugePage]
  · subst h; right; right; right; simp [fl4_abi.consts.object.Untyped]

/-- **A CNode retype is a RAM retype** (`UtArgs`' device clause: a device untyped makes only frames / untypeds;
(gen 102) `devK`). -/
theorem UtArgs.nt4 {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev reset : Bool}
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (h4 : nt.val = 4) : dev = false := by
  cases dev
  · rfl
  · exfalso
    rcases UtArgs.devK hU with h | h | h | h <;> omega

/-- (gen 102) **A device retype makes no TCB and no SC** (`devK`). -/
theorem UtArgs.devTS {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev reset : Bool}
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    dev = true → nt.val ≠ 1 ∧ nt.val ≠ 5 := by
  rintro rfl
  rcases UtArgs.devK hU with h | h | h | h <;> omega

/-- (gen 103) **An SC retype is a RAM retype** (`devTS`). -/
theorem UtArgs.dev5 {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev reset : Bool}
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (h5 : nt.val = 5) : dev = false := by
  cases dev
  · rfl
  · exact absurd h5 (UtArgs.devTS hU rfl).2

/-- (gen 111) **A kept slot is off a new TCB's words**: a TCB of the grown heap is an old one or lies in the hole. -/
theorem UtEnd.tcbOff {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) {t : U64}
    (ht : t ∈ H'.tcbs) : t ∈ H.tcbs ∨ ∀ x ∈ OS1, ∀ k : Nat, k < 4096 → x.val ≠ (t.val + k) % 2 ^ 64 := by
  rcases U.ex t .tcb (show H' t = some .tcb from ht) with h1 | ⟨-, j, hj, rfl, hk⟩
  · exact Or.inl (U.sub t _ h1)
  · right
    intro x hx k hk4 ev
    have hn1 : nt.val = 1 := (newKind_kind hk).1 rfl
    have hz : zA nt.val us = 12#u64 := by rw [hn1]; simp [zA]
    obtain ⟨hlo, hhi⟩ := U.wh (Or.inl hn1)
    have haw := U.A.aw
    have hpf := U.A.pf
    rw [hz] at hhi haw
    have h12 : (2 : Nat) ^ (12#u64 : U64).val = 4096 := by simp
    rw [h12] at hhi haw
    have hjw : j * 4096 + 4096 ≤ win.val * 4096 := by
      have : j + 1 ≤ win.val := hj
      calc j * 4096 + 4096 = (j + 1) * 4096 := by ring
        _ ≤ win.val * 4096 := Nat.mul_le_mul_right _ this
    have hbv := bjA_val (base := aligned) (z := 12#u64) (j := j) (by rw [h12]; omega)
    rw [h12] at hbv
    rw [hz, hbv] at ev
    exact U.off x hx ⟨by omega, by omega⟩

/-- **An IPC-buffer slot of the grown heap among the kept slots is an old one** (new TCBs lie in the hole). -/
theorem UtEnd.bufS {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) {x : U64}
    (hx : x ∈ OS1) (hb : x ∈ BufS H'.tcbs) : x ∈ BufS H.tcbs := by
  obtain ⟨t, ht, e⟩ := hb
  rcases U.tcbOff ht with h | h
  · exact ⟨t, h, e⟩
  · exact (h x hx 64 (by norm_num) (by rw [← e, sbWordA_eq, wa_val]; rfl)).elim

set_option maxHeartbeats 1000000 in
/-- **`BufInv` at the creation's end** (module docstring, gen 99): the source keeps an untyped (off `BufS` by the start's
`BufHold`), the destinations hold new caps (a new CNode an `other` object, `UtEnd.newo`; the slots off `BufS`,
`UtEnd.dcv` and the start's `CnOmega`), the other kept slots their start caps (`CnOP` over the kept heap, `kp`, then
the grown one); an IPC-buffer slot of the grown heap among them is an old one (`UtEnd.bufS`). -/
theorem UtEnd.buf {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb i0 : U64} {dev : Bool}
    {aligned nt us dest off win : U64} (hH : HeapOK H) (B0 : BufInv st H OS s0)
    (hcs : capA st s0 slot = .Untyped p sb i0 dev)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    BufInv st H' OS1 s' := by
  have hsB : slot ∉ BufS H.tcbs := (B0 slot (U.os _ U.src)).notBuf (by rw [hcs]; exact bufCap_ut)
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]
    exact ⟨CnOP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h), fun hb => absurd (U.bufS hx hb) hsB⟩
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    refine ⟨⟨fun q r g b hc => ?_, fun q t n hc => absurd hc (newCapA_zombie U.A.hn)⟩, fun hb => absurd (U.bufS hx hb) ?_⟩
    · obtain ⟨h4, rfl, rfl⟩ := newCapA_cnode U.A.hn hc
      exact (U.newo j hj h4).2
    · obtain ⟨z, hz, q, r, g, b, hcz, i, hi, e⟩ := U.dcv j hj
      rw [e]; exact CnOP.slot_notBufS hH (by rw [← hcz]; exact (B0 z hz).1) hi
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    have hb0 := B0 x (U.os x hx)
    exact ⟨CnOP.grow U.grow (U.kp x hx hxs hb0.1), fun hb => hb0.2 (U.bufS hx hb)⟩

/-- (gen 111) **A `SLOT_EPT` slot of the grown heap among the kept slots is an old one** (`UtEnd.bufS` at slot 5). -/
theorem UtEnd.eptS {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) {x : U64}
    (hx : x ∈ OS1) (hb : x ∈ EptS H'.tcbs) : x ∈ EptS H.tcbs := by
  obtain ⟨t, ht, e⟩ := hb
  rcases U.tcbOff ht with h | h
  · exact ⟨t, h, e⟩
  · exact (h x hx 160 (by norm_num) (by rw [← e, slotIdx_valm t 5#u64 (by simp)]; rfl)).elim

/-- (gen 111) **MdbEptS's `EptSlot` at the creation's end**: the source holds an untyped (off `EptS` by the start's
`EptSlot`), the destinations are CNode slots (`UtEnd.dcv`, off `EptS` by `CnOP.slot_notEptS`), the other kept slots
keep their caps; a `SLOT_EPT` slot of the grown heap among them is an old one (`UtEnd.eptS`). -/
theorem UtEnd.ept {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb i0 : U64} {dev : Bool}
    {aligned nt us dest off win : U64} (hH : HeapOK H) (B0 : BufInv st H OS s0) (E0 : EptSlot st H OS s0)
    (hcs : capA st s0 slot = .Untyped p sb i0 dev)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    EptSlot st H' OS1 s' := by
  intro x hx hE
  have hE0 := U.eptS hx hE
  by_cases hxs : x = slot
  · rw [hxs] at hE0
    exact absurd hE0 (E0.notE (U.os _ U.src) (by rw [hcs]; exact eptCap_ut))
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    obtain ⟨z, hz, q, r, g, b, hcz, i, hi, e⟩ := U.dcv j hj
    rw [e] at hE0
    exact absurd hE0 (CnOP.slot_notEptS hH (by rw [← hcz]; exact (B0 z hz).1) hi)
  · rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    exact E0 x (U.os x hx) hE0

/-- (gen 112) **A kept TCB's `IPC_BUFFER` word across a `UW` step** (`LiveAgN.uw`'s field frame at offset 3512). -/
theorem ib_uw {Ac : Set U64} {H1 : Heap} {s0 s' : S} {lo hi : Nat} {dbg : Prop}
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0) (h0 : dbg → 0#u64 ∈ Cs)
    (hH1 : ∀ q k, H1 q = some k → H q = some k)
    (hoff : ∀ q k (K : U64), H1 q = some k → K.val < 2 ^ k.bits → ¬ (lo ≤ (wa q K).val ∧ (wa q K).val < hi))
    (hw : WritesIn st s0 s' (UW st H s0 lo hi dbg)) : IbK st H1.tcbs s0 s' := by
  have hBk := hB.blk
  obtain ⟨-, wΩ, -⟩ := ks_work_units hBk
  obtain ⟨⟨Q, R, hQ⟩, -, -, -, -⟩ := hB
  have hT := hQ.tcbs
  have hcT : L.curW s0 ∈ H.tcbs := hQ.curT
  intro y hy1
  have hy : y ∈ H.tcbs := hH1 y _ hy1
  refine hw.mem_eq (field_aligned (hT y hy) (by simp) (by simp)) fun hb => ?_
  rcases hb with ((hl | ⟨hm, -⟩) | e | e) | hl | (e | e | e) | ⟨hdb, e | ⟨t, ht, e⟩⟩
  · exact tlow_ne_field hT hy (K := 3512#u64) (by simp) (by simp) hl rfl
  · exact ib_out hQ hy (hQ.omega _ hm) rfl
  · rw [stA_eq] at e; exact ib_ne_fld hQ hy hcT (by simp) (by simp) e
  · exact ib_ne_node hQ hy hQ.cur (by rw [act_val]; omega) e
  · exact hoff y .tcb 3512#u64 hy1 (by simp [HKind.bits]) hl
  · exact ib_out hQ hy (hQ.omega _ wΩ) e
  · unfold LawfulStore.nodeA at e
    exact ib_ne_node hQ hy hQ.cur (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) e
  · unfold LawfulStore.nodeA at e
    exact ib_ne_node hQ hy hQ.cur (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED]) e
  · exact ib_ne_node hQ hy (h0 hdb) (c := 0#u64) (o := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega) e
  · exact ib_ne_fld hQ hy ht (K := 3584#u64) (by simp) (by simp) e

/-- (gen 112) **MdbIpcAl's `IpcAl` at the creation's end**: a kept TCB's word by `ib_uw` (the start's `IpcAl`), a new
TCB's word 0 (`DbgX`'s last clause, from the zero window). -/
theorem UtEnd.ipc {Ac : Set U64} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64}
    {dev : Bool} {aligned nt us dest off win : U64} (hH : HeapOK H)
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0) (h0 : 0#u64 ∈ Cs)
    (I0 : IpcAl st H s0)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    IpcAl st H' s' := by
  have hnw : nwA st s1 = nwA st s0 := nodeAt_of_ksb U.w1.1 _ _
  have hoff : ∀ q k (K : U64), H1 q = some k → K.val < 2 ^ k.bits →
      ¬ (lo ≤ (wa q K).val ∧ (wa q K).val < hi) := fun q k K hq hK ⟨a, b⟩ => by
    have hf := hH.fits q k (U.sub q k hq)
    rw [wadd_val (by omega)] at a b
    rcases U.hole q k hq with g | g <;> omega
  have hwT : WritesIn st s0 s' (UW st H s0 lo hi True) := (U.w1.trans U.E.fr).mono fun b hb => by
    rcases hb with (h | h | h) | (h | ⟨hwk, h1, h2⟩ | h | ⟨t, ht, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl (capw_sub U.sub h))
    · exact Or.inr (Or.inl ⟨by have := (U.wh hwk).1; omega, by have := (U.wh hwk).2; omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨trivial, Or.inl (h.trans hnw)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨trivial, Or.inr ⟨t, U.sub t _ ht, h⟩⟩))
  have K := ib_uw hB (fun _ => h0) U.sub hoff hwT
  intro t ht
  rcases U.ex t .tcb ht with h1 | ⟨-, j, hj, rfl, hk⟩
  · rw [K t h1]; exact I0 t (U.sub t _ h1)
  · have hn1 : nt.val = 1 := (newKind_kind hk).1 rfl
    rw [show ibWordA (bjA aligned (zA nt.val us) j) = wa (bjA aligned (zA nt.val us) j) 3512#u64 from rfl,
      (U.X.2.2 j hj hn1).2.2.2.2.1]
    simp

set_option maxHeartbeats 1000000 in
/-- (gen 102) **MdbIdP's `IdP` at the creation's end** (Architect ruling of 2026-11-29 04:12Z, item 2): the idle word
and its `SC` field kept (`uw_agree`'s `LiveAgN`, the idle thread a kept TCB `UtEnd.idl`); the source keeps an untyped;
a new `Thread` / `SchedContext` cap is a RAM retype's (`hdv`, from `UtArgs.devTS`) and names an object of the source
region, off the idle area by `A64Layout.idleOff`, while the idle thread and its SC lie in it (`idleIn` / `idleScIn`);
other new caps are no `Thread` / `SchedContext` / `IoPort` (`newCapA_idP`); the other kept slots keep their caps. -/
theorem UtEnd.ci {H1 H' : Heap} {OS1 : Set U64} {ia ie lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev) (LY : A64Layout st H OS ia ie s0)
    (C0 : CapInv st (IdP (L.idleW s0) (L.mem s0 (scA (L.idleW s0)))) OS s0)
    (hdv : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 5)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    CapInv st (IdP (L.idleW s') (L.mem s' (scA (L.idleW s')))) OS1 s' := by
  obtain ⟨Ac, hB⟩ := R.bxi
  obtain ⟨hN, -, -, -⟩ := uw_agree R.heap hB (runnable_ne_inactive R.run) R.core0 U.sub U.hole U.reg U.w1 U.E.fr U.wh
  rw [hN.idle, (hN.tcb _ U.idl).1]
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]; exact IdP.ut _ _ _ _ _ _
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    have hoff : (nt.val = 1 ∨ nt.val = 5) →
        (bjA aligned (zA nt.val us) j).val < ia ∨ ie ≤ (bjA aligned (zA nt.val us) j).val := by
      intro h15
      have hd : dev = false := by
        cases dev
        · rfl
        · exact absurd h15 (fun h => h.elim (hdv rfl).1 (hdv rfl).2)
      subst hd
      have ho := LY.idleOff slot R.src p sb fi R.cap
      have hpa := U.A.pa
      have haw := U.A.aw
      have hpf := U.A.pf
      have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
      obtain ⟨hv, hle⟩ := bj_facts hj hfit
      have h1 : 1 ≤ 2 ^ (zA nt.val us).val := Nat.one_le_two_pow
      omega
    generalize bjA aligned (zA nt.val us) j = b at hoff ⊢
    have hI := LY.idleIn
    have hIs := LY.idleScIn
    by_cases h1 : nt.val = 1
    · have hb := hoff (Or.inl h1)
      rw [h1]; show IdP _ _ (.Thread b)
      refine ⟨fun e => ?_, (fun _ e => by cases e), (fun _ _ _ e => by cases e)⟩
      injection e with e
      rw [e] at hb; omega
    by_cases h5 : nt.val = 5
    · have hb := hoff (Or.inr h5)
      rw [h5]; show IdP _ _ (.SchedContext b us)
      refine ⟨(fun e => by cases e), fun _ e => ?_, (fun _ _ _ e => by cases e)⟩
      injection e with e
      rw [e] at hb; omega
    · exact newCapA_idP U.A.hn h1 h5 _ _ _ _ _
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    exact C0 x (U.os x hx)

set_option maxHeartbeats 1000000 in
/-- (gen 103) **MdbScP's `ScCapP` at the creation's end** (Architect ruling of 2026-11-29 04:36Z): the source keeps an
untyped; a new SC cap is type 5's at a creation base, an SC of the grown heap (`hns`, from `UtAr`'s new objects)
above the source's base, which is non-null (`A64Layout.ut0`; a device retype makes no SC, `hdv`); the other kept slots
keep their caps, whose SCs survive the kept heap (`hkp`: `H1 = H`, or the reset's drop by `ScCapP.reset`) and the
grown one. -/
theorem UtEnd.sc {H1 H' : Heap} {OS1 : Set U64} {ia ie lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev) (LY : A64Layout st H OS ia ie s0)
    (C0 : CapInv st (ScCapP H.scs) OS s0) (hdv : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 5)
    (hkp : ∀ x ∈ OS1, x ≠ slot → ScCapP H.scs (capA st s0 x) → ScCapP H1.scs (capA st s0 x))
    (hns : ∀ j, j < win.val → nt.val = 5 → bjA aligned (zA nt.val us) j ∈ H'.scs)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    CapInv st (ScCapP H'.scs) OS1 s' := by
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]; exact ScCapP.ut _ _ _ _ _
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    intro q z hc
    obtain ⟨h5, rfl, -⟩ := newCapA_sc U.A.hn hc
    refine ⟨hns j hj h5, fun e => ?_⟩
    have hd : dev = false := by
      cases dev
      · rfl
      · exact absurd h5 (hdv rfl).2
    subst hd
    have h0 := LY.ut0 slot R.src p sb fi R.cap
    have hpa := U.A.pa
    have haw := U.A.aw
    have hpf := U.A.pf
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
    obtain ⟨hv, -⟩ := bj_facts hj hfit
    rw [e] at hv
    have h00 : (0#u64 : U64).val = 0 := rfl
    omega
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    exact ScCapP.grow U.grow (hkp x hx hxs (C0 x (U.os x hx)))

set_option maxHeartbeats 1000000 in
/-- (gen 104) **MdbCtOff's `CtOff` at the creation's end** (Architect ruling of 2026-11-29 05:03Z, G2): the state-block
base kept (`WritesIn`); the source keeps an untyped; a new CNode cap is a RAM retype's (`UtEnd.newo`) of radix
`us < 64` (`hus`, from `UtArgs.us64`) at a creation base inside the source region, whose slots lie in the region,
which `KsOffA` keeps off the state block (`RegionOffNodes`), while every IRQ-node slot is a state-block word; no new
cap is a `Zombie`; the other kept slots keep their caps. -/
theorem UtEnd.ct {H1 H' : Heap} {OS1 : Set U64} {ia ie lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev) (LY : A64Layout st H OS ia ie s0)
    (C0 : CtOff st (L.ksb s0) OS s0) (hus : us.val < 64)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    CtOff st (L.ksb s') OS1 s' := by
  refine CtOff.ks (U.E.fr.1.trans U.w1.1) ?_
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]; exact CtOffP.ut _ _ _ _ _
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    refine ⟨fun q r g g2 hc => ?_, fun q t n hc => absurd hc (newCapA_zombie U.A.hn)⟩
    obtain ⟨h4, rfl, hr⟩ := newCapA_cnode U.A.hn hc
    rw [hr]
    have hd : dev = false := (U.newo j hj h4).1
    subst hd
    have hK := (R.stz.2.2 slot R.src p sb fi R.cap).2
    have hks := LY.ksw
    have hpa := U.A.pa
    have haw := U.A.aw
    have hpf := U.A.pf
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
    obtain ⟨hv, hle⟩ := bj_facts hj hfit
    have hz : (zA nt.val us).val = us.val + 5 := by
      rw [h4]; simp [zA, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    rw [hz] at hv hle haw hfit
    generalize bjA aligned (zA nt.val us) j = b at hv hle ⊢
    have hP : 2 ^ (us.val + 5) = 2 ^ us.val * 32 := by rw [pow_add]; norm_num
    intro i hi hI
    obtain ⟨i', hi', e⟩ := hI
    rw [Nat.mod_eq_of_lt hus] at hi
    have h1 : i.val * 32 < 2 ^ 64 := by omega
    have h2 : b.val + i.val * 32 < 2 ^ 64 := by omega
    have hsv : (slotIdx b i).val = b.val + i.val * 32 := by
      unfold slotIdx
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
      omega
    have hiv : (irqSlotA (L.ksb s0) i').val = (L.ksb s0).val + 43232 + i'.val * 32 := by
      unfold irqSlotA
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
      omega
    have ev := congrArg UScalar.val e
    rw [hsv, hiv] at ev
    omega
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    exact C0 x (U.os x hx)

set_option maxHeartbeats 1000000 in
/-- (gen 108) **MdbFrOff's `FrOff` at the creation's end** (Architect ruling of 2026-11-29 07:24Z, item 2): the
state-block base kept; the source keeps an untyped; a new non-device frame is a RAM retype's (`newCapA_frame_dev`) at a
creation base of size `zA` (`newCapA_frame_z`), inside the source region, which `KsOffA` keeps off the state block and
the nodes, and off every kept slot by `hfo` (the creation's interval off the kept slots, for an object of at least
4 KiB); the other kept slots keep their caps and `FrOffP` shrinks to `OS1 ⊆ OS`. -/
theorem UtEnd.fo {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev) (C0 : FrOff st Cs OS (L.ksb s0) s0)
    (hfo : dev = false → 12 ≤ (zA nt.val us).val → 0 < win.val → ∀ x ∈ OS1,
      x.val + 32 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ x.val)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    FrOff st Cs OS1 (L.ksb s') s' := by
  refine FrOff.ks (U.E.fr.1.trans U.w1.1) ?_
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]; exact FrOffP.ut _ _ _ _ _ _ _
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    intro ptr size rights x1 x2 x3 x4 hc bits hb
    have hd := newCapA_frame_dev U.A.hn hc
    obtain ⟨rfl, ez⟩ := newCapA_frame_z U.A.hn hc hb
    subst hd
    have hz : 12 ≤ (zA nt.val us).val := by
      rw [← ez]; cases size <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> simp
    have hK := R.stz.2.2 slot R.src p sb fi R.cap
    have hpa := U.A.pa
    have haw := U.A.aw
    have hpf := U.A.pf
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
    obtain ⟨hv, hle⟩ := bj_facts hj hfit
    rw [ez]
    refine ⟨fun y hy => ?_, RegOffK.sub (regOffK_of hK) (by omega) (by omega)⟩
    rcases hfo rfl hz (by omega) y hy with h | h
    · left; omega
    · right; omega
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    exact FrOffP.mono U.os (C0 x (U.os x hx))

/-- (gen 108) The creation's interval of a non-reset RAM retype of an object of at least 4 KiB is off every `OS`
slot (MdbFrOff's `OSOK.off8` at the source's free part, a hole of `H`). -/
theorem UtDecP.fo {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {aligned nt us : U64} (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev) {win : U64}
    (hal : aligned.val % 8 = 0) (hA0 : p.val + fi.val ≤ aligned.val)
    (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val) :
    dev = false → 12 ≤ (zA nt.val us).val → 0 < win.val → ∀ x ∈ OS,
      x.val + 32 ≤ aligned.val ∨ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ x.val := fun hd hz hw => by
  subst hd
  have h1 : 2 ^ 12 ≤ 2 ^ (zA nt.val us).val := Nat.pow_le_pow_right (by norm_num) hz
  have h2 : 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.le_mul_of_pos_left _ hw
  exact OSOK.off8 R.heap R.os (R.stz.1.2.2.1 slot R.src p sb fi R.cap) hal hA0 hAw (by omega)

/-- (gen 104) A decode's retype size gives the user size below 64 (`untyped.retype_size.okA`). -/
theorem UtArgs.us64 {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev reset : Bool}
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    us.val < 64 := by
  obtain ⟨_, _, _, _, _, _, ers, -⟩ := hU
  exact (untyped.retype_size.okA ers).2.1

section glue
variable {A : Type _} {ar : machine.Arch A}

/-- The restart and a reset's words from the decode's start: the CNode decode's, the region, `PPW`. -/
theorem rst_words {s0 s2 s1 : S} {slot p sb : U64} {T Ω : Set U64}
    (hw : WritesIn st s0 s2 (fun b => b = stA (L.curW s0) ∨ b = L.nodeAt s0 (L.cpu s0) layout.node.SCHED_ACTION))
    (hsw : ∀ b, (b = slot ∨ b = wa slot 8#u64) → W7.CapW T Ω H.frame b) (hw1 : WritesIn st s2 s1 (RstW st s2 slot p sb)) :
    WritesIn st s0 s1 (fun b => CnW st T Ω H.frame s0 b ∨ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨
      PPW st s0 b) :=
  (hw.trans hw1).mono fun b hb => by
    rcases hb with h | h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl (hsw b h))
    · exact Or.inr (Or.inr (PPW.of hw.1 hw.2.1 h))

set_option maxHeartbeats 1000000 in
/-- (gen 136) **The creation's start record after the restart write** without a reset (`live0I`'s `C`, moved). -/
theorem CrtP.of0 {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win) :
    CrtP st H Cs H.frame OS s2 slot p sb fi dev aligned nt us dest off win := by
  obtain ⟨Ac, hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  obtain ⟨q2, hDb2⟩ := restart_qd q R.dbg (runnable_ok R.run).1 e
  have hSt2 := StZ.restart R.heap R.os q R.stz k w
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, -⟩ := id hU
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hdc' := untyped.retype_dest.covC R.os R.ty R.stz.1.1 (R.ext x hxm hx0) erd
  have hdn := UtArgs.hdn R.ty R.ext hU
  have hAr : UtAr H p sb fi dev aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  exact ⟨R.heap, R.os, hSt2, R.fr.keepO k, R.cz.keepO k w.1, R.src, by rw [k.capA R.src]; exact R.cap, hn, hus,
      by rw [← hval]; exact hv64, hAr, R.core0, q2.nodes _ R.core0,
      fun hb' => capw_ne_node q2 hb' R.core0 (by rw [debug_val]; omega) rfl, hDb2.dh _ R.core0,
      fun j hj => (hdc' j hj).1, fun j hj => by rw [k.capA (hdc' j hj).1]; exact hdn j hj,
      fun j hj => R.os.canon R.win (hdc' j hj).1, fun j hj => by
        obtain ⟨z, hz, p', r', g', b', ez, hcv⟩ := (hdc' j hj).2
        exact ⟨z, hz, p', r', g', b', by rw [k.capA hz, ez], hcv⟩⟩

/-- (gen 142) **`BlkOK` at the restart state** (`UtDecP.restart`'s, without the reset's childlessness). -/
theorem UtDecP.blk2 {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) :
    ∃ Ac, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 := by
  obtain ⟨Ac, hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  have hb2 := sched.set_thread_state.restart_blk (Es := ∅) s0 (L.curW s0) hb q.curT (runnable_ok R.run).1
    (runnable_ok R.run).2
  rw [e, WP.spec_ok] at hb2
  exact ⟨Ac, hb2.1⟩

set_option maxHeartbeats 2000000 in
/-- (gen 142) **`live0I` with `UtEndB`** (`BlkOK` at the restart state, `UtDecP.blk2`; the created `Tcb` window,
`liveRW`; `live0I`'s body, moved); `live0I` is its projection. -/
theorem untyped.retype.live0IBH (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {ia ie : Nat} (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev)
    (LN : LiveNamed st H Cs OS ia ie s0) (VR : ValidReplies st H s0) (LY : A64Layout st H OS ia ie s0)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    {H' : Heap} (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (I : Heap → Set U64 → S → Prop)
    (hI : ∀ (s1 s' : S) (lo hi : Nat),
      UtEnd st H Cs OS s0 slot p sb dev H H' OS s1 s' lo hi aligned nt us dest off win →
        UtEndB st Cs H s1 s' dev aligned nt us win → WinHi st s' aligned nt us win.val → I H' OS s') :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r =>
      (LiveNamed st H' Cs OS ia ie r.2.1 ∧ ValidReplies st H' r.2.1 ∧ A64Layout st H' OS ia ie r.2.1) ∧
        I H' OS r.2.1 ⦄ := by
  obtain ⟨Ac, hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  have hAr : UtAr H p sb fi dev aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  obtain ⟨hdev, -, -, hA0, hAw, -⟩ := id hAr
  have C : CrtP st H Cs H.frame OS s2 slot p sb fi dev aligned nt us dest off win := CrtP.of0 R e hU
  have hb2 := R.blk2 e
  have hw1 : ∀ lo hi : Nat, WritesIn st s0 s2 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨
      (lo ≤ b.val ∧ b.val < hi) ∨ PPW st s0 b) := fun _ _ => w.mono fun b hb => Or.inl (Or.inr hb)
  have hRT := RTgt.of_inv hb.2.2.1.2.1
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have hKT : KTgt st H Cs s0 := KTgt.of_inv (XInv.dbg hB0.2.2.1) hB0.2.2.1.2.2.yt
  cases dev
  · have hKs := R.stz.2.2 slot R.src p sb fi R.cap
    have hb0 : 0 < aligned.val :=
      lt_of_lt_of_le (LY.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
    refine WP.spec_mono (untyped.retype.liveRWH hA C hb0 a) fun r ⟨E, X, WT, WH⟩ => ?_
    exact UtEnd.live R LN VR LY (fun U => hI _ _ (p.val + fi.val) (p.val + 2 ^ sb.val) U ⟨hb2, fun _ => WT⟩ WH)
      (fun _ h _ => h) ⟨CrtA.of_args R hU, fun _ _ h => h,
      R.stz.1.2.2.1 slot R.src p sb fi R.cap,
      ⟨fun c hc => (hKs.1 c hc).imp (fun g => by omega) id, hKs.2.imp (fun g => by omega) id⟩, hRT, hKT,
      fun _ h => h, fun x hx _ => hx, R.src, hw1 (p.val + fi.val) (p.val + 2 ^ sb.val), fun y hy _ => k.capA hy,
      C.dO, E, X, fun _ => ⟨hA0, hAw⟩, hHH', hEx, UtArgs.dcv R.ty R.ext hU,
      fun j hj h4 => ⟨rfl, hHn rfl j hj _ (by rw [h4]; simp [newKind])⟩,
      OSOK.off_hole R.heap R.os (R.stz.1.2.2.1 slot R.src p sb fi R.cap), fun _ _ _ h => h, q.idleT, hHn,
      fun _ => ⟨hA0, hAw⟩, fun _ => C.fr, C.os, C.heap,
      fun x hx _ => hx⟩
  · refine WP.spec_mono (untyped.retype.liveD C a) fun r ⟨E, X⟩ => ?_
    obtain ⟨a1, a2, a3⟩ := hdev rfl
    exact UtEnd.live R LN VR LY (fun U => hI _ _ 0 0 U ⟨hb2, fun h => absurd h (by simp)⟩ (fun h => (a3 h).elim)) (fun _ h _ => h) ⟨CrtA.of_args R hU, fun _ _ h => h,
      fun _ _ _ => Or.inr (Nat.zero_le _), ⟨fun _ _ => Or.inr (Nat.zero_le _), Or.inr (Nat.zero_le _)⟩, hRT, hKT,
      fun _ h => h, fun x hx _ => hx, R.src, hw1 0 0, fun y hy _ => k.capA hy, C.dO, E, X,
      fun h => absurd h (by unfold WKA; omega), hHH', hEx, UtArgs.dcv R.ty R.ext hU,
      fun _ _ h4 => absurd (UtArgs.nt4 hU h4) (by simp), fun _ _ h => by omega, fun _ _ _ h => h, q.idleT,
      fun h => absurd h (by simp), fun h => absurd h (by simp), fun _ => C.fr, C.os, C.heap,
      fun x hx _ => hx⟩

set_option maxHeartbeats 2000000 in
/-- Project the original post from the shared creation proof. -/
theorem untyped.retype.live0IB (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {ia ie : Nat} (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev)
    (LN : LiveNamed st H Cs OS ia ie s0) (VR : ValidReplies st H s0) (LY : A64Layout st H OS ia ie s0)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    {H' : Heap} (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (I : Heap → Set U64 → S → Prop)
    (hI : ∀ (s1 s' : S) (lo hi : Nat),
      UtEnd st H Cs OS s0 slot p sb dev H H' OS s1 s' lo hi aligned nt us dest off win →
        UtEndB st Cs H s1 s' dev aligned nt us win → I H' OS s') :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r =>
      (LiveNamed st H' Cs OS ia ie r.2.1 ∧ ValidReplies st H' r.2.1 ∧ A64Layout st H' OS ia ie r.2.1) ∧
        I H' OS r.2.1 ⦄ :=
  untyped.retype.live0IBH hA R LN VR LY e a hU hHH' hEx hHn I
    fun s1 s' lo hi U B _ => hI s1 s' lo hi U B

set_option maxHeartbeats 2000000 in
/-- (gen 77) **`live0` with a further invariant `I`** from the creation's end facts `UtEnd` (kept heap `H`, slots
`OS`, the hole the source's free part for RAM, empty for a device). -/
theorem untyped.retype.live0I (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {ia ie : Nat} (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev)
    (LN : LiveNamed st H Cs OS ia ie s0) (VR : ValidReplies st H s0) (LY : A64Layout st H OS ia ie s0)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    {H' : Heap} (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (I : Heap → Set U64 → S → Prop)
    (hI : ∀ (s1 s' : S) (lo hi : Nat),
      UtEnd st H Cs OS s0 slot p sb dev H H' OS s1 s' lo hi aligned nt us dest off win → I H' OS s') :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r =>
      (LiveNamed st H' Cs OS ia ie r.2.1 ∧ ValidReplies st H' r.2.1 ∧ A64Layout st H' OS ia ie r.2.1) ∧
        I H' OS r.2.1 ⦄ :=
  untyped.retype.live0IB hA R LN VR LY e a hU hHH' hEx hHn I fun s1 s' lo hi U _ => hI s1 s' lo hi U

/-- **The decode's retype without a reset keeps `LiveNamed ∧ ValidReplies ∧ A64Layout`** over the grown heap of
`UtAr`, RAM (`liveR`, the hole the source's free part) and device (`liveD`, no hole); (gen 77) `live0I` with no
further invariant. -/
theorem untyped.retype.live0 (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {ia ie : Nat} (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi dev)
    (LN : LiveNamed st H Cs OS ia ie s0) (VR : ValidReplies st H s0) (LY : A64Layout st H OS ia ie s0)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    {H' : Heap} (hHH' : ∀ q k, H q = some k → H' q = some k)
    (hEx : ∀ q k, H' q = some k → H q = some k ∨
      (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r =>
      LiveNamed st H' Cs OS ia ie r.2.1 ∧ ValidReplies st H' r.2.1 ∧ A64Layout st H' OS ia ie r.2.1 ⦄ :=
  WP.spec_mono (untyped.retype.live0I hA R LN VR LY e a hU hHH' hEx hHn (fun _ _ _ => True) fun _ _ _ _ _ => trivial)
    fun _ h => h.1

/-! ## (gen 126) The reset's drop at the decode's start -/

/-- (gen 126) **The kept heap's facts over a childless RAM untyped's drop** at the decode's start `s0` (what `live_end`
/ `UtEnd` read over `H.drop` / `OffR`; `sysLI`'s RAM-reset branch and MdbDropR's `SysL.dropR`, proofs moved from
`sysLI`). -/
structure DropF (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (s0 : S) (slot p sb : U64) :
    Prop where
  src : slot ∈ OffR p.val (p.val + 2 ^ sb.val) OS
  nn : ∀ x ∈ OS, capA st s0 x ≠ .Null → x ∈ OffR p.val (p.val + 2 ^ sb.val) OS
  rt : RTgt st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) s0
  bt : ∀ t ∈ H.tcbs, L.mem s0 (stA t) = sched.TS_BLOCKED_ON_REPLY →
    t ∈ (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs
  kt : KTgt st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs s0
  idl : L.idleW s0 ∈ (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs
  hole : ∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k →
    q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val
  sub : ∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k → H q = some k
  p8 : p.val % 8 = 0
  pf : p.val + 2 ^ sb.val ≤ 2 ^ 64
  kp : ∀ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS, x ≠ slot → CnOP H (capA st s0 x) →
    CnOP (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (capA st s0 x)
  kps : ∀ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS, x ≠ slot → ScCapP H.scs (capA st s0 x) →
    ScCapP (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs (capA st s0 x)
  off : ∀ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS, ¬ (p.val ≤ x.val ∧ x.val < p.val + 2 ^ sb.val)

/-- (gen 126) **`DropF` from the decode's record**, the region's `DropOK` and the slot's childlessness at `s0`
(`sysLI`'s RAM-reset facts, moved). -/
theorem DropF.of {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi false)
    (P0 : DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s0)
    (hnd0 : ∀ G par, TreeA st OS G par s0 → ∀ y, ¬ Mdb.Desc par y slot) : DropF st H Cs OS s0 slot p sb := by
  obtain ⟨Ac0, hB0⟩ := R.bxi
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨hsrc1, -, -, -, -, -, hnull⟩ := reset_startS R.stz.1 R.src R.cap hnd0
    (not_islN_region q (R.stz.2.2 slot R.src p sb fi R.cap))
  have hRT := RTgt.drop hb.2.2.1.2.1 P0
  have hBT : ∀ t ∈ H.tcbs, L.mem s0 (stA t) = sched.TS_BLOCKED_ON_REPLY →
      t ∈ (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs := fun t ht e =>
    Heap.mem_tcbs_drop.2 ⟨ht, fun hD => absurd (((P0.dead t .tcb ht hD).1 ht).1.symm.trans e)
      (by simp [sched.TS_INACTIVE, sched.TS_BLOCKED_ON_REPLY])⟩
  have hKT := KTgt.drop (XInv.dbg hB0.2.2.1) hB0.2.2.1.2.2.yt P0
  have hiT : L.idleW s0 ∈ H.tcbs := q.idleT
  have hIT : L.idleW s0 ∈ (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs :=
    Heap.mem_tcbs_drop.2 ⟨hiT, fun hD => ((P0.dead (L.idleW s0) .tcb hiT hD).1 hiT).2.2.2.2.1 rfl⟩
  have hhole : ∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k →
      q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val := fun q k hq => by
    obtain ⟨hnd, hq'⟩ := Heap.drop_eq_some.1 hq
    unfold RegionD MeetsR at hnd
    rw [hq'] at hnd
    simp only [Option.elim, not_not] at hnd
    exact hnd
  have hH1 : ∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k → H q = some k :=
    fun q k hq => (Heap.drop_eq_some.1 hq).2
  have hnn : ∀ x ∈ OS, capA st s0 x ≠ .Null → x ∈ OffR p.val (p.val + 2 ^ sb.val) OS := fun x hx hx0 => by
    by_contra hn'; exact hx0 (hnull x hx hn')
  obtain ⟨hpal, h47, -⟩ := R.utv
  have hp8 : p.val % 8 = 0 := by
    have h4 := R.ur.ge4 R.src R.cap
    have hdv : 8 ∣ 2 ^ sb.val := by
      have : 2 ^ sb.val = 2 ^ 3 * 2 ^ (sb.val - 3) := by rw [← Nat.pow_add]; congr 1; omega
      rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
    have := Nat.mod_mod_of_dvd p.val hdv
    omega
  obtain ⟨G, par, hM, -, -, -, -, hTr, hUi⟩ := id R.stz.1.1
  have hRin : RegionIn H p.val (p.val + 2 ^ sb.val) := ((R.ur slot R.src) p sb fi false R.cap).2 rfl
  have hkp : ∀ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS, x ≠ slot → CnOP H (capA st s0 x) →
      CnOP (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (capA st s0 x) := fun x hx hxs h =>
    CnOP.reset R.heap hUi R.src R.cap (hnd0 G par ⟨hM, hTr, hUi⟩) hRin hx.1 hxs h
  have hkps : ∀ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS, x ≠ slot → ScCapP H.scs (capA st s0 x) →
      ScCapP (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs (capA st s0 x) := fun x hx hxs h =>
    ScCapP.reset hUi R.src R.cap (hnd0 G par ⟨hM, hTr, hUi⟩) hRin hx.1 hxs h
  have hoff : ∀ x ∈ OffR p.val (p.val + 2 ^ sb.val) OS, ¬ (p.val ≤ x.val ∧ x.val < p.val + 2 ^ sb.val) :=
    fun x hx h => by rcases hx.2 with h' | h' <;> omega
  exact ⟨hsrc1, hnn, hRT, hBT, hKT, hIT, hhole, hH1, hp8, al_fit hpal (by omega) p.bv.isLt, hkp, hkps, hoff⟩

/-- (gen 126) **The reset's preempted exit as a creation's end record** (no object created; `sysLI`'s, moved): from
the decode's start `s0`, the words written up to `s1` and the kept caps. -/
theorem UtEnd.drop0 {s0 s1 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi i : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi false) (F : DropF st H Cs OS s0 slot p sb)
    (hw1 : WritesIn st s0 s1 (fun b => CnW st H.tcbs H.omega H.frame s0 b ∨
      (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val) ∨ PPW st s0 b))
    (keep : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ slot → capA st s1 y = capA st s0 y)
    (hci : capA st s1 slot = .Untyped p sb i false) :
    UtEnd st H Cs OS s0 slot p sb false (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s1 s1 p.val
      (p.val + 2 ^ sb.val) p 0#u64 4#u64 0#u64 0#u64 0#u64 :=
  ⟨CrtA.none F.p8 F.pf, F.sub, F.hole, R.stz.2.2 slot R.src p sb fi R.cap, F.rt, F.kt, fun _ h => h.1, F.nn, F.src,
    hw1, keep, fun j hj => absurd hj (by simp), CrtE.none hci 4#u64 0#u64 0#u64,
    DbgX.start _ _ _ _ _, fun h => absurd h (by unfold WKA; simp), fun _ _ h => h, fun _ _ h => Or.inl h,
    fun j hj => absurd hj (by simp), fun j hj => absurd hj (by simp), F.off, F.kp, F.idl,
    fun _ j hj => absurd hj (by simp), fun _ => ⟨le_refl _, by
      rw [show (0#u64 : U64).val = 0 from rfl, Nat.zero_mul]; exact Nat.add_le_add_left (Nat.zero_le _) _⟩, fun h => absurd h (by simp),
    OSOK.dropR R.heap R.os (R.ur.rin R.src R.cap), R.heap.drop, fun x hx h => ⟨hx, h⟩⟩

set_option maxHeartbeats 1000000 in
/-- (gen 126) **`SysL`'s liveness, layout and cap fields at the reset's preempted exit** (`sysLI`'s, moved): from
`drop0`'s record, `live_end` and the `UtEnd` field lemmas. -/
theorem UtEnd.sysL0 {s0 s1 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {ia ie : Nat}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb fi false) (B : SysL st H Cs OS ia ie s0)
    (F : DropF st H Cs OS s0 slot p sb)
    (U : UtEnd st H Cs OS s0 slot p sb false (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s1 s1 p.val
      (p.val + 2 ^ sb.val) p 0#u64 4#u64 0#u64 0#u64 0#u64) :
    (LiveNamed st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s1 ∧
      ValidReplies st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) s1 ∧
      A64Layout st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie s1) ∧
    (BufInv st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s1 ∧
      CapInv st (IdP (L.idleW s1) (L.mem s1 (scA (L.idleW s1)))) (OffR p.val (p.val + 2 ^ sb.val) OS) s1 ∧
      (CapInv st (ScCapP (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs) (OffR p.val (p.val + 2 ^ sb.val) OS) s1 ∧
        CtOff st (L.ksb s1) (OffR p.val (p.val + 2 ^ sb.val) OS) s1 ∧
        (FrOff st Cs (OffR p.val (p.val + 2 ^ sb.val) OS) (L.ksb s1) s1 ∧
          (EptSlot st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s1 ∧
            IpcAl st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) s1)))) := by
  have B0 : BufInv st H OS s0 := BufInv.of B.cn B.bh
  exact UtEnd.live (I := fun H2 O2 s2 =>
    BufInv st H2 O2 s2 ∧ CapInv st (IdP (L.idleW s2) (L.mem s2 (scA (L.idleW s2)))) O2 s2 ∧
      (CapInv st (ScCapP H2.scs) O2 s2 ∧ CtOff st (L.ksb s2) O2 s2 ∧ (FrOff st Cs O2 (L.ksb s2) s2 ∧
        (EptSlot st H2 O2 s2 ∧ IpcAl st H2 s2)))) R B.ln B.vr B.ly
    (fun U => ⟨U.buf R.heap B0 R.cap, U.ci R B.ly B.ci (fun h => absurd h (by simp)),
      ⟨U.sc R B.ly B.sc (fun h => absurd h (by simp)) F.kps (fun j hj => absurd hj (by simp)),
        U.ct R B.ly B.ct (by simp), ⟨U.fo R B.fo (fun _ _ h => absurd h (by simp)),
          ⟨U.ept R.heap B0 B.ep R.cap, U.ipc R.heap R.bxi.choose_spec R.core0 B.ipc⟩⟩⟩⟩) F.bt U
/-- (gen 133) **What a creation's end adds to `UtEnd` for the S1a placement facts**: the user size bound (`UtArgs.us64`;
4 at the reset's preempted exit) and every object of the decode's heap kept, or inside the hole `[lo, hi)` (a RAM
reset drops exactly the region's objects, `RegionIn`; no reset and a device reset keep the heap). -/
structure UtX (H H1 : Heap) (lo hi : Nat) (us : U64) : Prop where
  us64 : us.val < 64
  kept : ∀ q k, H q = some k → H1 q = some k ∨ (lo ≤ q.val ∧ q.val + 2 ^ k.bits ≤ hi)

theorem UtX.refl {lo hi : Nat} {us : U64} (h : us.val < 64) : UtX H H lo hi us := ⟨h, fun _ _ hq => Or.inl hq⟩

theorem UtX.drop {lo hi : Nat} {us : U64} (hR : RegionIn H lo hi) (h : us.val < 64) :
    UtX H (H.drop (RegionD H lo hi)) lo hi us :=
  ⟨h, fun q k hq => by
    by_cases hD : RegionD H lo hi q
    · exact Or.inr (RegionD.inside hR hq hD)
    · exact Or.inl ((Heap.drop_of_not hD).trans hq)⟩

set_option maxHeartbeats 4000000 in
/-- (gen 142) **`sysLZ` with `UtEndB` at every creation end** (`BlkOK` at the creation's start and the created `Tcb`
window: `live0IB`, MdbUtR's `stZFCRUGB`, a device reset's cap write by `blk_of_capw`; `sysLZ`'s body, moved); `sysLZ`
is its projection. -/
theorem untyped.decode.sysLBH (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        UtEndB st Cs H1 s1 s' dev aligned nt us win → WinHi st s' aligned nt us win.val → I H' OS1 s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨Ac0, hB0⟩ := R.bxi
  have B0 : BufInv st H OS s0 := BufInv.of B.cn B.bh
  refine untyped.decode.decG
    (P := fun _ s' => ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s') hA a lbl
    len slot buf p sb fi dev (fun _ => ⟨H, OS, B, hI0⟩) (fun h => (hfm.noShare h).elim)
    fun s2 reset aligned nt us dest off win e hU => ?_
  cases reset
  · obtain ⟨Ac', hb⟩ := R.blk
    obtain ⟨Q, Rq, q⟩ := hb.1
    obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, H', hH', hHH', hHn, hEx⟩ :
        UtAr H p sb fi dev aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
    refine WP.spec_mono (WP.spec_and (WP.spec_and (untyped.retype.stZFCA hA R.heap R.os R.win R.ty R.stz R.fr R.cz q
      R.dbg R.run e R.core0 a R.ext R.src R.cap hU hdev hal hfi hA0 hAw hH' hHH' hHn hinj hcan)
      (untyped.retype.urU hA R.heap R.os R.win R.ty R.stz R.ur q R.dbg R.run e R.core0 a R.ext R.src R.cap hU hdev
        hal hfi hA0 hAw hH' hinj hcan))
      (untyped.retype.live0IBH hA R B.ln B.vr B.ly e a hU hHH' hEx hHn
        (fun H' OS1 s' => (BufInv st H' OS1 s' ∧ CapInv st (IdP (L.idleW s') (L.mem s' (scA (L.idleW s')))) OS1 s' ∧
          (CapInv st (ScCapP H'.scs) OS1 s' ∧ CtOff st (L.ksb s') OS1 s' ∧ (FrOff st Cs OS1 (L.ksb s') s' ∧ (EptSlot st H' OS1 s' ∧ IpcAl st H' s')))) ∧
          I H' OS1 s')
        fun s1 s' lo hi U UB WH => ⟨⟨U.buf R.heap B0 R.cap, U.ci R B.ly B.ci (UtArgs.devTS hU),
          ⟨U.sc R B.ly B.sc (UtArgs.devTS hU) (fun _ _ _ h => h)
            (fun j hj h5 => ⟨us.val, hHn (UtArgs.dev5 hU h5) j hj _ (by rw [h5]; simp [newKind])⟩),
            U.ct R B.ly B.ct (UtArgs.us64 hU), ⟨U.fo R B.fo (UtDecP.fo R hal hA0 hAw), ⟨U.ept R.heap B0 B.ep R.cap, U.ipc R.heap R.bxi.choose_spec R.core0 B.ipc⟩⟩⟩⟩,
          hI H H' OS s1 s' lo hi aligned nt us dest off win U (UtX.refl (UtArgs.us64 hU)) (Or.inr ⟨_, hU⟩)
            (Or.inl rfl) UB WH⟩)) ?_
    rintro ⟨r, s', a'⟩ ⟨⟨⟨-, h1, h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩
    exact ⟨H', OS, ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8.1.1.cn, h8.1.1.bh, h8.1.2.1, h8.1.2.2.1, h8.1.2.2.2.1,
      h8.1.2.2.2.2.1, h8.1.2.2.2.2.2.1, h8.1.2.2.2.2.2.2⟩, h8.2⟩
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  have hsw : ∀ b, (b = slot ∨ b = wa slot 8#u64) → W7.CapW H.tcbs H.omega H.frame b := fun b hb' => by
    rcases hb' with e' | e'
    · subst e'; exact R.os.cw0 R.src
    · subst e'; exact R.os.cw R.src (by simp) (by simp)
  cases dev
  · -- a RAM reset: the dropped heap, `OffR`
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnd0, -⟩ := R.restart e he
    have F := DropF.of R (R.drop rfl he) hnd0
    obtain ⟨hsrc1, hnn, hRT, hBT, hKT, hIT, hhole, hH1, -, -, hkp, hkps, hoff⟩ := id F
    have hb0 : 0 < aligned.val :=
      lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
    refine WP.spec_mono (untyped.retype.stZFCRUGB hA R e a hU
      (fun H' OS' s' => (LiveNamed st H' Cs OS' ia ie s' ∧ ValidReplies st H' s' ∧ A64Layout st H' OS' ia ie s') ∧
        (BufInv st H' OS' s' ∧ CapInv st (IdP (L.idleW s') (L.mem s' (scA (L.idleW s')))) OS' s' ∧
          (CapInv st (ScCapP H'.scs) OS' s' ∧ CtOff st (L.ksb s') OS' s' ∧ (FrOff st Cs OS' (L.ksb s') s' ∧ (EptSlot st H' OS' s' ∧ IpcAl st H' s')))) ∧ I H' OS' s')
      (fun s1 i hci hw1 keep hb1 =>
        have U := UtEnd.drop0 R F (rst_words w hsw hw1) keep hci
        ⟨(UtEnd.sysL0 R B F U).1, (UtEnd.sysL0 R B F U).2,
          hI _ _ _ _ _ p.val (p.val + 2 ^ sb.val) p 0#u64 4#u64 0#u64 0#u64 0#u64 U
          (UtX.drop (R.ur.rin R.src R.cap) (by first | decide | simp)) (Or.inl rfl) (Or.inr ⟨rfl, he, rfl, rfl⟩)
          ⟨hb1, fun _ h => absurd h (by simp)⟩ (fun _ _ h => (Nat.not_lt_zero _ h).elim)⟩)
      (fun s1 a1 hw1 keep hb1 C H' _ hHH' hHn hEx => WP.spec_mono (untyped.retype.liveRWH hA C hb0 a1) fun r ⟨E, X, WT, WH⟩ =>
        UtEnd.live (I := fun H2 O2 s2 =>
        (BufInv st H2 O2 s2 ∧ CapInv st (IdP (L.idleW s2) (L.mem s2 (scA (L.idleW s2)))) O2 s2 ∧
          (CapInv st (ScCapP H2.scs) O2 s2 ∧ CtOff st (L.ksb s2) O2 s2 ∧ (FrOff st Cs O2 (L.ksb s2) s2 ∧ (EptSlot st H2 O2 s2 ∧ IpcAl st H2 s2)))) ∧ I H2 O2 s2) R B.ln B.vr B.ly
          (fun U => ⟨⟨U.buf R.heap B0 R.cap, U.ci R B.ly B.ci (fun h => absurd h (by simp)),
            ⟨U.sc R B.ly B.sc (fun h => absurd h (by simp)) hkps
              (fun j hj h5 => ⟨us.val, hHn rfl j hj _ (by rw [h5]; simp [newKind])⟩),
              U.ct R B.ly B.ct (UtArgs.us64 hU), ⟨U.fo R B.fo (fun _ _ _ x hx => by
                have := (CrtA.of_args R hU).pa
                have := (CrtA.of_args R hU).aw
                rcases hx.2 with h | h <;> omega), ⟨U.ept R.heap B0 B.ep R.cap, U.ipc R.heap R.bxi.choose_spec R.core0 B.ipc⟩⟩⟩⟩,
            hI _ _ _ _ _ p.val (p.val + 2 ^ sb.val) aligned nt us dest off win U
              (UtX.drop (R.ur.rin R.src R.cap) (UtArgs.us64 hU)) (Or.inr ⟨_, hU⟩) (Or.inr ⟨rfl, he, rfl, rfl⟩)
              ⟨hb1, fun _ => WT⟩ WH⟩) hBT
          ⟨CrtA.of_args R hU, hH1, hhole, R.stz.2.2 slot R.src p sb fi R.cap, hRT, hKT, fun _ h => h.1, hnn, hsrc1,
            rst_words w hsw hw1, keep, C.dO, E, X, fun _ => ⟨(CrtA.of_args R hU).pa, (CrtA.of_args R hU).aw⟩,
            hHH', hEx, UtArgs.dcv R.ty R.ext hU,
            fun j hj h4 => ⟨rfl, hHn rfl j hj _ (by rw [h4]; simp [newKind])⟩, hoff, hkp, hIT, hHn,
            fun _ => ⟨(CrtA.of_args R hU).pa, (CrtA.of_args R hU).aw⟩, fun _ => C.fr, C.os, C.heap,
            fun x hx h => ⟨hx, h⟩⟩)) ?_
    rintro ⟨r, s', a'⟩ ⟨H', OS', h1, h2, h3, h4, ⟨h5, h6, h7⟩, h8, h9⟩
    exact ⟨H', OS', ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8.1.cn, h8.1.bh, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1, h8.2.2.2.2.2.1, h8.2.2.2.2.2.2⟩, h9⟩
  · -- a device reset: the cap only, `H` / `OS`
    have hRT := RTgt.of_inv hb.2.2.1.2.1
    have hKT : KTgt st H Cs s0 := KTgt.of_inv (XInv.dbg hB0.2.2.1) hB0.2.2.1.2.2.yt
    obtain ⟨a1, a2, a3⟩ := (UtArgs.arithA R.ty R.ext R.cap R.utv hU).1 rfl
    refine WP.spec_mono (untyped.retype.stZFCRdUG hA R e a hU
      (fun H' OS' s' => (LiveNamed st H' Cs OS' ia ie s' ∧ ValidReplies st H' s' ∧ A64Layout st H' OS' ia ie s') ∧
        (BufInv st H' OS' s' ∧ CapInv st (IdP (L.idleW s') (L.mem s' (scA (L.idleW s')))) OS' s' ∧
          (CapInv st (ScCapP H'.scs) OS' s' ∧ CtOff st (L.ksb s') OS' s' ∧ (FrOff st Cs OS' (L.ksb s') s' ∧ (EptSlot st H' OS' s' ∧ IpcAl st H' s')))) ∧ I H' OS' s')
      (fun s1 a1' hw1 keep C H' _ hHH' _ hEx => WP.spec_mono (untyped.retype.liveD C a1') fun r ⟨E, X⟩ =>
        UtEnd.live (I := fun H2 O2 s2 =>
        (BufInv st H2 O2 s2 ∧ CapInv st (IdP (L.idleW s2) (L.mem s2 (scA (L.idleW s2)))) O2 s2 ∧
          (CapInv st (ScCapP H2.scs) O2 s2 ∧ CtOff st (L.ksb s2) O2 s2 ∧ (FrOff st Cs O2 (L.ksb s2) s2 ∧ (EptSlot st H2 O2 s2 ∧ IpcAl st H2 s2)))) ∧ I H2 O2 s2) R B.ln B.vr B.ly
          (fun U => ⟨⟨U.buf R.heap B0 R.cap, U.ci R B.ly B.ci (UtArgs.devTS hU),
            ⟨U.sc R B.ly B.sc (UtArgs.devTS hU) (fun _ _ _ h => h)
              (fun j hj h5 => absurd (UtArgs.dev5 hU h5) (by simp)),
              U.ct R B.ly B.ct (UtArgs.us64 hU), ⟨U.fo R B.fo (fun h => absurd h (by simp)), ⟨U.ept R.heap B0 B.ep R.cap, U.ipc R.heap R.bxi.choose_spec R.core0 B.ipc⟩⟩⟩⟩,
            hI _ _ _ _ _ 0 0 aligned nt us dest off win U (UtX.refl (UtArgs.us64 hU)) (Or.inr ⟨_, hU⟩)
              (Or.inl rfl) ⟨let ⟨Ac2, h2⟩ := R.blk2 e; ⟨Ac2, (blk_of_capw h2 hw1 hsw).1⟩,
                fun h => absurd h (by simp)⟩ (fun h => (a3 h).elim)⟩) (fun _ h _ => h)
          ⟨CrtA.of_args R hU, fun _ _ h => h, fun _ _ _ => Or.inr (Nat.zero_le _),
            ⟨fun _ _ => Or.inr (Nat.zero_le _), Or.inr (Nat.zero_le _)⟩, hRT, hKT, fun _ h => h, fun x hx _ => hx,
            R.src, (w.trans hw1).mono fun b hb' => by
              rcases hb' with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl (hsw b h)),
            keep, C.dO, E, X, fun h => absurd h (by unfold WKA; omega), hHH', hEx, UtArgs.dcv R.ty R.ext hU,
            fun _ _ h4 => absurd (UtArgs.nt4 hU h4) (by simp), fun _ _ h => by omega, fun _ _ _ h => h,
            q.idleT, fun h => absurd h (by simp), fun h => absurd h (by simp), fun _ => C.fr, C.os, C.heap,
            fun x hx _ => hx⟩)) ?_
    rintro ⟨r, s', a'⟩ ⟨H', OS', h1, h2, h3, h4, ⟨h5, h6, h7⟩, h8, h9⟩
    exact ⟨H', OS', ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8.1.cn, h8.1.bh, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1, h8.2.2.2.2.2.1, h8.2.2.2.2.2.2⟩, h9⟩

set_option maxHeartbeats 4000000 in
/-- Project the original post from the shared creation proof. -/
theorem untyped.decode.sysLB (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        UtEndB st Cs H1 s1 s' dev aligned nt us win → I H' OS1 s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ :=
  untyped.decode.sysLBH hA D P B hcap hfm a lbl len buf I hI0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win U X hw hp UB _ =>
      hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win U X hw hp UB

set_option maxHeartbeats 4000000 in
/-- (gen 136) **`sysLY` with the kept heap's provenance at every end**: the decode's heap itself, or (a RAM reset)
the childless source's dropped region `[p, p + 2^sb)` (`ensure_no_children` = Ok); gen 134's `sysLY` body, moved;
`sysLY` is now its projection. -/
theorem untyped.decode.sysLZ (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        I H' OS1 s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ :=
  untyped.decode.sysLB hA D P B hcap hfm a lbl len buf I hI0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp _ => hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp

/-- (gen 134) **`sysLX` with the creation's arguments at every end** (`UtArgs` of the decode, or an empty window at the
reset's preempted exit; gen 136: a projection of `sysLZ`). -/
theorem untyped.decode.sysLY (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        I H' OS1 s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ :=
  untyped.decode.sysLZ hA D P B hcap hfm a lbl len buf I hI0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win U X hw _ => hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win U X hw

/-- (gen 133) **`sysLI` with `UtX` at every creation's end** (gen 134: a projection of `sysLY`). -/
theorem untyped.decode.sysLX (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        I H' OS1 s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ :=
  untyped.decode.sysLY hA D P B hcap hfm a lbl len buf I hI0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win U X _ => hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win U X

/-- (gen 77) **`untyped.decode.sysL` with a further invariant `I`** of the heap and slots after: `I` at the decode's
start (its error exits) and from every creation's end facts `UtEnd` (the reset's preempted exit, a creation with or
without a reset, RAM or device), over the same `H'` / `OS'` as `SysL`. (gen 133: `sysLX`'s projection.) -/
theorem untyped.decode.sysLI (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → I H' OS1 s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ :=
  untyped.decode.sysLX hA D P B hcap hfm a lbl len buf I hI0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win U _ => hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win U

/-- **`untyped::decode` keeps `SysL`** (module docstring): from QueueInvAll's `DecPre`, MdbLive's `SysPlace` of the
invoked untyped slot over `Sg = H.frame`, the bundle `SysL` and **[P] `A64FrameMasks`**, `∃ H' OS', SysL` after
— without a reset over `UtAr`'s grown heap and `OS`, with a RAM reset over the grown dropped heap and `OffR` (at its
preempted exit over the dropped heap), with a device reset over the grown heap and `OS`; (gen 77) `sysLI` with no
further invariant. -/
theorem untyped.decode.sysL (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ⦄ :=
  WP.spec_mono (untyped.decode.sysLI hA D P B hcap hfm a lbl len buf (fun _ _ _ => True) trivial
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) fun _ ⟨H', OS', h, _⟩ => ⟨H', OS', h⟩

end glue

end ST
end R
end W7

end

end Fl4ProofsA64.P1

/-
P1 (aarch64, gen 68): **the untyped decode with and without the reset** (Architect ruling of 2026-11-28 10:35Z) —
`untyped::decode` keeps `∃ H' OS', StZ H' Cs OS' ∧ FrameOK H' OS' ∧ CoverZ OS'` for `reset = false` (gen 67's
`untyped.retype.stZFCA`, `H' ⊇ H`, `OS' = OS`) and `reset = true` (RAM: `H' ⊇ H.drop (RegionD H p (p + 2^b))`,
`OS' = OffR p (p + 2^b) OS`; device: `H' ⊇ H`, `OS' = OS`); every exit of the reset (its preemption) keeps the
shrunk sets.

* **`UtDecP`** (item 3): the shared premises of the untyped decode as one record at the decode's start, so the
  gen-68 tops carry one binder instead of gen 66/67's list; **`UtAr`**: the retype's arithmetic (gen 69's case
  hypotheses `hdev`, `hal`, `hfi`, `hA0`, `hAw`, `hinj`, `hcan` and the heap growth `hH'` / `hHH'` / `hHn`) over the
  heap after the optional reset (QueueUtRetype's `utHeap`) and the free index there (0 after a reset).
* **`UtDecP.restart`** (item 2): at the restart state, from the decode's start — the bundle (`StZ.restart`,
  `keepO`), the scheduler invariant and debug lists (`restart_qd`), `BlkOK` (`set_thread_state.restart_blk`), the
  restart's write frame and action (`restart_frame`, `vckW2`, hence `DropOK.restart` and `ResetOK`), `WuApart` (the
  state block kept) and the slot's childlessness (`ensure_no_children.noDesc` at the start, the restart keeping the
  tree).
* **`untyped.retype.stZFCK`**: the creation from the reset's exit over the sets it left — MdbZK's
  `untyped.retype.stZ`, MdbNHO's `fr` and MdbCovR's `covR` at `CovZ` — shared by both reset tops.
* **`untyped.retype.stZFCR`** (RAM): gen 67's `untyped.reset_untyped.stZFC` with MdbRstD's `reset_untyped.wr`
  from the restart state, then `stZFCK` over `H.drop` / `OffR`: the slots placed over the dropped heap (`OSOK.dropR`), node 0's words
  from the restart state (the region off the nodes, the slot's words and `PPW` off its debug head), the head no
  dropped TCB (`DropOK.node`, `nw_kept`), the destination off the region (`reset_offCov`) and covered by the
  `retype_dest` CNode cap read at the start, kept along the reset (`capA_keepRst`).
* **`untyped.retype.stZFCRd`** (device): `reset_untyped.devZ`, then the creation over `H` / `OS`.
* **`untyped.decode.stZFCR`**: QueueDecUt's `decG` over the three cases.

No named premise; new definitions and theorems only. Case hypotheses: the fields of `UtDecP` (existing forms;
`RegionIn` new, l4v `valid_untyped`).

(gen 69, ruling of 2026-11-28 11:09Z) `UtDecP`'s field `arith` (`UtAr` for every `UtArgs`) is replaced by the case
facts it rests on — `utv` (l4v `valid_cap` of the untyped cap: aligned to its size, at most `untyped_max_bits` = 47
bits, free index within the size), `devf` / `devr` (l4v `valid_untyped` for a device untyped: no ghost object meets
its free part; with no children, none meets its region) — and **`UtDecP.arith`** proves the old field's statement
(MdbUtW's `UtArgs.arithA`, `utGrow.grow`), so the gen-68 tops are unchanged.

(gen 70, ruling of 2026-11-28 11:32Z) The ghost heap `H` holds RAM objects only: `UtAr` asks for the new objects in
the grown heap only for a RAM retype, and `UtDecP.arith` takes the heap itself for a device retype, so gen 69's case
facts `devf` / `devr` are gone (the device-reset vacuity of §73 closed). `utv` and `RegionIn` are no longer case facts:
`UtDecP` carries MdbUtV's invariant `UtRV` (field `ur`), and **`UtDecP.utv`** / `UtRV.rin` read them off it (with
`UtInvA.fib`); `rst` keeps only `ResetOK`. **`untyped.retype.stZFCKG`** is `stZFCK` with any further invariant of the
grown heap (`stZFCK` its instance at `True`, by P0 totality); **`untyped.retype.stZFCRU`** / **`stZFCRdU`** (the two
reset tops' proofs moved there, `stZFCR` / `stZFCRd` their corollaries, statements unchanged) and
**`untyped.decode.stZFCRU`** carry `UtRV` beside `StZ ∧ FrameOK ∧ CoverZ` over the same `∃ H' OS'`.

(gen 71, ruling of 2026-11-28 12:02Z, item 1) `UtDecP`'s `blk` and `rst` are no longer case facts in that form:
`blk` is replaced by the decode's entry invariant itself (field `bxi`, `DecPre.bxi` over the heap's sets) and
**`UtDecP.blk`** reads `BlkOK` off it (QueueRecv's `BXI.blk`); `rst` is replaced by `drop` (QueueHeapDrop's `DropOK`
for the region of a childless RAM untyped) and **`UtDecP.rst`** proves the old field's statement — the cap, its
alignment / size / fit (MdbUtV's `UtRV`, now with `4 ≤ sb`, **`UtRV.ge4`**), the free index (`UtInvA.fib`) and
`RegionOffNodes` (`StZ`'s `KsOffA`). `DropOK` itself (the region's objects dead and unreferenced, the current thread
and SC outside it) is still a case fact: no A64 invariant relates heap objects to the caps naming them (l4v
`if_live_then_nonz_cap` / `sym_refs`); see the a64 handoff §75 for its size and plan.

(gen 75, ruling of 2026-11-28 13:39Z, plan (a)) `UtAr` (def body, in place) also asks the grown heap's exactness (every
object of `H'` is old or, for a RAM retype, a new object at a creation base; `utGrow.exact`), and
**`untyped.retype.stZFCKG`**'s hook `hI` (statement changed in place) receives all four facts of the grown heap. The
creation's start facts are the record **`CrtP`**; **`untyped.retype.stZFCRUG`** / **`stZFCRdUG`** are the reset tops
with a further fact `K` of the sets and state (at the RAM reset's preempted exit and at the creation's end);
`stZFCRU` / `stZFCRdU` are their instances at `K := True` (proofs only).

(gen 142) **`untyped.retype.stZFCRUGB`** (`stZFCRUG`'s body, moved): QueueReset's `resetP1Step_holds` at the restart
state (`ResetOK` as for `reset_untyped.wr`) gives `BlkOK` over the dropped heap at the reset's end to both further
facts; `stZFCRUG` is its projection (statement unchanged).
-/
import Fl4ProofsA64.P1.MdbRstD
import Fl4ProofsA64.P1.MdbUtC
import Fl4ProofsA64.P1.MdbUtW
import Fl4ProofsA64.P1.MdbUtV
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- **The arithmetic of a checked untyped retype** (gen 69's case hypotheses, `stZFA`'s `hdev` … `hcan`), over the
heap `H` the creation starts from and the untyped's free index `fi` there (gen 70: the new objects asked in the grown
heap only for a RAM retype — device frames are no ghost-heap objects, ruling of 2026-11-28 11:32Z). -/
def UtAr (H : Heap) (p sb fi : U64) (dev : Bool) (aligned nt us dest off win : U64) : Prop :=
  (dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14) ∧ aligned.val % 8 = 0 ∧ fi.val < 2 ^ sb.val ∧
    p.val + fi.val ≤ aligned.val ∧ aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val ∧
    (∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l) ∧
    (∀ j, j < win.val → CapRt.Canonical (bjA aligned (zA nt.val us) j)) ∧
    ∃ H' : Heap, (∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val)) ∧
      (∀ q k, H q = some k → H' q = some k) ∧
      (dev = false →
        ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) ∧
      (∀ q k, H' q = some k → H q = some k ∨
        (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k))

/-- (gen 75) **The grown heap has no other objects**: each is an old one or a new object at a creation base. -/
theorem utGrow.exact {H : Heap} {nt us aligned win q : U64} {k : HKind}
    (hq : utGrow H nt us aligned win q = some k) : H q = some k ∨
      ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k := by
  unfold utGrow at hq
  split at hq
  · rename_i hc
    obtain ⟨-, j, hj, rfl⟩ := hc
    exact Or.inr ⟨j, hj, rfl, hq⟩
  · exact Or.inl hq

/-- **The shared premises of the untyped decode** (ruling of 2026-11-28 10:35Z, item 3), at the decode's start `s0`
for the invoked slot `slot` holding `Untyped p sb fi dev`: the bundle and placement, the scheduler invariant
(`BlkOK` over the heap's sets) and debug lists, the current thread running, the extra caps and the slot in `OS`,
the slot a cap slot, the preemption point's word off every slot; for a RAM untyped without children (the reset
runs) QueueHeapDrop's `DropOK` for its region (gen 71; gen 68–70: all of QueueUtRetype's `ResetOK`, now
`UtDecP.rst`); (gen 71) the scheduler invariant as the decode's entry invariant `BXI` (`UtDecP.blk`); (gen 70) the carried untyped-cap invariant `UtRV` (MdbUtV: validity of every live
untyped cap, `RegionIn` of every RAM one), from which gen 68/69's `RegionIn` / `utv` follow (`UtRV.rin`,
`UtDecP.utv`); the retype's arithmetic (`UtAr`) follows (`UtDecP.arith`, gen 69). -/
structure UtDecP (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Sg Rp Nt OS : Set U64) (s0 : S)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot p sb fi : U64) (dev : Bool) : Prop where
  heap : HeapOK H
  os : OSOK H.tcbs H.omega Sg OS
  win : WinOK H.tcbs H.omega
  ty : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0
  stz : StZ st H Cs OS s0
  fr : FrameOK st H OS s0
  cz : CoverZ st OS s0
  bxi : ∃ Ac, BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0
  dbg : DbgTz st H.tcbs Cs s0
  run : Runnable (L.mem s0 (Fl4ProofsA64.P1.stA (L.curW s0)))
  core0 : 0#u64 ∈ Cs
  ext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS
  src : slot ∈ OS
  cap : capA st s0 slot = .Untyped p sb fi dev
  slotw : CapSlotW H.tcbs H.omega H.frame slot
  wu : WuApart OS (L.ksb s0)
  drop : dev = false → (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) →
    DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s0
  ur : UtRV st H OS s0

/-- **Gen 69's `utv`** (the untyped cap's validity) from the carried `UtRV` and `MdbST`'s `UtInvA.fib`. -/
theorem UtDecP.utv {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev) :
    p.val % 2 ^ sb.val = 0 ∧ sb.val ≤ 47 ∧ fi.val ≤ 2 ^ sb.val :=
  R.ur.utv R.stz.1.1 R.src R.cap

/-- (gen 71) **`BlkOK` at the decode's start from the decode's entry invariant** `BXI` (`DecPre.bxi` over the heap's
sets; QueueRecv's `BXI.blk`: the same five invariants). -/
theorem UtDecP.blk {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev) :
    ∃ Ac, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 :=
  let ⟨Ac, h⟩ := R.bxi; ⟨Ac, h.blk⟩

/-- (gen 71) **QueueUtRetype's `ResetOK` at the decode's start** (gen 68's former field `rst`, same statement): the
slot's cap (`cap`), its alignment and size (`UtRV`: aligned, 4 ≤ `sb` ≤ 47, hence the fit below `2^64`, MdbUtW's
`al_fit`), the free index within the size (`UtInvA.fib`), the region off the nodes and the kernel-global area (`StZ`'s
`KsOffA`); only the objects' droppability (`DropOK`, field `drop`) is still a case fact. -/
theorem UtDecP.rst {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev) :
    dev = false → (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) → ResetOK st H Cs s0 slot p sb fi dev := by
  intro hd he
  subst hd
  obtain ⟨hal, h47, hfi⟩ := R.utv
  have h4 := R.ur.ge4 R.src R.cap
  exact ⟨by rw [capA_eq, R.cap], hal, al_fit hal (by omega) p.bv.isLt, R.drop rfl he,
    R.stz.2.2 slot R.src p sb fi R.cap, hfi, h4, by omega⟩

/-- **The retype's arithmetic and heap growth from the record** (gen 69, the former field `arith`): MdbUtW's
`UtArgs.arithA` (the decode's checks and `utv`) and, for a RAM untyped, `utGrow.grow` over the heap after the optional
reset — free of the creation's window by `ValidUntypedA` (no reset) or the reset's drop (reset); (gen 70) for a
device untyped the heap itself (no ghost objects created, so no device freeness asked). -/
theorem UtDecP.arith {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev) :
    ∀ (reset : Bool) (aligned nt us dest off win : U64),
      UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win →
      UtAr (utHeap H (reset && !dev) p sb) p sb (if reset then 0#u64 else fi) dev aligned nt us dest off win := by
  intro reset aligned nt us dest off win hU
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, hPM⟩ := UtArgs.arithA R.ty R.ext R.cap R.utv hU
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  obtain ⟨hn, hus, -⟩ := untyped.retype_size.okA ers
  cases dev
  · have hfree : ∀ q k, utHeap H (reset && !false) p sb q = some k →
        q.val + 2 ^ k.bits ≤ p.val + (if reset then 0#u64 else fi).val ∨ p.val + 2 ^ sb.val ≤ q.val := by
      intro q k hq
      cases reset <;> simp only [utHeap, Bool.false_and, Bool.true_and, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte] at hq ⊢
      · exact R.stz.1.2.2.1 slot R.src p sb fi R.cap q k hq
      · obtain ⟨hnd, hq'⟩ := Heap.drop_eq_some.1 hq
        unfold RegionD MeetsR at hnd
        rw [hq'] at hnd
        simp only [Option.elim, not_not] at hnd
        show _ ≤ p.val + (0#u64 : U64).val ∨ _
        simpa using hnd
    obtain ⟨g1, g2, g3⟩ := utGrow.grow hn hus hfree hA0 hAw hPM
    exact ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, _, g1, g2, fun _ => g3, fun q k hq =>
      (utGrow.exact hq).imp id fun h => ⟨rfl, h⟩⟩
  · -- a device retype leaves the ghost heap unchanged (ruling item 1)
    exact ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, _, fun q k hq => Or.inl hq, fun q k hq => hq, fun h => (by cases h),
      fun q k hq => Or.inl hq⟩

section arch
variable {A : Type _} {ar : machine.Arch A}

/-- The restart's facts shared by both reset tops: the bundle, the scheduler invariant, the debug lists, `BlkOK`
and the slot's childlessness at the restart state. -/
theorem UtDecP.restart {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    (he : ∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) :
    ∃ (Ac : Set U64) (Q : U64 → U64 → List U64) (Rq : U64 → List U64),
      SchedQueuesInvX st H.tcbs Cs H.omega H ∅ s0 Q Rq ∧ OSKeep st OS s0 s2 ∧
      WritesIn st s0 s2 (fun b => b = Fl4ProofsA64.P1.stA (L.curW s0) ∨
        b = L.nodeAt s0 (L.cpu s0) layout.node.SCHED_ACTION) ∧
      (L.actionW s2 = L.actionW s0 ∨ L.actionW s2 = sched.ACTION_CHOOSE_NEW) ∧
      SchedQueuesInvX st H.tcbs Cs H.omega H {y | y ∈ (∅ : Set U64) ∧ y ≠ L.curW s0} s2 Q Rq ∧
      DbgTz st H.tcbs Cs s2 ∧ StZ st H Cs OS s2 ∧ FrameOK st H OS s2 ∧ CoverZ st OS s2 ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      capA st s2 slot = .Untyped p sb fi dev ∧ WuApart OS (L.ksb s2) ∧
      (∀ G par, TreeA st OS G par s0 → ∀ y, ¬ Mdb.Desc par y slot) ∧
      (∀ G par, TreeA st OS G par s2 → ∀ y, ¬ Mdb.Desc par y slot) := by
  obtain ⟨Ac, hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  obtain ⟨q2, hDb2⟩ := restart_qd q R.dbg (runnable_ok R.run).1 e
  have hb2 := sched.set_thread_state.restart_blk (Es := ∅) s0 (L.curW s0) hb q.curT (runnable_ok R.run).1
    (runnable_ok R.run).2
  have hv := sched.set_thread_state.vckW2 s0 (L.curW s0) sched.TS_RESTART q.tcbs (q.nodes _ q.cur) q.curT
  rw [e, WP.spec_ok] at hb2 hv
  obtain ⟨v, he⟩ := he
  cases v
  have hrev : obj.Slot.revocable st slot s0 = ok true := R.stz.1.2.1 slot R.src (by rw [R.cap]; rfl)
  have hnd0 : ∀ G par, TreeA st OS G par s0 → ∀ y, ¬ Mdb.Desc par y slot := fun G par hT =>
    cdt.ensure_no_children.noDesc R.os hT R.src R.cap hrev he
  have ksym : OSKeep st OS s2 s0 := fun y hy =>
    ⟨(k y hy).1.symm, (k y hy).2.1.symm, (k y hy).2.2.1.symm, (k y hy).2.2.2.symm⟩
  exact ⟨Ac, Q, Rq, q, k, w, hv.2.1, q2, hDb2, StZ.restart R.heap R.os q R.stz k w, R.fr.keepO k, R.cz.keepO k w.1,
    hb2.1, by rw [k.capA R.src]; exact R.cap, by rw [w.1]; exact R.wu, hnd0,
    fun G par hT => hnd0 G par (hT.keepO ksym)⟩

/-- Node 0's debug-list head at the restart state is no dropped TCB. -/
theorem nw_kept {D : U64 → Prop} {s2 : S} (P : DropOK st H D Cs s2) (h0 : 0#u64 ∈ Cs)
    (hDb : DbgTz st H.tcbs Cs s2) :
    L.mem s2 (nwA st s2) = 0#u64 ∨ (H.drop D) (L.mem s2 (nwA st s2)) = some .tcb := by
  rcases hDb.dh _ h0 with h | h
  · exact Or.inl h
  · right
    have h' : H (L.mem s2 (nwA st s2)) = some .tcb := h
    rw [Heap.drop_of_not ((P.node _ h0).2.2 (by rw [h']; simp))]; exact h'

/-- (gen 75) **The creation's start facts** (`untyped.retype.stZFCKG`'s hypotheses as one record): the sets `H1` /
`OS1` the reset left (or the decode's), the bundle there, the source slot and cap, the type / size bounds, the
retype's arithmetic, node 0 placed with its debug head off every cap-slot word and null or a heap TCB, the
destination slots in `OS1`, null, canonical and covered by a CNode cap. -/
structure CrtP (st : machine.Store S) [L : LawfulStore st] (H1 : Heap) (Cs Sg OS1 : Set U64) (s1 : S)
    (slot p sb fi1 : U64) (dev : Bool) (aligned nt us dest off win : U64) : Prop where
  heap : HeapOK H1
  os : OSOK H1.tcbs H1.omega Sg OS1
  stz : StZ st H1 Cs OS1 s1
  fr : FrameOK st H1 OS1 s1
  cz : CoverZ st OS1 s1
  src : slot ∈ OS1
  cap : capA st s1 slot = .Untyped p sb fi1 dev
  hn : nt.val < 15
  hus : us.val < 64
  hz : (zA nt.val us).val < 64
  ar : UtAr H1 p sb fi1 dev aligned nt us dest off win
  core0 : 0#u64 ∈ Cs
  n0 : NodePlaced st H1.tcbs s1 0#u64
  nc : ¬ W7.CapW H1.tcbs H1.omega Sg (nwA st s1)
  hd : L.mem s1 (nwA st s1) = 0#u64 ∨ H1 (L.mem s1 (nwA st s1)) = some .tcb
  dO : ∀ j, j < win.val → djA dest off j ∈ OS1
  dn : ∀ j, j < win.val → capA st s1 (djA dest off j) = .Null
  dc : ∀ j, j < win.val → obj.sext48 (djA dest off j) = ok (djA dest off j)
  zO : ∀ j, j < win.val → ∃ z ∈ OS1, ∃ p' r' g' b',
    capA st s1 z = .CNode p' r' g' b' ∧ CovBy (.CNode p' r' g' b') (djA dest off j)

set_option maxHeartbeats 1000000 in
/-- (gen 70) **`stZFCK` with any further invariant `I` of the grown heap**: `I H' OS1` after the creation for every
grown heap `H'` of the old objects plus objects in the window (`hI`), carried with the same `H'`. -/
theorem untyped.retype.stZFCKG (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} (hH1 : HeapOK H1)
    (hO1 : OSOK H1.tcbs H1.omega Sg OS1) {s1 : S} (hS1 : StZ st H1 Cs OS1 s1) (hF1 : FrameOK st H1 OS1 s1)
    (hC1 : CoverZ st OS1 s1) (a1 : A) {slot p sb fi1 : U64} {dev : Bool} (hsrc : slot ∈ OS1)
    (hci : capA st s1 slot = .Untyped p sb fi1 dev) {aligned nt us dest off win : U64} (hn : nt.val < 15)
    (hus : us.val < 64) (hz : (zA nt.val us).val < 64) (hAr : UtAr H1 p sb fi1 dev aligned nt us dest off win)
    (h0 : 0#u64 ∈ Cs) (hN0 : NodePlaced st H1.tcbs s1 0#u64) (hnC : ¬ W7.CapW H1.tcbs H1.omega Sg (nwA st s1))
    (hhd0 : L.mem s1 (nwA st s1) = 0#u64 ∨ H1 (L.mem s1 (nwA st s1)) = some .tcb)
    (hdO : ∀ j, j < win.val → djA dest off j ∈ OS1)
    (hdn : ∀ j, j < win.val → capA st s1 (djA dest off j) = .Null)
    (hdc : ∀ j, j < win.val → obj.sext48 (djA dest off j) = ok (djA dest off j))
    (hzO : ∀ j, j < win.val → ∃ z ∈ OS1, ∃ p' r' g' b',
      capA st s1 z = .CNode p' r' g' b' ∧ CovBy (.CNode p' r' g' b') (djA dest off j)) (I : Heap → Set U64 → S → Prop)
    (hI : ∀ H' : Heap, (∀ q k, H' q = some k → H1 q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val)) →
      (∀ q k, H1 q = some k → H' q = some k) →
      (dev = false →
        ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) →
      (∀ q k, H' q = some k → H1 q = some k ∨
        (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)) →
      untyped.retype st ar s1 a1 slot false aligned nt us dest off win dev ⦃ r => I H' OS1 r.2.1 ⦄) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win dev ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ∧
        I H' OS' r.2.1 ⦄ := by
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, H', hH', hHH', hHn, hEx⟩ := hAr
  obtain ⟨hSA, -, hK1⟩ := id hS1
  obtain ⟨hS1', -, hV1, hUZ1, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, hNl1, -, hTr1, hUi1⟩ := id hS1'
  have hnA := nodeAt_aligned hN0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 h0 hN0 (by rw [debug_val]; omega)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (untyped.retype.stZ hA hH1 hO1 hS1 a1 hsrc hci nt us dest off win aligned dev
      rfl hn hz hdev hal hfi hA0 hAw hH' h0 hN0 hnC hhd0 hdO hdn hdc hinj hcan hus (fun j hj => by
        obtain ⟨z, hz, p', r', g', b', ez, hcv⟩ := hzO j hj
        exact ⟨z, hz, by rw [ez]; exact hcv⟩))
    (WP.spec_and (untyped.retype.fr hA hH1 hO1 hS1 hF1 hHH' a1 hsrc hci nt us dest off win aligned dev rfl hn hz
      hdev hal hfi hA0 hAw hHn h0 hN0 hnC hhd0 hdO hdn hdc hinj hcan hus)
    (untyped.retype.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hA hH1 hO1 ⟨hM1, hTr1, hUi1⟩ hNl1 hV1 hUZ1 hC1
      a1 hsrc hci nt us dest off win aligned dev rfl hn hz hdev hal hfi hA0 hAw hnA hnC hnF hhd0 hdO hdn hdc hinj
      hcan hus (fun j hj => by
        obtain ⟨z, hz, p', r', g', b', ez, hcv⟩ := hzO j hj
        exact ⟨z, hz, by rw [ez]; exact CovZ.cnode hcv⟩)))) (hI H' hH' hHH' hHn hEx)) ?_
  rintro r' ⟨⟨⟨-, h1⟩, h2, -, h3⟩, h4⟩
  exact ⟨H', _, h1, h2, h3, h4⟩

set_option maxHeartbeats 1000000 in
/-- **The creation from the reset's exit** (both reset tops): MdbZK's `untyped.retype.stZ`, MdbNHO's `fr` and
MdbCovR's `covR` at `CovZ` over the sets `H1` / `OS1` the reset left, the destination covered by a CNode cap. -/
theorem untyped.retype.stZFCK (hA : P0.ArchTotal ar) {H1 : Heap} {OS1 : Set U64} (hH1 : HeapOK H1)
    (hO1 : OSOK H1.tcbs H1.omega Sg OS1) {s1 : S} (hS1 : StZ st H1 Cs OS1 s1) (hF1 : FrameOK st H1 OS1 s1)
    (hC1 : CoverZ st OS1 s1) (a1 : A) {slot p sb fi1 : U64} {dev : Bool} (hsrc : slot ∈ OS1)
    (hci : capA st s1 slot = .Untyped p sb fi1 dev) {aligned nt us dest off win : U64} (hn : nt.val < 15)
    (hus : us.val < 64) (hz : (zA nt.val us).val < 64) (hAr : UtAr H1 p sb fi1 dev aligned nt us dest off win)
    (h0 : 0#u64 ∈ Cs) (hN0 : NodePlaced st H1.tcbs s1 0#u64) (hnC : ¬ W7.CapW H1.tcbs H1.omega Sg (nwA st s1))
    (hhd0 : L.mem s1 (nwA st s1) = 0#u64 ∨ H1 (L.mem s1 (nwA st s1)) = some .tcb)
    (hdO : ∀ j, j < win.val → djA dest off j ∈ OS1)
    (hdn : ∀ j, j < win.val → capA st s1 (djA dest off j) = .Null)
    (hdc : ∀ j, j < win.val → obj.sext48 (djA dest off j) = ok (djA dest off j))
    (hzO : ∀ j, j < win.val → ∃ z ∈ OS1, ∃ p' r' g' b',
      capA st s1 z = .CNode p' r' g' b' ∧ CovBy (.CNode p' r' g' b') (djA dest off j)) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win dev ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ⦄ :=
  WP.spec_mono (untyped.retype.stZFCKG hA hH1 hO1 hS1 hF1 hC1 a1 hsrc hci hn hus hz hAr h0 hN0 hnC hhd0 hdO hdn hdc
    hzO (fun _ _ _ => True) fun _ _ _ _ _ => WP.spec_mono
      (P0.untyped.retype.p0 st ar s1 a1 slot false aligned nt us dest off win dev L.total hA) fun _ _ => trivial)
    fun _ ⟨H', OS', h1, h2, h3, _⟩ => ⟨H', OS', h1, h2, h3⟩

set_option maxHeartbeats 4000000 in
/-- (gen 142) **`stZFCRUG` with `BlkOK` over the dropped heap at the reset's end** (QueueReset's `resetP1Step_holds`
from the restart state's `BlkOK` / `ResetOK`, given to both further facts; `stZFCRUG`'s body, moved); `stZFCRUG` is
its projection. -/
theorem untyped.retype.stZFCRUGB (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi false)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win)
    (K : Heap → Set U64 → S → Prop)
    (hK : ∀ (s1 : S) (i : U64), capA st s1 slot = .Untyped p sb i false →
      WritesIn st s2 s1 (RstW st s2 slot p sb) →
      (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ slot → capA st s1 y = capA st s0 y) →
      (∃ Ac1, BlkOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs Cs
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).frame (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).replies
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).ntfns
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scBits Ac1 s1) →
      K (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s1)
    (hI : ∀ (s1 : S) (a1 : A), WritesIn st s2 s1 (RstW st s2 slot p sb) →
      (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ slot → capA st s1 y = capA st s0 y) →
      (∃ Ac1, BlkOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs Cs
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).frame (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).replies
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scs (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).ntfns
        (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).scBits Ac1 s1) →
      CrtP st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs Sg (OffR p.val (p.val + 2 ^ sb.val) OS) s1 slot p sb
        0#u64 false aligned nt us dest off win → ∀ H' : Heap,
      (∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
        (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val)) →
      (∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k → H' q = some k) →
      (false = false →
        ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) →
      (∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
        (false = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)) →
      untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
        K H' (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ⦄) :
    untyped.retype st ar s2 a slot true aligned nt us dest off win false ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ∧
        UtRV st H' OS' r.2.1 ∧ K H' OS' r.2.1 ⦄ := by
  have hH := R.heap
  have hO := R.os
  have hsrc := R.src
  have hcs := R.cap
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨Ac, Q, Rq, q, k, w, hact, q2, hDb2, hSt2, hF2, hCZ2, hb2, hcs2, hW2, hnd0, hnd2⟩ := R.restart e he
  obtain ⟨hcap0, hpal, hfit, P0, hnode0, hsz⟩ := R.rst rfl he
  have hRin := R.ur.rin R.src R.cap
  have P2 := DropOK.restart P0 q w hact
  have hnode2 : RegionOffNodes st Cs s2 p.val (p.val + 2 ^ sb.val) := by
    unfold RegionOffNodes LawfulStore.nodeBase at hnode0 ⊢; rw [w.1]; exact hnode0
  have hRk2 : ResetOK st H Cs s2 slot p sb fi false := ⟨by rw [capA_eq, hcs2], hpal, hfit, P2, hnode2, hsz⟩
  obtain ⟨hxO, -, -, -, -, -, hnull⟩ := reset_startS hSt2.1 hsrc hcs2 hnd2 (not_islN_region q2 hnode2)
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hz : (zA nt.val us).val < 64 := by rw [← hval]; exact hv64
  have hAr : UtAr (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb 0#u64 false aligned nt us dest off win :=
    R.arith _ _ _ _ _ _ _ hU
  have hS0 := R.stz.1.1
  obtain ⟨G0, par0, hM0, -, -, -, -, hTr0, hU0⟩ := id hS0
  have hdc' := untyped.retype_dest.covC hO R.ty hS0 (R.ext x hxm hx0) erd
  have hdn0 := UtArgs.hdn R.ty R.ext hU
  apply untyped.retype.resetT
  refine WP.spec_mono (WP.spec_and (untyped.reset_untyped.stZFC hA hH hO hb2 R.slotw hRk2 hSt2 hF2 hCZ2 hsrc hnd2
    (R.ur.rin R.src R.cap) hW2 a) (WP.spec_and (untyped.reset_untyped.wr hA hb2 R.slotw hRk2 a)
    (resetP1Step_holds (st := st) hA H Cs Ac s2 a slot p sb fi false hb2 hRk2.1 R.slotw hpal hfit P2 hnode2 hsz))) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨hS1, hF1, hC1⟩, i, hci, hi0⟩, hw1, H2, Ac2, hbR, hsh, -, -⟩
  dsimp only at hS1 hF1 hC1 hci hw1 hbR ⊢
  have e2 := reset_heap_eq hsh
  subst e2
  have keep : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ slot → capA st s1 y = capA st s0 y :=
    fun y hy hyx => (capA_keepRst hO q2 hW2 hsrc hw1 hy hyx).trans (k.capA hy.1)
  have hR1 : UtRV st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s1 := by
    refine UtRV.mono (H := H) (fun y hy => ?_) fun q k hq => (Heap.drop_eq_some.1 hq).2
    by_cases hyx : y = slot
    · rw [hyx, hci]
      have h1 := R.ur slot R.src
      rw [hcs] at h1
      exact h1.fi
    · rw [keep y hy hyx]; exact R.ur y hy.1
  refine ⟨fun hok => ?_, fun e' _ => ⟨_, _, hS1, hF1, hC1, hR1, hK s1 i hci hw1 keep ⟨Ac2, hbR⟩⟩⟩
  have hi := hi0 hok
  subst hi
  have hHd : HeapOK (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) := hH.drop
  have hOd := OSOK.dropR hH hO hRin
  have hN2 := q2.nodes _ R.core0
  have hN0 : NodePlaced st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs s1 0#u64 := by
    have h := hN2.ksb hw1.1
    exact ⟨h.align, h.fits, fun t ht => h.disj t (Heap.mem_tcbs_drop.1 ht).1⟩
  have enw : nwA st s1 = nwA st s2 := nodeAt_of_ksb hw1.1 _ _
  have hnC : ¬ W7.CapW (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).tcbs
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).omega Sg (nwA st s1) := fun hb => by
    rw [enw] at hb
    have hb' : W7.CapW H.tcbs H.omega Sg (nwA st s2) := by
      rcases hb with ⟨t, ht, K, hK, e'⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨t, (Heap.mem_tcbs_drop.1 ht).1, K, hK, e'⟩
      · exact Or.inr ⟨Heap.omega_drop_sub h1, h2⟩
    exact capw_ne_node q2 hb' R.core0 (by rw [debug_val]; omega) rfl
  have hnv : (nwA st s2).val = L.nodeBase s2 0#u64 + 88 := by
    rw [nodeAt_val hN2 (off := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega), debug_val]
  have hmn : L.mem s1 (nwA st s1) = L.mem s2 (nwA st s2) := by
    rw [enw]
    refine hw1.mem_eq (nodeAt_aligned hN2 (by rw [debug_val]; omega) (by rw [debug_val])) ?_
    rintro (⟨h1, h2⟩ | (e' | e') | hp)
    · rcases hnode2.1 _ R.core0 with g | g <;> omega
    · exact capw_ne_node q2 (hO.cw0 hsrc) R.core0 (o := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega) e'.symm
    · exact capw_ne_node q2 (hO.cw hsrc (k := 8#u64) (by simp) (by simp)) R.core0 (o := layout.node.DEBUG_TCBS)
        (by rw [debug_val]; omega) e'.symm
    · rcases hp with e' | e' | e'
      · have h3 := congrArg UScalar.val e'
        rw [ks_val q2 (o := layout.ks.WORK_UNITS) (by simp [layout.ks.WORK_UNITS])] at h3
        have : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
        simp only [LawfulStore.nodeBase] at hnv
        omega
      · unfold LawfulStore.nodeA at e'
        exact node_ne_node hN2 (q2.nodes _ q2.cur) (o := layout.node.DEBUG_TCBS) (o' := layout.node.CUR_TIME)
          (by rw [debug_val]; omega) (by simp [layout.node.CUR_TIME])
          (fun _ => by rw [debug_val]; simp [layout.node.CUR_TIME]) (congrArg UScalar.val e')
      · unfold LawfulStore.nodeA at e'
        exact node_ne_node hN2 (q2.nodes _ q2.cur) (o := layout.node.DEBUG_TCBS) (o' := layout.node.CONSUMED)
          (by rw [debug_val]; omega) (by simp [layout.node.CONSUMED])
          (fun _ => by rw [debug_val]; simp [layout.node.CONSUMED]) (congrArg UScalar.val e')
  have hhd0 : L.mem s1 (nwA st s1) = 0#u64 ∨
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (L.mem s1 (nwA st s1)) = some .tcb := by
    rw [hmn]; exact nw_kept P2 R.core0 hDb2
  have hdO : ∀ j, j < win.val → djA dest off j ∈ OffR p.val (p.val + 2 ^ sb.val) OS := fun j hj => by
    obtain ⟨hdj, z, hz, p', r', g', b', ez, hcv⟩ := hdc' j hj
    exact ⟨hdj, reset_offCov hU0 hsrc hcs (hnd0 G0 par0 ⟨hM0, hTr0, hU0⟩) hz (by rw [ez]; exact hcv)⟩
  have hzO : ∀ j, j < win.val → ∃ z ∈ OffR p.val (p.val + 2 ^ sb.val) OS, ∃ p' r' g' b',
      capA st s1 z = .CNode p' r' g' b' ∧ CovBy (.CNode p' r' g' b') (djA dest off j) := fun j hj => by
    obtain ⟨-, z, hz, p', r', g', b', ez, hcv⟩ := hdc' j hj
    have hz' : z ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by
      by_contra hn'
      have := hnull z hz hn'
      rw [k.capA hz, ez] at this; cases this
    have hzx : z ≠ slot := fun e' => by rw [e', hcs] at ez; cases ez
    exact ⟨z, hz', p', r', g', b', by rw [keep z hz' hzx, ez], hcv⟩
  have hdn : ∀ j, j < win.val → capA st s1 (djA dest off j) = .Null := fun j hj => by
    have hdx : djA dest off j ≠ slot := fun e' => by have := hdn0 j hj; rw [e', hcs] at this; cases this
    rw [keep _ (hdO j hj) hdx]; exact hdn0 j hj
  have hdc : ∀ j, j < win.val → obj.sext48 (djA dest off j) = ok (djA dest off j) :=
    fun j hj => hO.canon R.win (hdO j hj).1
  have hzl := UtArgs.zalA R.ty R.ext hcs R.utv hU
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := id hAr
  exact untyped.retype.stZFCKG hA hHd hOd hS1 hF1 hC1 a1 hxO hci hn hus hz hAr R.core0 hN0 hnC hhd0 hdO hdn hdc
    hzO (fun H' OS' s' => UtRV st H' OS' s' ∧ K H' OS' s') fun H' hH' hHH' hHn hEx => WP.spec_and
      (untyped.retype.ur hA hHd hOd hS1 hR1 a1 hxO hci nt us
      dest off win aligned false rfl hn hz hdev hal hfi hA0 hAw hH' hzl.1 hzl.2
      (by rw [← hval]; exact untyped.retype_size.ge4 ers) R.core0 hN0 hnC hhd0 hdO hdn hdc hinj hcan hus)
      (hI s1 a1 hw1 keep ⟨Ac2, hbR⟩ ⟨hHd, hOd, hS1, hF1, hC1, hxO, hci, hn, hus, hz, hAr, R.core0, hN0, hnC, hhd0, hdO, hdn,
        hdc, hzO⟩ H' hH' hHH' hHn hEx)

set_option maxHeartbeats 4000000 in
/-- **The reset branch of the untyped decode for a RAM untyped** (module docstring): the reset over the restart
state's facts (`ResetOK` / `BlkOK` / `WuApart` derived from the decode's start), then the creation over the shrunk
sets; (gen 70) with `UtRV` carried (MdbUtV: kept along the reset's drop, then `untyped.retype.ur`); (gen 75) with any
further fact `K` of the sets and state: at the reset's preempted exit (`hK`, from the slot's cap, the reset's words
`RstW` and the kept caps) and at the creation's end (`hI`, from the same facts, the creation's start record `CrtP`
and the grown heap's facts). -/
theorem untyped.retype.stZFCRUG (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi false)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win)
    (K : Heap → Set U64 → S → Prop)
    (hK : ∀ (s1 : S) (i : U64), capA st s1 slot = .Untyped p sb i false →
      WritesIn st s2 s1 (RstW st s2 slot p sb) →
      (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ slot → capA st s1 y = capA st s0 y) →
      K (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s1)
    (hI : ∀ (s1 : S) (a1 : A), WritesIn st s2 s1 (RstW st s2 slot p sb) →
      (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ slot → capA st s1 y = capA st s0 y) →
      CrtP st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs Sg (OffR p.val (p.val + 2 ^ sb.val) OS) s1 slot p sb
        0#u64 false aligned nt us dest off win → ∀ H' : Heap,
      (∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
        (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val)) →
      (∀ q k, (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k → H' q = some k) →
      (false = false →
        ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) →
      (∀ q k, H' q = some k → (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) q = some k ∨
        (false = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)) →
      untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
        K H' (OffR p.val (p.val + 2 ^ sb.val) OS) r.2.1 ⦄) :
    untyped.retype st ar s2 a slot true aligned nt us dest off win false ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ∧
        UtRV st H' OS' r.2.1 ∧ K H' OS' r.2.1 ⦄ :=
  untyped.retype.stZFCRUGB hA R e a hU K (fun s1 i h1 h2 h3 _ => hK s1 i h1 h2 h3) fun s1 a1 h1 h2 _ => hI s1 a1 h1 h2

/-- **The reset branch of the untyped decode for a RAM untyped** (module docstring): the reset over the restart
state's facts (`ResetOK` / `BlkOK` / `WuApart` derived from the decode's start), then the creation over the shrunk
sets; (gen 70) with `UtRV` carried (MdbUtV: kept along the reset's drop, then `untyped.retype.ur`); (gen 75)
`stZFCRUG` at `K := True`. -/
theorem untyped.retype.stZFCRU (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi false)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win) :
    untyped.retype st ar s2 a slot true aligned nt us dest off win false ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ∧
        UtRV st H' OS' r.2.1 ⦄ :=
  WP.spec_mono (untyped.retype.stZFCRUG hA R e a hU (fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
    fun s1 a1 _ _ _ _ _ _ _ _ => WP.spec_mono
      (P0.untyped.retype.p0 st ar s1 a1 slot false aligned nt us dest off win false L.total hA) fun _ _ => trivial)
    fun _ ⟨H', OS', h1, h2, h3, h4, _⟩ => ⟨H', OS', h1, h2, h3, h4⟩

/-- **The reset branch of the untyped decode for a RAM untyped** (module docstring): the reset over the restart
state's facts (`ResetOK` / `BlkOK` / `WuApart` derived from the decode's start), then the creation over the shrunk
sets. -/
theorem untyped.retype.stZFCR (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi false)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi false true aligned nt us dest off win) :
    untyped.retype st ar s2 a slot true aligned nt us dest off win false ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ⦄ :=
  WP.spec_mono (untyped.retype.stZFCRU hA R e a hU) fun _ ⟨H', OS', h1, h2, h3, _⟩ => ⟨H', OS', h1, h2, h3⟩

set_option maxHeartbeats 2000000 in
/-- **The reset branch of the untyped decode for a device untyped**: the reset only rewrites the cap
(`untyped.reset_untyped.devZ`), the creation runs over the same sets; (gen 70) with `UtRV` carried (the device
retype adds no ghost object); (gen 75) with any further fact `K` of the sets and state at the creation's end
(`hI`, from the slot's new cap, the reset's words — the slot's two — and the kept caps, the creation's start record
`CrtP` and the grown heap's facts); the device reset has no preempted exit. -/
theorem untyped.retype.stZFCRdUG (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi true)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi true true aligned nt us dest off win)
    (K : Heap → Set U64 → S → Prop)
    (hI : ∀ (s1 : S) (a1 : A), WritesIn st s2 s1 (fun w => w = slot ∨ w = wa slot 8#u64) →
      (∀ y ∈ OS, y ≠ slot → capA st s1 y = capA st s0 y) →
      CrtP st H Cs Sg OS s1 slot p sb 0#u64 true aligned nt us dest off win → ∀ H' : Heap,
      (∀ q k, H' q = some k → H q = some k ∨
        (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val)) →
      (∀ q k, H q = some k → H' q = some k) →
      (true = false →
        ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) →
      (∀ q k, H' q = some k → H q = some k ∨
        (true = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)) →
      untyped.retype st ar s1 a1 slot false aligned nt us dest off win true ⦃ r => K H' OS r.2.1 ⦄) :
    untyped.retype st ar s2 a slot true aligned nt us dest off win true ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ∧
        UtRV st H' OS' r.2.1 ∧ K H' OS' r.2.1 ⦄ := by
  have hH := R.heap
  have hO := R.os
  have hsrc := R.src
  have hcs := R.cap
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, -⟩ := id hU
  obtain ⟨Ac, Q, Rq, q, k, w, hact, q2, hDb2, hSt2, hF2, hCZ2, hb2, hcs2, hW2, hnd0, hnd2⟩ := R.restart e (hrs.1 rfl)
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hz : (zA nt.val us).val < 64 := by rw [← hval]; exact hv64
  have hAr : UtAr H p sb 0#u64 true aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
  have hS0 := R.stz.1.1
  have hdc' := untyped.retype_dest.covC hO R.ty hS0 (R.ext x hxm hx0) erd
  have hdn0 := UtArgs.hdn R.ty R.ext hU
  apply untyped.retype.resetT
  refine WP.spec_mono (untyped.reset_untyped.devZ ar hH hO hSt2 hF2 hCZ2 hsrc hcs2 hnd2 a) ?_
  rintro ⟨r, s1, a1⟩ ⟨hok1, -, ⟨hS1, hF1, hC1⟩, hci, hk1, hw1⟩
  dsimp only at hS1 hF1 hC1 hci hk1 hw1 ⊢
  have keep : ∀ y ∈ OS, y ≠ slot → capA st s1 y = capA st s0 y := fun y hy hyx => (hk1 y hy hyx).trans (k.capA hy)
  have hR1 : UtRV st H OS s1 := fun y hy => by
    by_cases hyx : y = slot
    · rw [hyx, hci]
      have h1 := R.ur slot R.src
      rw [hcs] at h1
      exact h1.fi
    · rw [keep y hy hyx]; exact R.ur y hy
  refine ⟨fun _ => ?_, fun e' he => by simp only at hok1 he; rw [hok1] at he; cases he⟩
  have hN2 := q2.nodes _ R.core0
  have hN0 : NodePlaced st H.tcbs s1 0#u64 := hN2.ksb hw1.1
  have enw : nwA st s1 = nwA st s2 := nodeAt_of_ksb hw1.1 _ _
  have hnC : ¬ W7.CapW H.tcbs H.omega Sg (nwA st s1) := fun hb => by
    rw [enw] at hb; exact capw_ne_node q2 hb R.core0 (by rw [debug_val]; omega) rfl
  have hhd0 : L.mem s1 (nwA st s1) = 0#u64 ∨ H (L.mem s1 (nwA st s1)) = some .tcb := by
    have hm : L.mem s1 (nwA st s1) = L.mem s2 (nwA st s2) := by
      rw [enw]
      refine hw1.mem_eq (nodeAt_aligned hN2 (by rw [debug_val]; omega) (by rw [debug_val])) ?_
      rintro (e' | e')
      · exact capw_ne_node q2 (hO.cw0 hsrc) R.core0 (o := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega)
          e'.symm
      · exact capw_ne_node q2 (hO.cw hsrc (k := 8#u64) (by simp) (by simp)) R.core0 (o := layout.node.DEBUG_TCBS)
          (by rw [debug_val]; omega) e'.symm
    rw [hm]; exact hDb2.dh _ R.core0
  have hdO : ∀ j, j < win.val → djA dest off j ∈ OS := fun j hj => (hdc' j hj).1
  have hzO : ∀ j, j < win.val → ∃ z ∈ OS, ∃ p' r' g' b',
      capA st s1 z = .CNode p' r' g' b' ∧ CovBy (.CNode p' r' g' b') (djA dest off j) := fun j hj => by
    obtain ⟨-, z, hz, p', r', g', b', ez, hcv⟩ := hdc' j hj
    have hzx : z ≠ slot := fun e' => by rw [e', hcs] at ez; cases ez
    exact ⟨z, hz, p', r', g', b', by rw [keep z hz hzx, ez], hcv⟩
  have hdn : ∀ j, j < win.val → capA st s1 (djA dest off j) = .Null := fun j hj => by
    have hdx : djA dest off j ≠ slot := fun e' => by have := hdn0 j hj; rw [e', hcs] at this; cases this
    rw [keep _ (hdO j hj) hdx]; exact hdn0 j hj
  have hdc : ∀ j, j < win.val → obj.sext48 (djA dest off j) = ok (djA dest off j) :=
    fun j hj => hO.canon R.win (hdO j hj)
  have hzl := UtArgs.zalA R.ty R.ext hcs R.utv hU
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := id hAr
  exact untyped.retype.stZFCKG hA hH hO hS1 hF1 hC1 a1 hsrc hci hn hus hz hAr R.core0 hN0 hnC hhd0 hdO hdn hdc hzO
    (fun H' OS' s' => UtRV st H' OS' s' ∧ K H' OS' s') fun H' hH' hHH' hHn hEx => WP.spec_and
      (untyped.retype.ur hA hH hO hS1 hR1 a1 hsrc hci nt us dest off
      win aligned true rfl hn hz hdev hal hfi hA0 hAw hH' hzl.1 hzl.2 (by rw [← hval]; exact untyped.retype_size.ge4 ers)
      R.core0 hN0 hnC hhd0 hdO hdn hdc hinj hcan hus)
      (hI s1 a1 hw1 keep ⟨hH, hO, hS1, hF1, hC1, hsrc, hci, hn, hus, hz, hAr, R.core0, hN0, hnC, hhd0, hdO, hdn, hdc,
        hzO⟩ H' hH' hHH' hHn hEx)


/-- **The reset branch of the untyped decode for a device untyped**: the reset only rewrites the cap
(`untyped.reset_untyped.devZ`), the creation runs over the same sets; (gen 70) with `UtRV` carried (the device
retype adds no ghost object); (gen 75) `stZFCRdUG` at `K := True`. -/
theorem untyped.retype.stZFCRdU (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi true)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi true true aligned nt us dest off win) :
    untyped.retype st ar s2 a slot true aligned nt us dest off win true ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ∧
        UtRV st H' OS' r.2.1 ⦄ :=
  WP.spec_mono (untyped.retype.stZFCRdUG hA R e a hU (fun _ _ _ => True)
    fun s1 a1 _ _ _ _ _ _ _ _ => WP.spec_mono
      (P0.untyped.retype.p0 st ar s1 a1 slot false aligned nt us dest off win true L.total hA) fun _ _ => trivial)
    fun _ ⟨H', OS', h1, h2, h3, h4, _⟩ => ⟨H', OS', h1, h2, h3, h4⟩

/-- **The reset branch of the untyped decode for a device untyped**: the reset only rewrites the cap
(`untyped.reset_untyped.devZ`), the creation runs over the same sets. -/
theorem untyped.retype.stZFCRd (hA : P0.ArchTotal ar) {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi true)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (a : A)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi true true aligned nt us dest off win) :
    untyped.retype st ar s2 a slot true aligned nt us dest off win true ⦃ r =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' r.2.1 ∧ FrameOK st H' OS' r.2.1 ∧ CoverZ st OS' r.2.1 ⦄ :=
  WP.spec_mono (untyped.retype.stZFCRdU hA R e a hU) fun _ ⟨H', OS', h1, h2, h3, _⟩ => ⟨H', OS', h1, h2, h3⟩

/-- **`untyped::decode` keeps `∃ H' OS', StZ ∧ FrameOK ∧ CoverZ` with and without the reset** (module docstring):
every premise in the record `UtDecP`; the shared-frame path `hsh` as before. -/
theorem untyped.decode.stZFCR (hA : P0.ArchTotal ar) {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev) (a : A)
    (lbl len buf : U64)
    (hsh : machine.sharing_enabled st s0 = ok true →
      untyped.retype_shared st ar s0 a len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
        ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' s' ∧ FrameOK st H' OS' s' ∧ CoverZ st OS' s' ⦄) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' s' ∧ FrameOK st H' OS' s' ∧ CoverZ st OS' s' ⦄ := by
  refine untyped.decode.decG (P := fun _ s' => ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' s' ∧
    FrameOK st H' OS' s' ∧ CoverZ st OS' s') hA a lbl len slot buf p sb fi dev (fun _ => ⟨H, OS, R.stz, R.fr, R.cz⟩)
    hsh fun s2 reset aligned nt us dest off win e hU => ?_
  cases reset
  · obtain ⟨Ac, hb⟩ := R.blk
    obtain ⟨Q, Rq, q⟩ := hb.1
    have hAr : UtAr H p sb fi dev aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
    obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, H', hH', hHH', hHn, -⟩ := hAr
    refine WP.spec_mono (untyped.retype.stZFCA hA R.heap R.os R.win R.ty R.stz R.fr R.cz q R.dbg R.run e R.core0 a
      R.ext R.src R.cap hU hdev hal hfi hA0 hAw hH' hHH' hHn hinj hcan) ?_
    rintro ⟨r, s', a'⟩ ⟨-, h1, h2, h3⟩
    exact ⟨H', OS, h1, h2, h3⟩
  · cases dev
    · refine WP.spec_mono (untyped.retype.stZFCR hA R e a hU) ?_
      rintro ⟨r, s', a'⟩ h; exact h
    · refine WP.spec_mono (untyped.retype.stZFCRd hA R e a hU) ?_
      rintro ⟨r, s', a'⟩ h; exact h

set_option maxHeartbeats 1000000 in
/-- (gen 70) **`untyped::decode` keeps `∃ H' OS', StZ ∧ FrameOK ∧ CoverZ ∧ UtRV`** — the carried untyped-cap
invariant beside the bundle, the same sets (MdbUtV's `untyped.retype.urU` for the non-reset retype over the grown
heap of `UtAr`, `stZFCRU` / `stZFCRdU` for the reset); `hsh` as before, with `UtRV` in its post. -/
theorem untyped.decode.stZFCRU (hA : P0.ArchTotal ar) {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev) (a : A)
    (lbl len buf : U64)
    (hsh : machine.sharing_enabled st s0 = ok true →
      untyped.retype_shared st ar s0 a len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
        ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' s' ∧ FrameOK st H' OS' s' ∧ CoverZ st OS' s' ∧
          UtRV st H' OS' s' ⦄) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' s' ∧ FrameOK st H' OS' s' ∧ CoverZ st OS' s' ∧
        UtRV st H' OS' s' ⦄ := by
  refine untyped.decode.decG (P := fun _ s' => ∃ (H' : Heap) (OS' : Set U64), StZ st H' Cs OS' s' ∧
    FrameOK st H' OS' s' ∧ CoverZ st OS' s' ∧ UtRV st H' OS' s') hA a lbl len slot buf p sb fi dev
    (fun _ => ⟨H, OS, R.stz, R.fr, R.cz, R.ur⟩) hsh fun s2 reset aligned nt us dest off win e hU => ?_
  cases reset
  · obtain ⟨Ac, hb⟩ := R.blk
    obtain ⟨Q, Rq, q⟩ := hb.1
    obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, H', hH', hHH', hHn, -⟩ :
        UtAr H p sb fi dev aligned nt us dest off win := R.arith _ _ _ _ _ _ _ hU
    refine WP.spec_mono (WP.spec_and (untyped.retype.stZFCA hA R.heap R.os R.win R.ty R.stz R.fr R.cz q R.dbg R.run
      e R.core0 a R.ext R.src R.cap hU hdev hal hfi hA0 hAw hH' hHH' hHn hinj hcan)
      (untyped.retype.urU hA R.heap R.os R.win R.ty R.stz R.ur q R.dbg R.run e R.core0 a R.ext R.src R.cap hU hdev
        hal hfi hA0 hAw hH' hinj hcan)) ?_
    rintro ⟨r, s', a'⟩ ⟨⟨-, h1, h2, h3⟩, h4⟩
    exact ⟨H', OS, h1, h2, h3, h4⟩
  · cases dev
    · refine WP.spec_mono (untyped.retype.stZFCRU hA R e a hU) ?_
      rintro ⟨r, s', a'⟩ h; exact h
    · refine WP.spec_mono (untyped.retype.stZFCRdU hA R e a hU) ?_
      rintro ⟨r, s', a'⟩ h; exact h

end arch

end ST
end R
end W7

end

end Fl4ProofsA64.P1

-- AArch64 port of Fl4Proofs.P1.QueueRetype (proofs/scratch/a64/port.py): the x86_64 text, re-checked
-- over Fl4CoreA64. Edits beyond the renaming are marked `-- a64:`.
-- a64 (gen 21): `newKind` is the AArch64 object table (see its docstring).
/-
P1: **retype keeps the invariants, over the heap with the region's dead
objects dropped and the new objects added** — the statement
(`RetypeP1Step`); its proof comes family by family in later rounds
(endpoints, notifications and replies in their zero forms, then SCs, then
TCBs).

* `DeadQ H s q`: the object at `q` is read by nothing P1 tracks (P3's
  `DeadP` is this, `DeadP_iff`).
* the reset is a step of its own (`ResetP1Step`): `reset_untyped` keeps
  `BlkOK` over the heap with the untyped region's (dead) objects dropped;
  its writes (the region, the cap's slot, the preemption point's words) are
  P1's to follow, the preemption point by `preemption_point.pp`; it keeps the
  current thread's words (`ResetKeeps`, for a preempted reset);
* after it, the region `[lo, hi)` the object creation may overwrite (the
  free part holding the window `[A, A + w k)`);
* the write frame of the creation: the cap-slot words (`CapW`), the region,
  and the debug-list words (`DbgW`, a new TCB is appended);
* the region after: zero, but a new TCB's context, domain, debug-link and
  name words (`TcbInitK`), when the new objects are in the heap
  (`newKind`); the region before: its objects dead;
* the current thread lies off the region.
-/
import Fl4ProofsA64.P1.QueueHeapDrop
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- `q` is the address of the `j`-th new object of the window. -/
def NewAt (A k w : Nat) (q : U64) : Prop := ∃ j, j < w ∧ q.val = A + j * k

/-- The heap kind of the new objects of FL4 type `n` (user size `us`), if
they are heap objects: TCB, endpoint, notification, CNode, SC, reply, and the
untracked kernel objects (`.other`). a64: the AArch64 object numbering and sizes
(`fl4_abi::consts::object`, `objects::object_size`, crates/fl4-core/src/arch/aarch64/objects.rs): 7 ArmHugePage
(1 GiB), 8 ArmVSpace (4 KiB), 9 ArmSmallPage (4 KiB), 10 ArmLargePage (2 MiB), 11 ArmPageTable (4 KiB), 12 ArmVcpu
(`bits::VCPU` = 12), 13 ArmStage2VSpace (`bits::STAGE2_VSPACE` = 13), 14 ArmHighVSpace (`bits::HIGH_VSPACE` = 13);
x86_64's table (PDPT/PML4/EPT tables, a 32 KiB VCPU at 14) does not apply. Frames: P1 reads none of their words,
which are user words; as `other` objects they are what P3's `SpecCover.arch` asks of the spec's frames, and
`FrApartH` exempts them. -/
def newKind (n us : Nat) : Option HKind :=
  if n = 1 then some .tcb else if n = 2 then some .ep else if n = 3 then some .ntfn else
  if n = 4 then some (.other (us + 5)) else if n = 5 then some (.sc us) else if n = 6 then some .reply else
  if n = 8 ∨ n = 9 ∨ n = 11 ∨ n = 12 then some (.other 12) else
  if n = 13 ∨ n = 14 then some (.other 13) else if n = 7 then some (.other 30) else
  if n = 10 then some (.other 21) else none

/-- Only type 5 makes SCs, of the user size. -/
theorem newKind_sc {n us z : Nat} (h : newKind n us = some (.sc z)) : n = 5 ∧ z = us := by
  unfold newKind at h
  by_cases h1 : n = 1
  · simp [h1] at h
  by_cases h2 : n = 2
  · simp [h2] at h
  by_cases h3 : n = 3
  · simp [h3] at h
  by_cases h4 : n = 4
  · simp [h4] at h
  by_cases h5 : n = 5
  · simp [h5] at h; exact ⟨h5, h.symm⟩
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5] at h
  split_ifs at h <;> simp at h

/-- The TCB words a new TCB's creation initialises: the context
(registers, debug registers, FPU: below `F`), the domain (`F + 104`), the
debug links (`F + 248`, `F + 256`) and the name (from `F + 272`), inside the
TCB. -/
def TcbInitK (K : Nat) : Prop := (K < 3328 ∨ K = 3432 ∨ K = 3576 ∨ K = 3584 ∨ 3600 ≤ K) ∧ K < 4096

/-- **The region after a retype** (module docstring): zero, but the
initialised words of the new TCBs, when the new objects are heap objects of
a tracked kind.  The `.other` kinds' words are unconstrained: P1 reads none
of them, and their creation writes non-zero words (a VCPU's `vcpu::init`:
its list link, `XCR0`, the I/O bitmap and the VMCS/VMCB defaults; a PML4's
kernel mappings, `copy_global_mappings`). -/
def WinInit (st : machine.Store S) [L : LawfulStore st] (s' : S) (lo hi A k w n us : Nat) : Prop :=
  (newKind n us).isSome → (∀ z, newKind n us ≠ some (.other z)) → ∀ b : U64, Aligned b → lo ≤ b.val → b.val < hi →
    L.mem s' b = 0#u64 ∨ (n = 1 ∧ ∃ j, j < w ∧ ∃ K, TcbInitK K ∧ b.val = A + j * k + K)

/-- The objects meeting the region `[lo, hi)` (those a reset or retype drops). -/
def RegionD (H : Heap) (lo hi : Nat) (q : U64) : Prop :=
  MeetsR lo hi q.val (q.val + 2 ^ ((H q).elim 0 HKind.bits))

/-- The region `[lo, hi)` misses the cores' nodes and the kernel-global area
(P3's: kernel memory is never untyped memory). -/
def RegionOffNodes (st : machine.Store S) [L : LawfulStore st] (Cs : Set U64) (s : S) (lo hi : Nat) : Prop :=
  (∀ c ∈ Cs, L.nodeBase s c + 4288 ≤ lo ∨ hi ≤ L.nodeBase s c) ∧
    ((L.ksb s).val + 788736 ≤ lo ∨ hi ≤ (L.ksb s).val)  -- a64: 13568->223488; gen 129: the whole `ks::SIZE`

/-- An untyped cap's size and free index (P3's `valid_untyped`/`valid_cap`:
at least x64's `MIN_UNTYPED_BITS` = 4 bits, below 64, the free index within
the size). -/
def UtSize (fi sb : U64) : Prop := fi.val ≤ 2 ^ sb.val ∧ 4 ≤ sb.val ∧ sb.val < 64

/-- A debug-list link after a retype: null, a kept TCB of `H` (off the
region), or a new TCB (of a TCB retype, `n = 1`). -/
def NewTcbRef (H : Heap) (lo hi A k w n : Nat) (x : U64) : Prop :=
  x = 0#u64 ∨ (H x = some .tcb ∧ ¬ RegionD H lo hi x) ∨ (n = 1 ∧ NewAt A k w x)

/-- **The debug lists after a retype** (P3's: its `TcbLoopW` frame, a TCB
retype linking the new TCBs in): every TCB's debug links and every core's
list head are `NewTcbRef`. -/
def DbgLinksOK (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s' : S)
    (lo hi A k w n : Nat) : Prop :=
  (∀ y, NewTcbRef H lo hi A k w n y → y ≠ 0#u64 →
    NewTcbRef H lo hi A k w n (L.mem s' (dnA y)) ∧ NewTcbRef H lo hi A k w n (L.mem s' (dpA y))) ∧
  ∀ c ∈ Cs, NewTcbRef H lo hi A k w n (L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS))

/-- **The retype window's placement** (P3's: the window's base is aligned to
the object size, the slot size `k` is the object's `2^bits`, the window lies
in the untyped's region, which does not wrap, and untyped memory is never at
the null address; an SC's size is at least the minimum: `us` is FL4's
decode-convention size, the SC's total size bits (`user_size`, the object is
`2 ^ us` bytes), checked against `MIN_SCHED_CONTEXT` = 7 by the retype decode
— not the spec's size-minus-7). -/
def WinPlaced (A k w n us : Nat) : Prop :=
  (∀ kd, newKind n us = some kd → A % 2 ^ kd.bits = 0 ∧ k % 2 ^ kd.bits = 0) ∧ A + w * k ≤ 2 ^ 64 ∧ 0 < A ∧
    (n = 5 → 7 ≤ us)

/-- **P1's half of retype** (module docstring): from `BlkOK` over `H`'s
sets, with the region's objects droppable (`DropOK`: dead, unreferenced, the
current thread and SC off the region),
the write frame and the region's contents after, `BlkOK` over a heap `H'`
that keeps `H`'s objects off the region, drops the ones on it, and has the
new objects (of kind `newKind n us`, each within its window slot `k`), with
the dead staying dead. -/
def RetypeP1Step (st : machine.Store S) [L : LawfulStore st] (s s' : S) (H : Heap) (Cs Ac : Set U64)
    (lo hi A k w n us : Nat) : Prop :=
  BlkOK st (Heap.tcbs H) Cs (Heap.omega H) H (Heap.frame H) (Heap.replies H) (Heap.scs H) (Heap.ntfns H)
      (Heap.scBits H) Ac s →
    lo ≤ A → A + w * k ≤ hi → (∀ kd, newKind n us = some kd → 2 ^ kd.bits ≤ k) →
    DropOK st H (RegionD H lo hi) Cs s → RegionOffNodes st Cs s lo hi →
    WritesIn st s s' (fun b => CapW (Heap.tcbs H) (Heap.omega H) (Heap.frame H) b ∨ (lo ≤ b.val ∧ b.val < hi) ∨
      DbgW st (Heap.tcbs H) Cs s b) →
    WinInit st s' lo hi A k w n us → DbgLinksOK st H Cs s' lo hi A k w n → WinPlaced A k w n us → 0#u64 ∈ Cs →
    ∃ (H' : Heap) (Ac' : Set U64),
      BlkOK st (Heap.tcbs H') Cs (Heap.omega H') H' (Heap.frame H') (Heap.replies H') (Heap.scs H') (Heap.ntfns H')
        (Heap.scBits H') Ac' s' ∧
      (∀ q kd, H q = some kd → ¬ MeetsR lo hi q.val (q.val + 2 ^ kd.bits) → H' q = some kd) ∧
      (∀ q kd, H' q = some kd → (H q = some kd ∧ ¬ MeetsR lo hi q.val (q.val + 2 ^ kd.bits)) ∨
        (NewAt A k w q ∧ newKind n us = some kd)) ∧
      (∀ q, NewAt A k w q → ∀ kd, newKind n us = some kd → H' q = some kd) ∧
      (∀ q, H' q = H q → DeadQ st H s q → DeadQ st H' s' q)

/-- What the reset keeps for the current thread (for a preempted reset's
`DecPost`): the current thread, SC and scheduler action words, and the
current thread's `SC` and state words. -/
def ResetKeeps (st : machine.Store S) [L : LawfulStore st] (s s' : S) : Prop :=
  L.curW s' = L.curW s ∧ L.cscW s' = L.cscW s ∧ L.actionW s' = L.actionW s ∧
    L.mem s' (scA (L.curW s)) = L.mem s (scA (L.curW s)) ∧ L.mem s' (stA (L.curW s)) = L.mem s (stA (L.curW s))

open Classical in
/-- **P1's half of the reset** (module docstring): `reset_untyped` on the
slot `x` (a cap slot, `CapSlotW`) of an untyped cap `Untyped p sb fi dev`
(its size and free index valid, `UtSize`),
from `BlkOK` over `H`'s sets with the objects meeting the region droppable
(`DropOK`), ends in `BlkOK` over `H` with those objects dropped, the dead
staying dead. -/
def ResetP1Step (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) : Prop :=
  ∀ (H : Heap) (Cs Ac : Set U64) (s : S) (a : A) (x p sb fi : U64) (dev : Bool),
    BlkOK st (Heap.tcbs H) Cs (Heap.omega H) H (Heap.frame H) (Heap.replies H) (Heap.scs H) (Heap.ntfns H)
      (Heap.scBits H) Ac s →
    obj.Slot.cap st x s = ok (.Untyped p sb fi dev) →
    CapSlotW (Heap.tcbs H) (Heap.omega H) (Heap.frame H) x →
    p.val % 2 ^ sb.val = 0 → p.val + 2 ^ sb.val ≤ 2 ^ 64 →
    DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s → RegionOffNodes st Cs s p.val (p.val + 2 ^ sb.val) →
    UtSize fi sb →
    untyped.reset_untyped st ar s a x ⦃ res => ∃ (H' : Heap) (Ac' : Set U64),
      BlkOK st (Heap.tcbs H') Cs (Heap.omega H') H' (Heap.frame H') (Heap.replies H') (Heap.scs H')
        (Heap.ntfns H') (Heap.scBits H') Ac' res.2.1 ∧
      (∀ q, H' q = if MeetsR p.val (p.val + 2 ^ sb.val) q.val (q.val + 2 ^ ((H q).elim 0 HKind.bits))
        then none else H q) ∧
      (∀ q, H' q = H q → DeadQ st H s q → DeadQ st H' res.2.1 q) ∧
      ResetKeeps st s res.2.1 ⦄

end

end Fl4ProofsA64.P1

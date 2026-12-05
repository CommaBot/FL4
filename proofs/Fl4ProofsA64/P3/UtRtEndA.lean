/-
P3 (aarch64, A64-P3 Untyped W3): **`UtRtFrA`'s old/new splits from A64 P1's `UtEnd`** (Architect/lead 01:19Z).

The splits are those of the creation step, from the creation's start `s1` (kept heap `H1`, slots `OS1`; after the
reset if any) to its end `s'` (grown heap `H'`): `UtEnd.grow` / `ex` / `hn` for objects, `UtEnd.E` (`CrtE`) for
caps. `s0` is the decode's start.

* `utEnd_capsA`: each slot of `OS1` is the untyped (new free index), a destination holding a new cap, or unchanged.
* `utEnd_dstNullA`, `utEnd_deadMonoA`: destinations were null at `s1`; a thread dead after was dead before.
* `utEnd_ipcHeapA`: `UtIpcHeapA` at `H'` with the new endpoint, notification and reply ghosts.
* `utEnd_scSizeA`: `scSize` at `H'` (the heap split from `UtEnd`; the spec objects' split is a hypothesis).
* `utEnd_frBaseA`: `FrBaseApartA` at `s'`.
* `utEnd_newDevFrA` (**the new device frame half of `DevFrDisjA`**): a new device frame comes from a device
  untyped, and no heap object is at its base. `utEnd_devFrDisjA`: `DevFrDisjA` at `s'`.

Not given by `UtEnd`:
* a new TCB's VCPU word (closure item E): `ut_createTcb_vcpuA` per object, carried along the creation loop;
* the spec side (`σ'`): the spec's `retype_region` outcome;
* the VSpace ghosts (`Z.Pp`, `Z.S1`, `Z.X`, `Z.Y`, `Z.T2`, `SetsInHA`, `VsRelA`, `ExtVsRelA`): wait for `vsrel-1a`.

Hypotheses beyond P1's records: `hcx1` (`CrtP.cap`), `hfa` (`UtAr`: the objects start at or above the free index),
`UtInvA` and `ObjAllocA` at `s1`. No named premise; new theorems only.
-/
import Fl4ProofsA64.P3.UtRtFrA
import Fl4ProofsA64.P1.MdbLiveU
import Fl4ProofsA64.P1.S1aDevFr
import Fl4ProofsA64.P3.EntryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- `isFrA` of a new cap depends on the type only. -/
theorem utNewCap_frA (n : Nat) (b b' u : U64) (d : Bool) : isFrA (newCapA n b u d) = isFrA (newCapA n b' u d) := by
  unfold newCapA
  simp only [apply_ite isFrA]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H H1 H' : Heap} {Cs OS OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool} {lo hi : Nat}
  {aligned nt us dest off win : U64}
  (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
include U

/-- The new objects' addresses. -/
theorem utEnd_bjA {j : Nat} (hj : j < win.val) :
    (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val < p.val + 2 ^ sb.val := by
  have hpos : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
  have h1 : j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := by
    have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  have h2 := U.A.aw
  have h3 := U.A.pf
  exact ⟨bjA_val (by omega), by omega⟩

/-- **The caps' split** (`CrtE`). -/
theorem utEnd_capsA {y : U64} :
    (y = slot ∧ ∃ nfi, capA st s' y = .Untyped p sb nfi dev) ∨
      (∃ j, j < win.val ∧ y = djA dest off j ∧
        capA st s' y = newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) ∨
      (y ≠ slot ∧ (∀ j, j < win.val → y ≠ djA dest off j) ∧ (y ∈ OS1 → capA st s' y = capA st s1 y)) := by
  by_cases e : y = slot
  · exact Or.inl ⟨e, e ▸ U.E.src⟩
  by_cases hd : ∃ j, j < win.val ∧ y = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hd
    exact Or.inr (Or.inl ⟨j, hj, rfl, U.E.new j hj⟩)
  · have hn : ∀ j, j < win.val → y ≠ djA dest off j := fun j hj e' => hd ⟨j, hj, e'⟩
    exact Or.inr (Or.inr ⟨e, hn, fun hy => U.E.keep y hy e hn⟩)

/-- The destinations were null at the creation's start. -/
theorem utEnd_dstNullA (hnn : capA st s0 slot ≠ .Null) {j : Nat} (hj : j < win.val) :
    djA dest off j ≠ slot ∧ capA st s1 (djA dest off j) = .Null := by
  have n0 := U.A.dn0 j hj
  have ne : djA dest off j ≠ slot := fun e => hnn (e ▸ n0)
  exact ⟨ne, (U.k1 _ (U.dO j hj) ne).trans n0⟩

/-- A thread dead after the creation was dead at its start. -/
theorem utEnd_deadMonoA (hnn : capA st s0 slot ≠ .Null) {fi1 : U64}
    (hcx1 : capA st s1 slot = .Untyped p sb fi1 dev) {k : DKindA} {q : U64} (h : DeadA st OS1 k s' q) :
    DeadA st OS1 k s1 q := by
  obtain ⟨nfi, e⟩ := U.E.src
  refine utRt_deadMonoA hcx1 e U.src (fun u hu ne hnull => ⟨hu, U.E.keep u hu ne fun j hj ej => ?_⟩) h
  exact hnull (ej ▸ (utEnd_dstNullA U hnn hj).2)

/-- **`UtIpcHeapA` at the grown heap**, the ghosts extended by a RAM retype's new objects. -/
theorem utEnd_ipcHeapA {N E Rp : Set U64} (h : UtIpcHeapA H1 N E Rp) :
    UtIpcHeapA H' (N ∪ {q | nt.val = 3 ∧ ∃ j < (if dev then 0 else win.val), q = bjA aligned (zA nt.val us) j})
      (E ∪ {q | nt.val = 2 ∧ ∃ j < (if dev then 0 else win.val), q = bjA aligned (zA nt.val us) j})
      (Rp ∪ {q | nt.val = 6 ∧ ∃ j < (if dev then 0 else win.val), q = bjA aligned (zA nt.val us) j}) := by
  refine utRt_ipcHeap_newA h U.grow (nt := nt.val) (us := us.val) (win := if dev then 0 else win.val)
    (at_ := fun j => bjA aligned (zA nt.val us) j) (fun j hj k hk => ?_)
  cases hd : dev
  · rw [hd] at hj; exact U.hn hd j (by simpa using hj) k hk
  · rw [hd] at hj; simp at hj

/-- A grown-heap object is an old one or a new one at a destination's base (`UtEnd.ex`). -/
theorem utEnd_heapA {q : U64} {k : HKind} (h : H' q = some k) :
    H1 q = some k ∨ (dev = false ∧ ∃ j, j < win.val ∧ q = bjA aligned (zA nt.val us) j ∧
      newKind nt.val us.val = some k) := U.ex q k h

/-- **`scSize` at the grown heap.** `hold` / `hnew` are the spec objects' split. -/
theorem utEnd_scSizeA {m : Fl4SpecA64.McState} {σ σ' : Fl4SpecA64.State Unit}
    (h : ∀ c ∈ H1.scs, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
      n + Fl4SpecA64.minSchedContextBits ≤ H1.scBits c ∧
        (NotIdleScA m (scNameA m c) → n + Fl4SpecA64.minSchedContextBits = H1.scBits c))
    (hold : ∀ c ∈ H1.scs, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c))
    (hnew : dev = false → nt.val = 5 → ∀ j, j < win.val →
      σ'.kheap (scNameA m (bjA aligned (zA nt.val us) j)) =
        some (.schedContext Fl4SpecA64.defaultSchedContext (us.val - Fl4SpecA64.minSchedContextBits))) :
    ∀ c ∈ H'.scs, ∀ x n, σ'.kheap (scNameA m c) = some (.schedContext x n) →
      n + Fl4SpecA64.minSchedContextBits ≤ H'.scBits c ∧
        (NotIdleScA m (scNameA m c) → n + Fl4SpecA64.minSchedContextBits = H'.scBits c) := by
  refine utRt_scSizeA h (C := H1.scs) (subset_refl _) U.grow (fun c hc => ?_)
  obtain ⟨z, hz⟩ := hc
  rcases U.ex c _ hz with old | ⟨hd, j, hj, e, hk⟩
  · exact Or.inl ⟨⟨z, old⟩, hold c ⟨z, old⟩⟩
  · obtain ⟨h5, rfl⟩ := newKind_sc hk
    refine Or.inr ⟨us.val, hz, ?_, e ▸ hnew hd h5 j hj⟩
    exact U.A.sc h5

/-- **A new cap's range** (E0.5b): `[bj, bj + 2^z)`, inside the untyped's free part. -/
theorem utEnd_newRngA {fi1 : U64} (hcx1 : capA st s1 slot = .Untyped p sb fi1 dev)
    (hfa : p.val + fi1.val ≤ aligned.val) {j : Nat} (hj : j < win.val) :
    baseA (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      topA (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) =
        aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val - 1 ∧
      p.val + fi1.val ≤ baseA (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) ∧
      topA (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev) < p.val + 2 ^ sb.val := by
  obtain ⟨hv, hlt⟩ := utEnd_bjA U hj
  have hpos := Nat.two_pow_pos (zA nt.val us).val
  have hs1 : j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := by
    have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  have hsb := capA_ut_b hcx1
  have hz : (zA nt.val us).val < 64 := by
    by_contra hz
    push_neg at hz
    have e1 : 2 ^ 64 ≤ 2 ^ (zA nt.val us).val := Nat.pow_le_pow_right (by norm_num) hz
    have e2 : 2 ^ sb.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hsb
    have := U.A.aw
    omega
  have hfit : (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by
    have := U.A.aw
    have := U.A.pf
    omega
  obtain ⟨b1, t1⟩ := newCapA_range U.A.hn (bjA aligned (zA nt.val us) j) us dev hz hfit
  have := U.A.aw
  refine ⟨by rw [b1, hv], by rw [t1, hv], by rw [b1, hv]; omega, by rw [t1, hv]; omega⟩

/-- **`FrBaseApartA` at the creation's end.** `hrev`: the revocable bits of the kept slots. -/
theorem utEnd_frBaseA {par : U64 → Option U64} (h : FrBaseApartA st OS1 s1) (I : UtInvA st OS1 par s1) {fi1 : U64}
    (hcx1 : capA st s1 slot = .Untyped p sb fi1 dev) (hfa : p.val + fi1.val ≤ aligned.val)
    (hrev : ∀ y ∈ OS1, (∀ j, j < win.val → y ≠ djA dest off j) → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s1 y) :
    FrBaseApartA st OS1 s' := by
  have hl : FrLamA st OS1 s' := by
    refine utRt_lamA h.2.2 I U.src hcx1 (fun y => ∃ j, j < win.val ∧ y = djA dest off j) ?_ ?_ ?_ ?_
    · intro y hy ny p0 rt mp e asid va hc
      rcases utEnd_capsA U (y := y) with ⟨-, nfi, e'⟩ | ⟨j, hj, ey, -⟩ | ⟨-, -, k⟩
      · rw [e'] at hc; cases hc
      · exact (ny ⟨j, hj, ey⟩).elim
      · exact ⟨y, hy, p0, rt, mp, e, asid, va, by rw [← k hy]; exact hc, by rw [k hy], by rw [k hy]⟩
    · intro z hz nz pz
      rcases utEnd_capsA U (y := z) with ⟨ez, nfi, e'⟩ | ⟨j, hj, ey, -⟩ | ⟨-, hn, k⟩
      · refine ⟨slot, U.src, by rw [hcx1]; exact physA_ut _ _ _ _, ?_, ?_, fun f _ => ?_⟩
        · rw [e', hcx1]; unfold baseA; rw [ptrA_ut, ptrA_ut]
        · rw [e', hcx1]; unfold topA; rw [ptrA_ut, sizeA_ut, ptrA_ut, sizeA_ut]
        · rw [hcx1] at f; simp [isFrA] at f
      · exact (nz ⟨j, hj, ey⟩).elim
      · exact ⟨z, hz, by rw [← k hz]; exact pz, by rw [k hz], by rw [k hz],
          fun f r => ⟨by rw [k hz]; exact f, by rw [hrev z hz hn]; exact r⟩⟩
    · rintro y hy ⟨j, hj, ey⟩ _
      obtain ⟨b1, t1, b2, t2⟩ := utEnd_newRngA U hcx1 hfa hj
      rw [ey, U.E.new j hj]
      exact ⟨b2, t2⟩
    · rintro y hy z hz ⟨j, hj, ey⟩ ⟨l, hl, ez⟩ hne _ _
      have hjl : j ≠ l := fun e' => hne (by rw [ey, ez, e'])
      obtain ⟨b1, t1, -, -⟩ := utEnd_newRngA U hcx1 hfa hj
      obtain ⟨b2, t2, -, -⟩ := utEnd_newRngA U hcx1 hfa hl
      rw [ey, ez, U.E.new j hj, U.E.new l hl]
      have hpos := Nat.two_pow_pos (zA nt.val us).val
      refine Or.inl ?_
      unfold DisjA
      rw [b1, t1, b2, t2]
      rcases Nat.lt_or_gt_of_ne hjl with hlt | hgt
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at this
        left; omega
      · have := Nat.mul_le_mul_right (2 ^ (zA nt.val us).val) (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at this
        right; omega
  refine utRt_frBaseA h I U.src hcx1 (fun y => ∃ j, j < win.val ∧ y = djA dest off j) (fun y hy hk => ?_)
    (fun y z hy hz fy kz => ?_) hl
  · rcases utEnd_capsA U (y := y) with ⟨-, nfi, e⟩ | ⟨j, hj, ey, e⟩ | ⟨-, -, k⟩
    · rw [e] at hk
      rcases hk with hk | hk
      · cases hk
      · have := hk.2.1; simp [isUtA] at this
    · refine Or.inr ⟨⟨j, hj, ey⟩, ?_⟩
      obtain ⟨hv, hlt⟩ := utEnd_bjA U hj
      rw [e, newCapA_ptr, hv]
      exact ⟨by omega, hlt, fun _ => utRt_newTopA U.A.hn hj (capA_ut_b hcx1) U.A.pa U.A.aw
        (le_trans U.A.aw U.A.pf) dev⟩
    · exact Or.inl ⟨y, hy, (k hy).symm⟩
  · obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨l, hl, rfl⟩ := hz
    rw [U.E.new j hj] at fy
    rw [U.E.new l hl] at kz
    have := kz.2.2
    rw [utNewCap_frA nt.val (bjA aligned (zA nt.val us) l) (bjA aligned (zA nt.val us) j), fy] at this
    cases this

/-- **The new device frame half of `DevFrDisjA`**: a new device frame comes from a device untyped (which adds no heap
object), and no old heap object starts at its base (`ObjAllocA`: that base is in the untyped's free part). -/
theorem utEnd_newDevFrA {Z : XSetsA} (ha : ObjAllocA (st := st) Z H1 OS1 s1) {fi1 : U64}
    (hcx1 : capA st s1 slot = .Untyped p sb fi1 dev) (hfa : p.val + fi1.val ≤ aligned.val) (hn : nt.val < 15)
    {j : Nat} (hj : j < win.val) {q rights asid va : U64} {size : capability.FrameSize} {mapped ept : Bool}
    (hc : capA st s' (djA dest off j) = .Frame q size rights true mapped ept asid va) :
    dev = true ∧ H' q = none := by
  rw [U.E.new j hj] at hc
  have hd : dev = true := by
    revert hc
    cases dev
    · intro hc
      exfalso
      generalize nt.val = n at hc hn
      interval_cases n <;> simp [newCapA] at hc
    · intro _; rfl
  refine ⟨hd, ?_⟩
  obtain ⟨e, -⟩ := newCapA_devFr hn hc
  obtain ⟨hv, hlt⟩ := utEnd_bjA U hj
  cases hq : H' q with
  | none => rfl
  | some k =>
    exfalso
    rcases U.ex q k hq with old | ⟨hdf, -⟩
    · have hpos : 0 < 2 ^ k.bits := Nat.two_pow_pos _
      have hqv : q.val = aligned.val + j * 2 ^ (zA nt.val us).val := by rw [e, hv]
      rcases ha q (2 ^ k.bits) (Or.inr (Or.inr (Or.inr ⟨k, old, rfl⟩))) slot U.src p sb fi1 dev hcx1 with
        h | h | ⟨-, h⟩ <;> omega
    · rw [hd] at hdf; cases hdf

/-- **`DevFrDisjA` at the creation's end.** `hσ`: the spec's data pages off the untyped's free part are kept. -/
theorem utEnd_devFrDisjA {Z : XSetsA} {σ σ' : Fl4SpecA64.State Unit} (h : DevFrDisjA st H1 OS1 s1 σ)
    {par : U64 → Option U64} (I : UtInvA st OS1 par s1) (ha : ObjAllocA (st := st) Z H1 OS1 s1) {fi1 : U64}
    (hcx1 : capA st s1 slot = .Untyped p sb fi1 dev) (hfa : p.val + fi1.val ≤ aligned.val) (hn : nt.val < 15)
    (hσ : ∀ q : U64, ¬ (p.val + fi1.val ≤ q.val ∧ q.val < p.val + 2 ^ sb.val) →
      ∀ d pg, σ.kheap (specPtr q) = some (.archObj (.dataPage d pg)) →
        σ'.kheap (specPtr q) = some (.archObj (.dataPage d pg))) :
    DevFrDisjA st H' OS1 s' σ' := by
  refine utRt_devFrDisjA h I U.src hcx1 (fun y hy q size rights mapped ept asid va hc => ?_)
    (fun q hq => ⟨?_, hσ q hq⟩)
  · rcases utEnd_capsA U (y := y) with ⟨-, nfi, e⟩ | ⟨j, hj, ey, -⟩ | ⟨-, -, k⟩
    · rw [e] at hc; cases hc
    · refine Or.inr (fun kd hk => ?_)
      rw [ey] at hc
      rw [(utEnd_newDevFrA U ha hcx1 hfa hn hj hc).2] at hk
      cases hk
    · exact Or.inl ⟨y, hy, (k hy).symm⟩
  · cases h' : H' q with
    | none =>
      cases h1 : H1 q with
      | none => rfl
      | some k => rw [U.grow q k h1] at h'; cases h'
    | some k =>
      rcases U.ex q k h' with old | ⟨-, j, hj, e, -⟩
      · exact old.symm
      · exfalso
        obtain ⟨hv, hlt⟩ := utEnd_bjA U hj
        apply hq
        rw [e, hv]
        exact ⟨by omega, hlt⟩

end

end

end Fl4ProofsA64.P3

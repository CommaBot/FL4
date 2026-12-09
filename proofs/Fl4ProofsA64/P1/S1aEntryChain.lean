/-
P1 (aarch64, A64-P1 entry composition, E1 spike): **the chain invariant of the S1a entry** and its first stage.

`S1aStepR2K` hides its heap and slot witnesses, and each stage's `.s1a` consumes premises (`DelIn`'s deletion fields, `BlkOK`,
`hc0`, the column facts) that it does not export, so the stage theorems cannot be fed to one another. `S1aChain` is the
`S1aStepR2K` post **with its witnesses `H`, `OS`, `Vc`, `Pt` named** (the column set `Ub` free, the deletion frame set `Uq` fixed) together
with exactly the premises of the next stage that the previous one must hand over: the deletion inputs that depend on the state through
`ksb` and `FrUb`/`VcCap` only (`DelS`, `fu`, `vcc`), `BlkOK` and `0 ∈ Cs`.
* `S1aChain.toR2K`: the chain is an `S1aStepR2K` state.
* **`sched.update_timestamp.chain`**: `update_timestamp` maps a chain state to a chain state (column set shrinking, `Ub' ⊆ Ub`).
Named premises: [P] `P0.ArchTotal`. No [J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aCTime

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

/-- **The chain invariant** (module docstring). -/
structure S1aChain {S : Type _} (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat) (Ac : Set U64)
    (s : S) : Prop where
  del : DelS ar H OS (OSN OS (L.ksb s)) Vc Uq Pt (L.ksb s)
  fu : FrUb st Uq OS s
  vcc : VcCap st Vc OS s
  sys : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  hc0 : 0#u64 ∈ Cs
  col : S1aArmCol st H Cs OS Vc Ub s
  kc : S1aCapCol st H OS Ub s
  df : DevFrAl st OS s
  r2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s
  sep : S1aKtUt st OS Kt s
  hik : S1aHiK st OS Kt KLv s

/-- **A chain state is an `S1aStepR2K` state** (witnesses `H`, `OS`, `Vc`, `Ub`, `Pt`). -/
theorem S1aChain.toR2K {s : S} (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n s :=
  ⟨H, OS, Vc, Ub, Pt, ⟨C.sys, C.sym, Set.Subset.refl _, C.vcc, C.col, C.kc, C.r2.pageTables, C.r2.hvPt,
    C.r2.footprint, C.df, C.r2.highHeaders, C.r2.eptRoots, C.r2.pageObjects, C.r2.highObjects⟩, C.sep, C.r2.ex, C.hik⟩

set_option maxHeartbeats 8000000 in
/-- **`update_timestamp` maps a chain state to a chain state.** -/
theorem sched.update_timestamp.chain (hA : P0.ArchTotal ar) {s : S} (a : A)
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s) :
    sched.update_timestamp st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s' ⦄ := by
  obtain ⟨Q, R, q⟩ := id C.blk.1
  refine WP.spec_mono (WP.spec_and
    (sched.update_timestamp.keepS (Vc := Vc) hA a C.sys C.sym C.blk C.del.heap C.del.os C.hc0 C.del.vr C.del.wu)
    (sched.update_timestamp.w hA s a (q.nodes _ q.cur))) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨⟨arm, tab, mem, slots⟩, blk'⟩, hk, -, -⟩ := hh
  have vs : VsKeep st (L.ksb s) Pt s s' := mem.2 Uq Pt C.del.vr C.fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s' :=
    C.r2.ofImage mem.1 vs (.ofSame C.r2.capRefs.refs fun _ hy => Or.inl (slots.capA hy))
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C.col))
  refine ⟨Ub', hsub, ?_⟩
  have kc' := S1aCapCol.ofOSK slots C.kc
  exact ⟨by rw [hk]; exact C.del, C.fu.keepO slots, arm.2.2.2.1 C.vcc, arm.1, arm.2.1, blk', C.hc0, hC, hK,
    arm.devFr C.df, R', C.sep.keep slots, C.hik.keep ⟨EdgeKeepOn.ofVsKeep C.r2 vs, arm.hiRoots C.r2.highHeaders⟩⟩

end Fl4ProofsA64.P1.W7.R.ST

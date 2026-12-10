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
import Fl4ProofsA64.P1.S1aCBudget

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
  ts : TcbSlotsOS H.tcbs OS
  hks : HeapKsOff H (L.ksb s)
  col : S1aArmCol st H Cs OS Vc Ub s
  kc : S1aCapCol st H OS Ub s
  df : DevFrAl st OS s
  r2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s
  sep : S1aKtUt st OS Kt s
  hik : S1aHiK st OS Kt KLv s

/-- **Smart constructor** (all 15 fields named): the one place a field is added; `S1aChain.ofKeepParts` is the common case. -/
theorem S1aChain.ofParts {s : S}
    (del : DelS ar H OS (OSN OS (L.ksb s)) Vc Uq Pt (L.ksb s)) (fu : FrUb st Uq OS s) (vcc : VcCap st Vc OS s)
    (sys : SysL st H Cs OS ia ie s) (sym : SymL st H Cs s)
    (blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hc0 : 0#u64 ∈ Cs)
    (ts : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s)) (col : S1aArmCol st H Cs OS Vc Ub s)
    (kc : S1aCapCol st H OS Ub s) (df : DevFrAl st OS s) (r2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (sep : S1aKtUt st OS Kt s) (hik : S1aHiK st OS Kt KLv s) :
    S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s :=
  { del := del, fu := fu, vcc := vcc, sys := sys, sym := sym, blk := blk, hc0 := hc0, ts := ts, hks := hks, col := col,
    kc := kc, df := df, r2 := r2, sep := sep, hik := hik }

/-- **Smart constructor for a step from a chain state `C` at `s`** (`hc0`, `ts` carried over from `C`; every other field
is supplied by the step). -/
theorem S1aChain.ofKeepParts {s q : S}
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s) {Ub' Ac' : Set U64}
    (del : DelS ar H OS (OSN OS (L.ksb q)) Vc Uq Pt (L.ksb q)) (fu : FrUb st Uq OS q) (vcc : VcCap st Vc OS q)
    (sys : SysL st H Cs OS ia ie q) (sym : SymL st H Cs q)
    (blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' q) (hks : HeapKsOff H (L.ksb q))
    (col : S1aArmCol st H Cs OS Vc Ub' q) (kc : S1aCapCol st H OS Ub' q) (df : DevFrAl st OS q)
    (r2 : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q) (sep : S1aKtUt st OS Kt q) (hik : S1aHiK st OS Kt KLv q) :
    S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' q :=
  S1aChain.ofParts del fu vcc sys sym blk C.hc0 C.ts hks col kc df r2 sep hik

/-- **A chain state is an `S1aStepR2K` state** (witnesses `H`, `OS`, `Vc`, `Ub`, `Pt`). -/
theorem S1aChain.toR2K {s : S} (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s) :
    S1aStepR2K st Cs Ub Kt KLv ia ie n s :=
  ⟨H, OS, Vc, Ub, Pt, ⟨C.sys, C.sym, Set.Subset.refl _, C.vcc, C.col, C.kc, C.r2.pageTables, C.r2.hvPt,
    C.r2.footprint, C.df, C.r2.highHeaders, C.r2.eptRoots, C.r2.pageObjects, C.r2.highObjects⟩, C.sep, C.r2.ex, C.hik⟩


/-- **A cap-keeping step keeps the chain** (`S1aStepR2K.ofKeep'`'s proof, with the chain's named witnesses). -/
theorem S1aChain.ofKeep {s q : S} (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ OSKeep st OS s q)
    (blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac q := by
  obtain ⟨arm, tab, mem, slots⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt C.del.vr C.fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    C.r2.ofImage mem.1 vs (.ofSame C.r2.capRefs.refs fun _ hy => Or.inl (slots.capA hy))
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C.col))
  exact ⟨Ub', hsub, C.ofKeepParts (by rw [mem.1]; exact C.del) (C.fu.keepO slots) (arm.2.2.2.1 C.vcc) arm.1 arm.2.1 blk
    (by rw [mem.1]; exact C.hks) hC hK (arm.devFr C.df) R' (C.sep.keep slots)
    (C.hik.keep ⟨EdgeKeepOn.ofVsKeep C.r2 vs, arm.hiRoots C.r2.highHeaders⟩)⟩

/-- **A Reply-walk step keeps the chain** (`S1aStepR2K.ofXfer2`'s proof). -/
theorem S1aChain.ofXfer2 {s q : S} (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ XferSlots2 st H OS Vc s q)
    (blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac q := by
  obtain ⟨arm, tab, mem, m, x1, v1, x2, v2⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt C.del.vr C.fu
  have Rm : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n m :=
    C.r2.ofImage v1.1.1 (v1.1.2 Uq Pt C.del.vr C.fu) (x1.s1aImage C.r2.capRefs.refs)
  have vr' : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb m) Pt := by rw [v1.1.1]; exact C.del.vr
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    Rm.ofImage v2.1.1 (v2.1.2 Uq Pt vr' (v1.2 Uq C.fu)) (x2.s1aImage Rm.capRefs.refs)
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C.col))
  exact ⟨Ub', hsub, C.ofKeepParts (by rw [mem.1]; exact C.del) (v2.2 Uq (v1.2 Uq C.fu)) (arm.2.2.2.1 C.vcc) arm.1 arm.2.1 blk
    (by rw [mem.1]; exact C.hks) hC hK (arm.devFr C.df) R' (x2.ktUt (x1.ktUt C.sep))
    (C.hik.keep ⟨EdgeKeepOn.ofVsKeep C.r2 vs, arm.hiRoots C.r2.highHeaders⟩)⟩

/-- **A Reply-walk post keeps the chain** (`S1aStepR2K.ofRpPost`'s proof). -/
theorem S1aChain.ofRpPost {s q : S} (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (P : RpPost st H Cs OS Vc ia ie Ac s q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac q :=
  C.ofXfer2 ((fun h => ⟨h.1, h.2, P.2.2.2.2.1.1, P.2.2.2.2.2⟩)
    (ArmQIAt.ofXC (Vc := Vc) ⟨P.1, P.2.1⟩ ⟨Ac, P.2.2.1⟩ P.2.2.2.1 P.2.2.2.2.1.1.toVs)) P.2.2.1

set_option maxHeartbeats 8000000 in
/-- **`update_timestamp` maps a chain state to a chain state.** -/
theorem sched.update_timestamp.chain (hA : P0.ArchTotal ar) {s : S} (a : A)
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s) :
    sched.update_timestamp st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s' ⦄ :=
  WP.spec_mono (sched.update_timestamp.keepS (Vc := Vc) hA a C.sys C.sym C.blk C.del.heap C.del.os C.hc0 C.del.vr C.del.wu)
    fun _ d => C.ofKeep d.1 d.2

set_option maxHeartbeats 8000000 in
/-- **`commit_time` maps a chain state to a chain state.** -/
theorem sched.commit_time.chain (hA : P0.ArchTotal ar) {s : S} (a : A)
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s) :
    sched.commit_time st ar s a ⦃ s' => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s' ⦄ :=
  WP.spec_mono (sched.commit_time.keepS (Vc := Vc) hA a C.sys C.sym C.blk C.del.heap C.del.os C.del.sca C.hc0 C.del.vr C.hks)
    fun _ d => C.ofKeep d.1 d.2

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **`end_timeslice` maps a chain state to a chain state** (`end_timeslice.s1a`'s proof; per-state facts as there). -/
theorem sched.end_timeslice.chain (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (cto : Bool)
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (hc : CurOK st H.tcbs s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s) :
    sched.end_timeslice st ar s a cto ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s' ⦄ := by
  have h0 := C.sys.ly.h0
  have B := C.sys
  have Y := C.sym
  have h := C.blk
  have hks := C.hks
  have R0 : RpW st H Cs OS Vc ia ie Ac s s := RpW.start B Y h
  have E : (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ =>
        ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s' ⦄ :=
    WP.spec_mono (end_suff.dmd hA 0#u64 a h h0 Y B.vr hc) fun r d => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at d ⊢
      exact C.ofRpPost (R0.dmdK Pz.heap Pz.os C.del.sca Pz.core0 C.del.vr hks
        (fun k hk => by rw [h0] at hk; cases hk) d.1 d.2).1.post
  unfold sched.end_timeslice
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e1 : sc = L.cscW s := sc_post
  have e2 : ct = L.curW s := ct_post
  subst e1 e2
  step with sporadic.is_round_robin.spec as ⟨rr⟩
  step with obj.Tcb.state.spec
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun valid _ => ?_
  · split
    · exact P0.faults.valid_timeout_handler.p0 st s _ L.total
    · simp
  split
  · split
    · exact E
    · split
      · step with P0.obj.Sc.badge.p0 st _ s L.total as ⟨badge⟩
        exact WP.spec_mono (faults.handle_timeout.rpw hA a (L.curW s) _ Pz R0 C.del.sca C.ts hks C.del.vr hcb
          (fun e => not_runnable_inactive (e ▸ hc.run)) hRV) fun r P => by
            obtain ⟨s', a'⟩ := r
            simp only [WP.uncurry'_pair] at P ⊢
            exact C.ofRpPost P
      · exact E
  · exact E


end Fl4ProofsA64.P1.W7.R.ST

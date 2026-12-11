import Fl4ProofsA64.P1.S1aActUtSched
import Fl4ProofsA64.P1.S1aActUtReset0

/-!
P1 (aarch64, Wave 35 slot 2): **the write frame of the Untyped Retype decode for a free-index-0 RAM Untyped** (`untyped.decode.frame0`).

`untyped.decode.saKeep` keeps a predicate of five scheduler words; its reset branch goes through `untyped.retype.stZFCRUGB`, whose frame
(`RstW ∨ slot ∨ PPW`) contains `CUR_TIME` and `CONSUMED`, although `reset_untyped` writes nothing when `free_index = 0`. For a source `Untyped` cap
whose free index **is** `0`, `untyped.retype.reset0` turns the reset branch into the no-reset one, and the reset's heap drop removes nothing
(`utDrop_fresh`: no object lies in the region of a free-index-0 Untyped; the same argument as `S1aRtIn.heap1_fresh`). This module gives the decode's frame without the reset's words:

* **`utDrop_fresh`**: `H.drop (RegionD H p (p + 2^sb)) = H` for a free-index-0 source.
* **`Fr0 st H p sb s`**: the words the decode may write: the current thread's `STATE`, the core's `SCHED_ACTION` (the restart), and the creation's frame (`RFw`) of some
  window after the restart state, **with the window's arithmetic `CrtA st s p sb …` (it lies inside the source Untyped `[p, p + 2^sb)`, `CrtA.pa`/`CrtA.aw`)**.
* **`CrtP.of0t`**: `CrtP.of0` at the `reset = true` arguments of a free-index-0 source (a copy of `CrtP.of0`'s 14-line body; the heap is `H` by `utDrop_fresh`).
* **`untyped.decode.frame0`**: for `Untyped p sb 0 false` (RAM, free index `0`), `untyped.decode` writes only `Fr0` words (`WritesIn st s s' (Fr0 st H p sb s)`), for every result.
* **`Fr0'`**, **`untyped.decode.frame0'`** (W36): the same with the creation's word-level frame `RFw'` (the exact slot words, no longer all of `CapW`).
  **`frameNR'`**: also for any free index when the source slot has a CDT child (no reset). **`frameF`** proves both forms; `frame0` is its projection.

Not covered: the shared-frame path (`mask.noShare`). The statement is general in the state; whether a particular word avoids `Fr0` is a placement fact of the caller.

Premises: [P] `P0.ArchTotal` as in `saKeep`; the decode's entry facts (`DecPre`, `SysPlace`, `SysL`, the cap, `A64FrameMasks`). No `[S]`/`[W]`/`[V?]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {OS Cs Rp Nt Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **A free-index-0 RAM Untyped has no heap object in its region**, so the reset's drop is the identity. -/
theorem utDrop_fresh {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb : U64} {Sg : Set U64}
    (R : UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb 0#u64 false) :
    H.drop (RegionD H p.val (p.val + 2 ^ sb.val)) = H := by
  funext x
  by_cases hD : RegionD H p.val (p.val + 2 ^ sb.val) x
  · cases e : H x with
    | none => unfold Heap.drop; classical simp [hD, e]
    | some k =>
      exfalso
      have valid := R.stz.1.2.2.1 slot R.src p sb 0#u64 R.cap x k e
      have := Nat.two_pow_pos k.bits
      have zero : (0#u64 : U64).val = 0 := rfl
      unfold RegionD MeetsR at hD
      rw [e] at hD
      simp only [Option.elim] at hD
      omega
  · exact Heap.drop_of_not hD

variable (st H) in
/-- The words a free-index-0 RAM Untyped decode from `s` may write (module docstring). -/
def Fr0 (p sb : U64) (s : S) (b : U64) : Prop :=
  b = Fl4ProofsA64.P1.stA (L.curW s) ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨
    ∃ (s2 : S) (aligned nt us dest off win : U64), CrtA st s p sb aligned nt us dest off win ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2 ∧
      RFw st H H.frame s2 (WKA nt) aligned (zA nt.val us) win.val b

/-- **`CrtP.of0` at the `reset = true` arguments** of a free-index-0 source (the arguments of `CrtP.of0` do not use the flag). -/
theorem CrtP.of0t {s0 s2 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb : U64}
    (R : UtDecP st H Cs H.frame Rp Nt OS s0 extra slot p sb 0#u64 false)
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb 0#u64 false true aligned nt us dest off win) :
    CrtP st H Cs H.frame OS s2 slot p sb 0#u64 false aligned nt us dest off win := by
  obtain ⟨Ac, hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  obtain ⟨q2, hDb2⟩ := restart_qd q R.dbg (runnable_ok R.run).1 e
  have hSt2 := StZ.restart R.heap R.os q R.stz k w
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, -⟩ := id hU
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hdc' := untyped.retype_dest.covC R.os R.ty R.stz.1.1 (R.ext x hxm hx0) erd
  have hdn := UtArgs.hdn R.ty R.ext hU
  have hAr : UtAr H p sb 0#u64 false aligned nt us dest off win := by
    have h := R.arith _ _ _ _ _ _ _ hU
    simp only [utHeap, Bool.not_false, Bool.and_true, ite_true] at h
    rw [utDrop_fresh R] at h
    exact h
  exact
    { heap := R.heap
      os := R.os
      stz := hSt2
      fr := R.fr.keepO k
      cz := R.cz.keepO k w.1
      src := R.src
      cap := by rw [k.capA R.src]; exact R.cap
      hn := hn
      hus := hus
      hz := by rw [← hval]; exact hv64
      ar := hAr
      core0 := R.core0
      n0 := q2.nodes _ R.core0
      nc := fun hb' => capw_ne_node q2 hb' R.core0 (by rw [debug_val]; omega) rfl
      hd := hDb2.dh _ R.core0
      dO := fun j hj => (hdc' j hj).1
      dn := fun j hj => by rw [k.capA (hdc' j hj).1]; exact hdn j hj
      dc := fun j hj => R.os.canon R.win (hdc' j hj).1
      zO := fun j hj => by
        obtain ⟨z, hz, p', r', g', b', ez, hcv⟩ := (hdc' j hj).2
        exact ⟨z, hz, p', r', g', b', by rw [k.capA hz, ez], hcv⟩ }  -- audit:anon-ok existential witnesses of the field `zO`, not a record

variable (st H) in
/-- `Fr0` with the creation's word-level frame `RFw'` (the source slot `slot` and its successor named). -/
def Fr0' (slot p sb : U64) (s : S) (b : U64) : Prop :=
  b = Fl4ProofsA64.P1.stA (L.curW s) ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨
    ∃ (s2 : S) (aligned nt us dest off win : U64), CrtA st s p sb aligned nt us dest off win ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2 ∧
      RFw' st H s2 (WKA nt) slot (nxA st s2 slot) aligned (zA nt.val us) (djA dest off) win.val b

set_option maxHeartbeats 8000000 in
/-- **The decode of a RAM Untyped that does not reset, or whose free index is `0`, writes only `Fr0'` words** (so also only
`Fr0` words). -/
theorem untyped.decode.frameF (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false)) (mask : A64FrameMasks st s)
    (hr : fi = 0#u64 ∨ ∀ v, cdt.ensure_no_children st s slot ≠ ok (.Ok v))
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi false) buf extra ⦃ _ s' _ =>
      WritesIn st s s' (Fr0' st H slot p sb s) ∧ WritesIn st s s' (Fr0 st H p sb s) ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  refine untyped.decode.decG (P := fun _ s' => WritesIn st s s' (Fr0' st H slot p sb s) ∧
      WritesIn st s s' (Fr0 st H p sb s)) hA a lbl len slot buf p sb fi false
    (fun _ => ⟨WritesIn.refl _ _, WritesIn.refl _ _⟩) (fun h => (mask.noShare h).elim) ?_
  intro s2 reset aligned nt us dest off win e args
  obtain ⟨Ac2, hb2⟩ := R.blk
  obtain ⟨Q2, Rq2, q2⟩ := hb2.1
  obtain ⟨-, w⟩ := restart_frame (OS := OS) R.os q2 e
  have wF : WritesIn st s s2 (fun b => b = Fl4ProofsA64.P1.stA (L.curW s) ∨
      b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := w
  have fin : ∀ {s3 : S}, CrtA st s p sb aligned nt us dest off win →
      WritesIn st s2 s3 (RFw st H H.frame s2 (WKA nt) aligned (zA nt.val us) win.val) →
      WritesIn st s2 s3 (RFw' st H s2 (WKA nt) slot (nxA st s2 slot) aligned (zA nt.val us) (djA dest off) win.val) →
      WritesIn st s s3 (Fr0' st H slot p sb s) ∧ WritesIn st s s3 (Fr0 st H p sb s) := fun hCA w3 w3' =>
    ⟨(wF.trans w3').mono fun b hb => hb.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h))
        fun h => Or.inr (Or.inr ⟨s2, aligned, nt, us, dest, off, win, hCA, e, h⟩),
      (wF.trans w3).mono fun b hb => hb.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h))
        fun h => Or.inr (Or.inr ⟨s2, aligned, nt, us, dest, off, win, hCA, e, h⟩)⟩
  cases reset
  · have C := CrtP.of0 R e args
    have pos : 0 < aligned.val :=
      lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R args).pa
    refine WP.spec_mono (untyped.retype.liveRF hA C pos a) ?_
    rintro _ ⟨E, -, -, -, F, -⟩
    exact fin (CrtA.of_args R args) E.fr F
  · obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, resetEq, rest⟩ := args
    obtain ⟨v, nc⟩ := resetEq.1 rfl
    cases v
    have h0 : fi = 0#u64 := hr.resolve_right fun h => h () nc
    subst h0
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hcs2, -⟩ := R.restart e ⟨(), nc⟩
    have hc : obj.Slot.cap st slot s2 = ok (.Untyped p sb 0#u64 false) := (capA_eq _ _).trans (congrArg ok hcs2)
    have args' : UtArgs st s extra slot p sb 0#u64 false true aligned nt us dest off win :=
      ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, resetEq, rest⟩
    rw [untyped.retype.reset0 st ar s2 a slot hc]
    have C := CrtP.of0t R e args'
    have pos : 0 < aligned.val :=
      lt_of_lt_of_le (B.ly.ut0 slot R.src p sb 0#u64 R.cap) (CrtA.of_args R args').pa
    refine WP.spec_mono (untyped.retype.liveRF hA C pos a) ?_
    rintro _ ⟨E, -, -, -, F, -⟩
    exact fin (CrtA.of_args R args') E.fr F

/-- **The decode of a free-index-0 RAM Untyped writes only `Fr0` words** (module docstring). -/
theorem untyped.decode.frame0 (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb 0#u64 false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb 0#u64 false)) (mask : A64FrameMasks st s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb 0#u64 false) buf extra ⦃ _ s' _ => WritesIn st s s' (Fr0 st H p sb s) ⦄ :=
  WP.spec_mono (untyped.decode.frameF hA D P B cap mask (Or.inl rfl) a lbl len buf) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact h.2

/-- `frame0` with the word-level frame. -/
theorem untyped.decode.frame0' (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb 0#u64 false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb 0#u64 false)) (mask : A64FrameMasks st s)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb 0#u64 false) buf extra ⦃ _ s' _ =>
      WritesIn st s s' (Fr0' st H slot p sb s) ⦄ :=
  WP.spec_mono (untyped.decode.frameF hA D P B cap mask (Or.inl rfl) a lbl len buf) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact h.1

/-- The word-level frame for an Untyped whose slot has a CDT child (any free index; no reset runs). -/
theorem untyped.decode.frameNR' (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false)) (mask : A64FrameMasks st s)
    (hc : ∀ v, cdt.ensure_no_children st s slot ≠ ok (.Ok v)) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi false) buf extra ⦃ _ s' _ =>
      WritesIn st s s' (Fr0' st H slot p sb s) ⦄ :=
  WP.spec_mono (untyped.decode.frameF hA D P B cap mask (Or.inr hc) a lbl len buf) fun r h => by
    obtain ⟨_, _, _⟩ := r
    exact h.1

end Fl4ProofsA64.P1.W7.R.ST

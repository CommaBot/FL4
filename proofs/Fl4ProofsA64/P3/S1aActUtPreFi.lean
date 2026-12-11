import Fl4ProofsA64.P3.S1aActUtPreOk
import Fl4ProofsA64.P1.S1aActUtDecFr0

/-!
P3 (aarch64, Wave 36 slot 1): **the source Untyped's new free index after a Retype, as a number** (`untyped.decode.nfiR0`, `untyped.decode.nfiNR`).

`liveRF` (S3, `MdbLiveU`) concludes, for a retype of `win` objects of size bits `z = zA nt us` from the aligned base `al` out of the Untyped `Untyped p sb _ false` at `slot`, that the source's new cap is `Untyped p sb nfi false` with
`nfi = al + win * 2^z - p`. These two theorems state it for a *decode run* (so that the aligned base and the window are the decode's, pinned by the caller's hypotheses, the ones of `untyped.decode.okR0` / `okNR`):

* `nfiR0`: a free-index-0 source (the reset is a no-op); `nfiNR`: a source with a CDT child (no reset, any free index).
The conclusion is about the decode's end state `q` (the retype's end state), whose existence and equation the hypotheses give (`okR0` / `okNR`). Premises: those of `okR0` / `okNR` and the decode's entry facts (`DecPre`, `SysPlace`, `SysL`, `A64FrameMasks`). No [S].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A} {H : Heap}
  {OS Cs Rp Nt : Set U64} {ia ie : Nat}

/-- **The new free index of a free-index-0 source after a Retype** (module docstring). -/
theorem untyped.retype.nfiR0 (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s s2 q : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb : U64} {a : A} {a' : A}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb 0#u64 false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb 0#u64 false))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64}
    (args : UtArgs st s extra slot p sb 0#u64 false true aligned nt us dest off win)
    (run : untyped.retype st ar s2 a slot false aligned nt us dest off win false = ok (core.result.Result.Ok (), q, a')) :
    ∃ nfi : U64, nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val ∧
      capA st q slot = .Untyped p sb nfi false := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have C := CrtP.of0t R e args
  have pos : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb 0#u64 R.cap) (CrtA.of_args R args).pa
  have h := untyped.retype.liveRF hA C pos a
  rw [run, WP.spec_ok] at h
  exact h.2.2.2.2.2

/-- **The new free index of a source with a CDT child after a Retype** (module docstring; `reset = false`). -/
theorem untyped.retype.nfiNR (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s s2 q : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {a : A} {a' : A}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64}
    (args : UtArgs st s extra slot p sb fi false false aligned nt us dest off win)
    (run : untyped.retype st ar s2 a slot false aligned nt us dest off win false = ok (core.result.Result.Ok (), q, a')) :
    ∃ nfi : U64, nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val ∧
      capA st q slot = .Untyped p sb nfi false := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have C := CrtP.of0 R e args
  have pos : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R args).pa
  have h := untyped.retype.liveRF hA C pos a
  rw [run, WP.spec_ok] at h
  exact h.2.2.2.2.2

/-- **A free-index-0 source's retype: the word-level frame and the new free index** (`liveRF`'s 5th and 6th conjuncts, for the retype run `run`). -/
theorem untyped.retype.factsR0 (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s s2 q : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb : U64} {a : A} {a' : A}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb 0#u64 false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb 0#u64 false))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64}
    (args : UtArgs st s extra slot p sb 0#u64 false true aligned nt us dest off win)
    (run : untyped.retype st ar s2 a slot false aligned nt us dest off win false = ok (core.result.Result.Ok (), q, a')) :
    WritesIn st s2 q (RFw' st H s2 (WKA nt) slot (nxA st s2 slot) aligned (zA nt.val us) (djA dest off) win.val) ∧
    ∃ nfi : U64, nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val ∧
      capA st q slot = .Untyped p sb nfi false := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have C := CrtP.of0t R e args
  have pos : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb 0#u64 R.cap) (CrtA.of_args R args).pa
  have h := untyped.retype.liveRF hA C pos a
  rw [run, WP.spec_ok] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

end

end Fl4ProofsA64.P1.W7.R.ST

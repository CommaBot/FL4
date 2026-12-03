/-
P3 (aarch64, A64-P3 Untyped W2, FL4 side): **FL4's `reset_untyped`, case by case**, as equations over the law-abiding
store.

* `ut_reset_noopA`: a slot with an unused untyped (`free_index = 0`) is left as it is.
* `ut_reset_devA`: a used device untyped only gets free index 0.
* `ut_reset_smallA`: a used RAM untyped below the chunk size is cleared whole, then gets free index 0.
* `ut_reset_chunkedA`: a used RAM untyped of at least a chunk runs the chunk loop from `(free_index - 1)` rounded
  down to a chunk.
* `ut_reset_stepA`: one chunk clears `[ptr + offset, + 64 KiB)` and writes free index `offset`; at offset 0 the loop
  ends `Ok`, otherwise it reaches the preemption point, then continues one chunk lower or ends with its error.

No named premise. New lemmas only.
-/
import Fl4ProofsA64.P1.MdbRstD
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

theorem ut_slot_capA {s : S} {x : U64} {c : capability.Cap} (h : capA st s x = c) :
    obj.Slot.cap st x s = ok c := by
  rw [capA_eq, h]

theorem ut_reset_noopA {s : S} {a : A} {x p sb : U64} {dev : Bool} (hc : capA st s x = .Untyped p sb 0#u64 dev) :
    untyped.reset_untyped st ar s a x = ok (core.result.Result.Ok (), s, a) := by
  unfold untyped.reset_untyped
  rw [ut_slot_capA hc, bind_ok]
  unfold untyped.as_untyped
  simp only [bind_ok, ↓reduceIte]

theorem ut_reset_devA {s s2 : S} {a : A} {x p sb fi : U64} (hc : capA st s x = .Untyped p sb fi true)
    (hfi : fi ≠ 0#u64) (hset : obj.Slot.set_cap st x s (.Untyped p sb 0#u64 true) = ok s2) :
    untyped.reset_untyped st ar s a x = ok (core.result.Result.Ok (), s2, a) := by
  unfold untyped.reset_untyped
  rw [ut_slot_capA hc, bind_ok]
  unfold untyped.as_untyped
  simp only [bind_ok, ite_eq_right hfi, ↓reduceIte, hset]

theorem ut_reset_smallA {s s2 : S} {a : A} {x p sb fi n : U64} (hc : capA st s x = .Untyped p sb fi false)
    (hfi : fi ≠ 0#u64) (hsb : sb < untyped.RESET_CHUNK_BITS) (hn : (1#u64 <<< (sb &&& 63#u64) : Result U64) = ok n)
    (hset : obj.Slot.set_cap st x (L.zr s p n) (.Untyped p sb 0#u64 false) = ok s2) :
    untyped.reset_untyped st ar s a x = ok (core.result.Result.Ok (), s2, a) := by
  unfold untyped.reset_untyped
  rw [ut_slot_capA hc, bind_ok]
  unfold untyped.as_untyped
  simp only [bind_ok, ite_eq_right hfi, Bool.false_eq_true, ↓reduceIte, ite_eq_left hsb, lift, hn, L.clear_free_eq, hset]

theorem ut_reset_chunkedA {s : S} {a : A} {x p sb fi i i1 : U64} (hc : capA st s x = .Untyped p sb fi false)
    (hfi : fi ≠ 0#u64) (hsb : ¬ sb < untyped.RESET_CHUNK_BITS) (hi : (fi - 1#u64 : Result U64) = ok i)
    (h1 : (untyped.RESET_CHUNK - 1#u64 : Result U64) = ok i1) :
    untyped.reset_untyped st ar s a x =
      untyped.reset_untyped_loop st ar s a x p sb false (i &&& ~~~i1) := by
  unfold untyped.reset_untyped
  rw [ut_slot_capA hc, bind_ok]
  unfold untyped.as_untyped
  simp only [bind_ok, ite_eq_right hfi, Bool.false_eq_true, ↓reduceIte, ite_eq_right hsb, hi, h1, lift]

/-- The state after one chunk: the chunk zeroed and the free index written. -/
theorem ut_reset_stepA {s s2 : S} {a : A} {x p sb off : U64} {dev : Bool}
    (hset : obj.Slot.set_cap st x (L.zr s (core.num.U64.wrapping_add p off) untyped.RESET_CHUNK)
      (.Untyped p sb off dev) = ok s2) (hcap : capA st s2 x = .Untyped p sb off dev) :
    untyped.reset_untyped_loop.body st ar x p sb dev s a off =
      (if off = 0#u64 then ok (ControlFlow.done (core.result.Result.Ok (), s2, a)) else do
        let (r, s3, a1) ← sched.preemption_point st ar s2 a
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (ControlFlow.cont (s3, a1, core.num.U64.saturating_sub off untyped.RESET_CHUNK))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.Exc) residual
          ok (ControlFlow.done (r1, s3, a1))) := by
  unfold untyped.reset_untyped_loop.body
  simp only [lift, bind_ok, L.clear_free_eq, hset]
  split
  · rfl
  rw [ut_slot_capA hcap, bind_ok]
  unfold untyped.as_untyped
  simp only [bind_ok, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
  rfl

end

end Fl4ProofsA64.P3

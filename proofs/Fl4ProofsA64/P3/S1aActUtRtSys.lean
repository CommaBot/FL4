import Fl4ProofsA64.P3.S1aMainTcbSys

/-!
P3 (aarch64, W36, c3): **the tail of the `syscall` of a Retype of one fixed-size object, for any object type** (`rt_post_keep`; `rc_syscall_rt` is in `S1aMainTcbSys`).

* `rt_post_keep`: the tail `q → y` (`STATE` of `c` and the five scheduler node words) keeps every aligned word that is not `c`'s `STATE` word and not a node word, so the new object's words and the destination and source slots pass it (the type-agnostic part of `tcb_post_y`, `S1aMainTcbPost`).
Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The tail `q → y` keeps every aligned word that is neither `c`'s `STATE` word nor a node word** (the type-agnostic part of `tcb_post_y`). -/
theorem rt_post_keep {s q y : BS} {c : U64}
    (tail : WritesIn bst q y (fun b => b = stA c ∨ SchedResW (rcPre s c) b)) {b : U64} (ab : Aligned b)
    (hs : b ≠ stA c) (hn : ∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o) :
    bL.mem y b = bL.mem q b := by
  refine tail.2.2 b ab ?_
  rintro (e | e)
  · exact hs e
  · unfold SchedResW at e
    rcases e with e | e | e | e | e <;>
      exact hn _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
        layout.node.IPI_PENDING_HI]) e

end

end Fl4ProofsA64.P3

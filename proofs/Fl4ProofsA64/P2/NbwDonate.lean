-- GENERATED from Fl4Proofs/P2/FootTimerFireW.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (p2lf): waking a thread from a fired timer's signal, on the guarded store

`send_signal` wakes a thread `w` from a wait on notification `n` (its `WAITING` queue head after `ntfn_dequeue`,
or its bound thread blocked in `Recv` after `cancel_ipc`) with the same tail, `wakeTail`: `w` made `RUNNING`, the
badge register, `maybe_donate_sched_context`, `possible_switch_to` when schedulable, `unblock_sporadic`.
`wakeTail.guard`: on any store `gS` answering `R` reads and `W` writes as `st`, for a thread `w` that is not the
current thread, may run here (`fire_ok`'s `wake_ok`: this core, the current domain), takes no SC from `n`, and with
the action `RESUME_CURRENT`, `wakeTail` is its real run; the state-dependent words are premises at every state
reached from the start by writes to `w`'s `STATE`, its badge register and this core's `SCHED_ACTION` (`WkD`).
`WkPre`'s SC facts (`REFILL_MAX`, `SPORADIC`, the ring) are asked only when `w` has an SC: `is_schedulable` reads
`REFILL_MAX` only then (`sched.is_schedulable.guardC`, `schedule_tcb.guardC`, `set_thread_state.guardVC` / `gwC`)
and `unblock_sporadic` reads `SPORADIC` and runs `unblock_check` only then (`sc_sporadic_true`).

Pieces: `sched.possible_switch_to.guard_here`, `notification.maybe_donate_sched_context.guard_ndN`,
`notification.unblock_sporadic.guard`.

No named premises.

AArch64 copy (P2-A64NB gen 2): `maybe_donate_sched_context.guard_nd` only, renamed `guard_ndN`
(line P2-A64T's full copy of this module declares the x86_64 name); a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessSched  -- a64: x86_64 P2.FootTimerFireQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1
open Fl4ProofsA64.P2.PathObl (bind_guard_congr)  -- a64: the kept lemma uses no other name

-- a64: not ported wakeTail

section gst
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]

-- a64: not ported NodeSt.of_wi

-- a64: not ported sched.possible_switch_to.guard_here

/-- **`maybe_donate_sched_context` that donates nothing** (`t` has an SC, or `n` has none): reads `t`'s `SC` and,
when it is null, `n`'s. -/
theorem notification.maybe_donate_sched_context.guard_ndN {A : Type} (ar : machine.Arch A) (X : S) (a : A)
    (t n : U64) (r1 : R (scA t)) (r2 : L.mem X (scA t) = 0#u64 → R (ntfnScA n))
    (hnd : L.mem X (scA t) = 0#u64 → L.mem X (ntfnScA n) = 0#u64) :
    notification.maybe_donate_sched_context gS ar X a t n = ok (X, a) ∧
      notification.maybe_donate_sched_context st ar X a t n = ok (X, a) := by
  have key : ∀ (M : machine.Store S), obj.Tcb.sc M t X = ok (L.mem X (scA t)) →
      (L.mem X (scA t) = 0#u64 → obj.Ntfn.sc M n X = ok (L.mem X (ntfnScA n))) →
      notification.maybe_donate_sched_context M ar X a t n = ok (X, a) := by
    intro M e1 e2
    unfold notification.maybe_donate_sched_context
    rw [e1]
    simp only [bind_ok]
    by_cases h0 : L.mem X (scA t) = 0#u64
    · rw [if_pos h0, e2 h0, hnd h0]
      simp only [bind_ok, eq_of_spec_fd (obj.Sc.is_null.spec 0#u64), decide_true, ↓reduceIte]
    · rw [if_neg h0]
  refine ⟨key gS ?_ ?_, key st (tcb_sc_ok X t) fun _ => eq_of_spec_fd (obj.Ntfn.sc.val (L := L) X n)⟩
  · rw [PathObl.obj.Tcb.sc.guard (gS := gS) t X r1, tcb_sc_ok]
  · intro h0
    rw [PathObl.obj.Ntfn.sc.guard (gS := gS) n X (r2 h0), eq_of_spec_fd (obj.Ntfn.sc.val (L := L) X n)]

-- a64: not ported sporadic.sc_sporadic.guardQ

-- a64: not ported sc_sporadic_true

-- a64: not ported sched.is_schedulable.guardC

-- a64: not ported sched.schedule_tcb.guardC

-- a64: not ported sched.set_thread_state.guardVC

-- a64: not ported set_thread_state.gwC

-- a64: not ported notification.unblock_sporadic.guard

-- a64: not ported possible_switch_to_here_st

-- a64: not ported WkD

-- a64: not ported WkPre

-- a64: not ported wakeTail.guard

end gst

end Fl4ProofsA64.P2

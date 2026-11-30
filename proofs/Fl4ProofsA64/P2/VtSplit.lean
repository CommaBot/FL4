-- GENERATED from Fl4Proofs/P2/AccessLvmSplit.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line lvm, gen 6): **an accepted `local_vm_exit` run, read back** (the equations the acc walk starts from)

* `current_vm_ok_true`: the head's `current_vm_ok` passed: the current thread is homed here, yields to no SC, runs
  on the current SC, which is on this core;
* `aq_true`: `awaken_quiet` passed: no timer and no release due;
* `vexit_split`: an accepted `handle_vcpu_exit_local` is its checks passing at the entry state (the current thread
  `RUNNING_VM`, bound to `v ≠ 0` and to `n`, `PENDING` read as `i3`, a quiet notification when `i3 = 0`,
  `current_vm_ok`, `is_schedulable`, `sched_quiet`) and its work `vexitTail` returning `true`;
* `vexitTail_split`, `vfinish_split`: the work's and `finish`'s steps, each an equation of the real run;
* `vcpu.check_np`: `vcpu.check` of a `RUNNING_VM` thread with `PENDING = 0` and a quiet bound notification
  changes nothing.

No named premises.

AArch64 copy (P2-A64VT, `xtask/scripts/port_p2_a64.py`): the declarations the VM-timer local path uses; a line
`-- a64: not ported` marks one left out; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.VreA  -- a64: x86_64 P2.AccessLvmSets
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported current_vm_ok_true

-- a64: not ported aq_true

variable {A : Type} (ar : machine.Arch A)

-- a64: not ported vexit_split

-- a64: not ported vexitTail_split

/-- **`finish`, read back.** -/
theorem vfinish_split {s s' : S} {a a' : A} (h : localvm.finish st ar s a = ok (s', a')) :
    ∃ s4 a4 s5 a5 t, sched.schedule st ar s a = ok (s4, a4) ∧ sched.activate_thread st ar s4 a4 = ok (s5, a5) ∧
      sched.cur_thread st s5 = ok t ∧ vcpu.check st ar s5 a5 t = ok (s', a') := by
  unfold localvm.finish at h
  obtain ⟨⟨s4, a4⟩, e4, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s5, a5⟩, e5, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨t, et, h⟩ := bind_eq_ok h
  exact ⟨s4, a4, s5, a5, t, e4, e5, et, h⟩

-- a64: not ported vcpu.check_np


-- a64: not ported vcpu_get_congr

theorem ntfn_state_congr {s s1 : S} {n : U64}
    (h : L.mem s1 (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) =
      L.mem s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE)) :
    obj.Ntfn.state st n s1 = obj.Ntfn.state st n s := by
  unfold obj.Ntfn.state obj.Ntfn.tail_state
  simp only [lift, bind_ok, L.read_eq, h]

-- a64: not ported vcpu_bound_congr

theorem bound_ntfn_congr {s s1 : S} {t : U64} (h : L.mem s1 (boundA t) = L.mem s (boundA t)) :
    obj.Tcb.bound_ntfn st t s1 = obj.Tcb.bound_ntfn st t s := by
  rw [eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s1 t), eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) s t), h]

-- a64: not ported activate_id


/-- **`ntfn_quiet` passed**: a bound notification is not active. -/
theorem nq_true {s : S} {n : U64} (h : localvm.ntfn_quiet st s n = ok true) :
    n ≠ 0#u64 → ∀ x, obj.Ntfn.state st n s = ok x → x ≠ obj.NTFN_ACTIVE := by
  intro hn x ex
  unfold localvm.ntfn_quiet at h
  rw [if_neg hn, ex] at h
  simp only [bind_ok] at h
  have e := ok_inj_ff h
  exact bne_iff_ne.mp e

end

end Fl4ProofsA64.P2

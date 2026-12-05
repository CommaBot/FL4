/-
P3 (AArch64, delete hooks W3 Reply (b)): **`remote_tcb_stall` is the no-op on one core**, a bound VCPU allowed: the
thread, and the `RUN_CALLER` of its VCPU if any, are on the current core. `P3/ScPopDonA`'s `stall_keepA` asks for no
bound VCPU. The typing of `RUN_CALLER` (`0` or a thread) that gives `hrc` from [S] `numNodes = 1` is the caller's.

No named premise. New module.
-/
import Fl4ProofsA64.P3.ScPopDonA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **The stall of a local thread whose run caller, if any, is local** (module docstring). -/
theorem stall_single_noopA (a : A) {s : S} {f : U64} (haff : L.mem s (affA f) = L.cpu s)
    (hrc : L.mem s (wa f 3664#u64) ≠ 0#u64 → L.mem s (wa (L.mem s (wa f 3664#u64)) 24#u64) ≠ 0#u64 →
      L.mem s (affA (L.mem s (wa (L.mem s (wa f 3664#u64)) 24#u64))) = L.cpu s) :
    smp.remote_tcb_stall st ar s a f = ok (s, a) := by
  have eaff : ∀ t, obj.Tcb.affinity st t s = ok (L.mem s (affA t)) := fun t =>
    eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s t)
  have ev : vcpu.bound st s f = ok (L.mem s (wa f 3664#u64)) := by
    unfold vcpu.bound
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
    simp only [bind_ok, lift, L.read_eq]
  by_cases hv0 : L.mem s (wa f 3664#u64) = 0#u64
  · exact stall_none ar a (c := L.cpu s) (by rw [eaff, haff]) (L.cur_cpu_eq s) (by rw [ev, hv0])
  have erc : vcpu.RUN_CALLER = (24#u64 : U64) := by
    unfold vcpu.RUN_CALLER
    rfl
  unfold smp.remote_tcb_stall
  simp only [eaff, haff, L.cur_cpu_eq, ev, erc, lift, bind_ok, uncurry_apply_pair, L.read_eq, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, hv0, not_false_eq_true]
  simp only [not_true_eq_false, ↓reduceIte, bind_ok, uncurry_apply_pair]
  rw [ev, bind_ok, if_pos hv0]
  by_cases hc0 : L.mem s (wa (L.mem s (wa f 3664#u64)) 24#u64) = 0#u64
  · rw [if_neg (not_not.2 hc0)]
  · rw [if_pos hc0, eaff, bind_ok, if_neg (not_not.2 (hrc hv0 hc0))]

end

end

end Fl4ProofsA64.P3.Sched

/-
P1 (aarch64, Wave 16 slot 4, T4): **the `fast = true` entry's hit routes meet the general entry** (assembly lemmas).

* `rr_hit_same`: an accepted `fastpath.reply_recv` after a passing `budget_ok` (the `SysReplyRecv` route of `syscall.syscall … true`) ends where
  the general `syscall … false` ends (`rr_same`, `syscall_rr_general` of P1/FastRRSame; `StoreExt` [P], the read bundle `RRPre`).
* `syscall_trap_general`, `syscall_unk_general`: the general `syscall … false` of a trapped thread / of an out-of-range number, from the
  `fast = false` run of `unknown_syscall_fault` / `handle_unknown_syscall` it ends in (the `fast = false` twins of
  `syscall_trap_fast` of P1/LocalSys).
Named premises: [P] `StoreExt`; `RRPre` is the read bundle P1/FastTailRR derives from `EntryInv`. No new [J]/[W]; no free `∀ σ` hook.
New file only.
-/
import Fl4ProofsA64.P1.FastRRSame
import Fl4ProofsA64.P1.FastDecline
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64

section
variable {S : Type _} {A : Type _} {st : machine.Store S} (ar : machine.Arch A) [L : LawfulStore st]

/-- **The accepted ReplyRecv route of the fast entry is the general entry.** -/
theorem rr_hit_same (hX : StoreExt st) {s s1 s2 s' : S} {a a2 a' : A} {n : I64} {t nx i1 : U64}
    (et : sched.cur_thread st s = ok t) (enx : obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1)
    (ef : obj.Tcb.flags st t s1 = ok i1)
    (c1 : ¬ (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true)
    (hn : n = fl4_abi.syscall.SysReplyRecv)
    (c2 : ¬ n < fl4_abi.syscall.SYSCALL_MIN) (c3 : ¬ n > fl4_abi.syscall.SYSCALL_MAX)
    (eb : syscall.budget_ok st ar s1 a = ok (true, s2, a2))
    (hP : RRPre (L := L) ar s2 a2)
    (hrr : fastpath.reply_recv st ar s2 a2 = ok (true, s', a')) :
    syscall.syscall st ar s a n false = ok (false, s', a') := by
  subst hn
  obtain ⟨X, a'', hd, hf⟩ := rr_same ar hX hrr hP
  exact syscall_rr_general ar et enx es1 ef c1 c2 c3 eb hd hf

/-- **The general `syscall … false` of a trapped thread, from the `fast = false` fault run.** -/
theorem syscall_trap_general {s s1 s' : S} {a a' : A} {t nx i1 x8 : U64} {n : I64}
    (et : sched.cur_thread st s = ok t) (enx : obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1)
    (ef : obj.Tcb.flags st t s1 = ok i1)
    (c1 : (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true)
    (ex8 : obj.Tcb.reg st t s1 layout.reg.X8 = ok x8)
    (hf : syscall.unknown_syscall_fault st ar s1 a x8 false = ok (false, s', a')) :
    syscall.syscall st ar s a n false = ok (false, s', a') := by
  unfold syscall.syscall
  rw [et]; simp only [bind_ok]
  rw [enx]; simp only [lift, bind_ok]
  rw [es1]; simp only [bind_ok]
  rw [ef]; simp only [lift, bind_ok, if_pos c1]
  rw [ex8]; simp only [bind_ok]
  exact hf

/-- **The general `syscall … false` of an out-of-range number, from the `fast = false` `handle_unknown_syscall` run.** -/
theorem syscall_unk_general {s s1 s' : S} {a a' : A} {t nx i1 : U64} {n : I64}
    (et : sched.cur_thread st s = ok t) (enx : obj.Tcb.reg st t s layout.reg.NEXT_IP = ok nx)
    (es1 : obj.Tcb.set_reg st t s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1)
    (ef : obj.Tcb.flags st t s1 = ok i1)
    (c1 : ¬ (i1 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true)
    (hu : n < fl4_abi.syscall.SYSCALL_MIN ∨ n > fl4_abi.syscall.SYSCALL_MAX)
    (hf : syscall.handle_unknown_syscall st ar s1 a n false = ok (false, s', a')) :
    syscall.syscall st ar s a n false = ok (false, s', a') := by
  unfold syscall.syscall
  rw [et]; simp only [bind_ok]
  rw [enx]; simp only [lift, bind_ok]
  rw [es1]; simp only [bind_ok]
  rw [ef]; simp only [lift, bind_ok, if_neg c1]
  by_cases hlt : n < fl4_abi.syscall.SYSCALL_MIN
  · simp only [hlt, ite_true]; exact hf
  · have hgt : n > fl4_abi.syscall.SYSCALL_MAX := hu.resolve_left hlt
    simp only [hlt, hgt, ite_true, ite_false]; exact hf

end
end Fl4ProofsA64.P1

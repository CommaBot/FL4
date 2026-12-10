import Fl4ProofsA64.P3.S1aCfgDisp
import Fl4ProofsA64.P3.S1aRunFin
import Fl4ProofsA64.P3.S1aRunPre

/-!
P3 (aarch64, W36 slot 4): **the whole `syscall` of the round-robin, null-thread `SchedControl_ConfigureFlags` (`Send` / `NBSend`)** (`rc_syscall_cfg`).

At a `RunCtx` state `s` (current thread `c`), the entry prefix (`rcPre`: the `FAULT_IP` write), `budget_ok` (the clock reads `CUR_TIME`: the identity, true), `rc_dispatch_cfg` (the state `cfX`) and `finish` (`finish_resume_vals0`: the current thread resumes on its own SC) return
`(false, y, a')`, with `y`: the target SC `p`'s ring `rperiod = 0`, `rmax = 2`, `rhead = 0`, `rtail = 1`, refill `0 = (now, ticks)`, refill `1 = (now, 0)` and its core / badge / `SPORADIC` words; `RunCtx` again; `REPROGRAM = CONSUMED = 0`,
`SCHED_ACTION = RESUME_CURRENT`; and the explicit write set (the `FAULT_IP` word, `p`'s window, the thread's `STATE`, five node words).
Premises: hypotheses only (`CfgMsg`, `CfgTgt`, the arch facts). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- **The state after the entry prefix**: the current thread's `FAULT_IP := NEXT_IP - 4`. -/
def rcPre (s : BS) (c : U64) : BS :=
  bL.wr s (Endp.regA c layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem s (regWA c layout.reg.NEXT_IP)) 4#u64)

/-- **`syscall` of the round-robin null-thread `ConfigureFlags`: the call returns** (module docstring; the values are the next statements). -/
theorem rc_syscall_cfg {T : Set U64} {s : BS} {a a1 : WA} {c sc cn ib k16 s16 cpu kx sa p sz bud badge fl tk mx mnu mb mr n h amt : U64}
    {sb : Nat} (R : RunCtx bst T c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : CfgMsg (rcPre s c) c cn ib k16 s16 cpu kx sa p sz bud badge fl) (G : CfgTgt T (rcPre s c) c sc p sb)
    {number : Std.I64} (hn : number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysNBSend)
    (hclk : AR1.now a = ok (n, a1))
    (hT : bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CUR_TIME) = n)
    (hh : bL.mem (rcPre s c) (core.num.U64.wrapping_add sc layout.sc.REFILL_HEAD) = h)
    (ha : bL.mem (rcPre s c) (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add sc layout.sc.REFILLS)
      (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)) 8#u64) = amt)
    (hle : (bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED)).val ≤ amt.val)
    (hge2 : mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED)).val)
    (hmx : sporadic.max_period_us AR1 a1 = ok mx) (hbmx : bud ≤ mx) (hmin : sporadic.min_budget_us = ok mnu)
    (htk : AR1.us_to_ticks a1 bud = ok tk) (hmb : sporadic.min_budget AR1 a1 = ok mb) (hge : mb ≤ tk)
    (hmr : sporadic.refill_absolute_max sz = ok mr) :
    ∃ (X y : BS) (a' : WA), syscall.syscall bst AR1 s a number false = ok (false, y, a') ∧
      X = cfX bst (rcPre s c) c p (bL.curTime (bL.wr (rcPre s c) (stA c) sched.TS_RESTART)) tk cpu badge
        (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64) ∧
      syscall.finish bst AR1 X a1 = ok (y, a') := by
  have R1 : RunCtx bst T c sc cn ib (rcPre s c) := R.wrFip _
  have hbud : syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) :=
    budget_ok_true_of_words R1.placed hclk hT R1.csc hh ha hmb hle hge2
  have disp := rc_dispatch_cfg R1 hcn M G hn hmx hbmx hmin htk hmb hge hmr
  obtain ⟨X, hX⟩ : ∃ X, X = cfX bst (rcPre s c) c p (bL.curTime (bL.wr (rcPre s c) (stA c) sched.TS_RESTART)) tk cpu badge
      (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64) := ⟨_, rfl⟩
  rw [← hX] at disp
  obtain ⟨⟨y, a'⟩, ef, -⟩ := spec_ex_rr (Fl4ProofsA64.P0.syscall.finish.p0 bst AR1 X a1 bstTotal Wit2.ar1_total)
  have hrng : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hn with rfl | rfl <;>
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  have hfl0 : bL.mem (rcPre s c) (core.num.U64.wrapping_add c 3456#u64) = 0#u64 := R1.flags
  refine ⟨X, y, a', ?_, hX, ef⟩
  unfold syscall.syscall
  simp only [cur_thread_ok, R.cur, bind_ok, tcb_reg_eqA, lift, ut_set_regA, flags_ok]
  unfold rcPre at hfl0 hbud disp
  simp [hfl0, hrng.1, hrng.2, hbud, disp, ef]

end

end Fl4ProofsA64.P3

import Fl4ProofsA64.P3.S1aCfgSts
import Fl4ProofsA64.P3.S1aRunMsg
import Fl4ProofsA64.P1.S1aActScCfgVal

/-!
P3 (aarch64, W36 slot 4): **`decode_sched_control` of the round-robin, null-thread `ConfigureFlags` (the values of its success branch)** (`rc_decode_cfg`).

At a `RunCtx` state `s` (current thread `c`), for the `SchedControlConfigureFlags` message (`lbl = 40`, length `5`) whose one extra cap is the slot `sa ≠ 0` holding `.SchedContext p sz`:
`MR0 = MR1 = bud` (budget = period, so the round-robin branch `refill_new` runs), `MR2 = 0` (no extra refills), `MR3 = badge`, `MR4 = fl` (the `flags` word of the IPC buffer): the decode **returns `Ok ()`** and the state
`cfNull … (wr s (stA c) TS_RESTART) p now ticks cpu badge sporadic`: the Restart write, then the round-robin ring of `p` (`rnState`), the core, the badge and the `SPORADIC` word (`1` iff `fl` has the flag bit).
Arch premises (hypotheses on `ar`/`a`): `max_period_us`, `us_to_ticks bud`, `min_budget`, with `bud ≤ max`, `min_budget ≤ ticks` (the budget check takes the sufficient branch).
Target premises (a state fact, no `Ac`): `p`'s `TCB` field is `0` (no thread), `Placed p sb` with `2 ≤ absMax sb`, the `CUR_TIME` word outside the SC; the thread-state word is not one of `p`'s.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Wit

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}

/-- `syscall_arg` of a message register reads the thread's register word. -/
theorem rc_syscallArg_reg {s : S} {c buf : U64} {i r : U64} (hi : i.val < 4) (hr : msg.msg_register i = ok r) :
    msg.syscall_arg st s c buf i = ok (L.mem s (regWA c r)) := by
  unfold msg.syscall_arg
  have : i < msg.N_MSG_REGISTERS := by
    rw [UScalar.lt_equiv]; simp [msg.N_MSG_REGISTERS]; omega
  rw [if_pos this, hr, bind_ok, tcb_reg_eqA]

/-- `syscall_arg` of word `i ≥ 4` reads the buffer word `i + 1`. -/
theorem rc_syscallArg_buf {s : S} {c buf : U64} (hb : buf ≠ 0#u64) :
    msg.syscall_arg st s c buf 4#u64 = ok (L.mem s (bufWA buf 5#u64)) := by
  unfold msg.syscall_arg
  have : ¬ (4#u64 : U64) < msg.N_MSG_REGISTERS := by
    rw [UScalar.lt_equiv]; simp [msg.N_MSG_REGISTERS]
  rw [if_neg this, if_pos (by simpa using hb)]
  simp only [lift, bind_ok]
  rw [buf_get_eqA]
  rfl

/-- **The values of the round-robin, null-thread decode** (module docstring). -/
theorem rc_decode_cfg {T : Set U64} {s : S} {a : A} {c sc cn ib : U64} (R : RunCtx st T c sc cn ib s)
    {sa p sz cpu bud badge fl tk mx mnu mb mr : U64} {sb : Nat}
    (hsa : sa ≠ 0#u64) (hcap : capA st s sa = .SchedContext p sz) (hib : ib ≠ 0#u64)
    (hm0 : L.mem s (regWA c layout.reg.X2) = bud) (hm1 : L.mem s (regWA c layout.reg.X3) = bud)
    (hm2 : L.mem s (regWA c layout.reg.X4) = 0#u64) (hm3 : L.mem s (regWA c layout.reg.X5) = badge)
    (hfl : L.mem s (bufWA ib 5#u64) = fl)
    (hmx : sporadic.max_period_us ar a = ok mx) (hbmx : bud ≤ mx) (hmin : sporadic.min_budget_us = ok mnu)
    (htk : ar.us_to_ticks a bud = ok tk) (hmb : sporadic.min_budget ar a = ok mb) (hge : mb ≤ tk)
    (hmr : sporadic.refill_absolute_max sz = ok mr)
    (hsc0 : sc ≠ 0#u64) (hr : L.rmax s sc ≠ 0#u64) (hne : maxA sc ≠ stA c) (hal : Aligned (maxA sc))
    (hnull : L.mem s (scTcbA p) = 0#u64) (hnT : scTcbA p ≠ stA c) (hnA : Aligned (scTcbA p))
    (hP : Placed p sb) (hm : 2 ≤ absMax sb)
    (hct : Aligned (L.nodeA s layout.node.CUR_TIME) ∧ Outside (L.nodeA s layout.node.CUR_TIME) p sb)
    (cpuc : U64) :
    schedcontext.decode_sched_control st ar s a fl4_abi.label.SchedControlConfigureFlags cpuc 5#u64 ib (rcExtra sa) =
      ok (.Ok (), cfNull st (L.wr s (stA c) sched.TS_RESTART) p (L.curTime (L.wr s (stA c) sched.TS_RESTART)) tk cpuc badge
        (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64), a) := by
  have hc5 := R.taddr
  have v3328 : (stA c).val = c.val + 3328 := by rw [stA_eq]; exact tw_val hc5.fits (by simp)
  have hstA : Aligned (stA c) := by unfold Aligned; have := hc5.align; omega
  obtain ⟨s1, e1, h1⟩ := spec_ex_rr (rc_sts_restart R hsc0 hr hne hal)
  have ar0 : msg.msg_register 0#u64 = ok layout.reg.X2 := by simp [msg.msg_register]
  have ar1 : msg.msg_register 1#u64 = ok layout.reg.X3 := by simp [msg.msg_register]
  have ar2 : msg.msg_register 2#u64 = ok layout.reg.X4 := by simp [msg.msg_register]
  have ar3 : msg.msg_register 3#u64 = ok layout.reg.X5 := by simp [msg.msg_register]
  have a0 := rc_syscallArg_reg (st := st) (s := s) (c := c) (buf := ib) (i := 0#u64) (by simp) ar0
  have a1 := rc_syscallArg_reg (st := st) (s := s) (c := c) (buf := ib) (i := 1#u64) (by simp) ar1
  have a2 := rc_syscallArg_reg (st := st) (s := s) (c := c) (buf := ib) (i := 2#u64) (by simp) ar2
  have a3 := rc_syscallArg_reg (st := st) (s := s) (c := c) (buf := ib) (i := 3#u64) (by simp) ar3
  have a4 := rc_syscallArg_buf (st := st) (s := s) (c := c) hib
  rw [hm0] at a0
  rw [hm1] at a1
  rw [hm2] at a2
  rw [hm3] at a3
  rw [hfl] at a4
  have ex : schedcontext.extra_cap st s (rcExtra sa) 0#usize = ok (some (.SchedContext p sz)) := by
    unfold schedcontext.extra_cap
    have i0 : Array.index_usize (rcExtra sa) 0#usize = ok sa := by unfold rcExtra; rfl
    have nn : obj.Slot.is_null sa = ok false := by unfold obj.Slot.is_null; simp [hsa]
    rw [if_neg (by decide), i0, bind_ok, nn, bind_ok, if_neg (by simp), capA_eq, hcap, bind_ok]
  have l5 : ¬ ((5#u64 : U64) < 5#u64) := by simp
  have n1 : ¬ bud > mx := not_lt.mpr hbmx
  have n2 : ¬ tk < mb := not_lt.mpr hge
  have n3 : ¬ tk > tk := lt_irrefl _
  have n4 : ∀ x : U64, ¬ (0#u64 > x) := fun x => by
    rw [gt_iff_lt, UScalar.lt_equiv]; simp
  have hn1 : L.mem (L.wr s (stA c) sched.TS_RESTART) (scTcbA p) = 0#u64 :=
    (L.mem_wr_ne hstA hnA (fun e => hnT (UScalar.eq_of_val_eq e).symm)).trans hnull
  have hct1 : Aligned (L.nodeA (L.wr s (stA c) sched.TS_RESTART) layout.node.CUR_TIME) ∧
      Outside (L.nodeA (L.wr s (stA c) sched.TS_RESTART) layout.node.CUR_TIME) p sb := by
    unfold LawfulStore.nodeA at hct ⊢
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact hct
  subst h1
  obtain ⟨⟨s2, a2'⟩, e5, h5⟩ := spec_ex_rr (schedcontext.configure_flags.null (st := st) (ar := ar) a p cpuc tk tk
    (core.num.U64.wrapping_add 0#u64 sporadic.MIN_REFILLS) badge fl hn1 rfl hP hm hct1)
  unfold schedcontext.decode_sched_control
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, cur_thread_ok, R.cur, bind_ok, ex, l5, hmx, hmin,
    a0, a1, a2, a3, a4, htk, hmb, hmr, n1, n2, n3, n4, e1, lift]
  rw [e5]
  simp only [bind_ok]
  obtain ⟨h5a, h5s⟩ := h5
  simp only at h5a h5s
  rw [h5a, h5s]
  rfl

end

end Fl4ProofsA64.P3

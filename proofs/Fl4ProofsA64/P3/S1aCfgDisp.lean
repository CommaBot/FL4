import Fl4ProofsA64.P3.S1aCfgDec
import Fl4ProofsA64.P3.S1aCfgFrame
import Fl4ProofsA64.P3.A64Wit2EntryA

/-!
P3 (aarch64, W36 slot 4): **`dispatch_syscall` of the round-robin, null-thread `SchedControl_ConfigureFlags` (`Send` / `NBSend`)** (`rc_dispatch_cfg`).

At a `RunCtx` state `sP` (the state after the entry prefix) the dispatch returns the state `cfX` (`P3/S1aCfgFrame`): the ring of the target SC `p`, the `set_cpu`, badge and `SPORADIC` words written,
the invoking thread's `STATE` word `Running` again. The path: `msg_info` (`rc_msgInfo`), the CSpace walk of the invoked cptr and of the extra cap (`rc_lookupSlot`, `rc_extraCaps`), `lookup_ipc_buffer` (`rc_ipcBuffer`),
`decode_invocation`'s `SchedControl` arm (`rc_decode_cfg`), the `Restart → Running` write of `handle_invocation` (`sts_cur`: the thread stays schedulable), `after_invocation` of `Ok` (the identity).
**`CfgMsg`**: the message and the two capabilities at the state (words of the registers, the IPC buffer and the two cap slots); **`CfgTgt`**: the target SC's words and its distance from the context's words.
Premises: hypotheses only (the structures and the arch facts). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- **The ConfigureFlags message and its two capabilities at `s`** (module docstring): the invoked cptr `k16` names slot `s16`, which holds `SchedControl cpu`; the extra cap's cptr `kx` (buffer word `122`) names `sa`, which holds the target `SchedContext p sz`;
`MR0 = MR1 = bud` (budget = period), `MR2 = 0` (no extra refills), `MR3 = badge`, `MR4 = fl`. -/
structure CfgMsg (s : BS) (c cn ib k16 s16 cpu kx sa p sz bud badge fl : U64) : Prop where
  cptr : bL.mem s (regWA c layout.reg.CAP) = k16
  k16lt : k16.val < 8192
  s16v : s16.val = cn.val + 32 * k16.val
  cap16 : capA bst s s16 = .SchedControl cpu
  info : bL.mem s (regWA c layout.reg.MSG_INFO) = 147589#u64
  ibne : ib ≠ 0#u64
  w122 : bL.mem s (bufWA ib 122#u64) = kx
  kxlt : kx.val < 8192
  sav : sa.val = cn.val + 32 * kx.val
  sane : sa ≠ 0#u64
  capsa : capA bst s sa = .SchedContext p sz
  mr0 : bL.mem s (regWA c layout.reg.X2) = bud
  mr1 : bL.mem s (regWA c layout.reg.X3) = bud
  mr2 : bL.mem s (regWA c layout.reg.X4) = 0#u64
  mr3 : bL.mem s (regWA c layout.reg.X5) = badge
  mr4 : bL.mem s (bufWA ib 5#u64) = fl

/-- **The current thread `c` stays schedulable on its SchedContext `sc` and no time is charged, at `s`**: `sc` is non-null and active (`REFILL_MAX ≠ 0`, an aligned word that is not `c`'s `STATE` word), and the core's `CONSUMED` word is `0`.
So `set_thread_state c Running` only writes the state word, and `finish` resumes `c`. -/
structure CurScRun (s : BS) (c sc : U64) : Prop where
  sc0 : sc ≠ 0#u64
  rmax : bL.rmax s sc ≠ 0#u64
  maxne : maxA sc ≠ stA c
  maxal : Aligned (maxA sc)
  cons : bL.mem s (bL.nodeA s layout.node.CONSUMED) = 0#u64

/-- **The target SchedContext `p` and the context's words at `s`** (module docstring): `p` has no thread and a placed window of `2 ^ sb` bytes with room for two refills; the window contains none of the words
`RunCtx` and the thread-state/scheduling words read (the thread's `STATE`, `SC`, `IN_QUEUES`, yield words, the node's words, the current SC's `REFILL_MAX` word). -/
structure CfgTgt (T : Set U64) (s : BS) (c sc p : U64) (sb : Nat) : Prop extends CurScRun s c sc where
  null : bL.mem s (scTcbA p) = 0#u64
  tcbne : scTcbA p ≠ stA c
  tcbal : Aligned (scTcbA p)
  placed : Placed p sb
  room : 2 ≤ absMax sb
  clock : Aligned (bL.nodeA s layout.node.CUR_TIME) ∧ Outside (bL.nodeA s layout.node.CUR_TIME) p sb
  stOut : Outside (stA c) p sb
  maxOut : Outside (maxA sc) p sb
  scOut : Outside (scA c) p sb
  inqOut : Outside (inqA c) p sb
  nodeOut : ∀ o : U64, o.val < 4288 → Outside (bL.nodeAt s (bL.cpu s) o) p sb
  yieldOut : Outside (yieldA c) p sb
  footOut : ∀ b, RcFoot bst c s b → Outside b p sb


/-- **`dispatch_syscall` of the round-robin null-thread `ConfigureFlags`** (module docstring). -/
theorem rc_dispatch_cfg {T : Set U64} {sP : BS} {a1 : WA} {c sc cn ib k16 s16 cpu kx sa p sz bud badge fl tk mx mnu mb mr : U64}
    {sb : Nat} (R : RunCtx bst T c sc cn ib sP) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : CfgMsg sP c cn ib k16 s16 cpu kx sa p sz bud badge fl) (G : CfgTgt T sP c sc p sb)
    {number : Std.I64} (hn : number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysNBSend)
    (hmx : sporadic.max_period_us AR1 a1 = ok mx) (hbmx : bud ≤ mx) (hmin : sporadic.min_budget_us = ok mnu)
    (htk : AR1.us_to_ticks a1 bud = ok tk) (hmb : sporadic.min_budget AR1 a1 = ok mb) (hge : mb ≤ tk)
    (hmr : sporadic.refill_absolute_max sz = ok mr) :
    syscall.dispatch_syscall bst AR1 sP a1 number =
      ok (cfX bst sP c p (bL.curTime (bL.wr sP (stA c) sched.TS_RESTART)) tk cpu badge
        (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64), a1) := by
  have c5 := R.taddr
  have v3328 : (stA c).val = c.val + 3328 := by rw [stA_eq]; exact tw_val c5.fits (by simp)
  have hstA : Aligned (stA c) := by unfold Aligned; have := c5.align; omega
  have hlbl : fl4_abi.label.SchedControlConfigureFlags = 36#u64 := by
    simp [fl4_abi.label.SchedControlConfigureFlags]
  have dec := rc_decode_cfg (st := bst) (ar := AR1) (a := a1) R (sa := sa) (p := p) (sz := sz) (cpu := cpu) (bud := bud)
    (badge := badge) (fl := fl) (tk := tk) (mx := mx) (mnu := mnu) (mb := mb) (mr := mr) (sb := sb)
    M.sane M.capsa M.ibne M.mr0 M.mr1 M.mr2 M.mr3 M.mr4 hmx hbmx hmin htk hmb hge hmr G.sc0 G.rmax G.maxne G.maxal G.null
    G.tcbne G.tcbal G.placed G.room G.clock cpu
  rw [hlbl] at dec
  -- the states
  have W := cfNull_writes (st := bst) (z := bL.wr sP (stA c) sched.TS_RESTART) G.placed G.room
    (bL.curTime (bL.wr sP (stA c) sched.TS_RESTART)) tk cpu badge
    (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64)
  generalize hsd : cfNull bst (bL.wr sP (stA c) sched.TS_RESTART) p (bL.curTime (bL.wr sP (stA c) sched.TS_RESTART)) tk cpu badge
    (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64) = sd at W dec
  have hk : bL.ksb sd = bL.ksb sP := W.1.trans (bL.ksb_wr _ _ _)
  have hc' : bL.cpu sd = bL.cpu sP := W.2.1.trans (bL.cpu_wr _ _ _)
  have nodeEq : ∀ o, bL.nodeAt sd (bL.cpu sd) o = bL.nodeAt sP (bL.cpu sP) o := fun o => by
    rw [hc', nodeAt_of_ksb hk]
  have outKeep : ∀ b, Aligned b → Outside b p sb → b ≠ stA c → bL.mem sd b = bL.mem sP b := fun b hb ho hne => by
    rw [W.mem_eq hb (not_not.2 ho), bL.mem_wr_ne hstA hb (fun e => hne (UScalar.eq_of_val_eq e).symm)]
  have keepN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem sd (bL.nodeAt sP (bL.cpu sP) o) = bL.mem sP (bL.nodeAt sP (bL.cpu sP) o) := fun o ho h8 => by
    refine outKeep _ (nodeAt_aligned R.placed ho h8) (G.nodeOut o ho) (fun e => ?_)
    have := nodeAt_out R.placed ho R.inT
    have := congrArg UScalar.val e
    omega
  have tcbKeep : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → Outside (core.num.U64.wrapping_add c K) p sb →
      bL.mem sd (core.num.U64.wrapping_add c K) = bL.mem sP (core.num.U64.wrapping_add c K) := fun K hK h8 h3 ho => by
    have hv := tw_val c5.fits hK
    refine outKeep _ (by unfold Aligned; have := c5.align; omega) ho (fun e => ?_)
    have := congrArg UScalar.val e
    omega
  have npd : NodePlaced bst T sd (bL.cpu sd) := by
    rw [hc']; exact R.placed.ksb hk
  have e_sts : sched.set_thread_state bst sd c sched.TS_RUNNING = ok (bL.wr sd (stA c) sched.TS_RUNNING) := by
    obtain ⟨r1, e1, h1⟩ := spec_ex_rr (sts_cur (st := bst) (s := sd) (c := c) (sc := sc) npd R.inT R.taddr
      (by rw [nodeEq]; exact (keepN layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans R.cur)
      (by rw [nodeEq]; exact (keepN layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans R.act)
      (by exact (tcbKeep 3464#u64 (by simp) (by simp) (by simp) G.scOut).trans R.scw)
      (by exact (tcbKeep 3592#u64 (by simp) (by simp) (by simp) G.inqOut).trans R.inq)
      G.sc0 (by unfold LawfulStore.rmax; rw [outKeep _ G.maxal G.maxOut G.maxne]; exact G.rmax) G.maxne G.maxal (Or.inl rfl))
    rw [e1, h1]
  have curt : sched.cur_thread bst sP = ok c := (cur_thread_ok sP).trans (by rw [R.cur])
  have e_info := rc_msgInfo (s := sP) (c := c) M.info
  have e_slot := rc_lookupSlot (s := sP) R.cnode hcn M.k16lt M.s16v
  have e_cap : obj.Slot.cap bst s16 sP = ok (.SchedControl cpu) := (capA_eq sP s16).trans (congrArg ok M.cap16)
  have e_buf := rc_ipcBuffer R
  have e_ex := rc_extraCaps R M.ibne hcn M.kxlt M.sav M.w122
  have l1 : (5#u64 : U64) > msg.N_MSG_REGISTERS := by
    rw [gt_iff_lt, UScalar.lt_equiv]; simp [msg.N_MSG_REGISTERS]
  have hstate : obj.Tcb.state bst c sd = ok sched.TS_RESTART := by
    obtain ⟨v, ev, hv⟩ := spec_ex_rr (obj.Tcb.state.spec (st := bst) sd c)
    rw [ev, hv, W.mem_eq hstA (not_not.2 G.stOut), bL.mem_wr_same hstA]
  have key : ∀ blocking : Bool, syscall.handle_invocation bst AR1 sP a1 false blocking false false k16 =
      ok (core.result.Result.Ok (), bL.wr sd (stA c) sched.TS_RUNNING, a1) := by
    intro blocking
    unfold syscall.handle_invocation
    simp only [curt, bind_ok, e_info, e_slot, e_cap, e_buf, e_ex, l1, M.ibne, if_false, if_true, ite_true, ite_false,
      syscall.decode_invocation, dec, hstate, e_sts, Bool.false_eq_true]
    simp [hstate, e_sts]
  have hne : fl4_abi.syscall.SysNBSend ≠ fl4_abi.syscall.SysSend := by
    simp [fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysSend]
  unfold syscall.dispatch_syscall
  rcases hn with rfl | rfl
  · simp only [curt, bind_ok, tcb_reg_eqA, M.cptr, if_true, key true, syscall.after_invocation, cfX, hsd]
    simp
  · simp only [curt, bind_ok, tcb_reg_eqA, M.cptr, hne, if_true, if_false, key false, syscall.after_invocation, cfX, hsd]
    simp

end

end Fl4ProofsA64.P3

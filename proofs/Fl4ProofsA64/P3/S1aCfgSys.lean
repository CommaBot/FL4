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

/-- **The arch numbers of the budget (at the arch state `a1` the clock returns)**: the maximal period `mx ≥ bud`, `bud` in ticks `tk`, the minimal budget `mb ≤ tk`. -/
def CfgArchOK (a : WA) (s : BS) (bud mx tk mb : U64) : Prop :=
  ∀ a1 : WA, AR1.now a = ok (bL.mem s (bL.nodeA s layout.node.CUR_TIME), a1) →
    sporadic.max_period_us AR1 a1 = ok mx ∧ bud ≤ mx ∧ AR1.us_to_ticks a1 bud = ok tk ∧
      sporadic.min_budget AR1 a1 = ok mb ∧ mb ≤ tk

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


/-- **What `finish` leaves** (module docstring): the `RunCtx` again, the ring and words of `p`, `CONSUMED = 0`, and the write set. -/
theorem rc_cfg_post {T : Set U64} {sP X y : BS} {a1 a' : WA} {c sc cn ib p cpu now tk badge sp : U64} {sb : Nat}
    (R1 : RunCtx bst T c sc cn ib sP) (G : CfgTgt T sP c sc p sb) (hX : X = cfX bst sP c p now tk cpu badge sp)
    (ef : syscall.finish bst AR1 X a1 = ok (y, a')) :
    WritesIn bst sP y (fun b => (¬ Outside b p sb ∨ b = stA c) ∨ SchedResW sP b) ∧ RunCtx bst T c sc cn ib y ∧
    bL.rperiod y p = 0#u64 ∧ bL.rmax y p = 2#u64 ∧ bL.rhead y p = 0#u64 ∧ bL.rtail y p = 1#u64 ∧
    bL.refill y p 0#u64 = { time := now, amount := tk } ∧ bL.refill y p 1#u64 = { time := now, amount := 0#u64 } ∧
    bL.mem y (scCoreA p) = cpu ∧ bL.mem y (core.num.U64.wrapping_add p layout.sc.BADGE) = badge ∧
    bL.mem y (core.num.U64.wrapping_add p layout.sc.SPORADIC) = sp ∧ bL.mem y (scTcbA p) = 0#u64 ∧
    bL.mem y (bL.nodeAt sP (bL.cpu sP) layout.node.CONSUMED) = 0#u64 := by
  have c5 := R1.taddr
  have v3328 : (stA c).val = c.val + 3328 := by rw [stA_eq]; exact tw_val c5.fits (by simp)
  have hstA : Aligned (stA c) := by unfold Aligned; have := c5.align; omega
  have WX : WritesIn bst sP X (fun b => ¬ Outside b p sb ∨ b = stA c) := by
    rw [hX]; exact cfX_writes G.placed G.room hstA now tk cpu badge sp
  have hk : bL.ksb X = bL.ksb sP := WX.1
  have hc' : bL.cpu X = bL.cpu sP := WX.2.1
  have nodeEq : ∀ o, bL.nodeAt X (bL.cpu X) o = bL.nodeAt sP (bL.cpu sP) o := fun o => by rw [hc', nodeAt_of_ksb hk]
  have Xkeep : ∀ b, Aligned b → Outside b p sb → b ≠ stA c → bL.mem X b = bL.mem sP b := fun b hb ho hne =>
    WX.mem_eq hb (by rintro (h | h); exact h ho; exact hne h)
  have keepN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem X (bL.nodeAt sP (bL.cpu sP) o) = bL.mem sP (bL.nodeAt sP (bL.cpu sP) o) := fun o ho h8 => by
    refine Xkeep _ (nodeAt_aligned R1.placed ho h8) (G.nodeOut o ho) (fun e => ?_)
    have := nodeAt_out R1.placed ho R1.inT
    have := congrArg UScalar.val e
    omega
  have tcbKeep : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → Outside (core.num.U64.wrapping_add c K) p sb →
      bL.mem X (core.num.U64.wrapping_add c K) = bL.mem sP (core.num.U64.wrapping_add c K) := fun K hK h8 h3 ho => by
    have hv := tw_val c5.fits hK
    refine Xkeep _ (by unfold Aligned; have := c5.align; omega) ho (fun e => ?_)
    have := congrArg UScalar.val e
    omega
  have np : NodePlaced bst T X (bL.cpu X) := by rw [hc']; exact R1.placed.ksb hk
  have curX : bL.curW X = c := by
    unfold LawfulStore.curW; rw [nodeEq]
    exact (keepN layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans R1.cur
  have hact : bL.actionW X = sched.ACTION_RESUME_CURRENT := by
    unfold LawfulStore.actionW; rw [nodeEq]
    exact (keepN layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans
      (R1.act.trans resume_val.symm)
  have htm : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64 := by
    rw [nodeEq]
    exact (keepN layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])).trans R1.tmin
  have hrh : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64 := by
    rw [nodeEq]
    exact (keepN layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])).trans R1.rhd
  have hy : bL.mem X (yieldA (bL.curW X)) = 0#u64 := by
    rw [curX]
    exact (tcbKeep 3472#u64 (by simp) (by simp) (by simp) G.yieldOut).trans R1.yld
  have hst : bL.mem X (stA (bL.curW X)) = sched.TS_RUNNING := by
    rw [curX, hX]; unfold cfX; exact bL.mem_wr_same hstA
  have hc : bL.mem X (bL.nodeA X layout.node.CONSUMED) = 0#u64 := by
    show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CONSUMED) = 0#u64
    rw [nodeEq]
    exact (keepN layout.node.CONSUMED (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).trans G.cons
  have hcur : bL.mem X (bL.nodeA X layout.node.CUR_SC) = sc := by
    show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CUR_SC) = sc
    rw [nodeEq]
    exact (keepN layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).trans R1.csc
  have hsc : obj.Tcb.sc bst (bL.curW X) X = ok sc := by
    rw [curX]
    obtain ⟨v, ev, hv⟩ := spec_ex_rr (obj.Tcb.sc.spec (st := bst) X c)
    rw [ev, hv]
    exact congrArg ok ((tcbKeep 3464#u64 (by simp) (by simp) (by simp) G.scOut).trans R1.scw)
  have hrp : bL.mem X (bL.nodeA X layout.node.REPROGRAM) = 0#u64 := by
    show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.REPROGRAM) = 0#u64
    rw [nodeEq]
    exact (keepN layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])).trans R1.repr
  obtain ⟨FW, FC, FS, FRP, FCons, FCurSc, FSA⟩ := finish_resume_vals0 (ar := AR1) Wit2.ar1_total X y a1 a' np
    (by rw [curX]; exact R1.inT) (by rw [curX]; exact R1.taddr) hact htm hrh hy hst hc hcur hsc hrp ef
  have WY : WritesIn bst sP y (fun b => (¬ Outside b p sb ∨ b = stA c) ∨ SchedResW X b) :=
    WritesIn.trans WX FW
  have nA : ∀ o, bL.nodeA X o = bL.nodeAt sP (bL.cpu sP) o := fun o => nodeEq o
  have WYs : WritesIn bst sP y (fun b => (¬ Outside b p sb ∨ b = stA c) ∨ SchedResW sP b) :=
    WY.mono fun b hb => hb.imp id fun h => by
      unfold SchedResW at h ⊢
      simp only [nA] at h
      exact h
  have FS' : bL.mem y (stA c) = sched.TS_RUNNING := by simpa [curX] using FS
  have hkeep : ∀ b, Aligned b → ¬ Outside b p sb → bL.mem y b = bL.mem X b := fun b hb hin => by
    refine FW.mem_eq hb (fun hS => ?_)
    rcases hS with e | e | e | e | e <;> rw [e, nA] at hin <;> exact hin (G.nodeOut _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]))
  refine ⟨WYs, ?_, ?_⟩
  · refine R1.of_writes WY (fun b hb => ?_)
    rcases hb with (h | h) | h
    · exact Or.inl (fun hF => h (G.footOut b hF))
    · refine Or.inr ?_
      rw [h, FS']
      exact R1.run.symm
    · rcases h with e | e | e | e | e
      · refine Or.inr ?_
        rw [e, FSA, nA]
        rw [resume_val]; exact R1.act.symm
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.ARMED]
      · refine Or.inr ?_
        rw [e, FRP, nA]
        exact R1.repr.symm
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.IPI_PENDING]
      · rw [e, nA]
        refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.IPI_PENDING_HI]
  · have ring := cfX_vals_keep (st := bst) (sP := sP) (y := y) G.placed G.room hstA G.stOut G.null G.tcbne G.tcbal now tk cpu badge sp
      (by rw [← hX]; exact hkeep)
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := ring
    refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, ?_⟩
    have := FCons
    rw [show bL.nodeA X layout.node.CONSUMED = bL.nodeAt sP (bL.cpu sP) layout.node.CONSUMED from nodeEq _] at this
    exact this


/-- **`Post_cfg`** (module docstring of `S1aCfgSys`): the whole `syscall` of the round-robin null-thread `ConfigureFlags` returns `(false, y, a')`, where
`RunCtx` holds again at `y`; the target SC's ring is `rperiod = 0`, `rmax = 2`, `rhead = 0`, `rtail = 1`, refill `0 = (n, tk)` (`n` the clock, `tk` the budget in ticks), refill `1 = (n, 0)`;
its core, badge and `SPORADIC` words are `cpu`, `badge` and `1`/`0` by the flag bit; `CONSUMED = 0`; and `y` differs from `rcPre s c` only inside `p`, in the thread's `STATE` word and in the five scheduler node words. -/
theorem rc_syscall_cfg_post {T : Set U64} {s : BS} {a : WA} {c sc cn ib k16 s16 cpu kx sa p sz bud badge fl tk mx mb mr h amt : U64}
    {sb : Nat} (R : RunCtx bst T c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : CfgMsg (rcPre s c) c cn ib k16 s16 cpu kx sa p sz bud badge fl) (G : CfgTgt T (rcPre s c) c sc p sb)
    {number : Std.I64} (hn : number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysNBSend)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hAr : CfgArchOK a (rcPre s c) bud mx tk mb)
    (hh : bL.mem (rcPre s c) (core.num.U64.wrapping_add sc layout.sc.REFILL_HEAD) = h)
    (ha : bL.mem (rcPre s c) (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add sc layout.sc.REFILLS)
      (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)) 8#u64) = amt)
    (hle : (bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED)).val ≤ amt.val)
    (hge2 : mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED)).val)
    (hmr : sporadic.refill_absolute_max sz = ok mr) :
    ∃ (y : BS) (a' : WA), syscall.syscall bst AR1 s a number false = ok (false, y, a') ∧
      WritesIn bst (rcPre s c) y (fun b => (¬ Outside b p sb ∨ b = stA c) ∨ SchedResW (rcPre s c) b) ∧ RunCtx bst T c sc cn ib y ∧
      bL.rperiod y p = 0#u64 ∧ bL.rmax y p = 2#u64 ∧ bL.rhead y p = 0#u64 ∧ bL.rtail y p = 1#u64 ∧
      bL.refill y p 0#u64 = { time := bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CUR_TIME), amount := tk } ∧
      bL.refill y p 1#u64 = { time := bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CUR_TIME), amount := 0#u64 } ∧
      bL.mem y (scCoreA p) = cpu ∧ bL.mem y (core.num.U64.wrapping_add p layout.sc.BADGE) = badge ∧
      bL.mem y (core.num.U64.wrapping_add p layout.sc.SPORADIC) =
        (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64) ∧ bL.mem y (scTcbA p) = 0#u64 ∧
      bL.mem y (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED) = 0#u64 := by
  obtain ⟨a1, hclk0⟩ := clk
  obtain ⟨hmx, hbmx, htk, hmb, hge⟩ := hAr a1 hclk0
  obtain ⟨mnu, hmin, -⟩ := spec_ex_rr Fl4ProofsA64.P0.Consts.sporadic.min_budget_us.spec
  have hclk : AR1.now a = ok (bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CUR_TIME), a1) := hclk0
  generalize hT : bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CUR_TIME) = n at hclk ⊢

  obtain ⟨X, y, a', hsys, hX, ef⟩ := rc_syscall_cfg R hcn M G hn hclk hT hh ha hle hge2 hmx hbmx hmin htk hmb hge hmr
  have R1 : RunCtx bst T c sc cn ib (rcPre s c) := R.wrFip _
  obtain ⟨W, RY, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rc⟩ := rc_cfg_post R1 G hX ef
  have c5 := R1.taddr
  have v3328 : (stA c).val = c.val + 3328 := by rw [stA_eq]; exact tw_val c5.fits (by simp)
  have hstA : Aligned (stA c) := by unfold Aligned; have := c5.align; omega
  have hnow : bL.curTime (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) = n := by
    unfold LawfulStore.curTime
    show bL.mem (bL.wr (rcPre s c) (stA c) sched.TS_RESTART)
      (bL.nodeAt (bL.wr (rcPre s c) (stA c) sched.TS_RESTART) (bL.cpu (bL.wr (rcPre s c) (stA c) sched.TS_RESTART))
        layout.node.CUR_TIME) = n
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    rw [bL.mem_wr_ne hstA (nodeAt_aligned R1.placed (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
      (fun e => ?_)]
    · exact hT
    · have := nodeAt_out R1.placed (off := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) R1.inT
      omega
  rw [hnow] at r5 r6
  exact ⟨y, a', hsys, W, RY, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rc⟩

end

end Fl4ProofsA64.P3

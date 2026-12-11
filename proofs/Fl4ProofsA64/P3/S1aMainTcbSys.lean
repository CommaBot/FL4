import Fl4ProofsA64.P3.S1aActUtPreStep3
import Fl4ProofsA64.P3.S1aActUtPreLk
import Fl4ProofsA64.P3.S1aCfgSts

/-!
P3 (aarch64, Wave 36 slot 3, block B of slot 1's main-line step 3): **the whole `syscall` of the Retype of one fixed-size object** (`rc_syscall_rt`, any object type; the Thread instance `rc_syscall_tcb`; `rt_post_keep`: the tail `q → y` keeps every aligned word that is neither `c`'s `STATE` word nor a node word).

At a `RunCtx` state `s` with the message and target facts (`TcbMsg`, `TcbTgt` at `rcPre s c`), the arch clock and the budget words: the entry prefix, `budget_ok` (true), the lookups (invoked cptr `cf.k`, one extra cap), the decode,
`handle_invocation`'s `Restart → Running` write and `finish` (the current thread resumes) return `(false, y, a')`. It is generic in the Retype's word-level write set `Wq`:
* `hRet`: at the arch state the budget returns, the decode succeeds, writes only `c`'s `STATE` word and `Wq`, and leaves that word `Restart`;
* `hOut`: `Wq` avoids the words `RunCtx` reads, the SchedContext's `REFILL_MAX` word and the core's `CONSUMED` word.
The conclusion gives the same decode, the tail's write set (`STATE` of `c` and the five scheduler node words), `c` `Running` and `RunCtx` again, and the two halves of the syscall: `dispatch_syscall` ends at `X` (the decode's end with `c` `Running`) and `finish` goes from `X` to `y`.

Premises: hypotheses only (`CurScRun`: `c` stays schedulable, `CONSUMED = 0`). No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The whole `syscall` of a Retype, for any type** (module docstring; `rc_syscall_tcb` is its TCB instance). -/
theorem rc_syscall_rt {T : Set U64} {s : BS} {a : WA} {c sc cn ib UT nfi nt us hi amt : U64} {cf : Tcb3Cfg}
    (R : RunCtx bst T c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : RtMsg (rcPre s c) c cn ib UT nfi nt us cf) (K : CurScRun (rcPre s c) c sc)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hhd : bL.rhead (rcPre s c) sc = hi)
    (ha : bL.mem (rcPre s c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val))
    {Wq : U64 → Prop}
    (hRet : ∀ a1 : WA, syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) →
      ∃ (q : BS) (ad : WA),
        untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
          (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad) ∧
        WritesIn bst (rcPre s c) q (fun b => b = stA c ∨ Wq b) ∧ bL.mem q (stA c) = sched.TS_RESTART)
    (hOut : ∀ b, Wq b → ¬ RcFoot bst c (rcPre s c) b ∧ b ≠ maxA sc ∧ b ≠ bL.nodeA (rcPre s c) layout.node.CONSUMED) :
    ∃ (a1 : WA) (q : BS) (ad : WA) (y : BS) (a' : WA),
      syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) ∧
      untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
        (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad) ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst q y (fun b => b = stA c ∨ SchedResW (rcPre s c) b) ∧
      bL.mem y (stA c) = sched.TS_RUNNING ∧ RunCtx bst T c sc cn ib y ∧
      -- the two halves of the syscall: the dispatch ends at `X` (the decode's end with the caller running), `finish` goes from `X` to `y`
      ∃ (X : BS) (a2 : WA), syscall.dispatch_syscall bst AR1 (rcPre s c) a1 fl4_abi.syscall.SysSend = ok (X, a2) ∧
        syscall.finish bst AR1 X a2 = ok (y, a') ∧ X = bL.wr q (stA c) sched.TS_RUNNING := by
  have R1 : RunCtx bst T c sc cn ib (rcPre s c) := R.wrFip _
  -- the budget
  obtain ⟨a1, hnow⟩ := clk
  obtain ⟨mb, hmb, -⟩ := spec_ex_rr (Fl4ProofsA64.P0.sporadic.min_budget.p0 AR1 a1 Wit2.ar1_total)
  have hw := hbud a1 hnow mb hmb
  have hb : syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) :=
    budget_ok_true_of_words R1.placed hnow rfl R1.csc hhd ha hmb hw.1 hw.2
  obtain ⟨q, ad, dec, Wr, hst⟩ := hRet a1 hb
  -- the words at the decode's end
  have c5 := R1.taddr
  have hstA : Aligned (stA c) := by rw [stA_eq]; exact field_aligned c5 (by simp) (by simp)
  have hk : bL.ksb q = bL.ksb (rcPre s c) := Wr.1
  have hc : bL.cpu q = bL.cpu (rcPre s c) := Wr.2.1
  have nodeEq : ∀ o, bL.nodeAt q (bL.cpu q) o = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o := fun o => by
    rw [hc, nodeAt_of_ksb hk]
  have nodeSt : ∀ o : U64, o.val < 4288 → bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o ≠ stA c := fun o ho e => by
    rw [stA_eq] at e
    exact node_ne_field R1.placed ho R1.inT c5 (by simp) e
  have keep : ∀ b, Aligned b → RcFoot bst c (rcPre s c) b → b ≠ stA c → bL.mem q b = bL.mem (rcPre s c) b :=
    fun b hb' hF hne => Wr.mem_eq hb' (by
      rintro (h | h)
      · exact hne h
      · exact (hOut b h).1 hF)
  have keepN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      RcFoot bst c (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o) →
      bL.mem q (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o) = bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o) :=
    fun o ho h8 hF => keep _ (nodeAt_aligned R1.placed ho h8) hF (nodeSt o ho)
  have keepT : ∀ F : U64, F.val < 4096 → F.val % 8 = 0 → F.val ≠ 3328 → RcFoot bst c (rcPre s c) (wa c F) →
      bL.mem q (wa c F) = bL.mem (rcPre s c) (wa c F) := fun F h1 h2 h3 hF =>
    keep _ (field_aligned c5 h1 h2) hF (fun e => by
      rw [stA_eq] at e
      exact field_ne c5 c5 h1 (by simp) (fun _ => by simpa using h3) e)
  have npq : NodePlaced bst T q (bL.cpu q) := by rw [hc]; exact R1.placed.ksb hk
  have curq : bL.mem q (bL.nodeAt q (bL.cpu q) layout.node.CUR_THREAD) = c := by
    rw [nodeEq]
    exact (keepN _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]) (by unfold RcFoot; simp)).trans R1.cur
  have actq : bL.mem q (bL.nodeAt q (bL.cpu q) layout.node.SCHED_ACTION) = 0#u64 := by
    rw [nodeEq]
    exact (keepN _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) (by unfold RcFoot; simp)).trans R1.act
  have scwq : bL.mem q (scA c) = sc :=
    (keepT 3464#u64 (by simp) (by simp) (by simp) (by unfold RcFoot scA; simp)).trans R1.scw
  have inqq : bL.mem q (inqA c) = 0#u64 :=
    (keepT 3592#u64 (by simp) (by simp) (by simp) (by unfold RcFoot inqA; simp)).trans R1.inq
  have maxq : bL.mem q (maxA sc) = bL.mem (rcPre s c) (maxA sc) := Wr.mem_eq K.maxal (by
    rintro (h | h)
    · exact K.maxne h
    · exact (hOut _ h).2.1 rfl)
  have rmq : bL.rmax q sc ≠ 0#u64 := by
    show bL.mem q (maxA sc) ≠ 0#u64
    rw [maxq]; exact K.rmax
  have e_sts : sched.set_thread_state bst q c sched.TS_RUNNING = ok (bL.wr q (stA c) sched.TS_RUNNING) := by
    obtain ⟨r1, e1, h1⟩ := spec_ex_rr (sts_cur (st := bst) (s := q) (c := c) (sc := sc) npq R1.inT c5 curq actq scwq inqq
      K.sc0 rmq K.maxne K.maxal (Or.inl rfl))
    rw [e1, h1]
  have hstate : obj.Tcb.state bst c q = ok sched.TS_RESTART := by
    obtain ⟨v, ev, hv⟩ := spec_ex_rr (obj.Tcb.state.spec (st := bst) q c)
    rw [ev, hv, hst]
  -- the lookups
  have curt : sched.cur_thread bst (rcPre s c) = ok c := (cur_thread_ok _).trans (by rw [R1.cur])
  obtain ⟨-, e_slot, e_cap, e_info, e_buf, e_ex⟩ := rt_lookups R1 M hcn
  have l1 : (6#u64 : U64) > msg.N_MSG_REGISTERS := by
    rw [gt_iff_lt, UScalar.lt_equiv]; simp [msg.N_MSG_REGISTERS]
  have hlbl : fl4_abi.label.UntypedRetype = 1#u64 := by simp [fl4_abi.label.UntypedRetype]
  have dec1 := dec
  rw [hlbl] at dec1
  have key : ∀ blocking : Bool, syscall.handle_invocation bst AR1 (rcPre s c) a1 false blocking false false cf.k =
      ok (core.result.Result.Ok (), bL.wr q (stA c) sched.TS_RUNNING, ad) := by
    intro blocking
    unfold syscall.handle_invocation
    simp only [curt, bind_ok, e_info, e_slot, e_cap, e_buf, e_ex, l1, M.ibne, if_false, if_true, ite_true, ite_false,
      syscall.decode_invocation, dec1, hstate, e_sts, Bool.false_eq_true]
    simp [hstate, e_sts]
  have disp : syscall.dispatch_syscall bst AR1 (rcPre s c) a1 fl4_abi.syscall.SysSend =
      ok (bL.wr q (stA c) sched.TS_RUNNING, ad) := by
    unfold syscall.dispatch_syscall
    simp only [curt, bind_ok, tcb_reg_eqA, M.cptr, if_true, key true, syscall.after_invocation]
    simp
  obtain ⟨X, hX⟩ : ∃ X, X = bL.wr q (stA c) sched.TS_RUNNING := ⟨_, rfl⟩
  rw [← hX] at disp
  obtain ⟨⟨y, a'⟩, ef, -⟩ := spec_ex_rr (Fl4ProofsA64.P0.syscall.finish.p0 bst AR1 X ad bstTotal Wit2.ar1_total)
  have esys : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') := by
    have hrng : ¬ fl4_abi.syscall.SysSend < fl4_abi.syscall.SYSCALL_MIN ∧
        ¬ fl4_abi.syscall.SysSend > fl4_abi.syscall.SYSCALL_MAX := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
    have hfl0 : bL.mem (rcPre s c) (wa c 3456#u64) = 0#u64 := R1.flags
    have hb' := hb
    unfold syscall.syscall
    simp only [cur_thread_ok, R.cur, bind_ok, tcb_reg_eqA, lift, ut_set_regA, flags_ok]
    unfold rcPre at hfl0 hb' disp
    simp [hfl0, hrng.1, hrng.2, hb', disp, ef]
  -- after `finish`
  have WX : WritesIn bst q X (fun b => b = stA c) := by rw [hX]; exact writesIn_wr hstA
  have kX : bL.ksb X = bL.ksb (rcPre s c) := WX.1.trans hk
  have cX : bL.cpu X = bL.cpu (rcPre s c) := WX.2.1.trans hc
  have nX : ∀ o, bL.nodeAt X (bL.cpu X) o = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o := fun o => by
    rw [cX, nodeAt_of_ksb kX]
  have npX : NodePlaced bst T X (bL.cpu X) := by rw [cX]; exact R1.placed.ksb kX
  have xN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      RcFoot bst c (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o) →
      bL.mem X (bL.nodeAt X (bL.cpu X) o) = bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o) :=
    fun o ho h8 hF => by
      rw [nX, WX.mem_eq (nodeAt_aligned R1.placed ho h8) (nodeSt o ho)]
      exact keepN o ho h8 hF
  have xT : ∀ F : U64, F.val < 4096 → F.val % 8 = 0 → F.val ≠ 3328 → RcFoot bst c (rcPre s c) (wa c F) →
      bL.mem X (wa c F) = bL.mem (rcPre s c) (wa c F) := fun F h1 h2' h3 hF => by
    rw [WX.mem_eq (field_aligned c5 h1 h2') (fun e => by
      rw [stA_eq] at e
      exact field_ne c5 c5 h1 (by simp) (fun _ => by simpa using h3) e)]
    exact keepT F h1 h2' h3 hF
  have curX : bL.curW X = c :=
    (xN layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]) (by unfold RcFoot; simp)).trans R1.cur
  have actX : bL.actionW X = sched.ACTION_RESUME_CURRENT :=
    ((xN layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]) (by unfold RcFoot; simp)).trans
      R1.act).trans resume_val.symm
  have tmX := (xN layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by unfold RcFoot; simp)).trans R1.tmin
  have rhX := (xN layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD]) (by unfold RcFoot; simp)).trans R1.rhd
  have yX : bL.mem X (yieldA (bL.curW X)) = 0#u64 := by
    rw [curX]
    exact (xT 3472#u64 (by simp) (by simp) (by simp) (by unfold RcFoot yieldA; simp)).trans R1.yld
  have stX : bL.mem X (stA (bL.curW X)) = sched.TS_RUNNING := by
    rw [curX, hX]; exact bL.mem_wr_same hstA
  have consX : bL.mem X (bL.nodeA X layout.node.CONSUMED) = 0#u64 := by
    have ho : (layout.node.CONSUMED).val < 4288 := by simp [layout.node.CONSUMED]
    have al := nodeAt_aligned R1.placed ho (by simp [layout.node.CONSUMED])
    show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CONSUMED) = 0#u64
    rw [nX, WX.mem_eq al (nodeSt _ ho), Wr.mem_eq al (by
      rintro (h | h)
      · exact nodeSt _ ho h
      · exact (hOut _ h).2.2 rfl)]
    exact K.cons
  have cscX : bL.mem X (bL.nodeA X layout.node.CUR_SC) = sc :=
    (xN layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by unfold RcFoot; simp)).trans R1.csc
  have scX : obj.Tcb.sc bst (bL.curW X) X = ok sc := by
    rw [curX]
    obtain ⟨v, ev, hv⟩ := spec_ex_rr (obj.Tcb.sc.spec (st := bst) X c)
    rw [ev, hv]
    exact congrArg ok ((xT 3464#u64 (by simp) (by simp) (by simp) (by unfold RcFoot scA; simp)).trans R1.scw)
  have rpX : bL.mem X (bL.nodeA X layout.node.REPROGRAM) = 0#u64 :=
    (xN layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) (by unfold RcFoot; simp)).trans R1.repr
  obtain ⟨FW, -, FS, FRP, -, -, FSA⟩ := finish_resume_vals0 (ar := AR1) Wit2.ar1_total X y ad a' npX
    (by rw [curX]; exact R1.inT) (by rw [curX]; exact c5) actX tmX rhX yX stX consX cscX scX rpX ef
  have nA : ∀ o, bL.nodeA X o = bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) o := fun o => nX o
  have tail : WritesIn bst q y (fun b => b = stA c ∨ SchedResW (rcPre s c) b) :=
    (WritesIn.trans WX FW).mono fun b hb' => hb'.imp id fun h => by
      unfold SchedResW at h ⊢
      simp only [nA] at h
      exact h
  have FS' : bL.mem y (stA c) = sched.TS_RUNNING := by simpa [curX] using FS
  refine ⟨a1, q, ad, y, a', hb, dec, esys, tail, FS', R1.of_writes (WritesIn.trans Wr tail) (fun b hb' => ?_), X, ad, disp, ef, hX⟩
  rcases hb' with (h | h) | (h | h)
  · exact Or.inr (by rw [h, FS']; exact R1.run.symm)
  · exact Or.inl (hOut b h).1
  · exact Or.inr (by rw [h, FS']; exact R1.run.symm)
  · rcases h with e | e | e | e | e
    · refine Or.inr ?_
      rw [e]
      have v : bL.mem y (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.SCHED_ACTION) = 0#u64 := by
        rw [← nA, FSA, resume_val]
      exact v.trans R1.act.symm
    · rw [e]
      refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.ARMED]
    · refine Or.inr ?_
      rw [e]
      have v : bL.mem y (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.REPROGRAM) = 0#u64 := by
        rw [← nA]; exact FRP
      exact v.trans R1.repr.symm
    · rw [e]
      refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.IPI_PENDING]
    · rw [e]
      refine Or.inl (RcFoot.not_node R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp [layout.node.IPI_PENDING_HI]

/-- **B: the whole `syscall` of main-line step 3** (module docstring). -/
theorem rc_syscall_tcb {T : Set U64} {s : BS} {a : WA} {c sc cn ib UT nfi t hi amt : U64} {cf : Tcb3Cfg}
    (R : RunCtx bst T c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : TcbMsg (rcPre s c) c cn ib UT nfi cf) (_G : TcbTgt (rcPre s c) cn UT nfi t cf) (K : CurScRun (rcPre s c) c sc)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hhd : bL.rhead (rcPre s c) sc = hi)
    (ha : bL.mem (rcPre s c) (raA sc hi) = amt)
    (hbud : BudArchOK a (rcPre s c) (fun mb => (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeA (rcPre s c) layout.node.CONSUMED)).val))
    {Wq : U64 → Prop}
    (hRet : ∀ a1 : WA, syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) →
      ∃ (q : BS) (ad : WA),
        untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
          (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad) ∧
        WritesIn bst (rcPre s c) q (fun b => b = stA c ∨ Wq b) ∧ bL.mem q (stA c) = sched.TS_RESTART)
    (hOut : ∀ b, Wq b → ¬ RcFoot bst c (rcPre s c) b ∧ b ≠ maxA sc ∧ b ≠ bL.nodeA (rcPre s c) layout.node.CONSUMED) :
    ∃ (a1 : WA) (q : BS) (ad : WA) (y : BS) (a' : WA),
      syscall.budget_ok bst AR1 (rcPre s c) a = ok (true, rcPre s c, a1) ∧
      untyped.decode bst AR1 (rcPre s c) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc cn cf) (.Untyped UT cf.sb nfi false) ib
        (rcExtra (tcbExt cn cf)) = ok (core.result.Result.Ok (), q, ad) ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst q y (fun b => b = stA c ∨ SchedResW (rcPre s c) b) ∧
      bL.mem y (stA c) = sched.TS_RUNNING ∧ RunCtx bst T c sc cn ib y ∧
      -- the two halves of the syscall: the dispatch ends at `X` (the decode's end with the caller running), `finish` goes from `X` to `y`
      ∃ (X : BS) (a2 : WA), syscall.dispatch_syscall bst AR1 (rcPre s c) a1 fl4_abi.syscall.SysSend = ok (X, a2) ∧
        syscall.finish bst AR1 X a2 = ok (y, a') ∧ X = bL.wr q (stA c) sched.TS_RUNNING :=
  rc_syscall_rt R hcn M K clk hhd ha hbud hRet hOut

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

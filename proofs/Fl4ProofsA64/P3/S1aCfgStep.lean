import Fl4ProofsA64.P3.S1aCfgSys
import Fl4ProofsA64.P1.S1aActCloseK

/-!
P3 (aarch64, W36 slot 4): **the round-robin null-thread `SchedControl_ConfigureFlags` as one `S1aStepAny` step** (`rc_cfg_step`).

From the value leaf `rc_syscall_cfg_post` and the constructor `S1aStepAny.schedCtl`: at a `RunCtx` state `s` with the message and target facts (`CfgMsg`, `CfgTgt`), the arch clock, the budget words and the arch numbers,
the entry is one step of the run relation (`S1aStepAny … s y`, `Send` or `NBSend`) **and** `y` satisfies `Post_cfg` (`rc_syscall_cfg_post`).
The arm fact `ScArm` and the per-run prefix `S1aPre` are derived from `CfgMsg` (lookups `rc_lookupSlot` / `rc_msgInfo` / `rc_ipcBuffer` / `rc_extraCaps`, the prefix `rc_prefix`).
Premises (all hypotheses, none an unproved leaf): `RunCtx` (which also gives the caller's `STATE = Running`, so no `nvm`); `CfgMsg` / `CfgTgt` (the message words and the target SC's window); `hcn` (the CSpace root's slot range does not wrap); `hcpu : cpu ∈ g.Cs`;
**`hszb : sz.val = g.H.scBits p`** (the recorded size of the target SC cap is its object's size: for the witness's new SC, from the Retype record `g'.H.scBits p = 7`); `clk : ClockStill AR1 a (rcPre s c)` (the arch clock reads the core's `CUR_TIME` word) and `hAr : CfgArchOK a (rcPre s c) bud mx tk mb`
(at the arch state the clock returns: `max_period_us = mx ≥ bud`, `us_to_ticks bud = tk`, `min_budget = mb ≤ tk`); the head-refill words `hh` (`REFILL_HEAD = h`), `ha` (the head's amount `= amt`), `hle` (`CONSUMED ≤ amt`), `hge2` (`mb ≤ amt - CONSUMED`); `hmr : refill_absolute_max sz = ok mr`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- **The arm fact of the round-robin ConfigureFlags at the state after the prefix** (from `CfgMsg`). -/
theorem cfgMsg_scArm {T : Set U64} {sP : BS} {c sc cn ib k16 s16 cpu kx sa p sz bud badge fl : U64} {H : Heap} {Cs : Set U64}
    (R1 : RunCtx bst T c sc cn ib sP) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : CfgMsg sP c cn ib k16 s16 cpu kx sa p sz bud badge fl) (hcpu : cpu ∈ Cs) (hszb : sz.val = H.scBits p) :
    ScArm bst H Cs sP k16 := by
  refine ⟨{ slot := s16, bits_left := 0#u64 }, cpu, ib,
    { label := 36#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 }, rcExtra sa, ?_, ?_, ?_, ?_, ?_, ?_, hcpu, ?_⟩
  · rw [R1.cur]; exact rc_lookupSlot R1.cnode hcn M.k16lt M.s16v
  · exact (capA_eq sP s16).trans (congrArg ok M.cap16)
  · rw [R1.cur]; exact rc_msgInfo M.info
  · rw [R1.cur]; exact rc_ipcBuffer R1
  · rw [R1.cur]; exact rc_extraCaps R1 M.ibne hcn M.kxlt M.sav M.w122
  · simp [fl4_abi.label.SchedControlConfigureFlags]
  · intro x hx hne pp szz hcap
    have hv : (rcExtra sa).val = [sa, 0#u64, 0#u64] := rfl
    rw [hv] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have e := M.capsa.symm.trans hcap
      injection e with e1 e2
      subst e1; subst e2
      exact hszb
    · exact absurd rfl hne
    · exact absurd rfl hne


/-- **The round-robin null-thread ConfigureFlags is one step of the run relation, and `y` satisfies `Post_cfg`** (module docstring). -/
theorem rc_cfg_step {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (g : S1aG BS)
    {T : Set U64} {s : BS} {a : WA} {c sc cn ib k16 s16 cpu kx sa p sz bud badge fl tk mx mb mr h amt : U64}
    {sb : Nat} (R : RunCtx bst T c sc cn ib s) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : CfgMsg (rcPre s c) c cn ib k16 s16 cpu kx sa p sz bud badge fl) (G : CfgTgt T (rcPre s c) c sc p sb)
    {number : Std.I64} (hn : number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysNBSend)
    (hcpu : cpu ∈ g.Cs) (hszb : sz.val = g.H.scBits p)
    (clk : ClockStill (st := bst) AR1 a (rcPre s c)) (hAr : CfgArchOK a (rcPre s c) bud mx tk mb)
    (hh : bL.mem (rcPre s c) (core.num.U64.wrapping_add sc layout.sc.REFILL_HEAD) = h)
    (ha : bL.mem (rcPre s c) (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add sc layout.sc.REFILLS)
      (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)) 8#u64) = amt)
    (hle : (bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED)).val ≤ amt.val)
    (hge2 : mb.val ≤ amt.val - (bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED)).val)
    (hmr : sporadic.refill_absolute_max sz = ok mr) :
    ∃ (y : BS) (a' : WA),
      S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra slot s y ∧
      syscall.syscall bst AR1 s a number false = ok (false, y, a') ∧
      WritesIn bst (rcPre s c) y (fun b => (¬ Outside b p sb ∨ b = stA c) ∨ SchedResW (rcPre s c) b) ∧ RunCtx bst T c sc cn ib y ∧
      bL.rperiod y p = 0#u64 ∧ bL.rmax y p = 2#u64 ∧ bL.rhead y p = 0#u64 ∧ bL.rtail y p = 1#u64 ∧
      bL.refill y p 0#u64 = { time := bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CUR_TIME), amount := tk } ∧
      bL.refill y p 1#u64 = { time := bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CUR_TIME), amount := 0#u64 } ∧
      bL.mem y (scCoreA p) = cpu ∧ bL.mem y (core.num.U64.wrapping_add p layout.sc.BADGE) = badge ∧
      bL.mem y (core.num.U64.wrapping_add p layout.sc.SPORADIC) =
        (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64) ∧ bL.mem y (scTcbA p) = 0#u64 ∧
      bL.mem y (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CONSUMED) = 0#u64 := by
  obtain ⟨y, a', hsys, post⟩ := rc_syscall_cfg_post R hcn M G hn clk hAr hh ha hle hge2 hmr
  obtain ⟨a1, hclk0⟩ := clk
  obtain ⟨-, -, -, hmb, -⟩ := hAr a1 hclk0
  have hclk : AR1.now a = ok (bL.mem (rcPre s c) (bL.nodeAt (rcPre s c) (bL.cpu (rcPre s c)) layout.node.CUR_TIME), a1) := hclk0
  have R1 : RunCtx bst T c sc cn ib (rcPre s c) := R.wrFip _
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [R.cur, R.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 s a (S1aCapArm bst (ScArm bst g.H g.Cs)) := by
    refine rc_prefix R hclk rfl hh ha hmb hle hge2 (fun s2 a2 => S1aCapArm bst (ScArm bst g.H g.Cs) s2 a2) ?_
    intro cptr hcp
    have hcw : bL.curW (rcPre s c) = c := R1.cur
    unfold rcPre at hcw
    rw [hcw, tcb_reg_eqA] at hcp
    have hm0 : bL.mem (rcPre s c) (regWA c layout.reg.CAP) = cptr := ok_inj_ff hcp
    rw [M.cptr] at hm0
    subst hm0
    exact cfgMsg_scArm R1 hcn M hcpu hszb
  have mk : ∀ {blk : Bool}, ((number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true)) →
      S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra slot s y :=
    fun hnum => S1aStepAny.schedCtl hnum nvm hpre hsys
  have step : S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra slot s y := by
    rcases hn with h1 | h1
    · exact mk (blk := true) (Or.inl ⟨h1, rfl⟩)
    · exact mk (blk := false) (Or.inr (Or.inl ⟨h1, rfl⟩))
  exact ⟨y, a', step, hsys, post⟩


/-- **The ConfigureFlags entry after a run, with the user step between**: `S1aRunG.next` with `S1aStepG.same (schedCtl step)`. The user step (`hW`, `w`, `hP`, `UserRegs`, `UserVcpu`) and the state `s4` the entry starts from are
hypotheses; every other hypothesis is that of `rc_cfg_step` at `s4`. -/
theorem rc_cfg_run {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {g g1 : S1aG BS} {s s1 s2 s3 s4 : BS} {W : Set U64}
    (prev : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 s1)
    (ni : bL.idleW s1 ≠ bL.curW s1) (hW : ∀ b ∈ W, b ∈ g1.Uq ∧ FrBw g1.H g1.OS b ∧ FrCw bst g1.OS s1 b)
    (w : WritesIn bst s1 s2 (fun b => b ∈ W))
    (hP : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS s2 extra slot)
    (u : UserRegs bst g1.H.tcbs s2 s3) (uv : UserVcpu bst g1.Vc s3 s4)
    {T : Set U64} {a : WA} {c sc cn ib k16 s16 cpu kx sa p sz bud badge fl tk mx mb mr h amt : U64}
    {sb : Nat} (R : RunCtx bst T c sc cn ib s4) (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64)
    (M : CfgMsg (rcPre s4 c) c cn ib k16 s16 cpu kx sa p sz bud badge fl) (G : CfgTgt T (rcPre s4 c) c sc p sb)
    {number : Std.I64} (hn : number = fl4_abi.syscall.SysSend ∨ number = fl4_abi.syscall.SysNBSend)
    (hcpu : cpu ∈ g1.Cs) (hszb : sz.val = g1.H.scBits p)
    (clk : ClockStill (st := bst) AR1 a (rcPre s4 c)) (hAr : CfgArchOK a (rcPre s4 c) bud mx tk mb)
    (hh : bL.mem (rcPre s4 c) (core.num.U64.wrapping_add sc layout.sc.REFILL_HEAD) = h)
    (ha : bL.mem (rcPre s4 c) (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add sc layout.sc.REFILLS)
      (core.num.U64.wrapping_mul h layout.sc.REFILL_SIZE)) 8#u64) = amt)
    (hle : (bL.mem (rcPre s4 c) (bL.nodeAt (rcPre s4 c) (bL.cpu (rcPre s4 c)) layout.node.CONSUMED)).val ≤ amt.val)
    (hge2 : mb.val ≤ amt.val - (bL.mem (rcPre s4 c) (bL.nodeAt (rcPre s4 c) (bL.cpu (rcPre s4 c)) layout.node.CONSUMED)).val)
    (hmr : sporadic.refill_absolute_max sz = ok mr) :
    ∃ (y : BS) (a' : WA), S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y ∧
      syscall.syscall bst AR1 s4 a number false = ok (false, y, a') ∧
      WritesIn bst (rcPre s4 c) y (fun b => (¬ Outside b p sb ∨ b = stA c) ∨ SchedResW (rcPre s4 c) b) ∧ RunCtx bst T c sc cn ib y ∧
      bL.rperiod y p = 0#u64 ∧ bL.rmax y p = 2#u64 ∧ bL.rhead y p = 0#u64 ∧ bL.rtail y p = 1#u64 ∧
      bL.refill y p 0#u64 = { time := bL.mem (rcPre s4 c) (bL.nodeAt (rcPre s4 c) (bL.cpu (rcPre s4 c)) layout.node.CUR_TIME), amount := tk } ∧
      bL.refill y p 1#u64 = { time := bL.mem (rcPre s4 c) (bL.nodeAt (rcPre s4 c) (bL.cpu (rcPre s4 c)) layout.node.CUR_TIME), amount := 0#u64 } ∧
      bL.mem y (scCoreA p) = cpu ∧ bL.mem y (core.num.U64.wrapping_add p layout.sc.BADGE) = badge ∧
      bL.mem y (core.num.U64.wrapping_add p layout.sc.SPORADIC) =
        (if fl &&& fl4_abi.consts.sc_flag.SPORADIC ≠ 0#u64 then 1#u64 else 0#u64) ∧ bL.mem y (scTcbA p) = 0#u64 ∧
      bL.mem y (bL.nodeAt (rcPre s4 c) (bL.cpu (rcPre s4 c)) layout.node.CONSUMED) = 0#u64 := by
  obtain ⟨y, a', step, post⟩ := rc_cfg_step (Kt := Kt) (Re := Re) (KLv := KLv) (n0 := n0) (ia := ia) (ie := ie) (K := K)
    (extra := extra) (slot := slot) g1 R hcn M G hn hcpu hszb clk hAr hh ha hle hge2 hmr
  obtain ⟨hsys, rest⟩ := post
  exact ⟨y, a', S1aRunG.next prev ni hW w hP u uv (S1aStepG.same step), hsys, rest⟩


/-- **At the exit of a run, an SC with a non-zero `REFILL_MAX` word is in the chain's active set** (`S1aChainD.act_of_rmax` at the exit state of `S1aRunG.exit`):
the distinguishing conclusion of the configured round-robin SC (`rmax = 2`): it is active at the exit. -/
theorem cfg_run_exit {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (hA : P0.ArchTotal AR1) {g g1 : S1aG BS} {s y : BS}
    (E : S1aEntryState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra slot s)
    (run : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y) {p : U64} (hp : p ∈ g1.H.scs) (hr : bL.rmax y p ≠ 0#u64) :
    S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y ∧
      ∃ (Ac Ub : Set U64), S1aChainD bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq Ub g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.Lv Re g1.bits KLv n0 ia ie
        Ac K g1.Ty y ∧ p ∈ Ac := by
  have X := S1aRunG.exit hA E run
  obtain ⟨⟨Ac, Ub, D⟩, rest⟩ := X
  exact ⟨⟨⟨Ac, Ub, D⟩, rest⟩, Ac, Ub, D, S1aChainD.act_of_rmax D hp hr⟩

end

end Fl4ProofsA64.P3

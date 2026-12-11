import Fl4ProofsA64.P3.S1aYieldOkA
import Fl4ProofsA64.P3.S1aRunPre
import Fl4ProofsA64.P1.S1aActClose
import Fl4ProofsA64.P1.S1aActCloseK

/-!
P3 (aarch64, W36 slot 5): **the root `Yield` that switches to `t` as one step of the run relation** (`rc_yield_step`, mainline step 7).
`syscall.syscall.yield.switch_ok` gives the entry's value and exit; the entry is one `S1aStepAny.sys` step with `S1aEntryOK.yield` (whose prefix is `rc_prefix`, fed by `ClockStill` and `hbud`); `YieldExit.runCtx0` gives `RunCtx0` of `t` at the exit (`t` has no IPC buffer on the main line: step 5 configures it with a null buffer cap).

Premises: **[P]** `clk : ClockStill` (its own hypothesis: a closed run discharges it by the witness arch). The rest are word and queue facts at `x`, the state after the entry prefix: those of `switch_ok`, and `t`'s own words for `YieldExit.runCtx0` (`htT`, `htflags`, `htcn`). The step 6 → 7 seam supplies them. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 1000000 in
/-- **A `Yield` by `r` (no IPC buffer needed) that switches to `t`, `Restart` or `Running`**: the main lemma; `rc_yield_step` is its corollary. -/
theorem rc_yield_step0 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} (g : S1aG BS)
    {T Cs Ω Sg Ac : Set U64} {H : Heap} {s x : BS} {a : WA} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {zo zt : Nat} {osc tsc hi ti c t cn r tcn ts K' : U64}
    (ctx : RunCtx0 bst T r osc cn s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    -- the scheduler invariants
    (h : SchedQueuesInv bst T Cs Ω H x Q R) (hB : BoundInv bst T Ac x) (hS : SgOK bst Ω Sg x)
    (homega : ∀ y ∈ Ω, OutsideObjs bst T Cs x y)
    -- the caller's SchedContext
    (rr : RRSc bst x osc (bL.mem x (bL.nodeA x layout.node.CUR_TIME))) (hq : SCq bst x Ω osc zo)
    (hidle : bL.mem x (bL.nodeA x layout.node.IDLE_SC) ≠ osc)
    (hhi : bL.rhead x osc = hi) (hti : bL.rtail x osc = ti)
    (hc : bL.mem x (bL.nodeA x layout.node.CONSUMED) = c) (hosc0 : osc ≠ 0#u64) (hba : osc ∈ Ac)
    (hbud : BudArchOK a x (fun m =>
      c.val ≤ (bL.mem x (raA osc hi)).val ∧ m.val ≤ (bL.mem x (raA osc hi)).val - c.val ∧
        m.val ≤ (wa (bL.mem x (raA osc hi)) (bL.mem x (raA osc ti))).val))
    (hrp : bL.mem x (prioA r) = 255#u64) (hra : bL.mem x (affA r) = bL.cpu x)
    -- the thread switched in
    (hQt : Q (bL.cpu x) 255#u64 = [t]) (htst : bL.mem x (stA t) = ts)
    (hK : (ts = sched.TS_RESTART ∧ K' = 528#u64) ∨ (ts = sched.TS_RUNNING ∧ K' = 512#u64))
    (htinq : bL.mem x (inqA t) = sched.Q_QUEUED) (hty : bL.mem x (yieldA t) = 0#u64) (htsc : bL.mem x (scA t) = tsc)
    (htsc0 : tsc ≠ 0#u64) (hne : tsc ≠ osc) (hpt : bL.mem x (prioA t) = 255#u64) (hat : bL.mem x (affA t) = bL.cpu x)
    (htin : SCin bst x Ω tsc zt) (htr : bL.rperiod x tsc = 0#u64) (htact : bL.rmax x tsc ≠ 0#u64)
    (htY : ∀ w, Aligned w → InSC tsc zt w → ¬ YChgW bst x osc hi ti w)
    (htI : bL.idleW x ≠ t) (htT : t ∈ T) (htflags : bL.mem x (wa t 3456#u64) = 0#u64)
    (htcn : capA bst x (slotIdx t 0#u64) = .CNode tcn 13#u64 51#u64 0#u64)
    -- the domain time
    (hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hdtY : ¬ YChgW bst x osc hi ti (wa (bL.ksb x) layout.ks.DOMAIN_TIME)) :
    ∃ (b : Bool) (y : BS) (a' : WA),
      S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra gslot s y ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysYield false = ok (b, y, a') ∧
      RunCtx0 bst T t tsc tcn y ∧ YieldExitK bst T Cs Ω H x y Q R t osc tsc hi ti c K' ∧
      bL.curW y ≠ bL.idleW y ∧ WritesIn bst x y (YieldW bst x Q osc hi ti t) := by
  have W := syscall.syscall.yield.switch_ok0 Wit2.ar1_total ctx hx rr clk h hB hS homega hq hidle hhi hti hc hosc0 hba hbud
    hQt htst hK htinq hty htsc htsc0 hne hpt hat hrp hra htin htr htact htY hdt hdtY htI
  obtain ⟨⟨b, y, a'⟩, hsys, ex, hni, hW⟩ := W7.R.ST.specEx W
  have hpre : S1aPre bst AR1 s a (fun _ _ => True) := by
    obtain ⟨a1, hn⟩ := clk
    obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
    obtain ⟨hcle, hmbc, -⟩ := hbud a1 hn mb hmb
    have en : bL.nodeAt s (bL.cpu s) layout.node.CONSUMED = bL.nodeA x layout.node.CONSUMED := by
      unfold LawfulStore.nodeA
      rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
    have et : bL.nodeAt s (bL.cpu s) layout.node.CUR_TIME = bL.nodeA x layout.node.CUR_TIME := by
      unfold LawfulStore.nodeA
      rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
    refine rc_prefix0 (h := hi) (amt := bL.mem x (raA osc hi)) (mb := mb) ctx hn (by rw [← hx, et]) (by rw [← hx]; exact hhi)
      (by rw [← hx]; rfl) hmb (by rw [← hx, en, hc]; exact hcle) (by rw [← hx, en, hc]; exact hmbc)
      (fun _ _ => True) trivial
  have step : S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty
      extra gslot s y := by
    refine S1aStepAny.sys (S1aEntryOK.yield ?_) hsys
    exact WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact hr.1⟩
  exact ⟨b, y, a', step, hsys, ex.runCtx0 htT htI htflags hty htsc htcn, ex, hni, hW⟩

/-- **Mainline step 7: the root thread `r` yields to `t`** (module docstring). -/
theorem rc_yield_step {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} (g : S1aG BS)
    {T Cs Ω Sg Ac : Set U64} {H : Heap} {s x : BS} {a : WA} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {zo zt : Nat} {osc tsc hi ti c t cn ib r tcn : U64}
    (ctx : RunCtx bst T r osc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    -- the scheduler invariants
    (h : SchedQueuesInv bst T Cs Ω H x Q R) (hB : BoundInv bst T Ac x) (hS : SgOK bst Ω Sg x)
    (homega : ∀ y ∈ Ω, OutsideObjs bst T Cs x y)
    -- the caller's SchedContext
    (rr : RRSc bst x osc (bL.mem x (bL.nodeA x layout.node.CUR_TIME))) (hq : SCq bst x Ω osc zo)
    (hidle : bL.mem x (bL.nodeA x layout.node.IDLE_SC) ≠ osc)
    (hhi : bL.rhead x osc = hi) (hti : bL.rtail x osc = ti)
    (hc : bL.mem x (bL.nodeA x layout.node.CONSUMED) = c) (hosc0 : osc ≠ 0#u64) (hba : osc ∈ Ac)
    (hbud : BudArchOK a x (fun m =>
      c.val ≤ (bL.mem x (raA osc hi)).val ∧ m.val ≤ (bL.mem x (raA osc hi)).val - c.val ∧
        m.val ≤ (wa (bL.mem x (raA osc hi)) (bL.mem x (raA osc ti))).val))
    (hrp : bL.mem x (prioA r) = 255#u64) (hra : bL.mem x (affA r) = bL.cpu x)
    -- the thread switched in
    (hQt : Q (bL.cpu x) 255#u64 = [t]) (htst : bL.mem x (stA t) = sched.TS_RESTART)
    (htinq : bL.mem x (inqA t) = sched.Q_QUEUED) (hty : bL.mem x (yieldA t) = 0#u64) (htsc : bL.mem x (scA t) = tsc)
    (htsc0 : tsc ≠ 0#u64) (hne : tsc ≠ osc) (hpt : bL.mem x (prioA t) = 255#u64) (hat : bL.mem x (affA t) = bL.cpu x)
    (htin : SCin bst x Ω tsc zt) (htr : bL.rperiod x tsc = 0#u64) (htact : bL.rmax x tsc ≠ 0#u64)
    (htY : ∀ w, Aligned w → InSC tsc zt w → ¬ YChgW bst x osc hi ti w)
    (htI : bL.idleW x ≠ t) (htT : t ∈ T) (htflags : bL.mem x (wa t 3456#u64) = 0#u64)
    (htcn : capA bst x (slotIdx t 0#u64) = .CNode tcn 13#u64 51#u64 0#u64)
    -- the domain time
    (hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64)
    (hdtY : ¬ YChgW bst x osc hi ti (wa (bL.ksb x) layout.ks.DOMAIN_TIME)) :
    ∃ (b : Bool) (y : BS) (a' : WA),
      S1aStepAny bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te Kt g.U g.Lv Re g.bits KLv n0 ia ie K g.Ty extra gslot s y ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysYield false = ok (b, y, a') ∧
      RunCtx0 bst T t tsc tcn y ∧ YieldExit bst T Cs Ω H x y Q R t osc tsc hi ti c ∧
      bL.curW y ≠ bL.idleW y ∧ WritesIn bst x y (YieldW bst x Q osc hi ti t) :=
  rc_yield_step0 g ctx.toRunCtx0 hx clk h hB hS homega rr hq hidle hhi hti hc hosc0 hba hbud hrp hra hQt htst (Or.inl ⟨rfl, rfl⟩) htinq hty htsc htsc0 hne hpt hat htin htr htact htY htI htT htflags htcn hdt hdtY

end Fl4ProofsA64.P3

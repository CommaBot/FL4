import Fl4ProofsA64.P3.S1aMainSeam67
import Fl4ProofsA64.P3.S1aMainStep7
import Fl4ProofsA64.P3.S1aMainFrame7
import Fl4ProofsA64.P1.S1aBlkScq

/-!
P3 (aarch64, W36 slot 2): **step 7 of the main line** (**`main_step7`**): from the exit `z` of step 6 with `Main7`, the user step (nothing written but the entry prefix's `FAULT_IP`) and the root `Yield` extend the run, and
`t` is the current thread, running: `RunCtx0 … t …` and `MainEnd t y`.

Premises: [P] `clk` (`ClockStill`); [W] `hmin` (the minimal budget fits the root SC's head amount: the arch constant `MIN_BUDGET`, the same fact as step 6's `hbud`); [g] `U` (`Usr7`: a mapped user page, and the one register the
user step writes is off every `OS` slot); `RrOk` (`hi ≠ ti`, `hT ≤ now`, `tA = 0`: pure facts of the main-line parameters); `hIdle` (**the idle thread is not `t`: no source in `MainOld` yet** — `MainOld.idleW`, S4);
step-6 exit facts not in `Main7`: `RunCtx`, `SysPlace`. The premises are not shown satisfiable together **[V?]**. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **[g] The user step of step 7**: the root thread calls `Yield`, which writes no register. -/
structure Usr7 (g1 : S1aG BS) (p : MainP) (z : BS) : Prop where
  page : UsrPage g1 z []
  os : ∀ b, UsrAW [] [] p.r b → ∀ zz ∈ g1.OS, ¬ (zz.val ≤ b.val ∧ b.val < zz.val + 32)

/-- **The `BlkOK` of an exit state** (the active-SC set `Ac` is existential in the exit state). -/
theorem exit_blk {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g1 : S1aG BS} {y : BS}
    (E : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y) :
    ∃ Ac : Set U64, BlkOK bst g1.H.tcbs g1.Cs g1.H.omega g1.H g1.H.frame g1.H.replies g1.H.scs g1.H.ntfns g1.H.scBits Ac y := by
  obtain ⟨⟨Ac, _, D⟩, -⟩ := E
  exact ⟨Ac, D.ch.blk⟩

/-- **The words step 7 may write**, a function of the entry state `z` (no existential): the entry prefix's `FAULT_IP` word of the root thread `r`, and
the `Yield`'s words `YieldW` at the state `x` after that prefix, with the ready queue of the switched-to thread `t` spelled out (`[t]`). -/
def Step7W (r t : U64) (osc : obj.Sc) (hi ti : U64) (z : BS) (b : U64) : Prop :=
  b = Endp.regA r layout.reg.FAULT_IP ∨
  YieldW bst (bL.wr z (Endp.regA r layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem z (regWA r layout.reg.NEXT_IP)) 4#u64))
    (fun _ _ => [t]) osc hi ti t b

/-- **The values step 7 changes**, at the exit `y` (from the `YieldExit` of the root's `Yield`): the root SC `osc`'s head refill takes the tail's amount and the tail is
emptied; the thread switched in brings the SC `sc`; `CONSUMED`, the scheduler action, `REPROGRAM`, `TIMER_MIN` and `RELEASE_HEAD` are `0`; the idle thread is the same. -/
def Step7Vals (sc osc : obj.Sc) (hi ti : U64) (z y : BS) : Prop :=
  bL.mem y (raA osc hi) = core.num.U64.wrapping_add (bL.mem z (raA osc hi)) (bL.mem z (raA osc ti)) ∧ bL.mem y (raA osc ti) = 0#u64 ∧
  bL.mem y (bL.nodeA y layout.node.CUR_SC) = sc ∧ bL.mem y (bL.nodeA y layout.node.CONSUMED) = 0#u64 ∧
  bL.actionW y = 0#u64 ∧ bL.mem y (bL.nodeA y layout.node.REPROGRAM) = 0#u64 ∧
  bL.mem y (bL.nodeA y layout.node.TIMER_MIN) = 0#u64 ∧ bL.mem y (bL.nodeA y layout.node.RELEASE_HEAD) = 0#u64 ∧
  bL.idleW y = bL.idleW z

set_option maxHeartbeats 8000000 in
/-- **Step 7 of the main line** (module docstring). -/
theorem main_step7 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} {g g1 : S1aG BS} {s z : BS} (p : MainP) {ib : U64}
    (prev : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 z)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty z)
    (R : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib z) (m : Main7 g1.H p z) (hrr : p.RrOk)
    (a : WA) (hclk : ClockStill (st := bst) AR1 a z)
    (hmin : ∀ mb : U64, mb.bv = Fl4SpecA64.MIN_BUDGET → mb.val ≤ p.hA.val)
    (hcnk : p.crg = 13#u64 ∧ p.cg = 51#u64 ∧ p.cd = 0#u64)
    (hSP : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS z extra gslot)
    (U : Usr7 g1 p z) :
    ∃ y : BS,
      S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y ∧
      S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y ∧
      RunCtx0 bst g1.H.tcbs p.t p.sc p.cp y ∧ MainEnd p.t y ∧
      (∃ (b : Bool) (a' : WA), syscall.syscall bst AR1 (usrS4 p.r z [] []) a fl4_abi.syscall.SysYield false = ok (b, y, a')) ∧
      -- the root thread: still `Running`, queued, alone in the ready queue of priority 255
      bL.mem y (stA p.r) = sched.TS_RUNNING ∧ bL.mem y (inqA p.r) = sched.Q_QUEUED ∧ Q255Words (st := bst) y (bL.cpu y) p.r ∧
      WritesIn bst z y (Step7W p.r p.t p.rsc p.hi p.ti z) ∧ Step7Vals p.sc p.rsc p.hi p.ti z y := by
  have hIdle : bL.idleW z ≠ p.t := by rw [m.idleW]; exact m.idlNe
  obtain ⟨Q, Rq, sq⟩ := sqi_of_exit exit
  obtain ⟨Ac, blk⟩ := exit_blk exit
  have M := m.dRsc
  have S := m.dSc
  have hr := M.tr
  have hrf := hr.fits
  have hr12 := hr.align
  have htf := M.tt.fits
  have ht12 := M.tt.align
  have frsc := M.scFit
  have fsc := S.scFit
  have r8 := m.rscAl
  have s8 := m.scAl
  have hTP : TcbPlaced g1.H.tcbs := sq.tcbs
  -- the state after the user step and the entry prefix
  have e0 : usrS4 p.r z [] [] = z := rfl
  obtain ⟨x, hx⟩ : ∃ x, x = bL.wr z (Endp.regA p.r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem z (regWA p.r layout.reg.NEXT_IP)) 4#u64) := ⟨_, rfl⟩
  have fipv : (Endp.regA p.r layout.reg.FAULT_IP).val = p.r.val + 528 := by
    have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
    rw [Endp.regA_val hr (i := layout.reg.FAULT_IP) (by omega), h34]
  have haF : Aligned (Endp.regA p.r layout.reg.FAULT_IP) := by unfold Aligned; omega
  -- a word off the written one is the same
  have kx : ∀ b : U64, Aligned b → (b.val < p.r.val + 528 ∨ p.r.val + 536 ≤ b.val) → bL.mem x b = bL.mem z b := fun b ab hb => by
    rw [hx]
    exact bL.mem_wr_ne haF ab (fun e => by omega)
  have hk : bL.ksb x = bL.ksb z := by rw [hx]; exact LawfulStore.ksb_wr _ _ _
  have hc : bL.cpu x = bL.cpu z := by rw [hx]; exact LawfulStore.cpu_wr _ _ _
  have hN := sq.nodes _ sq.cur
  -- the node words
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem x (bL.nodeA x o) = bL.mem z (bL.nodeA z o) := fun o ho h8 => by
    have e : bL.nodeA x o = bL.nodeA z o := by unfold LawfulStore.nodeA; rw [hc, nodeAt_of_ksb hk]
    rw [e]
    have hn : (bL.nodeA z o).val < p.r.val ∨ p.r.val + 2 ^ 12 ≤ (bL.nodeA z o).val := nodeAt_out hN ho R.inT
    exact kx _ (nodeAt_aligned hN ho h8) (by omega)
  -- the words of `Ω`
  have inW : ∀ b ∈ g1.H.omega, bL.mem x b = bL.mem z b := fun b hb => by
    have ho := sq.omega b hb
    have := ho.2.1 p.r R.inT
    exact kx b ho.1 (by omega)
  have hmz : bL.mem z (maxA p.rsc) ≠ 0#u64 := by rw [m.rscMax]; exact m.rscMax0
  have hsz : bL.mem z (maxA p.sc) ≠ 0#u64 := by rw [m.scMax]; decide
  have inR : ∀ b : U64, b.val % 8 = 0 → p.rsc.val ≤ b.val → b.val < p.rsc.val + 128 → b ∈ g1.H.omega :=
    fun b h8 h1 h2 => (sc_words exit m.rscIn hmz (by unfold Aligned; exact h8) h1 h2).1
  have inS : ∀ b : U64, b.val % 8 = 0 → p.sc.val ≤ b.val → b.val < p.sc.val + 128 → b ∈ g1.H.omega :=
    fun b h8 h1 h2 => (sc_words exit m.scIn hsz (by unfold Aligned; exact h8) h1 h2).1
  have eaR : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      (wa p.rsc K').val % 8 = 0 ∧ p.rsc.val ≤ (wa p.rsc K').val ∧ (wa p.rsc K').val < p.rsc.val + 128 :=
    fun K' n e h8 hl => by rw [waL p.rsc K' n e (by omega)]; omega
  have eaS : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      (wa p.sc K').val % 8 = 0 ∧ p.sc.val ≤ (wa p.sc K').val ∧ (wa p.sc K').val < p.sc.val + 128 :=
    fun K' n e h8 hl => by rw [waL p.sc K' n e (by omega)]; omega
  have wR : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      bL.mem x (wa p.rsc K') = bL.mem z (wa p.rsc K') := fun K' n e h8 hl =>
    let h := eaR K' n e h8 hl
    inW _ (inR _ h.1 h.2.1 h.2.2)
  have wS : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      bL.mem x (wa p.sc K') = bL.mem z (wa p.sc K') := fun K' n e h8 hl =>
    let h := eaS K' n e h8 hl
    inW _ (inS _ h.1 h.2.1 h.2.2)
  have hi2 := m.rscHi2
  have ti2 := m.rscTi2
  have raH := rtA_raA_val (sc := p.rsc) (i := p.hi) r8 frsc hi2
  have raT := rtA_raA_val (sc := p.rsc) (i := p.ti) r8 frsc ti2
  have rrw : ∀ b : U64, b.val % 8 = 0 → p.rsc.val ≤ b.val → b.val < p.rsc.val + 128 →
      bL.mem x b = bL.mem z b := fun b h8 h1 h2 => inW b (inR b h8 h1 h2)
  have eidle : bL.idleW x = bL.idleW z :=
    nd layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
  -- the root SC at `x`
  have xPer : bL.mem x (periodA p.rsc) = 0#u64 :=
    (wR layout.sc.PERIOD _ rfl (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD])).trans m.rscPeriod
  have xMax : bL.mem x (maxA p.rsc) = p.mx :=
    (wR layout.sc.REFILL_MAX _ rfl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).trans m.rscMax
  have xHead : bL.mem x (headA p.rsc) = p.hi :=
    (wR layout.sc.REFILL_HEAD _ rfl (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])).trans m.rscHead
  have xTail : bL.mem x (tailA p.rsc) = p.ti :=
    (wR layout.sc.REFILL_TAIL _ rfl (by simp [layout.sc.REFILL_TAIL]) (by simp [layout.sc.REFILL_TAIL])).trans m.rscTail
  have xRt : bL.mem x (rtA p.rsc p.hi) = p.hT :=
    (rrw (rtA p.rsc p.hi) (by omega) (by omega) (by omega)).trans m.rscRh.1
  have xRa : bL.mem x (raA p.rsc p.hi) = p.hA :=
    (rrw (raA p.rsc p.hi) (by omega) (by omega) (by omega)).trans m.rscRh.2
  have xRaT : bL.mem x (raA p.rsc p.ti) = p.tA :=
    (rrw (raA p.rsc p.ti) (by omega) (by omega) (by omega)).trans m.rscRt
  have xnow : bL.mem x (bL.nodeA x layout.node.CUR_TIME) = p.now := by
    rw [nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]; exact m.curTime
  have xcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64 := by
    rw [nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]; exact m.consumed
  have rr : RRSc bst x p.rsc (bL.mem x (bL.nodeA x layout.node.CUR_TIME)) :=
    { per := xPer
      act := by rw [show bL.rmax x p.rsc = bL.mem x (maxA p.rsc) from rfl, xMax]; exact m.rscMax0
      ht := by
        rw [show bL.rhead x p.rsc = bL.mem x (headA p.rsc) from rfl, show bL.rtail x p.rsc = bL.mem x (tailA p.rsc) from rfl,
          xHead, xTail]
        exact hrr.1
      rdy := by
        rw [show bL.rhead x p.rsc = bL.mem x (headA p.rsc) from rfl, xHead, xnow]
        show bL.mem x (rtA p.rsc p.hi) ≤ p.now
        rw [xRt]
        exact (UScalar.le_equiv _ _).2 hrr.2.1 }
  -- the TCB words
  have xr : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → K'.val ≠ 528 → bL.mem x (wa p.r K') = bL.mem z (wa p.r K') :=
    fun K' h8 hl hn => by
      have e : (wa p.r K').val = p.r.val + K'.val := waV (by omega)
      exact kx _ (by unfold Aligned; omega) (by omega)
  have xt : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → bL.mem x (wa p.t K') = bL.mem z (wa p.t K') :=
    fun K' h8 hl => by
      have e : (wa p.t K').val = p.t.val + K'.val := waV (by omega)
      have := M.trne
      exact kx _ (by unfold Aligned; omega) (by omega)
  have xrp : bL.mem x (prioA p.r) = 255#u64 := by
    have e : prioA p.r = wa p.r 3448#u64 := rfl
    rw [e, xr _ (by simp) (by simp) (by simp)]; exact m.rPrio
  have xra : bL.mem x (affA p.r) = bL.cpu x := by
    have e : affA p.r = wa p.r 3520#u64 := rfl
    rw [e, xr _ (by simp) (by simp) (by simp), hc]; exact m.rAff
  have xst : bL.mem x (stA p.t) = sched.TS_RESTART := by
    rw [stA_eq, xt _ (by simp) (by simp), ← stA_eq]; exact m.tState
  have xinq : bL.mem x (inqA p.t) = sched.Q_QUEUED := by
    rw [inqA_eq, xt _ (by simp) (by simp), ← inqA_eq]; exact m.tInq
  have xty : bL.mem x (yieldA p.t) = 0#u64 := (xt 3472#u64 (by simp) (by simp)).trans m.tYield
  have xsc : bL.mem x (scA p.t) = p.sc := (xt 3464#u64 (by simp) (by simp)).trans m.tSc
  have xpt : bL.mem x (prioA p.t) = 255#u64 := (xt 3448#u64 (by simp) (by simp)).trans m.tPrio
  have xat : bL.mem x (affA p.t) = bL.cpu x := ((xt 3520#u64 (by simp) (by simp)).trans m.tAff).trans hc.symm
  have xfl : bL.mem x (wa p.t 3456#u64) = 0#u64 := (xt 3456#u64 (by simp) (by simp)).trans m.tFlags
  have xcn : capA bst x (slotIdx p.t 0#u64) = .CNode p.cp p.crg p.cg p.cd := by
    have hta := M.tt
    have eS : slotIdx p.t 0#u64 = wa p.t 0#u64 := by
      apply UScalar.eq_of_val_eq
      rw [slotIdx_val (by have := hta.fits; simp; omega) (by simp), Endp.tw_val hta (by simp)]; simp
    have e8 : wa (slotIdx p.t 0#u64) 8#u64 = wa p.t 8#u64 := by
      rw [eS]; apply UScalar.eq_of_val_eq
      rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
      have := hta.fits; simp [U64.size_def, U64.numBits]; omega
    have h := m.tCn
    unfold capA at h ⊢
    rw [e8, eS] at h ⊢
    rw [xt 0#u64 (by simp) (by simp), xt 8#u64 (by simp) (by simp)]
    exact h
  -- the scheduler invariants at `x`
  have sqx : SchedQueuesInv bst g1.H.tcbs g1.Cs g1.H.omega g1.H x Q Rq := by rw [hx]; exact sqi_fip sq R.inT
  have hNx : NodePlaced bst g1.H.tcbs x (bL.cpu x) := sqx.nodes _ sqx.cur
  have hB : BoundInv bst g1.H.tcbs Ac x := by rw [hx]; exact BoundInv.wrFip sq blk.2.1 R.inT
  have sgz := blk.2.2.2.2
  have hS : SgOK bst g1.H.omega g1.H.frame x := by rw [hx]; exact SgOK.wrFip sgz
  have hO := blk.2.2.1.1
  have hSC := blk.2.2.2.1
  have hq0 : SCq bst z g1.H.omega p.rsc (g1.H.scBits p.rsc) := BlkOK.scq blk m.rscIn
  have hqs : SCq bst z g1.H.omega p.sc (g1.H.scBits p.sc) := BlkOK.scq blk m.scIn
  have hSCin : SCin bst z g1.H.omega p.sc (g1.H.scBits p.sc) := ⟨hqs.1 hsz, hqs.2.1⟩
  have xhq : SCq bst x g1.H.omega p.rsc (g1.H.scBits p.rsc) := by rw [hx]; exact SCq.wrFip sq R.inT hq0
  have xSCin : SCin bst x g1.H.omega p.sc (g1.H.scBits p.sc) := by rw [hx]; exact SCin.wrFip sq R.inT hSCin
  have hba : p.rsc ∈ Ac := (hSC.act p.rsc m.rscIn).2 hmz
  have hne : p.sc ≠ p.rsc := fun e => by have := congrArg UScalar.val e; have := m.dScs; omega
  have xhi : bL.rhead x p.rsc = p.hi := xHead
  have xti : bL.rtail x p.rsc = p.ti := xTail
  have hQt : Q (bL.cpu x) 255#u64 = [p.t] := by
    rw [hc]; exact ReadyQueues.eq_single_of_words hTP (sq.ready _ sq.cur) m.tIn m.q255
  have xbud : BudArchOK a x (fun m' => (0#u64).val ≤ (bL.mem x (raA p.rsc p.hi)).val ∧
      m'.val ≤ (bL.mem x (raA p.rsc p.hi)).val - (0#u64).val ∧
        m'.val ≤ (wa (bL.mem x (raA p.rsc p.hi)) (bL.mem x (raA p.rsc p.ti))).val) := by
    intro a1 hn mb hmb
    obtain ⟨mb', emb', hv⟩ := specEx (Wit2.ar1_minBudget a1)
    have e : mb = mb' := by have := hmb.symm.trans emb'; simpa using this
    have hm := hmin mb (by rw [e]; exact hv)
    rw [xRa, xRaT, hrr.2.2]
    have h0 : wa p.hA 0#u64 = p.hA := by
      apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    rw [h0]
    exact ⟨by simp, by simpa using hm, hm⟩
  have xtr : bL.rperiod x p.sc = 0#u64 :=
    (wS layout.sc.PERIOD _ rfl (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD])).trans m.scPeriod
  have xtact : bL.rmax x p.sc ≠ 0#u64 := by
    have h := (wS layout.sc.REFILL_MAX _ rfl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).trans m.scMax
    show bL.mem x (maxA p.sc) ≠ 0#u64
    intro e; apply absurd (h.symm.trans e); decide
  -- the root SC and the new SC are disjoint objects
  have h128 : ∀ c ∈ g1.H.scs, 128 ≤ 2 ^ g1.H.scBits c := fun c hc => by
    have h7 := (hO.sc c hc).2
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ g1.H.scBits c := Nat.pow_le_pow_right (by norm_num) h7
  have dsc := hO.scDisj p.sc m.scIn p.rsc m.rscIn hne
  have hr128 := h128 p.rsc m.rscIn
  have hnodeV : ∀ o : U64, o.val < 4288 → (bL.nodeAt x (bL.cpu x) o).val = (bL.nodeBase x (bL.cpu x)) + o.val :=
    fun o ho => nodeAt_val hNx ho
  have htY : ∀ w, Aligned w → InSC p.sc (g1.H.scBits p.sc) w → ¬ YChgW bst x p.rsc p.hi p.ti w := by
    intro w hw hin hY
    unfold InSC at hin
    rcases hY with e | e | e | e
    · have := SCin.node_out xSCin sqx.omega sqx.cur hNx (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
        (by simp [layout.node.CONSUMED])
      unfold Outside at this
      have ev := congrArg UScalar.val e
      unfold LawfulStore.nodeA at ev
      omega
    · have ev := congrArg UScalar.val e
      rw [waL p.rsc layout.sc.CONSUMED 8 (by simp [layout.sc.CONSUMED]) (by omega)] at ev
      omega
    · have ev := congrArg UScalar.val e
      have := raH.2
      omega
    · have ev := congrArg UScalar.val e
      have := raT.2
      omega
  have ksW : (wa (bL.ksb x) layout.ks.DOMAIN_TIME).val = (bL.ksb x).val + 16 := by
    have := hNx.fits
    unfold LawfulStore.nodeBase at this
    exact waL _ _ 16 (by simp [layout.ks.DOMAIN_TIME]) (by omega)
  have domIn : wa (bL.ksb z) layout.ks.DOMAIN_TIME ∈ g1.H.omega :=
    sgz.ksΩ layout.ks.DOMAIN_TIME (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
  have xdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) = p.dtime := by
    rw [hk]; exact (inW _ domIn).trans m.domTime
  have hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64 := by rw [xdt]; exact m.domTime0
  have scK := hSC.scKs p.rsc m.rscIn
  have hdtY : ¬ YChgW bst x p.rsc p.hi p.ti (wa (bL.ksb x) layout.ks.DOMAIN_TIME) := by
    intro hY
    have hdo : wa (bL.ksb x) layout.ks.DOMAIN_TIME ∈ g1.H.omega := by rw [hk]; exact domIn
    rcases hY with e | e | e | e
    · have ho := (sqx.omega _ hdo).2.2 _ sqx.cur
      have ev := congrArg UScalar.val e
      unfold LawfulStore.nodeA at ev
      have c40 : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
      rw [hnodeV _ (by omega), c40] at ev
      omega
    · have ev := congrArg UScalar.val e
      rw [waL p.rsc layout.sc.CONSUMED 8 (by simp [layout.sc.CONSUMED]) (by omega)] at ev
      rw [← hk] at scK
      omega
    · have ev := congrArg UScalar.val e
      have := raH.2
      rw [← hk] at scK
      omega
    · have ev := congrArg UScalar.val e
      have := raT.2
      rw [← hk] at scK
      omega
  have hcn' : capA bst x (slotIdx p.t 0#u64) = .CNode p.cp 13#u64 51#u64 0#u64 := by
    rw [xcn, hcnk.1, hcnk.2.1, hcnk.2.2]
  -- the entry
  have ctxz : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib (usrS4 p.r z [] []) := R
  have hx' : x = bL.wr (usrS4 p.r z [] []) (Endp.regA p.r layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem (usrS4 p.r z [] []) (regWA p.r layout.reg.NEXT_IP)) 4#u64) := hx
  have hqx : SchedQueuesInv bst g1.H.tcbs g1.Cs g1.H.omega g1.H x Q Rq := sqx
  have tne : p.t ≠ p.r := fun e => M.trne (congrArg UScalar.val e)
  obtain ⟨b, y, a', step, hsys, R0, ex, hni, hW⟩ := rc_yield_step (Kt := Kt) (Re := Re) (KLv := KLv) (n0 := n0) (ia := ia) (ie := ie)
    (K := K) (extra := extra) (gslot := gslot) g1 (T := g1.H.tcbs) (Cs := g1.Cs) (Ω := g1.H.omega) (Sg := g1.H.frame) (Ac := Ac)
    (H := g1.H) (s := usrS4 p.r z [] []) (x := x) (a := a) (Q := Q) (R := Rq) (zo := g1.H.scBits p.rsc) (zt := g1.H.scBits p.sc)
    (osc := p.rsc) (tsc := p.sc) (hi := p.hi) (ti := p.ti) (c := 0#u64) (t := p.t) (cn := p.cn) (ib := ib) (r := p.r)
    (tcn := p.cp) ctxz hx'
    (by obtain ⟨a1, hn⟩ := hclk; exact ⟨a1, by rw [nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]; exact hn⟩)
    hqx hB hS sqx.omega rr xhq
    (by rw [nd _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])]; exact m.idleSc)
    xhi xti xcons m.rsc0 hba xbud xrp xra hQt xst xinq xty xsc m.sc0 hne xpt xat xSCin xtr xtact htY
    (fun e => hIdle (eidle.symm.trans e)) m.tIn xfl hcn' hdt hdtY
  have ni : bL.idleW z ≠ bL.curW z := by rw [R.cur]; exact R.nidle
  have fin := run_next_user (bl := []) (rl := []) (c := p.r) (sc := p.rsc) (cn := p.cn) (ib := ib) prev exit ni R hSP U.page
    (fun q hq => absurd hq List.not_mem_nil) (fun q hq => absurd hq List.not_mem_nil) U.os step
  -- the root thread at `y`: queued by `YieldExit`, its state word outside the write set
  have curx : bL.curW x = p.r :=
    (nd layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans R.cur
  obtain ⟨-, -, -, einv, ecs, econs, eact, erep, -, einqr, -, era, erat, eidl, eks, ecp, -, etm, erh⟩ := ex
  rw [curx] at einqr
  have stv : (stA p.r).val = p.r.val + 3328 := vStA R.taddr
  have hT : TcbPlaced g1.H.tcbs := hqx.tcbs
  have hNx' : NodePlaced bst g1.H.tcbs x (bL.cpu x) := hqx.nodes _ hqx.cur
  have nW : ¬ YieldW bst x Q p.rsc p.hi p.ti p.t (stA p.r) := by
    have e : stA p.r = wa p.r 3328#u64 := stA_eq _
    have h1 : ¬ RB bst x Q p.rsc p.hi p.ti (stA p.r) := by
      rw [e]
      refine rb_tcb hqx hqx.omega ?_ ?_ ?_ R.inT (by simp) (by simp) (by simp) (fun _ => by simp)
      · have h := eaR layout.sc.CONSUMED _ rfl (by simp [layout.sc.CONSUMED]) (by simp [layout.sc.CONSUMED])
        exact inR _ h.1 h.2.1 h.2.2
      · exact inR _ (by have := raH.1; omega) (by omega) (by have := raH.2; omega)
      · exact inR _ (by have := raT.1; omega) (by omega) (by have := raT.2; omega)
    have n := qfoot_field (L := bL) (s := x) (W := [p.t, p.r]) (c := bL.cpu x) (P := ChooseSwitchOff) (t := p.t) (y := p.r)
      (K := 3328#u64) hT (fun w hw => by simp at hw; rcases hw with rfl | rfl; exacts [m.tIn, R.inT]) hNx' hNx' m.tIn R.inT
      (by simp) (by simp) (by simp) (fun _ => by simp)
    have h2 : ¬ ChooseSwitchW bst x (bL.curW x) p.t (stA p.r) := by
      rw [curx, e]
      rintro (h | h | h)
      · exact n (Or.inl h)
      · exact n (Or.inr (Or.inr (Or.inl h)))
      · exact n (Or.inr (Or.inl h))
    have h3 : stA p.r ≠ wa p.t 512#u64 := fun h => by
      have ev := congrArg UScalar.val h
      rw [stv, waV (a := p.t) (b := 512#u64) (by simp; omega)] at ev
      simp at ev
      have := M.trne
      omega
    have h4 : stA p.r ≠ stA p.t := fun h => by
      have ev := congrArg UScalar.val h
      rw [stv, stA_eq, waV (a := p.t) (b := 3328#u64) (by simp; omega)] at ev
      simp at ev
      exact M.trne (by omega)
    rintro ((h | h) | (h | h))
    exacts [h1 h, h2 h, h3 h, h4 h]
  have rrun : bL.mem y (stA p.r) = sched.TS_RUNNING := by
    rw [hW.mem_eq (by unfold Aligned; omega) nW, stA_eq, xr _ (by simp) (by simp) (by simp), ← stA_eq]; exact R.run
  have rq : Q255Words (st := bst) y (bL.cpu y) p.r := by
    refine ReadyQueues.q255_words (einv.ready _ einv.cur) ?_
    rw [ecp, Function.update_self, Function.update_self, curx]
  have wr7 : WritesIn bst z y (Step7W p.r p.t p.rsc p.hi p.ti z) := by
    have hW' : WritesIn bst x y (YieldW bst x (fun _ _ => [p.t]) p.rsc p.hi p.ti p.t) :=
      hW.mono (fun b hb => by
        have e : Q (bL.mem x (affA (bL.curW x))) (bL.mem x (prioA (bL.curW x))) = [p.t] := by
          rw [curx, xra, xrp]; exact hQt
        unfold YieldW RB at hb ⊢
        rw [e] at hb
        exact hb)
    have h0 : WritesIn bst z x (fun b => b = Endp.regA p.r layout.reg.FAULT_IP) :=
      ⟨hk, hc, fun b ab hb => by rw [hx]; exact bL.mem_wr_ne haF ab (fun e => hb (UScalar.eq_of_val_eq e.symm))⟩
    refine (h0.trans hW').mono (fun b hb => ?_)
    unfold Step7W
    rw [← hx]
    exact hb
  have vals : Step7Vals p.sc p.rsc p.hi p.ti z y := by
    have nA : ∀ o, bL.nodeA y o = bL.nodeA x o := fun o => by
      unfold LawfulStore.nodeA; rw [ecp, nodeAt_of_ksb eks]
    have zH : bL.mem x (raA p.rsc p.hi) = bL.mem z (raA p.rsc p.hi) := rrw _ (by omega) (by omega) (by omega)
    have zT : bL.mem x (raA p.rsc p.ti) = bL.mem z (raA p.rsc p.ti) := rrw _ (by omega) (by omega) (by omega)
    refine ⟨by rw [era, zH, zT], erat, ?_, ?_, eact, ?_, ?_, ?_, eidl.trans eidle⟩ -- audit:anon-ok ∧, no structure
    · rw [nA]; exact ecs
    · rw [nA]; exact econs
    · rw [nA]; exact erep
    · rw [nA]; exact etm
    · rw [nA]; exact erh
  exact ⟨y, fin.1, fin.2, R0, by unfold MainEnd; exact ⟨R0.cur, R0.run⟩, ⟨b, a', hsys⟩, rrun, einqr, rq, wr7, vals⟩ -- audit:anon-ok ∃/∧, no structure

/-- **`ClockStill` along the main line** (the leaf of the step 4 → 7 segment): the arch state `a` of every entry of the segment is the same one, and the clock it reads is the core's `CUR_TIME` word, which no step of the segment writes. -/
theorem ClockStill.of_curTime {a : WA} {s s' : BS} (h : ClockStill (st := bst) AR1 a s) (e : bL.curTime s' = bL.curTime s) :
    ClockStill (st := bst) AR1 a s' := by
  obtain ⟨a1, hn⟩ := h
  exact ⟨a1, by rw [show bL.mem s' (bL.nodeA s' layout.node.CUR_TIME) = bL.mem s (bL.nodeA s layout.node.CUR_TIME) from e]; exact hn⟩

end Fl4ProofsA64.P3


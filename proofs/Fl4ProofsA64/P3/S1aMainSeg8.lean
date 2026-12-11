import Fl4ProofsA64.P3.S1aMain8
import Fl4ProofsA64.P3.S1aMainSeg7

/-!
P3 (aarch64, W36 slot 4): **entry 8 of the main line** (`main_step8`): from the exit `z` of step 7, the thread `p.t` (no IPC buffer) yields to the root thread `p.r` (`Running`); the run is extended, the root thread is current with its `RunCtx`, `p.t` is `Running`, queued and alone in the ready queue.

Premises: [P] `clk`; [W] `hmin` (the minimal budget fits the amount of `p.t`'s SC); words of `z` the closer supplies: `MainOld`, the root thread's, `hidl` (the idle SC is not `p.t`'s). No [S]/[J]. Not covered: `SysPlace` at the exit and `Main8` (the closer). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 8000000 in
/-- **Entry 8 of the main line** (module docstring). -/
theorem main_step8 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} {g g1 : S1aG BS} {s z : BS} (p : MainP) {ib iv : U64}
    (prev : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 z)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty z)
    -- the caller `p.t` (no IPC buffer)
    (R : RunCtx0 bst g1.H.tcbs p.t p.sc p.cp z) (m : MainOld g1.H p z)
    (M : MainDisj bst z p.r p.t p.rsc p.cn) (S : MainDisj bst z p.r p.t p.sc p.cn)
    (a : WA) (hclk : ClockStill (st := bst) AR1 a z)
    (hmin : ∀ mb : U64, mb.bv = Fl4SpecA64.MIN_BUDGET → mb.val ≤ p.a0.val) (ha1 : p.a1 = 0#u64) (ht0 : p.t0.val ≤ p.now.val)
    (hidl : bL.mem z (bL.nodeA z layout.node.IDLE_SC) ≠ p.sc) (hIdle : bL.idleW z ≠ p.r)
    (hSP : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS z extra gslot)
    (tPrio : bL.mem z (prioA p.t) = 255#u64) (tAff : bL.mem z (affA p.t) = bL.cpu z)
    -- the root thread `p.r`
    (rIn : p.r ∈ g1.H.tcbs) (rSt : bL.mem z (stA p.r) = sched.TS_RUNNING) (rInq : bL.mem z (inqA p.r) = sched.Q_QUEUED)
    (rQ : Q255Words (st := bst) z (bL.cpu z) p.r) (rYld : bL.mem z (yieldA p.r) = 0#u64) (rSc : bL.mem z (scA p.r) = p.rsc)
    (rFlags : bL.mem z (wa p.r 3456#u64) = 0#u64) (rCn : capA bst z (slotIdx p.r 0#u64) = .CNode p.cn 13#u64 51#u64 0#u64)
    (rIbv : bL.mem z (wa p.r 3512#u64) = iv ∧ iv &&& 4095#u64 = 0#u64)
    (rIbc : capA bst z (slotIdx p.r 2#u64) = .Frame ib .Small 3#u64 false false false 0#u64 0#u64) :
    ∃ y : BS,
      S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y ∧
      S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y ∧
      RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y ∧
      (∃ (b : Bool) (a' : WA), syscall.syscall bst AR1 (usrS4 p.t z [] []) a fl4_abi.syscall.SysYield false = ok (b, y, a')) ∧
      -- the thread that yielded: `Running`, queued, alone in the ready queue of priority 255
      bL.mem y (stA p.t) = sched.TS_RUNNING ∧ bL.mem y (inqA p.t) = sched.Q_QUEUED ∧ Q255Words (st := bst) y (bL.cpu y) p.t ∧
      WritesIn bst z y (Step8W p z) ∧ Step8Vals p z y ∧
      -- the charged SC's `consumed` word is rewritten with its value
      bL.mem y (wa p.sc layout.sc.CONSUMED) = bL.mem z (wa p.sc layout.sc.CONSUMED) ∧
      SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y extra gslot := by
  obtain ⟨Q, Rq, sq⟩ := sqi_of_exit exit
  obtain ⟨Ac, blk⟩ := exit_blk exit
  have hr := M.tt
  have hrf := hr.fits
  have hr12 := hr.align
  have htf := M.tr.fits
  have ht12 := M.tr.align
  have frsc := S.scFit
  have fsc := M.scFit
  have r8 := m.scAl
  have s8 := m.rscAl
  have hTP : TcbPlaced g1.H.tcbs := sq.tcbs
  -- the state after the user step and the entry prefix
  have e0 : usrS4 p.t z [] [] = z := rfl
  obtain ⟨x, hx⟩ : ∃ x, x = bL.wr z (Endp.regA p.t layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem z (regWA p.t layout.reg.NEXT_IP)) 4#u64) := ⟨_, rfl⟩
  have fipv : (Endp.regA p.t layout.reg.FAULT_IP).val = p.t.val + 528 := by
    have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
    rw [Endp.regA_val hr (i := layout.reg.FAULT_IP) (by omega), h34]
  have haF : Aligned (Endp.regA p.t layout.reg.FAULT_IP) := by unfold Aligned; omega
  -- a word off the written one is the same
  have kx : ∀ b : U64, Aligned b → (b.val < p.t.val + 528 ∨ p.t.val + 536 ≤ b.val) → bL.mem x b = bL.mem z b := fun b ab hb => by
    rw [hx]
    exact bL.mem_wr_ne haF ab (fun e => by omega)
  have hk : bL.ksb x = bL.ksb z := by rw [hx]; exact LawfulStore.ksb_wr _ _ _
  have hc : bL.cpu x = bL.cpu z := by rw [hx]; exact LawfulStore.cpu_wr _ _ _
  have hN := sq.nodes _ sq.cur
  -- the node words
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem x (bL.nodeA x o) = bL.mem z (bL.nodeA z o) := fun o ho h8 => by
    have e : bL.nodeA x o = bL.nodeA z o := by unfold LawfulStore.nodeA; rw [hc, nodeAt_of_ksb hk]
    rw [e]
    have hn : (bL.nodeA z o).val < p.t.val ∨ p.t.val + 2 ^ 12 ≤ (bL.nodeA z o).val := nodeAt_out hN ho R.inT
    exact kx _ (nodeAt_aligned hN ho h8) (by omega)
  -- the words of `Ω`
  have inW : ∀ b ∈ g1.H.omega, bL.mem x b = bL.mem z b := fun b hb => by
    have ho := sq.omega b hb
    have := ho.2.1 p.t R.inT
    exact kx b ho.1 (by omega)
  have hmz : bL.mem z (maxA p.sc) ≠ 0#u64 := by rw [m.scMax]; decide
  have hsz : bL.mem z (maxA p.rsc) ≠ 0#u64 := by rw [m.rscMax]; exact m.rscMax0
  have inR : ∀ b : U64, b.val % 8 = 0 → p.sc.val ≤ b.val → b.val < p.sc.val + 128 → b ∈ g1.H.omega :=
    fun b h8 h1 h2 => (sc_words exit m.scIn hmz (by unfold Aligned; exact h8) h1 h2).1
  have inS : ∀ b : U64, b.val % 8 = 0 → p.rsc.val ≤ b.val → b.val < p.rsc.val + 128 → b ∈ g1.H.omega :=
    fun b h8 h1 h2 => (sc_words exit m.rscIn hsz (by unfold Aligned; exact h8) h1 h2).1
  have eaR : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      (wa p.sc K').val % 8 = 0 ∧ p.sc.val ≤ (wa p.sc K').val ∧ (wa p.sc K').val < p.sc.val + 128 :=
    fun K' n e h8 hl => by rw [waL p.sc K' n e (by omega)]; omega
  have eaS : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      (wa p.rsc K').val % 8 = 0 ∧ p.rsc.val ≤ (wa p.rsc K').val ∧ (wa p.rsc K').val < p.rsc.val + 128 :=
    fun K' n e h8 hl => by rw [waL p.rsc K' n e (by omega)]; omega
  have wR : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      bL.mem x (wa p.sc K') = bL.mem z (wa p.sc K') := fun K' n e h8 hl =>
    let h := eaR K' n e h8 hl
    inW _ (inR _ h.1 h.2.1 h.2.2)
  have wS : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      bL.mem x (wa p.rsc K') = bL.mem z (wa p.rsc K') := fun K' n e h8 hl =>
    let h := eaS K' n e h8 hl
    inW _ (inS _ h.1 h.2.1 h.2.2)
  have hi2 : (0#u64 : U64).val < 2 := by simp
  have ti2 : (1#u64 : U64).val < 2 := by simp
  have raH := rtA_raA_val (sc := p.sc) (i := 0#u64) r8 frsc hi2
  have raT := rtA_raA_val (sc := p.sc) (i := 1#u64) r8 frsc ti2
  have rrw : ∀ b : U64, b.val % 8 = 0 → p.sc.val ≤ b.val → b.val < p.sc.val + 128 →
      bL.mem x b = bL.mem z b := fun b h8 h1 h2 => inW b (inR b h8 h1 h2)
  have eidle : bL.idleW x = bL.idleW z :=
    nd layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
  -- the root SC at `x`
  have xPer : bL.mem x (periodA p.sc) = 0#u64 :=
    (wR layout.sc.PERIOD _ rfl (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD])).trans m.scPeriod
  have xMax : bL.mem x (maxA p.sc) = 2#u64 :=
    (wR layout.sc.REFILL_MAX _ rfl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).trans m.scMax
  have xHead : bL.mem x (headA p.sc) = 0#u64 :=
    (wR layout.sc.REFILL_HEAD _ rfl (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])).trans m.scHead
  have xTail : bL.mem x (tailA p.sc) = 1#u64 :=
    (wR layout.sc.REFILL_TAIL _ rfl (by simp [layout.sc.REFILL_TAIL]) (by simp [layout.sc.REFILL_TAIL])).trans m.scTail
  have xRt : bL.mem x (rtA p.sc 0#u64) = p.t0 :=
    (rrw (rtA p.sc 0#u64) (by omega) (by omega) (by omega)).trans m.scR0.1
  have xRa : bL.mem x (raA p.sc 0#u64) = p.a0 :=
    (rrw (raA p.sc 0#u64) (by omega) (by omega) (by omega)).trans m.scR0.2
  have xRaT : bL.mem x (raA p.sc 1#u64) = p.a1 :=
    (rrw (raA p.sc 1#u64) (by omega) (by omega) (by omega)).trans m.scR1.2
  have xnow : bL.mem x (bL.nodeA x layout.node.CUR_TIME) = p.now := by
    rw [nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]; exact m.curTime
  have xcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64 := by
    rw [nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]; exact m.consumed
  have rr : RRSc bst x p.sc (bL.mem x (bL.nodeA x layout.node.CUR_TIME)) :=
    { per := xPer
      act := by rw [show bL.rmax x p.sc = bL.mem x (maxA p.sc) from rfl, xMax]; decide
      ht := by
        rw [show bL.rhead x p.sc = bL.mem x (headA p.sc) from rfl, show bL.rtail x p.sc = bL.mem x (tailA p.sc) from rfl,
          xHead, xTail]
        decide
      rdy := by
        rw [show bL.rhead x p.sc = bL.mem x (headA p.sc) from rfl, xHead, xnow]
        show bL.mem x (rtA p.sc 0#u64) ≤ p.now
        rw [xRt]
        exact (UScalar.le_equiv _ _).2 ht0 }
  -- the TCB words
  have xr : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → K'.val ≠ 528 → bL.mem x (wa p.t K') = bL.mem z (wa p.t K') :=
    fun K' h8 hl hn => by
      have e : (wa p.t K').val = p.t.val + K'.val := waV (by omega)
      exact kx _ (by unfold Aligned; omega) (by omega)
  have xt : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → bL.mem x (wa p.r K') = bL.mem z (wa p.r K') :=
    fun K' h8 hl => by
      have e : (wa p.r K').val = p.r.val + K'.val := waV (by omega)
      have := M.trne
      exact kx _ (by unfold Aligned; omega) (by omega)
  have xrp : bL.mem x (prioA p.t) = 255#u64 := by
    have e : prioA p.t = wa p.t 3448#u64 := rfl
    rw [e, xr _ (by simp) (by simp) (by simp)]; exact tPrio
  have xra : bL.mem x (affA p.t) = bL.cpu x := by
    have e : affA p.t = wa p.t 3520#u64 := rfl
    rw [e, xr _ (by simp) (by simp) (by simp), hc]; exact tAff
  have xst : bL.mem x (stA p.r) = sched.TS_RUNNING := by
    rw [stA_eq, xt _ (by simp) (by simp), ← stA_eq]; exact rSt
  have xinq : bL.mem x (inqA p.r) = sched.Q_QUEUED := by
    rw [inqA_eq, xt _ (by simp) (by simp), ← inqA_eq]; exact rInq
  have xty : bL.mem x (yieldA p.r) = 0#u64 := (xt 3472#u64 (by simp) (by simp)).trans rYld
  have xsc : bL.mem x (scA p.r) = p.rsc := (xt 3464#u64 (by simp) (by simp)).trans rSc
  have xpt : bL.mem x (prioA p.r) = 255#u64 := (xt 3448#u64 (by simp) (by simp)).trans ((show bL.mem z (wa p.r 3448#u64) = 255#u64 from m.rPrio))
  have xat : bL.mem x (affA p.r) = bL.cpu x := ((xt 3520#u64 (by simp) (by simp)).trans (show bL.mem z (wa p.r 3520#u64) = bL.cpu z from m.rAff)).trans hc.symm
  have xfl : bL.mem x (wa p.r 3456#u64) = 0#u64 := (xt 3456#u64 (by simp) (by simp)).trans rFlags
  have xcn : capA bst x (slotIdx p.r 0#u64) = .CNode p.cn 13#u64 51#u64 0#u64 := by
    have hta := M.tr
    have eS : slotIdx p.r 0#u64 = wa p.r 0#u64 := by
      apply UScalar.eq_of_val_eq
      rw [slotIdx_val (by have := hta.fits; simp; omega) (by simp), Endp.tw_val hta (by simp)]; simp
    have e8 : wa (slotIdx p.r 0#u64) 8#u64 = wa p.r 8#u64 := by
      rw [eS]; apply UScalar.eq_of_val_eq
      rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
      have := hta.fits; simp [U64.size_def, U64.numBits]; omega
    have h := rCn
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
  have hq0 : SCq bst z g1.H.omega p.sc (g1.H.scBits p.sc) := BlkOK.scq blk m.scIn
  have hqs : SCq bst z g1.H.omega p.rsc (g1.H.scBits p.rsc) := BlkOK.scq blk m.rscIn
  have hSCin : SCin bst z g1.H.omega p.rsc (g1.H.scBits p.rsc) := ⟨hqs.1 hsz, hqs.2.1⟩
  have xhq : SCq bst x g1.H.omega p.sc (g1.H.scBits p.sc) := by rw [hx]; exact SCq.wrFip sq R.inT hq0
  have xSCin : SCin bst x g1.H.omega p.rsc (g1.H.scBits p.rsc) := by rw [hx]; exact SCin.wrFip sq R.inT hSCin
  have hba : p.sc ∈ Ac := (hSC.act p.sc m.scIn).2 hmz
  have hne : p.rsc ≠ p.sc := fun e => by have := congrArg UScalar.val e; have := m.dScs; omega
  have xhi : bL.rhead x p.sc = 0#u64 := xHead
  have xti : bL.rtail x p.sc = 1#u64 := xTail
  have hQt : Q (bL.cpu x) 255#u64 = [p.r] := by
    rw [hc]; exact ReadyQueues.eq_single_of_words hTP (sq.ready _ sq.cur) rIn rQ
  have xbud : BudArchOK a x (fun m' => (0#u64).val ≤ (bL.mem x (raA p.sc 0#u64)).val ∧
      m'.val ≤ (bL.mem x (raA p.sc 0#u64)).val - (0#u64).val ∧
        m'.val ≤ (wa (bL.mem x (raA p.sc 0#u64)) (bL.mem x (raA p.sc 1#u64))).val) := by
    intro a1 hn mb hmb
    obtain ⟨mb', emb', hv⟩ := specEx (Wit2.ar1_minBudget a1)
    have e : mb = mb' := by have := hmb.symm.trans emb'; simpa using this
    have hm := hmin mb (by rw [e]; exact hv)
    rw [xRa, xRaT, ha1]
    have h0 : wa p.a0 0#u64 = p.a0 := by
      apply UScalar.eq_of_val_eq; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    rw [h0]
    exact ⟨by simp, by simpa using hm, hm⟩
  have xtr : bL.rperiod x p.rsc = 0#u64 :=
    (wS layout.sc.PERIOD _ rfl (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD])).trans m.rscPeriod
  have xtact : bL.rmax x p.rsc ≠ 0#u64 := by
    have h := (wS layout.sc.REFILL_MAX _ rfl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).trans m.rscMax
    show bL.mem x (maxA p.rsc) ≠ 0#u64
    intro e; exact m.rscMax0 (h.symm.trans e)
  -- the root SC and the new SC are disjoint objects
  have h128 : ∀ c ∈ g1.H.scs, 128 ≤ 2 ^ g1.H.scBits c := fun c hc => by
    have h7 := (hO.sc c hc).2
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ g1.H.scBits c := Nat.pow_le_pow_right (by norm_num) h7
  have dsc := hO.scDisj p.rsc m.rscIn p.sc m.scIn hne
  have hr128 := h128 p.sc m.scIn
  have hnodeV : ∀ o : U64, o.val < 4288 → (bL.nodeAt x (bL.cpu x) o).val = (bL.nodeBase x (bL.cpu x)) + o.val :=
    fun o ho => nodeAt_val hNx ho
  have htY : ∀ w, Aligned w → InSC p.rsc (g1.H.scBits p.rsc) w → ¬ YChgW bst x p.sc 0#u64 1#u64 w := by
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
      rw [waL p.sc layout.sc.CONSUMED 8 (by simp [layout.sc.CONSUMED]) (by omega)] at ev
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
  have scK := hSC.scKs p.sc m.scIn
  have hdtY : ¬ YChgW bst x p.sc 0#u64 1#u64 (wa (bL.ksb x) layout.ks.DOMAIN_TIME) := by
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
      rw [waL p.sc layout.sc.CONSUMED 8 (by simp [layout.sc.CONSUMED]) (by omega)] at ev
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
  -- the entry
  have ctxz : RunCtx0 bst g1.H.tcbs p.t p.sc p.cp (usrS4 p.t z [] []) := R
  have hx' : x = bL.wr (usrS4 p.t z [] []) (Endp.regA p.t layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem (usrS4 p.t z [] []) (regWA p.t layout.reg.NEXT_IP)) 4#u64) := hx
  have hqx : SchedQueuesInv bst g1.H.tcbs g1.Cs g1.H.omega g1.H x Q Rq := sqx
  have tne : p.r ≠ p.t := fun e => M.trne (congrArg UScalar.val e).symm
  obtain ⟨b, y, a', step, hsys, R0, ex, hni, hW⟩ := rc_yield_step0 (ts := sched.TS_RUNNING) (K' := 512#u64) (Kt := Kt) (Re := Re) (KLv := KLv) (n0 := n0) (ia := ia) (ie := ie)
    (K := K) (extra := extra) (gslot := gslot) g1 (T := g1.H.tcbs) (Cs := g1.Cs) (Ω := g1.H.omega) (Sg := g1.H.frame) (Ac := Ac)
    (H := g1.H) (s := usrS4 p.t z [] []) (x := x) (a := a) (Q := Q) (R := Rq) (zo := g1.H.scBits p.sc) (zt := g1.H.scBits p.rsc)
    (osc := p.sc) (tsc := p.rsc) (hi := 0#u64) (ti := 1#u64) (c := 0#u64) (t := p.r) (cn := p.cp) (r := p.t)
    (tcn := p.cn) ctxz hx'
    (by obtain ⟨a1, hn⟩ := hclk; exact ⟨a1, by rw [nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]; exact hn⟩)
    hqx hB hS sqx.omega rr xhq
    (by rw [nd _ (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])]; exact hidl)
    xhi xti xcons m.sc0 hba xbud xrp xra hQt xst (Or.inr ⟨rfl, rfl⟩) xinq xty xsc m.rsc0 hne xpt xat xSCin xtr xtact htY
    (fun e => hIdle (eidle.symm.trans e)) rIn xfl xcn hdt hdtY
  have ni : bL.idleW z ≠ bL.curW z := by rw [R.cur]; exact R.nidle
  -- the run and the exit state: the user step writes nothing
  have e0z : usrS4 p.t z [] [] = z := rfl
  rw [e0z] at step hsys
  have u : UserRegs bst g1.H.tcbs z z := e0z ▸ usrReg_userRegs R.inT (rl := []) (fun q hq => absurd hq List.not_mem_nil) z
  have uv : UserVcpu bst g1.Vc z z := UserVcpu.refl _
  have hWe : ∀ b ∈ (∅ : Set U64), b ∈ g1.Uq ∧ FrBw g1.H g1.OS b ∧ FrCw bst g1.OS z b := fun b hb => hb.elim
  have we : WritesIn bst z z (fun b => b ∈ (∅ : Set U64)) := WritesIn.refl _ _
  have fin : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y ∧
      S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y := by
    refine ⟨S1aRunG.next prev ni hWe we hSP u uv (S1aStepG.same step), ?_⟩
    have E0 := S1aExitState.user exit ni hWe we hSP
    have E1 := (S1aEntryState.userRegs E0 u).1
    have E2 := (S1aEntryState.userVcpu E1 uv).1
    exact S1aStepG.exit Wit2.ar1_total E2 (S1aStepG.same step)
  -- `SysPlace` at the exit: the `Yield` entry keeps it
  have hplace : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y extra gslot := by
    have hpre : S1aPre bst AR1 z a (fun _ _ => True) := by
      obtain ⟨a1, hn⟩ := hclk
      obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
      obtain ⟨hcle, hmbc, -⟩ := xbud a1 (by rw [nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]; exact hn) mb hmb
      have en : ∀ o, bL.nodeAt z (bL.cpu z) o = bL.nodeA x o := fun o => by
        unfold LawfulStore.nodeA
        rw [hc, nodeAt_of_ksb hk]
      refine rc_prefix0 (h := 0#u64) (amt := bL.mem x (raA p.sc 0#u64)) (mb := mb) R hn
        (by rw [← hx, en]; exact nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
        (by rw [← hx]; exact xhi) (by rw [← hx]; rfl) hmb (by rw [← hx, en, xcons]; exact hcle)
        (by rw [← hx, en, xcons]; exact hmbc) (fun _ _ => True) trivial
    have E0 := S1aExitState.user exit ni hWe we hSP
    obtain ⟨⟨Ac2, Ub2, D⟩, hP, hU, hC, ni', hRV⟩ := E0
    have pl := syscall.syscall.yield.place (st := bst) Wit2.ar1_total a D hP hU hC ni' hRV
      (WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
        ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
          obtain ⟨s2, a2⟩ := r
          simp only [WP.uncurry'_pair] at hr ⊢
          exact hr.1⟩)
    rw [hsys] at pl
    simpa only [WP.spec_ok, WP.uncurry'_pair] using pl
  -- the root thread at `y`: queued by `YieldExit`, its state word outside the write set
  have curx : bL.curW x = p.t :=
    (nd layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans R.cur
  have exK := ex
  obtain ⟨-, -, -, einv, ecs, econs, eact, erep, -, einqr, esc8, era, erat, eidl, eks, ecp, -, etm, erh⟩ := ex
  rw [curx] at einqr
  have stv : (stA p.t).val = p.t.val + 3328 := vStA R.taddr
  have hT : TcbPlaced g1.H.tcbs := hqx.tcbs
  have hNx' : NodePlaced bst g1.H.tcbs x (bL.cpu x) := hqx.nodes _ hqx.cur
  have nW : ¬ YieldW bst x Q p.sc 0#u64 1#u64 p.r (stA p.t) := by
    have e : stA p.t = wa p.t 3328#u64 := stA_eq _
    have h1 : ¬ RB bst x Q p.sc 0#u64 1#u64 (stA p.t) := by
      rw [e]
      refine rb_tcb hqx hqx.omega ?_ ?_ ?_ R.inT (by simp) (by simp) (by simp) (fun _ => by simp)
      · have h := eaR layout.sc.CONSUMED _ rfl (by simp [layout.sc.CONSUMED]) (by simp [layout.sc.CONSUMED])
        exact inR _ h.1 h.2.1 h.2.2
      · exact inR _ (by have := raH.1; omega) (by omega) (by have := raH.2; omega)
      · exact inR _ (by have := raT.1; omega) (by omega) (by have := raT.2; omega)
    have n := qfoot_field (L := bL) (s := x) (W := [p.r, p.t]) (c := bL.cpu x) (P := ChooseSwitchOff) (t := p.r) (y := p.t)
      (K := 3328#u64) hT (fun w hw => by simp at hw; rcases hw with rfl | rfl; exacts [rIn, R.inT]) hNx' hNx' rIn R.inT
      (by simp) (by simp) (by simp) (fun _ => by simp)
    have h2 : ¬ ChooseSwitchW bst x (bL.curW x) p.r (stA p.t) := by
      rw [curx, e]
      rintro (h | h | h)
      · exact n (Or.inl h)
      · exact n (Or.inr (Or.inr (Or.inl h)))
      · exact n (Or.inr (Or.inl h))
    have h3 : stA p.t ≠ wa p.r 512#u64 := fun h => by
      have ev := congrArg UScalar.val h
      rw [stv, waV (u := p.r) (k := 512#u64) (by simp; omega)] at ev
      simp at ev
      have := M.trne
      omega
    have h4 : stA p.t ≠ stA p.r := fun h => by
      have ev := congrArg UScalar.val h
      rw [stv, stA_eq, waV (u := p.r) (k := 3328#u64) (by simp; omega)] at ev
      simp at ev
      exact M.trne (by omega)
    rintro ((h | h) | (h | h))
    exacts [h1 h, h2 h, h3 h, h4 h]
  have rrun : bL.mem y (stA p.t) = sched.TS_RUNNING := by
    rw [hW.mem_eq (by unfold Aligned; omega) nW, stA_eq, xr _ (by simp) (by simp) (by simp), ← stA_eq]; exact R.run
  have rq : Q255Words (st := bst) y (bL.cpu y) p.t := by
    refine ReadyQueues.q255_words (einv.ready _ einv.cur) ?_
    rw [ecp, Function.update_self, Function.update_self, curx]
  have wr7 : WritesIn bst z y (Step7W p.t p.r p.sc 0#u64 1#u64 z) := by
    have hW' : WritesIn bst x y (YieldW bst x (fun _ _ => [p.r]) p.sc 0#u64 1#u64 p.r) :=
      hW.mono (fun b hb => by
        have e : Q (bL.mem x (affA (bL.curW x))) (bL.mem x (prioA (bL.curW x))) = [p.r] := by
          rw [curx, xra, xrp]; exact hQt
        unfold YieldW RB at hb ⊢
        rw [e] at hb
        exact hb)
    have h0 : WritesIn bst z x (fun b => b = Endp.regA p.t layout.reg.FAULT_IP) :=
      ⟨hk, hc, fun b ab hb => by rw [hx]; exact bL.mem_wr_ne haF ab (fun e => hb (UScalar.eq_of_val_eq e.symm))⟩
    refine (h0.trans hW').mono (fun b hb => ?_)
    unfold Step7W
    rw [← hx]
    exact hb
  have vals : Step7Vals p.rsc p.sc 0#u64 1#u64 z y := by
    have nA : ∀ o, bL.nodeA y o = bL.nodeA x o := fun o => by
      unfold LawfulStore.nodeA; rw [ecp, nodeAt_of_ksb eks]
    have zH : bL.mem x (raA p.sc 0#u64) = bL.mem z (raA p.sc 0#u64) := rrw _ (by omega) (by omega) (by omega)
    have zT : bL.mem x (raA p.sc 1#u64) = bL.mem z (raA p.sc 1#u64) := rrw _ (by omega) (by omega) (by omega)
    refine ⟨by rw [era, zH, zT], erat, ?_, ?_, eact, ?_, ?_, ?_, eidl.trans eidle⟩ -- audit:anon-ok ∧, no structure
    · rw [nA]; exact ecs
    · rw [nA]; exact econs
    · rw [nA]; exact erep
    · rw [nA]; exact etm
    · rw [nA]; exact erh
  have xib : ∃ jv : U64, bL.mem x (wa p.r 3512#u64) = jv ∧ jv &&& 4095#u64 = 0#u64 :=
    ⟨iv, (xt 3512#u64 (by simp) (by simp)).trans rIbv.1, rIbv.2⟩
  have xibc : capA bst x (slotIdx p.r 2#u64) = .Frame ib .Small 3#u64 false false false 0#u64 0#u64 := by
    have hta := M.tr
    have e2 : slotIdx p.r 2#u64 = wa p.r 64#u64 := by
      apply UScalar.eq_of_val_eq
      rw [slotIdx_val (by have := hta.fits; simp; omega) (by simp), Endp.tw_val hta (by simp)]; simp
    have e8 : wa (slotIdx p.r 2#u64) 8#u64 = wa p.r 72#u64 := by
      rw [e2]; apply UScalar.eq_of_val_eq
      rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
      have := hta.fits; simp [U64.size_def, U64.numBits]; omega
    have h := rIbc
    unfold capA at h ⊢
    rw [e8, e2] at h ⊢
    rw [xt 64#u64 (by simp) (by simp), xt 72#u64 (by simp) (by simp)]
    exact h
  have RY : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y :=
    YieldExitK.runCtx exK rIn (fun e => hIdle (eidle.symm.trans e)) xfl xty xsc xcn xib xibc
  have sc8 : bL.mem y (wa p.sc layout.sc.CONSUMED) = bL.mem z (wa p.sc layout.sc.CONSUMED) := by
    have e8 : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    have v : (wa p.sc layout.sc.CONSUMED).val = p.sc.val + 8 := waL p.sc _ 8 e8 (by omega)
    have xz : bL.mem x (wa p.sc layout.sc.CONSUMED) = bL.mem z (wa p.sc layout.sc.CONSUMED) :=
      kx _ (by unfold Aligned; omega) (by have := S.scT; omega)
    rw [esc8, xz]
    exact UScalar.eq_of_val_eq (by
      rw [core.num.U64.wrapping_add_val_eq]
      have : (bL.mem z (wa p.sc layout.sc.CONSUMED)).val < UScalar.size UScalarTy.U64 := by
        have := (bL.mem z (wa p.sc layout.sc.CONSUMED)).hSize
        omega
      simpa using Nat.mod_eq_of_lt this)
  exact ⟨y, fin.1, fin.2, RY, ⟨b, a', hsys⟩, rrun, einqr, rq, wr7, vals, sc8, hplace⟩ -- audit:anon-ok ∃/∧, no structure

end

end Fl4ProofsA64.P3.Wit

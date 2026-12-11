import Fl4ProofsA64.P3.S1aMainSeam56
import Fl4ProofsA64.P3.S1aMainStep6
import Fl4ProofsA64.P3.S1aMainQ
import Fl4ProofsA64.P3.S1aMainW6
import Fl4ProofsA64.P3.S1aMainFrame7

/-!
P3 (aarch64, W36 slot 2): **step 6 of the main line** (**`main_step6`**): from the exit of step 5 with `Main6`, the user
step and the `TCBWriteRegisters(resume)` entry extend the run, and `t` is in the `(cpu, 255)` ready queue.

Premises: [P] `hP` (`ArchPlat`), `hclk` (`ClockStill`); [W] `hrdy` (`t`'s SC is ready: its head refill time is not after
`now`), `hbud` (`BudArchOK`: both heads cover the minimal budget); [g] `U` (`Usr6`: a mapped user page, and the
registers the user step writes are off every `OS` slot); step-5 exit facts not in `Main6`: `RunCtx`, `SysPlace`.
The premises are not shown satisfiable together **[V?]**. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- The registers of step 6: invoke root slot 1001, label `TCBWriteRegisters`, resume, two registers (`ip`, `sp`). -/
def rl6 (ip sp : U64) : List (U64 × U64) :=
  [(layout.reg.CAP, 1001#u64), (layout.reg.X1, 12292#u64), (layout.reg.X2, 1#u64), (layout.reg.X3, 2#u64),
    (layout.reg.X4, ip), (layout.reg.X5, sp)]

theorem rl6_lt (ip sp : U64) : ∀ q ∈ rl6 ip sp, q.1.val < 37 := by
  intro q hq
  simp only [rl6, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]

theorem rl6_nodup (ip sp : U64) : ((rl6 ip sp).map Prod.fst).Nodup := by
  simp [rl6, layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]

/-- The queue invariant over writes of saved registers of a TCB. -/
theorem sqi_usrReg {S : Type} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {T Cs Ω : Set U64}
    {Q : U64 → U64 → List U64} {R : U64 → List U64} {r : U64} (hr : r ∈ T) (hT : TcbAddr r) :
    ∀ (rl : List (U64 × U64)) (s : S), (∀ q ∈ rl, q.1.val < 37) → SchedQueuesInv st T Cs Ω H s Q R →
      SchedQueuesInv st T Cs Ω H (usrReg st r s rl) Q R := by
  intro rl
  induction rl with
  | nil => exact fun _ _ h => h
  | cons q l ih =>
    intro s hq h
    have h37 := hq q (List.mem_cons_self ..)
    have ev := Endp.regA_val hT (i := q.1) h37
    have hf := hT.fits
    obtain ⟨k, eK⟩ : ∃ k : U64, k.val = 256 + 8 * q.1.val :=
      ⟨wa 256#u64 (core.num.U64.wrapping_mul q.1 8#u64), by
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
        simp [U64.size_def, U64.numBits]; omega⟩
    have e : Endp.regA r q.1 = wa r k := by
      apply UScalar.eq_of_val_eq
      rw [ev, waL _ _ _ eK (by omega)]; omega
    refine ih _ (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) ?_
    rw [e]
    exact inv_wr_field h hr (by omega) (by omega) (by omega)

/-- **[g] The user step of step 6.** -/
structure Usr6 (g1 : S1aG BS) (p : MainP) (y : BS) (ip sp : U64) : Prop where
  page : UsrPage g1 y []
  os : ∀ b, UsrAW [] (rl6 ip sp) p.r b → ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32)

set_option maxHeartbeats 4000000 in
/-- **Step 6 of the main line** (module docstring). -/
theorem main_step6 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} {g g1 : S1aG BS} {s y : BS} (p : MainP) {ib ip sp : U64}
    (prev : S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 y)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (R : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y) (m : Main6 g1.H p y)
    (hP : ∃ hPl : ArchPlat AR1, n0 = hPl.ipa) (a : WA) (hclk : ClockStill (st := bst) AR1 a y)
    (hrdy : p.t0.val ≤ p.now.val)
    (hbud : BudArchOK a y (fun mb => mb.val ≤ p.hA.val ∧ mb.val ≤ p.a0.val))
    (hSP : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y extra gslot)
    (U : Usr6 g1 p y ip sp) :
    ∃ z : BS,
      S1aRunG bst AR1 Kt Re KLv n0 ia ie K g s g1 z ∧
      S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty z ∧
      RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib z ∧
      Q255Words (st := bst) z (bL.cpu y) p.t ∧
      bL.mem z (stA p.t) = sched.TS_RESTART ∧ bL.mem z (inqA p.t) = sched.Q_QUEUED ∧
      bL.mem z (wa p.t 528#u64) = ip ∧ bL.mem z (wa p.t 512#u64) = ip ∧ bL.mem z (wa p.t 504#u64) = sp ∧
      bL.mem z (bL.nodeAt y (bL.cpu y) layout.node.CONSUMED) = 0#u64 ∧
      (∀ b ∈ g1.H.omega, bL.mem z b = bL.mem y b) ∧
      (∀ u, (u = p.r ∨ u = p.t) → ∀ K : U64, K.val % 8 = 0 → K.val < 4096 → ¬ W6Off K.val →
        bL.mem z (wa u K) = bL.mem y (wa u K)) ∧
      (∀ o : U64, o.val < 136 → o.val % 8 = 0 → ¬ W6NOff o.val →
        bL.mem z (bL.nodeAt y (bL.cpu y) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o)) ∧
      WritesIn bst y z (fun b => UsrAW [] (rl6 ip sp) p.r b ∨
        WrResW bst (rcPre (usrS4 p.r y [] (rl6 ip sp)) p.r) p.r p.t b) ∧
      (∃ a' : WA, syscall.syscall bst AR1 (usrS4 p.r y [] (rl6 ip sp)) a fl4_abi.syscall.SysSend false = ok (false, z, a')) ∧
      bL.mem z (faultA p.t) = 0#u64 := by
  have M := m.dRsc
  have hr := M.tr
  have hrf := hr.fits
  have hr12 := hr.align
  have fsc := m.dSc.scFit
  have frsc := M.scFit
  have fcn := M.cnFit
  have htf := M.tt.fits
  have ht12 := M.tt.align
  have c8 := m.old.cnAl
  have s8 := m.old.scAl
  have r8 := m.old.rscAl
  have hrl := rl6_lt ip sp
  have hal : ∀ q ∈ ([] : List (U64 × U64)), Aligned q.1 := fun q hq => absurd hq List.not_mem_nil
  obtain ⟨Q, Rq, sq⟩ := sqi_of_exit exit
  have hTP : TcbPlaced g1.H.tcbs := sq.tcbs
  have q0 : Q (bL.cpu y) 255#u64 = [] :=
    ReadyQueues.nil_of_head hTP (sq.ready _ sq.cur) (by simp) m.qEmpty
  have Rs : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib (usrS4 p.r y [] (rl6 ip sp)) :=
    (R.usrBuf hal (fun q hq => absurd hq List.not_mem_nil)).usrReg hTP hrl
  have hx : rcPre (usrS4 p.r y [] (rl6 ip sp)) p.r =
      bL.wr (usrS4 p.r y [] (rl6 ip sp)) (Endp.regA p.r layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem (usrS4 p.r y [] (rl6 ip sp)) (regWA p.r layout.reg.NEXT_IP)) 4#u64) := rfl
  have wU : WritesIn bst y (rcPre (usrS4 p.r y [] (rl6 ip sp)) p.r) (UsrAW [] (rl6 ip sp) p.r) :=
    usr_writes hr hal hrl y
  have sqx : SchedQueuesInv bst g1.H.tcbs g1.Cs g1.H.omega g1.H (rcPre (usrS4 p.r y [] (rl6 ip sp)) p.r) Q Rq := by
    rw [hx]
    exact sqi_fip (sqi_usrReg R.inT hr (rl6 ip sp) y hrl sq) R.inT
  have rg : ∀ i v : U64, (i, v) ∈ rl6 ip sp → bL.mem (rcPre (usrS4 p.r y [] (rl6 ip sp)) p.r) (regWA p.r i) = v :=
    fun i v hm => usr_regRd hr hrl (rl6_nodup ip sp) (fun q hq => by
      simp only [rl6, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [layout.reg.CAP, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]) _ hm
  generalize ex : rcPre (usrS4 p.r y [] (rl6 ip sp)) p.r = x at hx wU sqx rg ⊢
  have hk : bL.ksb x = bL.ksb y := wU.1
  have hc : bL.cpu x = bL.cpu y := wU.2.1
  -- a word outside the saved registers of `r`
  have kx : ∀ b : U64, Aligned b → (b.val < p.r.val + 256 ∨ p.r.val + 552 ≤ b.val) → bL.mem x b = bL.mem y b :=
    fun b ab h => wU.2.2 b ab (by
      rintro (⟨q, hq, -⟩ | ⟨q, hq, e⟩ | e)
      · exact absurd hq List.not_mem_nil
      · have h37 := hrl q hq
        have := Endp.regA_val hr (i := q.1) h37
        have := congrArg UScalar.val e
        omega
      · have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
        have := Endp.regA_val hr (i := layout.reg.FAULT_IP) (by omega)
        have := congrArg UScalar.val e
        omega)
  have al : ∀ (u K' : U64), u.val % 8 = 0 → K'.val % 8 = 0 → u.val + K'.val < 2 ^ 64 → Aligned (wa u K') :=
    fun u K' hu hk' hf => by unfold Aligned; rw [waV hf]; omega
  have xr : ∀ K' : U64, K'.val % 8 = 0 → (K'.val < 256 ∨ 552 ≤ K'.val) → K'.val < 4096 →
      bL.mem x (wa p.r K') = bL.mem y (wa p.r K') := fun K' h8 h hlt => by
    have e : (wa p.r K').val = p.r.val + K'.val := waV (by omega)
    exact kx _ (al _ _ (by omega) h8 (by omega)) (by omega)
  have xt : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → bL.mem x (wa p.t K') = bL.mem y (wa p.t K') := fun K' h8 hlt => by
    have e : (wa p.t K').val = p.t.val + K'.val := waV (by omega)
    have := M.trne
    have := M.tt.align
    exact kx _ (al _ _ (by omega) h8 (by omega)) (by omega)
  -- the words of an SC
  have xsc : ∀ (c : U64), c.val % 8 = 0 → c.val + 128 ≤ 2 ^ 64 → (c.val + 128 ≤ p.r.val ∨ p.r.val + 4096 ≤ c.val) →
      c ∈ g1.H.scs → bL.mem y (maxA c) ≠ 0#u64 → ∀ b : U64, b.val % 8 = 0 → c.val ≤ b.val → b.val < c.val + 128 →
      bL.mem x b = bL.mem y b ∧ b ∈ g1.H.omega := fun c h8 hf hd hin hm b b8 h1 h2 =>
    ⟨kx b b8 (by omega), (sc_words exit hin hm b8 h1 h2).1⟩
  have hmr : bL.mem y (maxA p.rsc) ≠ 0#u64 := by rw [m.old.rscMax]; exact m.old.rscMax0
  have hms : bL.mem y (maxA p.sc) ≠ 0#u64 := by rw [m.old.scMax]; decide
  have rscW := xsc p.rsc r8 frsc M.scR m.old.rscIn hmr
  have scW := xsc p.sc s8 fsc m.dSc.scR m.old.scIn hms
  have ea : ∀ (c K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 → c.val % 8 = 0 → c.val + 128 ≤ 2 ^ 64 →
      (wa c K').val % 8 = 0 ∧ c.val ≤ (wa c K').val ∧ (wa c K').val < c.val + 128 := fun c K' n e h8 hl hc8 hf => by
    rw [waL c K' n e (by omega)]; omega
  have rscK : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      bL.mem x (wa p.rsc K') = bL.mem y (wa p.rsc K') ∧ wa p.rsc K' ∈ g1.H.omega := fun K' n e h8 hl =>
    let h := ea p.rsc K' n e h8 hl r8 frsc
    rscW _ h.1 h.2.1 h.2.2
  have scK : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      bL.mem x (wa p.sc K') = bL.mem y (wa p.sc K') ∧ wa p.sc K' ∈ g1.H.omega := fun K' n e h8 hl =>
    let h := ea p.sc K' n e h8 hl s8 fsc
    scW _ h.1 h.2.1 h.2.2
  have rMax : bL.mem x (maxA p.rsc) = bL.mem y (maxA p.rsc) ∧ maxA p.rsc ∈ g1.H.omega :=
    rscK layout.sc.REFILL_MAX _ rfl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])
  have rHead : bL.mem x (headA p.rsc) = bL.mem y (headA p.rsc) ∧ headA p.rsc ∈ g1.H.omega :=
    rscK layout.sc.REFILL_HEAD _ rfl (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])
  have sTcb : bL.mem x (scTcbA p.sc) = bL.mem y (scTcbA p.sc) ∧ scTcbA p.sc ∈ g1.H.omega :=
    scK layout.sc.TCB _ rfl (by simp [layout.sc.TCB]) (by simp [layout.sc.TCB])
  have sMax : bL.mem x (maxA p.sc) = bL.mem y (maxA p.sc) ∧ maxA p.sc ∈ g1.H.omega :=
    scK layout.sc.REFILL_MAX _ rfl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])
  have sSpor : bL.mem x (sporA p.sc) = bL.mem y (sporA p.sc) ∧ sporA p.sc ∈ g1.H.omega :=
    scK layout.sc.SPORADIC _ rfl (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC])
  have sHead : bL.mem x (headA p.sc) = bL.mem y (headA p.sc) ∧ headA p.sc ∈ g1.H.omega :=
    scK layout.sc.REFILL_HEAD _ rfl (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])
  have hi2 : p.hi.val < 2 := m.old.rscHi2
  have ra := rtA_raA_val (sc := p.rsc) (i := p.hi) r8 frsc hi2
  have s0 := rtA_raA_val (sc := p.sc) (i := 0#u64) s8 fsc (by simp)
  have z0 : (0#u64 : U64).val = 0 := rfl
  have rAmt := rscW (raA p.rsc p.hi) (by omega) (by omega) (by omega)
  have sT0 := scW (rtA p.sc 0#u64) (by omega) (by omega) (by omega)
  have sA0 := scW (raA p.sc 0#u64) (by omega) (by omega) (by omega)
  -- the node and the kernel state
  have nw : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem x (bL.nodeA x o) = bL.mem y (bL.nodeA y o) :=
    fun o ho h8 => by
      have e : bL.nodeA x o = bL.nodeA y o := by unfold LawfulStore.nodeA; rw [hc, nodeAt_of_ksb hk]
      rw [e]
      have hn := M.nR o ho
      have hn' : (bL.nodeA y o).val < p.r.val ∨ p.r.val + 4096 ≤ (bL.nodeA y o).val := hn
      exact kx _ (nodeAt_aligned R.placed ho h8) (by omega)
  have hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64 := by
    rw [nw _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])]; exact m.old.consumed
  have hnow : bL.curTime x = p.now := by
    show bL.mem x (bL.nodeA x layout.node.CUR_TIME) = p.now
    rw [nw _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]; exact m.old.curTime
  have hnowy : bL.curTime y = p.now := m.old.curTime
  have clk : ClockStill (st := bst) AR1 a x := by
    obtain ⟨a1, hn⟩ := hclk
    refine ⟨a1, ?_⟩
    have e : bL.mem x (bL.nodeA x layout.node.CUR_TIME) = bL.mem y (bL.nodeA y layout.node.CUR_TIME) :=
      nw _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
    rw [e]; exact hn
  have ksK : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 100 → KsDisj (wa (bL.ksb y) K') p.idl p.r p.t p.cn →
      bL.mem x (wa (bL.ksb x) K') = bL.mem y (wa (bL.ksb y) K') := fun K' n e h8 hl d => by
    rw [hk]
    have hfit := R.placed.fits
    unfold LawfulStore.nodeBase at hfit
    have := m.old.ksbAl
    have ev : (wa (bL.ksb y) K').val = (bL.ksb y).val + n := waL _ _ n e (by omega)
    have := d.kr
    exact kx _ (by unfold Aligned; omega) (by omega)
  have hcw : bL.mem x (wa (bL.ksb x) layout.ks.CUR_DOMAIN) = p.dom :=
    (ksK _ 8 (by simp [layout.ks.CUR_DOMAIN]) (by omega) (by omega) m.ksCD).trans m.old.curDom
  have hdt : bL.mem x (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ≠ 0#u64 := by
    rw [(ksK _ 16 (by simp [layout.ks.DOMAIN_TIME]) (by omega) (by omega) m.ksDT).trans m.old.domTime]
    exact m.old.domTime0
  have hhi : bL.rhead x p.rsc = p.hi := by
    show bL.mem x (headA p.rsc) = p.hi
    exact rHead.1.trans m.old.rscHead
  have hamt : bL.mem x (raA p.rsc p.hi) = p.hA := rAmt.1.trans m.old.rscRh.2
  have hcle : (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ p.hA.val := by rw [hcons]; simp
  have qx : Q (bL.cpu x) 255#u64 = [] := by rw [hc]; exact q0
  have hcap : obj.Tcb.reg bst p.r x layout.reg.CAP = ok 1001#u64 := by
    rw [tcb_reg_eqA]; exact congrArg ok (rg _ _ (by simp [rl6]))
  have e1001 : (mainSlot p.cn 1001#u64).val = p.cn.val + 32 * 1001 := by
    rw [mainSlot_val (by simp; omega) (by simp)]; simp
  have hslotc : capA bst x (mainSlot p.cn 1001#u64) = .Thread p.t := by
    have e8 : (wa (mainSlot p.cn 1001#u64) 8#u64).val = p.cn.val + 32 * 1001 + 8 := by
      rw [waL _ _ 8 (by simp) (by omega), e1001]
    have cR := M.cnR
    rw [← m.slNew]
    unfold capA
    rw [kx (mainSlot p.cn 1001#u64) (by unfold Aligned; omega) (by omega),
      kx (wa (mainSlot p.cn 1001#u64) 8#u64) (by unfold Aligned; omega) (by omega)]
  have hractive : bL.mem x (maxA p.rsc) ≠ 0#u64 := by rw [rMax.1]; exact hmr
  have hpr : bL.mem x (prioA p.r) = 255#u64 := by
    have e : prioA p.r = wa p.r 3448#u64 := UScalar.eq_of_val_eq (by rw [prioA_val hr, waL _ _ 3448 (by simp) (by omega)])
    have h := m.old.rPrio
    rw [e] at h ⊢
    rw [xr _ (by simp) (by simp) (by simp)]; exact h
  have har : bL.mem x (affA p.r) = bL.cpu x := by
    rw [hc, affA_eq, xr _ (by simp) (by simp) (by simp), ← affA_eq]; exact m.old.rAff
  have tne : p.t ≠ p.r := fun e => M.trne (congrArg UScalar.val e)
  have hvcpu : bL.mem x (wa p.t 3664#u64) = 0#u64 := (xt _ (by simp) (by simp)).trans m.tRunVcpu
  have hst : bL.mem x (stA p.t) = sched.TS_INACTIVE := by
    rw [stA_eq, xt _ (by simp) (by simp), ← stA_eq]; exact m.tState
  have hinq : bL.mem x (inqA p.t) = 0#u64 := (xt 3592#u64 (by simp) (by simp)).trans m.tInq
  have hsct : bL.mem x (scA p.t) = p.sc := by
    have e : scA p.t = wa p.t 3464#u64 := UScalar.eq_of_val_eq (by rw [vScA M.tt, waL _ _ 3464 (by simp) (by omega)])
    have h := m.tSc
    rw [e] at h ⊢
    rw [xt _ (by simp) (by simp)]; exact h
  have hbound : bL.mem x (scTcbA p.sc) = p.t := sTcb.1.trans m.scTcbT
  have hactive : bL.mem x (maxA p.sc) ≠ 0#u64 := by rw [sMax.1]; exact hms
  have hnsp : bL.mem x (sporA p.sc) = 0#u64 := sSpor.1.trans m.old.scSpor
  have haff : bL.mem x (affA p.t) = bL.cpu x := by
    rw [hc, affA_eq, xt _ (by simp) (by simp), ← affA_eq]; exact m.tAff
  have hpt : bL.mem x (prioA p.t) = 255#u64 := by
    have e : prioA p.t = wa p.t 3448#u64 := UScalar.eq_of_val_eq (by rw [prioA_val M.tt, waL _ _ 3448 (by simp) (by omega)])
    have h := m.tPrio
    rw [e] at h ⊢
    rw [xt _ (by simp) (by simp)]; exact h
  have hdom : bL.mem x (domA p.t) = bL.mem x (wa (bL.ksb x) layout.ks.CUR_DOMAIN) := by
    rw [hcw]; exact (xt 3432#u64 (by simp) (by simp)).trans m.tDom
  have hthi : bL.rhead x p.sc = 0#u64 := by
    show bL.mem x (headA p.sc) = 0#u64
    exact sHead.1.trans m.old.scHead
  have hready : (bL.mem x (rtA p.sc 0#u64)).val ≤ (bL.curTime x).val := by
    rw [sT0.1, m.old.scR0.1, hnow]; exact hrdy
  have hmin : BudArchOK a x (fun mb =>
      mb.val ≤ p.hA.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ∧ mb.val ≤ (bL.mem x (raA p.sc 0#u64)).val) := by
    intro a1 hn mb hmb
    have hn' : AR1.now a = ok (bL.curTime y, a1) := by rw [hnowy, ← hnow]; exact hn
    have h := hbud a1 hn' mb hmb
    rw [hcons, sA0.1, m.old.scR0.2]
    exact ⟨by simpa using h.1, h.2⟩
  have hcn : p.cn.val + 32 * 8192 ≤ 2 ^ 64 := by omega
  obtain ⟨z, a', hstep, hsys, R', sq', z1, z2, z3, z4, z5, z6, wz, ft⟩ := rc_wr_step (Kt := Kt) (Re := Re) (KLv := KLv) (n0 := n0)
    (ia := ia) (ie := ie) (K := K) (extra := extra) (gslot := gslot) g1 hP (T := g1.H.tcbs)
    (s := usrS4 p.r y [] (rl6 ip sp)) (x := x) (a := a) (t := p.t) (tsc := p.sc) (cptr := 1001#u64)
    (slot := mainSlot p.cn 1001#u64) (hi := p.hi) (amt := p.hA) (thi := 0#u64)
    Rs hx clk hhi hamt hcle sqx qx hcap (rg _ _ (by simp [rl6])) (rg _ _ (by simp [rl6])) (rg _ _ (by simp [rl6]))
    (by simp) hcn (by simpa using e1001) hslotc m.old.rsc0 hractive rMax.2 hpr har m.tIn tne hvcpu hst hinq hsct
    m.old.sc0 hbound hactive hnsp ⟨sTcb.2, sMax.2, sSpor.2⟩ haff hpt hdom hthi ⟨sHead.2, sT0.2, sA0.2⟩ hready hmin hdt
  have step := run_next_user prev exit (c := p.r) (sc := p.rsc) (cn := p.cn) (ib := ib) (by rw [R.cur]; exact R.nidle)
    R hSP U.page hal hrl U.os hstep
  have e288 : regWA p.r layout.reg.X4 = wa p.r 288#u64 := by
    unfold regWA layout.tcb.REGS layout.reg.X4
    apply UScalar.eq_of_val_eq
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
    simp [U64.size_def, U64.numBits]
  have e296 : regWA p.r layout.reg.X5 = wa p.r 296#u64 := by
    unfold regWA layout.tcb.REGS layout.reg.X5
    apply UScalar.eq_of_val_eq
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
    simp [U64.size_def, U64.numBits]
  have x4 : bL.mem x (wa p.r 288#u64) = ip := e288 ▸ rg _ _ (by simp [rl6])
  have x5 : bL.mem x (wa p.r 296#u64) = sp := e296 ▸ rg _ _ (by simp [rl6])
  rw [hc] at sq' z6
  have qw : Q255Words (st := bst) z (bL.cpu y) p.t :=
    ReadyQueues.q255_words (sq'.ready _ sq.cur) (by simp)
  rw [nodeAt_of_ksb hk] at z6
  have kw := wr6_keep_words (T := g1.H.tcbs) (y := y) (s := x) (z := z) (rl := rl6 ip sp) R.inT m.tIn hr M.tt M.trne hrl
    (sqx.nodes _ sqx.cur) wU wz
  refine ⟨z, step.1, step.2, R', qw, z1, z2, z3.trans x4, z4.trans x4, z5.trans x5, ?_, -- audit:anon-ok
    wr6_keep_omega sqx R.inT m.tIn hrl wU wz, kw.1, kw.2, ?_, ⟨a', hsys⟩, ft⟩
  · refine z6.trans ?_
    have h := hcons
    unfold LawfulStore.nodeA at h
    rw [hc, nodeAt_of_ksb hk] at h
    exact h
  · exact ((wU.mono fun b h => Or.inl h).trans (wz.mono fun b h => Or.inr h)).mono fun b h => h.elim id id

end Fl4ProofsA64.P3

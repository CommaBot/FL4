import Fl4ProofsA64.P3.S1aMainSeg6
import Fl4ProofsA64.P3.S1aMainW6
import Fl4ProofsA64.P3.S1aMainOldBoot

/-!
P3 (aarch64, W36 slot 2): **the seam 6→7** (`Main7`, `main_seam67`).

`Main7 H p z` holds the words and facts the root `Yield` of step 7 reads at the exit `z` of step 6 (`main_step6`): the root SC's `RRSc` words, `t`'s words (`STATE = Restart`, `IN_QUEUES = Queued`, yield word, `SC`, priority, affinity, `FLAGS`, slot 0),
the root thread's priority and affinity, the node's `CUR_TIME`, `CONSUMED`, `IDLE_SC`, the `DOMAIN_TIME` word, and the `(cpu, 255)` ready queue as words (`Q255Words`: `[t]`).
`main_seam67` derives them from `Main6` at the exit `y` of step 5 and the frames `main_step6` returns: the `Ω` words (the SC rings and `DOMAIN_TIME`), the words of `r`/`t` outside `W6Off`, the node words below `136` outside `W6NOff`.

Premises: hypotheses only. No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

/-- **The facts step 7 reads, at the exit `z` of step 6** (module docstring). -/
structure Main7 (H : Heap) (p : MainP) (z : BS) : Prop where
  -- the root SC: a round-robin SC with a ready head and a tail amount `0`
  rscPeriod : bL.mem z (periodA p.rsc) = 0#u64
  rscMax : bL.mem z (maxA p.rsc) = p.mx
  rscHead : bL.mem z (headA p.rsc) = p.hi
  rscTail : bL.mem z (tailA p.rsc) = p.ti
  rscRh : bL.mem z (rtA p.rsc p.hi) = p.hT ∧ bL.mem z (raA p.rsc p.hi) = p.hA
  rscRt : bL.mem z (raA p.rsc p.ti) = p.tA
  -- the new SC
  scPeriod : bL.mem z (periodA p.sc) = 0#u64
  scMax : bL.mem z (maxA p.sc) = 2#u64
  -- the node and the kernel state
  consumed : bL.mem z (bL.nodeA z layout.node.CONSUMED) = 0#u64
  curTime : bL.curTime z = p.now
  idleSc : bL.mem z (bL.nodeA z layout.node.IDLE_SC) ≠ p.rsc
  domTime : bL.mem z (wa (bL.ksb z) layout.ks.DOMAIN_TIME) = p.dtime
  -- the root thread
  rPrio : bL.mem z (prioA p.r) = 255#u64
  rAff : bL.mem z (affA p.r) = bL.cpu z
  -- the thread `t` after step 6
  tState : bL.mem z (stA p.t) = sched.TS_RESTART
  tInq : bL.mem z (inqA p.t) = sched.Q_QUEUED
  tYield : bL.mem z (yieldA p.t) = 0#u64
  tSc : bL.mem z (scA p.t) = p.sc
  tPrio : bL.mem z (prioA p.t) = 255#u64
  tAff : bL.mem z (affA p.t) = bL.cpu z
  tFlags : bL.mem z (wa p.t 3456#u64) = 0#u64
  tCn : capA bst z (slotIdx p.t 0#u64) = .CNode p.cp p.crg p.cg p.cd
  q255 : Q255Words (st := bst) z (bL.cpu z) p.t
  idleW : bL.idleW z = p.idl
  idlNe : p.idl ≠ p.t
  -- the heap and the layout (independent of the state)
  tIn : p.t ∈ H.tcbs
  rscIn : p.rsc ∈ H.scs
  scIn : p.sc ∈ H.scs
  rscMx2 : p.mx = 2#u64
  rscHi2 : p.hi.val < 2
  rscTi2 : p.ti.val < 2
  rscAl : p.rsc.val % 8 = 0
  scAl : p.sc.val % 8 = 0
  dScs : p.sc.val + 128 ≤ p.rsc.val ∨ p.rsc.val + 128 ≤ p.sc.val
  rsc0 : p.rsc ≠ 0#u64
  sc0 : p.sc ≠ 0#u64
  domTime0 : p.dtime ≠ 0#u64
  rscMax0 : p.mx ≠ 0#u64
  dRsc : MainDisj bst z p.r p.t p.rsc p.cn
  dSc : MainDisj bst z p.r p.t p.sc p.cn

/-- **The exit state's `SgOK`** (its `ksΩ` puts the kernel-state block's words in `Ω`). -/
theorem exit_sgOK {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g1 : S1aG BS} {y : BS}
    (E : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y) :
    SgOK bst g1.H.omega g1.H.frame y := by
  obtain ⟨⟨_, _, D⟩, -⟩ := E
  exact D.ch.blk.2.2.2.2

set_option maxHeartbeats 4000000 in
/-- **The seam 6→7** (module docstring). -/
theorem main_seam67 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g1 : S1aG BS}
    {y z : BS} (p : MainP)
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (m : Main6 g1.H p y)
    (hk : bL.ksb z = bL.ksb y) (hc : bL.cpu z = bL.cpu y)
    (qw : Q255Words (st := bst) z (bL.cpu y) p.t)
    (zst : bL.mem z (stA p.t) = sched.TS_RESTART) (zinq : bL.mem z (inqA p.t) = sched.Q_QUEUED)
    (zcons : bL.mem z (bL.nodeAt y (bL.cpu y) layout.node.CONSUMED) = 0#u64)
    (fΩ : ∀ b ∈ g1.H.omega, bL.mem z b = bL.mem y b)
    (fT : ∀ u, (u = p.r ∨ u = p.t) → ∀ K : U64, K.val % 8 = 0 → K.val < 4096 → ¬ W6Off K.val →
      bL.mem z (wa u K) = bL.mem y (wa u K))
    (fN : ∀ o : U64, o.val < 136 → o.val % 8 = 0 → ¬ W6NOff o.val →
      bL.mem z (bL.nodeAt y (bL.cpu y) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o)) :
    Main7 g1.H p z := by
  have M := m.dRsc
  have S := m.dSc
  have o := m.old
  have frsc := M.scFit
  have fsc := S.scFit
  have r8 := o.rscAl
  have s8 := o.scAl
  have hmr : bL.mem y (maxA p.rsc) ≠ 0#u64 := by rw [o.rscMax]; exact o.rscMax0
  have hms : bL.mem y (maxA p.sc) ≠ 0#u64 := by rw [o.scMax]; decide
  have inR : ∀ b : U64, b.val % 8 = 0 → p.rsc.val ≤ b.val → b.val < p.rsc.val + 128 → b ∈ g1.H.omega :=
    fun b h8 h1 h2 => (sc_words exit o.rscIn hmr (by unfold Aligned; exact h8) h1 h2).1
  have inS : ∀ b : U64, b.val % 8 = 0 → p.sc.val ≤ b.val → b.val < p.sc.val + 128 → b ∈ g1.H.omega :=
    fun b h8 h1 h2 => (sc_words exit o.scIn hms (by unfold Aligned; exact h8) h1 h2).1
  have eaR : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      (wa p.rsc K').val % 8 = 0 ∧ p.rsc.val ≤ (wa p.rsc K').val ∧ (wa p.rsc K').val < p.rsc.val + 128 :=
    fun K' n e h8 hl => by rw [waL p.rsc K' n e (by omega)]; omega
  have eaS : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      (wa p.sc K').val % 8 = 0 ∧ p.sc.val ≤ (wa p.sc K').val ∧ (wa p.sc K').val < p.sc.val + 128 :=
    fun K' n e h8 hl => by rw [waL p.sc K' n e (by omega)]; omega
  have wR : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      bL.mem z (wa p.rsc K') = bL.mem y (wa p.rsc K') := fun K' n e h8 hl =>
    let h := eaR K' n e h8 hl
    fΩ _ (inR _ h.1 h.2.1 h.2.2)
  have wS : ∀ (K' : U64) (n : Nat), K'.val = n → n % 8 = 0 → n < 128 →
      bL.mem z (wa p.sc K') = bL.mem y (wa p.sc K') := fun K' n e h8 hl =>
    let h := eaS K' n e h8 hl
    fΩ _ (inS _ h.1 h.2.1 h.2.2)
  have hi2 : p.hi.val < 2 := o.rscHi2
  have ti2 : p.ti.val < 2 := o.rscTi2
  have raH := rtA_raA_val (sc := p.rsc) (i := p.hi) r8 frsc hi2
  have raT := rtA_raA_val (sc := p.rsc) (i := p.ti) r8 frsc ti2
  have fr : ∀ b : U64, b.val % 8 = 0 → p.rsc.val ≤ b.val → b.val < p.rsc.val + 128 →
      bL.mem z b = bL.mem y b := fun b h8 h1 h2 => fΩ b (inR b h8 h1 h2)
  -- the node
  have en : ∀ o' : U64, bL.nodeA z o' = bL.nodeAt y (bL.cpu y) o' := fun o' => by
    unfold LawfulStore.nodeA; rw [hc, nodeAt_of_ksb hk]
  have eny : ∀ o' : U64, bL.nodeA y o' = bL.nodeAt y (bL.cpu y) o' := fun o' => rfl
  have nw : ∀ o' : U64, o'.val < 136 → o'.val % 8 = 0 → ¬ W6NOff o'.val →
      bL.mem z (bL.nodeA z o') = bL.mem y (bL.nodeA y o') := fun o' h1 h2 h3 => by
    rw [en, eny]; exact fN o' h1 h2 h3
  -- the slot-0 words of `t`
  have hta := M.tt
  have eS : slotIdx p.t 0#u64 = wa p.t 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [slotIdx_val (by have := hta.fits; simp; omega) (by simp), Endp.tw_val hta (by simp)]; simp
  have e8 : wa (slotIdx p.t 0#u64) 8#u64 = wa p.t 8#u64 := by
    rw [eS]; apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, Endp.tw_val hta (by simp), Endp.tw_val hta (by simp)]
    have := hta.fits; simp [U64.size_def, U64.numBits]; omega
  have tw : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → ¬ W6Off K'.val →
      bL.mem z (wa p.t K') = bL.mem y (wa p.t K') := fun K' h8 hl hn => fT p.t (Or.inr rfl) K' h8 hl hn
  have rw' : ∀ K' : U64, K'.val % 8 = 0 → K'.val < 4096 → ¬ W6Off K'.val →
      bL.mem z (wa p.r K') = bL.mem y (wa p.r K') := fun K' h8 hl hn => fT p.r (Or.inl rfl) K' h8 hl hn
  have sgk := exit_sgOK exit
  refine
    { rscPeriod := (wR layout.sc.PERIOD _ rfl (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD])).trans o.rscPeriod
      rscMax := (wR layout.sc.REFILL_MAX _ rfl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).trans o.rscMax
      rscHead := (wR layout.sc.REFILL_HEAD _ rfl (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])).trans o.rscHead
      rscTail := (wR layout.sc.REFILL_TAIL _ rfl (by simp [layout.sc.REFILL_TAIL]) (by simp [layout.sc.REFILL_TAIL])).trans o.rscTail
      rscRh := ⟨(fr (rtA p.rsc p.hi) (by omega) (by omega) (by omega)).trans o.rscRh.1,
        (fr (raA p.rsc p.hi) (by omega) (by omega) (by omega)).trans o.rscRh.2⟩
      rscRt := (fr (raA p.rsc p.ti) (by omega) (by omega) (by omega)).trans o.rscRt.2
      scPeriod := (wS layout.sc.PERIOD _ rfl (by simp [layout.sc.PERIOD]) (by simp [layout.sc.PERIOD])).trans o.scPeriod
      scMax := (wS layout.sc.REFILL_MAX _ rfl (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])).trans o.scMax
      consumed := by rw [en]; exact zcons
      curTime := by
        show bL.mem z (bL.nodeA z layout.node.CUR_TIME) = p.now
        rw [en]
        exact (fN layout.node.CUR_TIME (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
          (by simp [W6NOff, layout.node.CUR_TIME])).trans o.curTime
      idleSc := by
        rw [en]
        have := fN layout.node.IDLE_SC (by simp [layout.node.IDLE_SC]) (by simp [layout.node.IDLE_SC])
          (by simp [W6NOff, layout.node.IDLE_SC])
        rw [this]; exact o.idleSc
      domTime := by
        have e : wa (bL.ksb z) layout.ks.DOMAIN_TIME = wa (bL.ksb y) layout.ks.DOMAIN_TIME := by rw [hk]
        rw [e]
        exact (fΩ _ (sgk.ksΩ layout.ks.DOMAIN_TIME (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))).trans
          o.domTime
      rPrio := (rw' 3448#u64 (by simp) (by simp) (by simp [W6Off])).trans o.rPrio
      rAff := ((rw' 3520#u64 (by simp) (by simp) (by simp [W6Off])).trans o.rAff).trans hc.symm
      tState := zst
      tInq := zinq
      tYield := (tw 3472#u64 (by simp) (by simp) (by simp [W6Off])).trans m.tYield
      tSc := (tw 3464#u64 (by simp) (by simp) (by simp [W6Off])).trans m.tSc
      tPrio := (tw 3448#u64 (by simp) (by simp) (by simp [W6Off])).trans m.tPrio
      tAff := ((tw 3520#u64 (by simp) (by simp) (by simp [W6Off])).trans m.tAff).trans hc.symm
      tFlags := (tw 3456#u64 (by simp) (by simp) (by simp [W6Off])).trans m.tFlags
      tCn := by
        have h := m.tCn
        unfold capA at h ⊢
        rw [e8, eS] at h ⊢
        rw [tw 0#u64 (by simp) (by simp) (by simp [W6Off]), tw 8#u64 (by simp) (by simp) (by simp [W6Off])]
        exact h
      q255 := by rw [hc]; exact qw
      idleW := by
        have := nw layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
          (by simp [W6NOff, layout.node.IDLE_THREAD])
        exact this.trans o.idleW
      idlNe := m.idlNe
      tIn := m.tIn
      rscIn := o.rscIn
      scIn := o.scIn
      rscMx2 := o.rscMx2
      rscHi2 := o.rscHi2
      rscTi2 := o.rscTi2
      rscAl := o.rscAl
      scAl := o.scAl
      dScs := o.dScs
      rsc0 := o.rsc0
      sc0 := o.sc0
      domTime0 := o.domTime0
      rscMax0 := o.rscMax0
      dRsc := M.node_congr hk hc
      dSc := S.node_congr hk hc }

end Fl4ProofsA64.P3

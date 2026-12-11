import Fl4ProofsA64.P3.S1aMainSeg45
import Fl4ProofsA64.P3.S1aMainOfW
import Fl4ProofsA64.P3.S1aMainOldUsr

/-!
P3 (aarch64, W36 slot 2): **the seam 5→6 of the main line** (**`main_seam56`**): what step 6 reads holds at the exit
of step 5.

* **`sc_words`**: at an exit state, the aligned words of the first 128 bytes of an active SC of the heap are words of
  `H.omega` and lie outside the kernel-global area.
* **`Keep6`**: the words step 6 reads that steps 4 and 5 do not write (`MainPinOld`, four words of `t`, the cap words of
  root slot 1001, the head word of the `(cpu, 255)` ready queue); **`keep45`**: they are unchanged.
* **`Main6`**: the facts step 6 reads. `MainNew` is not carried: step 5 writes the CDT words of `t`'s slots, which
  `MainPinNew` covers.

Premises: those facts of `main_step45`'s entry and conclusion (no new premise). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

theorem sc_words {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g1 : S1aG BS} {y : BS}
    (E : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    {c : U64} (hc : c ∈ g1.H.scs) (hm : bL.mem y (maxA c) ≠ 0#u64) {b : U64} (ha : Aligned b)
    (h1 : c.val ≤ b.val) (h2 : b.val < c.val + 128) :
    b ∈ g1.H.omega ∧ (b.val + 8 ≤ (bL.ksb y).val ∨ (bL.ksb y).val + 223488 ≤ b.val) := by
  obtain ⟨⟨_, _, D⟩, -⟩ := E
  have S := D.ch.blk.2.2.2.1
  have A := S.all c hc
  have W := A.1 hm
  have h2' : 2 ≤ (bL.rmax y c).val := by
    have := W.min_le
    have e : sporadic.MIN_REFILLS.val = 2 := by simp [sporadic.MIN_REFILLS]
    omega
  have h128 : 128 ≤ 2 ^ g1.H.scBits c := by
    have := (W.placed.bounds (m := (bL.rmax y c).val) h2' W.le_abs).2.1
    omega
  have hS := A.2.2 b ha ⟨h1, by omega⟩
  exact ⟨S.sub b hS, S.ks b hS⟩

/-- **The words step 6 reads that steps 4 and 5 do not write** (module docstring). -/
def Keep6 (p : MainP) (y : BS) (b : U64) : Prop :=
  MainPinOld p y b ∨
  (b.val = p.t.val + 3432 ∨ b.val = p.t.val + 3520 ∨ b.val = p.t.val + 3592 ∨ b.val = p.t.val + 3664 ∨
    b.val = p.t.val + 3456 ∨ b.val = p.t.val + 3472) ∨
  (b.val = p.cn.val + 32 * 1001 ∨ b.val = p.cn.val + 32 * 1001 + 8) ∨
  b = bL.nodeA y (rqOff 255#u64)

/-- A word none of the writes of steps 4 and 5 can be. -/
structure Safe45 (p : MainP) (y : BS) (ib b : U64) : Prop where
  buf : ∀ q ∈ bl4 ib, q.1 ≠ b
  r : b.val < p.r.val ∨ p.r.val + 4096 ≤ b.val ∨ b.val = p.r.val + 3440 ∨ b.val = p.r.val + 3448 ∨ b.val = p.r.val + 3520 ∨
    b.val = p.r.val + 3432 ∨ b.val = p.r.val + 3368
  t : b.val < p.t.val ∨ p.t.val + 4096 ≤ b.val ∨ b.val = p.t.val + 3432 ∨ b.val = p.t.val + 3520 ∨
    b.val = p.t.val + 3592 ∨ b.val = p.t.val + 3664 ∨ b.val = p.t.val + 3456 ∨ b.val = p.t.val + 3472
  sc : b.val ≠ p.sc.val + 24
  cn : b.val ≠ p.cn.val + 88 ∧ b.val ≠ p.cn.val + 120
  node : ∀ o : U64, o = layout.node.SCHED_ACTION ∨ o = layout.node.ARMED ∨ o = layout.node.REPROGRAM ∨
    o = layout.node.IPI_PENDING ∨ o = layout.node.IPI_PENDING_HI → bL.nodeAt y (bL.cpu y) o ≠ b

set_option maxHeartbeats 2000000 in
theorem keep6_safe {H : Heap} {T : Set U64} {p : MainP} {y : BS} {ib b : U64} (inv : MainInv H p y)
    (hbo : ∀ q ∈ bl4 ib, BufOff p y q.1) (hN : NodePlaced bst T y (bL.cpu y))
    (hsc : ∀ a : U64, Aligned a → p.sc.val ≤ a.val → a.val < p.sc.val + 128 →
      a.val + 8 ≤ (bL.ksb y).val ∨ (bL.ksb y).val + 223488 ≤ a.val)
    (k : Keep6 p y b) : Safe45 p y ib b := by
  have M := inv.dRsc
  have S := inv.dSc
  have I := inv.dIdlR
  have J := inv.dIdlS
  have hrf := M.tr.fits
  have htf := M.tt.fits
  have hr12 := M.tr.align
  have ht12 := M.tt.align
  have hif := I.ti.fits
  have fsc := S.scFit
  have frsc := M.scFit
  have fcn := M.cnFit
  have c8 := inv.cnAl
  have rt : p.t.val + 4096 ≤ p.r.val ∨ p.r.val + 4096 ≤ p.t.val := by have := M.trne; omega
  have nodeNe : ∀ o o' : U64, o.val < 4288 → o'.val < 4288 → o.val ≠ o'.val →
      bL.nodeAt y (bL.cpu y) o ≠ bL.nodeAt y (bL.cpu y) o' := fun o o' ho ho' hne e => by
    have := congrArg UScalar.val e
    rw [nodeAt_val hN ho, nodeAt_val hN ho'] at this
    omega
  have sres : ∀ o : U64, o = layout.node.SCHED_ACTION ∨ o = layout.node.ARMED ∨ o = layout.node.REPROGRAM ∨
      o = layout.node.IPI_PENDING ∨ o = layout.node.IPI_PENDING_HI → o.val < 4288 := fun o h => by
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
        layout.node.IPI_PENDING_HI]
  -- a word of one of the node's other offsets
  have nodeCase : ∀ o0 : U64, o0.val < 4288 → (∀ o : U64, o = layout.node.SCHED_ACTION ∨ o = layout.node.ARMED ∨
        o = layout.node.REPROGRAM ∨ o = layout.node.IPI_PENDING ∨ o = layout.node.IPI_PENDING_HI → o.val ≠ o0.val) →
      b = bL.nodeAt y (bL.cpu y) o0 → Safe45 p y ib b := fun o0 h0 hd e => by
    subst e
    have nr := M.nR o0 h0
    have nt := M.nT o0 h0
    have ns := S.nSc o0 h0
    have nc := M.nCn o0 h0
    exact
      { buf := fun q hq e => (hbo q hq).node o0 h0 e.symm
        r := by omega
        t := by omega
        sc := by omega
        cn := by omega
        node := fun o ho => nodeNe o o0 (sres o ho) h0 (hd o ho) }
  -- a word of the kernel-state block
  have ksCase : ∀ n : Nat, n < 223488 → b.val = (bL.ksb y).val + n → (∀ q ∈ bl4 ib, q.1 ≠ b) →
      KsDisj b p.idl p.r p.t p.cn → b.val ≠ p.sc.val + 24 → Safe45 p y ib b := fun n hn e hb d hs => by
    have kr := d.kr
    have kt := d.kt
    have kc := d.kc
    exact
      { buf := hb
        r := by omega
        t := by omega
        sc := hs
        cn := by omega
        node := fun o ho e' => by
          have := congrArg UScalar.val e'
          rw [nodeAt_val hN (sres o ho)] at this
          unfold LawfulStore.nodeBase at this
          omega }
  have ksW : ∀ (K : U64) (n : Nat), K.val = n → n < 223488 → (wa (bL.ksb y) K).val = (bL.ksb y).val + n := fun K n e hn => by
    have := hN.fits
    unfold LawfulStore.nodeBase at this
    exact waL _ _ n e (by omega)
  have ksSc : ∀ (a : U64) (n : Nat), n < 100 → a.val = (bL.ksb y).val + n → a.val ≠ p.sc.val + 24 := fun a n hn e h => by
    have es : (scTcbA p.sc).val = p.sc.val + 24 := by
      unfold scTcbA layout.sc.TCB; exact waL _ _ 24 (by simp) (by omega)
    have := inv.scAl
    have := hsc (scTcbA p.sc) (by unfold Aligned; omega) (by omega) (by omega)
    omega
  -- a word of a region other than the node and the kernel state
  rcases k with (h | h) | h | h | h
  · obtain ⟨h1, h2, h3⟩ := h
    have a1 := S.scR
    have a2 := S.scT
    have a3 := S.cnSc
    exact
      { buf := fun q hq e => by have := (hbo q hq).sc; rw [e] at this; omega
        r := by omega
        t := by omega
        sc := h3
        cn := by omega
        node := fun o ho e => by have := S.nSc o (sres o ho); rw [e] at this; omega }
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h
    · have a1 := M.scR
      have a2 := M.scT
      have a3 := M.cnSc
      have a4 := inv.dScs
      exact
        { buf := fun q hq e => by have := (hbo q hq).rsc; rw [e] at this; omega
          r := by omega
          t := by omega
          sc := by omega
          cn := by omega
          node := fun o ho e => by have := M.nSc o (sres o ho); rw [e] at this; omega }
    iterate 3
      · have a1 := S.scR
        have a2 := M.cnR
        exact
          { buf := fun q hq e => by have := (hbo q hq).r; rw [e] at this; omega
            r := by omega
            t := by omega
            sc := by omega
            cn := by omega
            node := fun o ho e => by have := M.nR o (sres o ho); rw [e] at this; omega }
    · have a1 := I.ir
      have a2 := I.it
      have a3 := J.isc
      have a4 := I.icn
      exact
        { buf := fun q hq e => by have := (hbo q hq).idl; rw [e] at this; omega
          r := by omega
          t := by omega
          sc := by omega
          cn := by omega
          node := fun o ho e => by have := I.nI o (sres o ho); rw [e] at this; omega }
    · obtain ⟨j, hj, hb⟩ := h
      have a1 := M.cnR
      have a2 := M.cnT
      have a3 := S.cnSc
      have hlt : j ≤ 1000 := by omega
      exact
        { buf := fun q hq e => by have := (hbo q hq).cn; rw [e] at this; omega
          r := by omega
          t := by omega
          sc := by omega
          cn := by omega
          node := fun o ho e => by have := M.nCn o (sres o ho); rw [e] at this; omega }
    · refine nodeCase layout.node.CONSUMED (by simp [layout.node.CONSUMED]) (fun o ho => ?_) h
      rcases ho with rfl | rfl | rfl | rfl | rfl <;>
        simp [layout.node.CONSUMED, layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
          layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]
    · refine nodeCase layout.node.CUR_TIME (by simp [layout.node.CUR_TIME]) (fun o ho => ?_) h
      rcases ho with rfl | rfl | rfl | rfl | rfl <;>
        simp [layout.node.CUR_TIME, layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
          layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]
    · refine nodeCase layout.node.IDLE_SC (by simp [layout.node.IDLE_SC]) (fun o ho => ?_) h
      rcases ho with rfl | rfl | rfl | rfl | rfl <;>
        simp [layout.node.IDLE_SC, layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
          layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]
    · have e : b.val = (bL.ksb y).val + 16 := h ▸ ksW _ 16 (by simp [layout.ks.DOMAIN_TIME]) (by omega)
      exact ksCase 16 (by omega) e (fun q hq e' => (hbo q hq).dt (e'.trans h)) (h ▸ inv.ksDT) (ksSc b 16 (by omega) e)
    · have e : b.val = (bL.ksb y).val + 8 := h ▸ ksW _ 8 (by simp [layout.ks.CUR_DOMAIN]) (by omega)
      exact ksCase 8 (by omega) e (fun q hq e' => (hbo q hq).cd (e'.trans h)) (h ▸ inv.ksCD) (ksSc b 8 (by omega) e)
    · rcases h with h | h | h
      · refine nodeCase layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (fun o ho => ?_) h
        rcases ho with rfl | rfl | rfl | rfl | rfl <;>
          simp [layout.node.IDLE_THREAD, layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
            layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]
      all_goals
        have a1 := S.scR
        have a2 := M.cnR
        exact
          { buf := fun q hq e => by have := (hbo q hq).r; rw [e] at this; omega
            r := by omega
            t := by omega
            sc := by omega
            cn := by omega
            node := fun o ho e => by have := M.nR o (sres o ho); rw [e] at this; omega }
  · have a1 := S.scT
    have a2 := M.cnT
    exact
      { buf := fun q hq e => by have := (hbo q hq).t; rw [e] at this; omega
        r := by omega
        t := by omega
        sc := by omega
        cn := by omega
        node := fun o ho e => by have := M.nT o (sres o ho); rw [e] at this; omega }
  · have a1 := M.cnR
    have a2 := M.cnT
    have a3 := S.cnSc
    exact
      { buf := fun q hq e => by have := (hbo q hq).cn; rw [e] at this; omega
        r := by omega
        t := by omega
        sc := by omega
        cn := by omega
        node := fun o ho e => by have := M.nCn o (sres o ho); rw [e] at this; omega }
  · have h255 : (255#u64).val = 255 := by simp
    have rq := rqOff_val (p := 255#u64) (by omega)
    refine nodeCase (rqOff 255#u64) (by omega) (fun o ho => ?_) h
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [rq, h255, layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
        layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]

set_option maxHeartbeats 4000000 in
/-- **Steps 4 and 5 do not write the `Keep6` words** (module docstring). -/
theorem keep45 {H : Heap} {T : Set U64} {p : MainP} {y y' : BS} {ib mcp : U64} (inv : MainInv H p y)
    (hbo : ∀ q ∈ bl4 ib, BufOff p y q.1) (hN : NodePlaced bst T y (bL.cpu y))
    (hsc : ∀ a : U64, Aligned a → p.sc.val ≤ a.val → a.val < p.sc.val + 128 →
      a.val + 8 ≤ (bL.ksb y).val ∨ (bL.ksb y).val + 223488 ≤ a.val)
    (w : WritesIn bst y y' (fun b => (UsrAW (bl4 ib) (rl4 mcp) p.r b ∨
      SspW (rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r) p.r p.t p.sc mcp b) ∨ (UsrAW (bl5 ib) rl5 p.r b ∨ Cfg5W p y b)))
    (hal4 : ∀ q ∈ bl4 ib, Aligned q.1) :
    WritesIn bst y y' (fun b => (UsrAW (bl4 ib) (rl4 mcp) p.r b ∨
        SspW (rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r) p.r p.t p.sc mcp b) ∨ (UsrAW (bl5 ib) rl5 p.r b ∨
        Cfg5W p y b)) ∧
      ∀ b : U64, Keep6 p y b → ¬ ((UsrAW (bl4 ib) (rl4 mcp) p.r b ∨
        SspW (rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r) p.r p.t p.sc mcp b) ∨ (UsrAW (bl5 ib) rl5 p.r b ∨
        Cfg5W p y b)) := by
  refine ⟨w, fun b k => ?_⟩
  have s := keep6_safe inv hbo hN hsc k
  have M := inv.dRsc
  have hr := M.tr
  have hrf := hr.fits
  have htf := M.tt.fits
  have hr12 := hr.align
  have fsc := inv.dSc.scFit
  have fcn := M.cnFit
  have sr := s.r
  have st' := s.t
  have eS : (stA p.r).val = p.r.val + 3328 := by rw [stA_eq]; exact waL _ _ 3328 (by simp) (by omega)
  have e1 : (wa p.t 3440#u64).val = p.t.val + 3440 := waL _ _ 3440 (by simp) (by omega)
  have e2 : (prioA p.t).val = p.t.val + 3448 := prioA_val M.tt
  have e3 : (scA p.t).val = p.t.val + 3464 := vScA M.tt
  have e4 : (scTcbA p.sc).val = p.sc.val + 24 := waL _ _ 24 (by simp [layout.sc.TCB]) (by omega)
  have e5 : (wa p.t 3512#u64).val = p.t.val + 3512 := waL _ _ 3512 (by simp) (by omega)
  have hv : ∀ u v : U64, u = v → u.val = v.val := fun _ _ h => congrArg UScalar.val h
  have rr : b.val < p.r.val + 256 ∨ p.r.val + 552 ≤ b.val := by omega
  have wx4 := usr_writes hr hal4 (rl4_lt mcp) y
  have hal5 : ∀ q ∈ bl5 ib, Aligned q.1 := fun q hq => by
    obtain ⟨q', hq', e⟩ := bl5_addr hq
    exact e ▸ hal4 q' hq'
  generalize rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r = x4 at wx4 ⊢
  have node4 : ¬ SchedResW (sspX x4 p.r p.t p.sc mcp) b := fun h => by
    have hk : bL.ksb (sspX x4 p.r p.t p.sc mcp) = bL.ksb y := by
      unfold sspX; simp only [LawfulStore.ksb_wr]; exact wx4.1
    have hc : bL.cpu (sspX x4 p.r p.t p.sc mcp) = bL.cpu y := by
      unfold sspX; simp only [LawfulStore.cpu_wr]; exact wx4.2.1
    unfold SchedResW LawfulStore.nodeA at h
    rw [hc] at h
    simp only [nodeAt_of_ksb hk] at h
    rcases h with h | h | h | h | h <;> exact s.node _ (by simp) h.symm
  have node5 : ¬ SchedResW y b := fun h => by
    unfold SchedResW LawfulStore.nodeA at h
    rcases h with h | h | h | h | h <;> exact s.node _ (by simp) h.symm
  rintro ((h | h) | (h | h))
  · exact notUsrAW4 hr s.buf rr h
  · rcases h with (h | h | h | h | h) | h
    · have := hv _ _ h; omega
    · have := hv _ _ h; omega
    · have := hv _ _ h; omega
    · have := hv _ _ h; omega
    · have := hv _ _ h; have := s.sc; omega
    · exact node4 h
  · exact notUsrAW5 hr s.buf rr h
  · have c2 : (mainSlot p.cn 2#u64).val = p.cn.val + 64 := by
      rw [mainSlot_val (by simp; omega) (by simp)]; simp
    have c3 : (mainSlot p.cn 3#u64).val = p.cn.val + 96 := by
      rw [mainSlot_val (by simp; omega) (by simp)]; simp
    have eT0 : (slotIdx p.t layout.tcb.SLOT_CTABLE).val = p.t.val := vD1 M
    have eT1 : (slotIdx p.t layout.tcb.SLOT_VTABLE).val = p.t.val + 32 := vD2 M
    have r32 : (wa p.r 32#u64).val = p.r.val + 32 := waL _ _ 32 (by simp) (by omega)
    have ncn := s.cn
    rcases h with (h | h) | h
    · have := hv _ _ h; omega
    · rcases h with (h | h) | h
      · have := InsFoot.val h (by rw [eT0]; omega) (by rw [c2]; omega) (by omega)
        rw [eT0, c2] at this
        omega
      · have := InsFoot.val h (by rw [eT1]; omega) (by rw [c3]; omega) (by rw [r32]; omega)
        rw [eT1, c3, r32] at this
        omega
      · have := hv _ _ h; omega
    · exact node5 h

/-- **A cap written as its encoding reads back** (`decodeF ∘ encodeF = id` on a well-formed cap). -/
theorem capA_of_enc {s : BS} {x w0 w1 : U64} {c : capability.Cap} (hE : capability.Cap.encode c = ok (w0, w1))
    (hW : CapRt.EncWf c) (h0 : bL.mem s x = w0) (h1 : bL.mem s (wa x 8#u64) = w1) : capA bst s x = c := by
  unfold capA
  rw [h0, h1]
  rw [CapRt.encode_eq] at hE
  simp only [Result.ok.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, rfl⟩ := hE
  exact CapRt.decodeF_encodeF c hW

/-- **The facts step 6 reads** (module docstring). -/
structure Main6 (H : Heap) (p : MainP) (y : BS) : Prop where
  old : MainOld H p y
  scTcbT : bL.mem y (scTcbA p.sc) = p.t
  qEmpty : (bL.rqQ y (bL.cpu y) 255#u64).head = 0#u64
  slNew : capA bst y (mainSlot p.cn 1001#u64) = .Thread p.t
  tState : bL.mem y (stA p.t) = sched.TS_INACTIVE
  tSc : bL.mem y (scA p.t) = p.sc
  tPrio : bL.mem y (prioA p.t) = 255#u64
  tAff : bL.mem y (affA p.t) = bL.cpu y
  tInq : bL.mem y (inqA p.t) = 0#u64
  tRunVcpu : bL.mem y (wa p.t 3664#u64) = 0#u64
  tDom : bL.mem y (domA p.t) = p.dom
  tIn : p.t ∈ H.tcbs
  /-- `t`'s FLAGS and yield words (zero from step 3, not written by steps 4 and 5) and its slot 0 (the root CNode cap that step 5 installs) -/
  tFlags : bL.mem y (wa p.t 3456#u64) = 0#u64
  tYield : bL.mem y (yieldA p.t) = 0#u64
  tCn : capA bst y (slotIdx p.t 0#u64) = .CNode p.cp p.crg p.cg p.cd
  /-- the idle thread's TCB is not `t`'s (`IdlDisj.it`) -/
  idlNe : p.idl ≠ p.t
  dRsc : MainDisj bst y p.r p.t p.rsc p.cn
  dSc : MainDisj bst y p.r p.t p.sc p.cn
  ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn
  ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn

/-- **The changing values at the exit of step 5**: the values at the exit of step 3 (`p.vals`) except the two CDT
successor words of root slots 2 and 3 (read from `y'`), the SC's `TCB` word (`t`) and the priority-255 queue head (`0`). -/
def MainP.v56 (p : MainP) (y' : BS) : MainV :=
  { p.vals with
    vNxCn := bL.mem y' (wa (mainSlot p.cn 2#u64) 24#u64)
    vNxVs := bL.mem y' (wa (mainSlot p.cn 3#u64) 24#u64)
    vScTcb := p.t
    vQ255 := 0#u64 }

set_option maxHeartbeats 2000000 in
/-- **The seam 5→6** (module docstring): the changing values are `p.v56 y'`, not an existential. -/
theorem main_seam56 {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g1 : S1aG BS}
    {y y' : BS} (p : MainP) {ib mcp : U64}
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (R : RunCtx bst g1.H.tcbs p.r p.rsc p.cn ib y) (inv : MainInv g1.H p y) (e3 : p.AtExit3)
    (hbo : ∀ q ∈ bl4 ib, BufOff p y q.1) (hal4 : ∀ q ∈ bl4 ib, Aligned q.1)
    (hprio : bL.mem y' (prioA p.t) = 255#u64) (hsct : bL.mem y' (scA p.t) = p.sc)
    (htcb : bL.mem y' (scTcbA p.sc) = p.t) (hst : bL.mem y' (stA p.t) = sched.TS_INACTIVE)
    {w0 w1 : U64} (hS0 : bL.mem y' (slotIdx p.t layout.tcb.SLOT_CTABLE) = w0)
    (hS1 : bL.mem y' (wa (slotIdx p.t layout.tcb.SLOT_CTABLE) 8#u64) = w1)
    (hE0 : capability.Cap.encode (.CNode p.cp p.crg p.cg p.cd) = ok (w0, w1))
    (hW0 : CapRt.EncWf (.CNode p.cp p.crg p.cg p.cd))
    (w : WritesIn bst y y' (fun b => (UsrAW (bl4 ib) (rl4 mcp) p.r b ∨
      SspW (rcPre (usrS4 p.r y (bl4 ib) (rl4 mcp)) p.r) p.r p.t p.sc mcp b) ∨ (UsrAW (bl5 ib) rl5 p.r b ∨ Cfg5W p y b))) :
    Main6 g1.H (p.withV (p.v56 y')) y' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, eInq, eQ255⟩ := id e3
  have hm : bL.mem y (maxA p.sc) ≠ 0#u64 := by rw [inv.scMax]; decide
  have hsc : ∀ a : U64, Aligned a → p.sc.val ≤ a.val → a.val < p.sc.val + 128 →
      a.val + 8 ≤ (bL.ksb y).val ∨ (bL.ksb y).val + 223488 ≤ a.val :=
    fun a ha h1 h2 => (sc_words exit inv.scIn hm ha h1 h2).2
  obtain ⟨w, off⟩ := keep45 inv hbo R.placed hsc w hal4
  have kp : ∀ b : U64, Aligned b → Keep6 p y b → bL.mem y' b = bL.mem y b := fun b ab k => w.2.2 b ab (off b k)
  have hk : bL.ksb y' = bL.ksb y := w.1
  have hc : bL.cpu y' = bL.cpu y := w.2.1
  have M := inv.dRsc
  have htf := M.tt.fits
  have ht12 := M.tt.align
  have fcn := M.cnFit
  have c8 := inv.cnAl
  have h255 : (255#u64).val = 255 := by simp
  have rq := rqOff_val (p := 255#u64) (by omega)
  have aQ : Aligned (bL.nodeA y (rqOff 255#u64)) := nodeAt_aligned R.placed (by omega) (by omega)
  have qy : bL.mem y' (bL.nodeA y (rqOff 255#u64)) = 0#u64 := by
    rw [kp _ aQ (Or.inr (Or.inr (Or.inr rfl)))]
    exact inv.q255.trans eQ255
  have qE : (bL.rqQ y' (bL.cpu y') 255#u64).head = 0#u64 := by
    show bL.mem y' (bL.nodeAt y' (bL.cpu y') (rqOff 255#u64)) = 0#u64
    rw [hc, nodeAt_of_ksb hk]
    exact qy
  have cc : MainChgOld (p.withV (p.v56 y')) y' := { nxCn := rfl, nxVs := rfl, scTcb := htcb, q255 := qE }
  have old : MainOld g1.H (p.withV (p.v56 y')) y' :=
    MainOld.of_writes inv.toMainOld w (fun b _ hb hp => off b (Or.inl hp) hb) R.placed inv.fit (fun _ h => h) cc
  have tw : ∀ (K' : U64), K'.val % 8 = 0 → (K'.val = 3432 ∨ K'.val = 3520 ∨ K'.val = 3592 ∨ K'.val = 3664 ∨
      K'.val = 3456 ∨ K'.val = 3472) →
      bL.mem y' (wa p.t K') = bL.mem y (wa p.t K') := fun K' h8 h => by
    have e : (wa p.t K').val = p.t.val + K'.val := waV (by omega)
    exact kp _ (by unfold Aligned; omega) (Or.inr (Or.inl (by omega)))
  have e1001 : (mainSlot p.cn 1001#u64).val = p.cn.val + 32 * 1001 := by
    rw [mainSlot_val (by simp; omega) (by simp)]; simp
  have e8 : (wa (mainSlot p.cn 1001#u64) 8#u64).val = p.cn.val + 32 * 1001 + 8 := by
    rw [waL _ _ 8 (by simp) (by omega), e1001]
  have cap : capA bst y' (mainSlot p.cn 1001#u64) = capA bst y (mainSlot p.cn 1001#u64) := by
    unfold capA
    rw [kp _ (by unfold Aligned; omega) (Or.inr (Or.inr (Or.inl (Or.inl e1001)))),
      kp _ (by unfold Aligned; omega) (Or.inr (Or.inr (Or.inl (Or.inr e8))))]
  have eC : layout.tcb.SLOT_CTABLE = 0#u64 := by simp [layout.tcb.SLOT_CTABLE]
  rw [eC] at hS0 hS1
  exact
    { old := old
      scTcbT := htcb
      qEmpty := qE
      slNew := cap.trans inv.slNew
      tState := hst
      tSc := hsct
      tPrio := hprio
      tAff := ((tw 3520#u64 (by simp) (by simp)).trans inv.tAff).trans hc.symm
      tInq := ((tw 3592#u64 (by simp) (by simp)).trans inv.tInq).trans eInq
      tRunVcpu := (tw 3664#u64 (by simp) (by simp)).trans inv.tRunVcpu
      tDom := (tw 3432#u64 (by simp) (by simp)).trans inv.tDom
      tIn := inv.tIn
      tFlags := (tw 3456#u64 (by simp) (by simp)).trans inv.tFlags
      tYield := (tw 3472#u64 (by simp) (by simp)).trans inv.tYield
      tCn := capA_of_enc hE0 hW0 hS0 hS1
      idlNe := show p.idl ≠ p.t from fun e => by have := inv.dIdlR.it; have := congrArg UScalar.val e; omega
      dRsc := M.node_congr hk hc
      dSc := inv.dSc.node_congr hk hc
      ksDT := by rw [hk]; exact inv.ksDT
      ksCD := by rw [hk]; exact inv.ksCD }

end Fl4ProofsA64.P3

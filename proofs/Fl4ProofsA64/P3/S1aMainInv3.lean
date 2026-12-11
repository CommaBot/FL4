import Fl4ProofsA64.P3.S1aMainW3Apart
import Fl4ProofsA64.P3.S1aMainRun3
import Fl4ProofsA64.P3.S1aNewTcb
import Fl4ProofsA64.P3.S1aActUtKeep

/-!
P3 (aarch64, W36 slot 4): **`main_inv_3`: `MainInv` at the exit of main-line step 3** (the proof of `MainInv3Stmt`'s shape, at the boot positions).

* **`MainOld` at `y`** from `MainOld` before the step: `MainOld.of_writes` (S2) with the write set `W3`; its `hW` is `W3Geo.apart_old` (`S1aMainW3Apart`), the four changing words keep their values because `W3` misses them (same lemma).
* **`MainNew` at `y`** from `Post3`: `NewTcbZero` (`newTcbZero_of_win` from `Post3.win` and `Post3.zero`) gives the new TCB's cap slots, `STATE`, `MCP`, `SC`, `YIELD_TO`, affinity, `IN_QUEUES`, `RUN_VCPU`, `vcpu.bound`; `Post3.dom` and `MainOld.curDom` give the domain word; `Post3.cap` gives slot `1001`; `Post3.heap` gives `t ∈ H'.tcbs` and the TCB set.
Premises (named): the boot positions `W3Geo`; the entry heap's TCB set `{idl, r}` and that `t` is fresh in it (`g1.H t = none`) for the SC set to carry over; `nx ∈ w1OS` when non-null; `MainFit`; the layout facts for `t` (`MainDisj`, `IdlDisj`, `KsDisj`; from `Post3.addr` and the boot layout).
No [S]/[J]/[W] of its own. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
  Fl4ProofsA64.P0.Consts Fl4Proofs.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The values of `p` as a `MainV`: `p.withV (MainV.ofP p) = p`. -/
def MainV.ofP (p : MainP) : MainV :=
  { vMcp := p.vMcp, vSc := p.vSc, vScTcb := p.vScTcb, vS0a := p.vS0a, vS0b := p.vS0b, vS1a := p.vS1a, vS1b := p.vS1b,
    vNxCn := p.vNxCn, vNxVs := p.vNxVs, vState := p.vState, vInq := p.vInq, vQ255 := p.vQ255 }

theorem MainP.withV_ofP (p : MainP) : p.withV (MainV.ofP p) = p := rfl

/-- **`MainNew` at `y` from `Post3`** (module docstring). -/
theorem mainNew_of_post3 {g1 g' : S1aG BS} {s4 y : BS} {extra : Aeneas.Std.Array obj.Slot 3#usize} {p : MainP} {UT nfi : U64}
    (hP : p.AtExit3) (post : Post3 g1 g' s4 y extra p.r p.cn UT nfi p.t mainCf) (hcur : bL.mem y (wa (bL.ksb y) 8#u64) = p.dom)
    (hcpu : bL.cpu y = 0#u64) (ht : TcbAddr p.t)
    (hT : ∀ u ∈ g1.H.tcbs, u = p.idl ∨ u = p.r)
    (dRsc : MainDisj bst y p.r p.t p.rsc p.cn) (dSc : MainDisj bst y p.r p.t p.sc p.cn)
    (dIdlR : IdlDisj bst y p.idl p.r p.t p.rsc p.cn) (dIdlS : IdlDisj bst y p.idl p.r p.t p.sc p.cn)
    (ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn)
    (ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn) :
    MainNew g'.H p y := by
  obtain ⟨hMcp, hSc, hScTcb, hS0a, hS0b, hS1a, hS1b, hNxCn, hNxVs, hState, hInq, hQ⟩ := hP
  have nz : NewTcbZero bst y p.t := newTcbZero_of_win ht (by simp) post.win post.zero
  have nzw : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → ¬ TcbInitK K.val → bL.mem y (wa p.t K) = 0#u64 :=
    fun K h1 h2 h3 => nz.word h1 h2 h3
  exact
    { slNew := by
        have h : tcbDst p.cn mainCf = mainSlot p.cn 1001#u64 := by
          unfold tcbDst mainSlot; rw [show mainCf.d = 1001#u64 from rfl]
        rw [← h]; exact post.cap
      tSlot0 := by
        have := nz.slot ht (i := 0#u64) (by simp)
        rw [hS0a, hS0b]; exact this
      tSlot1 := by
        have := nz.slot ht (i := 1#u64) (by simp)
        rw [hS1a, hS1b]; exact this
      tSlot2 := nz.slot ht (i := 2#u64) (by simp)
      tSlot3 := nz.slot ht (i := 3#u64) (by simp)
      tState := by rw [hState]; exact nz.state
      tMcp := by rw [hMcp]; exact nzw 3440#u64 (by simp) (by simp) (by simp [TcbInitK])
      tSc := by rw [hSc, scA_eq]; exact nzw 3464#u64 (by simp) (by simp) (by simp [TcbInitK])
      tYield := nzw 3472#u64 (by simp) (by simp) (by simp [TcbInitK])
      tFlags := nzw 3456#u64 (by simp) (by simp) (by simp [TcbInitK])
      tAff := by rw [affA_eq, hcpu]; exact nzw 3520#u64 (by simp) (by simp) (by simp [TcbInitK])
      tInq := by rw [hInq]; exact nzw 3592#u64 (by simp) (by simp) (by simp [TcbInitK])
      tRunVcpu := post.zero 3664#u64 (by unfold TcbZK; simp)
      tVcpu := by
        have h0 := post.zero 3664#u64 (by unfold TcbZK; simp)
        unfold vcpu.bound
        rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
        simp only [lift, bind_ok, LawfulStore.read_eq]
        rw [h0]
      tDom := by
        have := post.dom
        rw [← hcur]; exact this
      tIn := post.heap.1
      tcbs := fun u hu => by
        rw [post.heap.2.1] at hu
        rcases hu with rfl | hu
        · exact Or.inr (Or.inr rfl)
        · rcases hT u hu with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      dRsc := dRsc, dSc := dSc, dIdlR := dIdlR, dIdlS := dIdlS, ksDT := ksDT, ksCD := ksCD }

/-- **`MainOld` at `y`** from `MainOld` before the step (`MainOld.of_writes` with `W3`; module docstring). -/
theorem mainOld_of_w3 {g1 g' : S1aG BS} {s4 y : BS} {extra : Aeneas.Std.Array obj.Slot 3#usize} {p : MainP} {UT nfi : U64}
    {T : Set U64} (G : W3Geo p mainCf s4 (rcPre s4 p.r)) (fit : MainFit p)
    (hN : NodePlaced bst T (rcPre s4 p.r) (bL.cpu (rcPre s4 p.r)))
    (old : MainOld g1.H p (rcPre s4 p.r))
    (w : WritesIn bst (rcPre s4 p.r) y (W3 s4 p.r p.cn p.t mainCf g1.H))
    (post : Post3 g1 g' s4 y extra p.r p.cn UT nfi p.t mainCf)
    (hT : ∀ u ∈ g1.H.tcbs, u = p.idl ∨ u = p.r) (hfresh : ∀ q ∈ g1.H.scs, q ≠ p.t)
    (hnx : nxA bst (bL.wr (rcPre s4 p.r) (stA p.r) sched.TS_RESTART) (tcbSrc p.cn mainCf) ≠ 0#u64 →
      nxA bst (bL.wr (rcPre s4 p.r) (stA p.r) sched.TS_RESTART) (tcbSrc p.cn mainCf) ∈ w1OS KB IB 1) :
    MainOld g'.H p y := by
  have hAp := fun {b : U64} (h : W3 s4 p.r p.cn p.t mainCf g1.H b) => G.apart_old hT hnx h
  have hK : ∀ b : U64, Aligned b → ¬ W3 s4 p.r p.cn p.t mainCf g1.H b → bL.mem y b = bL.mem (rcPre s4 p.r) b :=
    fun b hb hn => w.2.2 b hb hn
  have hal : ∀ b : U64, MainChgOldAddr p (rcPre s4 p.r) b → Aligned b := fun b hb => by
    have := G.chg_num hb
    unfold Aligned; omega
  have kc : ∀ b : U64, MainChgOldAddr p (rcPre s4 p.r) b → bL.mem y b = bL.mem (rcPre s4 p.r) b :=
    fun b hb => hK b (hal b hb) (fun hw => (hAp hw).2 hb)
  have nodeY : ∀ o : U64, bL.nodeAt y (bL.cpu y) o = bL.nodeAt (rcPre s4 p.r) (bL.cpu (rcPre s4 p.r)) o := fun o => by
    rw [w.2.1, nodeAt_of_ksb w.1]
  have c : MainChgOld (p.withV (MainV.ofP p)) y := by
    rw [MainP.withV_ofP]
    exact
      { nxCn := (kc _ (Or.inl rfl)).trans old.nxCn
        nxVs := (kc _ (Or.inr (Or.inl rfl))).trans old.nxVs
        scTcb := (kc _ (Or.inr (Or.inr (Or.inl rfl)))).trans old.scTcb
        q255 := by
          have h1 := kc _ (Or.inr (Or.inr (Or.inr rfl)) : MainChgOldAddr p (rcPre s4 p.r)
            (bL.nodeAt (rcPre s4 p.r) (bL.cpu (rcPre s4 p.r)) (rqOff 255#u64)))
          have h2 := old.q255
          unfold LawfulStore.rqQ at h2 ⊢
          simp only at h2 ⊢
          rw [nodeY, h1]; exact h2 }
  have hH : ∀ q ∈ g1.H.scs, q ∈ g'.H.scs := fun q hq => by
    obtain ⟨z, hz⟩ := id hq
    exact ⟨z, by rw [post.heap.2.2 q (hfresh q hq), hz]⟩
  have := MainOld.of_writes (v := MainV.ofP p) old w (fun b hb hw => (hAp hw).1) hN fit hH c
  rwa [MainP.withV_ofP] at this

/-- **`MainInv` at the exit of main-line step 3** (module docstring): `MainOld` by `MainOld.of_writes`, `MainNew` by `Post3`. -/
theorem main_inv_3 {g1 g' : S1aG BS} {s4 y : BS} {extra : Aeneas.Std.Array obj.Slot 3#usize} {p : MainP} {UT nfi : U64}
    {T : Set U64} (hP : p.AtExit3) (G : W3Geo p mainCf s4 (rcPre s4 p.r)) (fit : MainFit p)
    (hN : NodePlaced bst T (rcPre s4 p.r) (bL.cpu (rcPre s4 p.r)))
    (old : MainOld g1.H p (rcPre s4 p.r))
    (w : WritesIn bst (rcPre s4 p.r) y (W3 s4 p.r p.cn p.t mainCf g1.H))
    (post : Post3 g1 g' s4 y extra p.r p.cn UT nfi p.t mainCf)
    (hT : ∀ u ∈ g1.H.tcbs, u = p.idl ∨ u = p.r) (hfresh : ∀ q ∈ g1.H.scs, q ≠ p.t)
    (hnx : nxA bst (bL.wr (rcPre s4 p.r) (stA p.r) sched.TS_RESTART) (tcbSrc p.cn mainCf) ≠ 0#u64 →
      nxA bst (bL.wr (rcPre s4 p.r) (stA p.r) sched.TS_RESTART) (tcbSrc p.cn mainCf) ∈ w1OS KB IB 1)
    (dRsc : MainDisj bst y p.r p.t p.rsc p.cn) (dSc : MainDisj bst y p.r p.t p.sc p.cn)
    (dIdlR : IdlDisj bst y p.idl p.r p.t p.rsc p.cn) (dIdlS : IdlDisj bst y p.idl p.r p.t p.sc p.cn)
    (ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) p.idl p.r p.t p.cn)
    (ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) p.idl p.r p.t p.cn) :
    MainInv g'.H p y := by
  have oldY := mainOld_of_w3 G fit hN old w post hT hfresh hnx
  have hc8 : layout.ks.CUR_DOMAIN = 8#u64 := UScalar.eq_of_val_eq (by simp)
  have hcur : bL.mem y (wa (bL.ksb y) 8#u64) = p.dom := by
    have := oldY.curDom
    rwa [hc8] at this
  have hcpu : bL.cpu y = 0#u64 := w.2.1.trans G.hcpu
  have ht : TcbAddr p.t := tcbAddr_lit rfl (by have := G.htlo; omega) G.ht4 (by have := G.hthi; omega)
  exact { toMainOld := oldY, toMainNew := mainNew_of_post3 hP post hcur hcpu ht hT dRsc dSc dIdlR dIdlS ksDT ksCD }

end

end Fl4ProofsA64.P3

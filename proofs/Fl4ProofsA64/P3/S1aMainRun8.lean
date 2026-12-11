import Fl4ProofsA64.P3.S1aMain8Keep8
import Fl4ProofsA64.P3.S1aMain8Y3
import Fl4ProofsA64.P3.S1aMain8At

/-!
P3 (aarch64, W36 slot 4): **`main_run_8`: the eight-step main line** (`main_run_7`, then the new thread's `SysYield` back to the root thread).

The `Main8` facts are collected at the exit `y5` of step 5 (`Main8Carry`: `Main6`, the slot facts of step 3 carried by `keep45_c8`, `MainOld`),
carried over steps 6, 7, 8 by `keep8_step6/7/8`; `SysPlace` is taken over step 7 by the `Yield` entry, and step 8 is `main_step8`.
Premises: those of `main_run_7`. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "IP" => (bwv IPb)
local notation "SL53" => (bwv (RRb + 32 * 53))

/-- The geometry of `Pin8` moves with the state only through `ksb` and `cpu`. -/
theorem Geo8.congr {p : MainP} {y y' : BS} (G : Geo8 p y) (hk : bL.ksb y' = bL.ksb y) (hc : bL.cpu y' = bL.cpu y) : Geo8 p y' := by
  have nb : bL.nodeBase y' (bL.cpu y') = bL.nodeBase y (bL.cpu y) := by
    show (bL.ksb y').val + 223488 + (bL.cpu y').val * 4288 = (bL.ksb y).val + 223488 + (bL.cpu y).val * 4288
    rw [hk, hc]
  exact
    { dRsc := G.dRsc.node_congr hk hc
      dSc := G.dSc.node_congr hk hc
      dI := G.dI.node_congr hk hc
      ksDT := by rw [hk]; exact G.ksDT
      ksCD := by rw [hk]; exact G.ksCD
      placed := { align := by rw [nb]; exact G.placed.align, fits := by rw [nb]; exact G.placed.fits, disj := fun _ h => h.elim } }

variable {r mt sl : U64} {uw : U64 → U64}

set_option maxHeartbeats 8000000 in
/-- **Entry 8 on top of the seven-step main line** (module docstring). -/
theorem main_run_8_of (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) {Re bits : U64 → Nat} {a : WA}
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState)
    {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS} {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS}
    {a' a1 a2 : WA} {y2 : BS} {a4 : WA} {g3 : S1aG BS} {y3 : BS} {a5 : WA} {q3 : BS} {H3 : Heap} {a6 a7 : WA} {y4 y5 z y : BS}
    (M : MainRun7Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y) :
    ∃ y8 : BS, MainRun8Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8 := by
  have M7 := M
  obtain ⟨M6p, run7, exit7, R0, -, ⟨b7, a7', hsys7⟩, rSt, rInq, rQ, w7, V7⟩ := M
  have M6p' := M6p
  obtain ⟨M5, hclk5, -, -, -, exit6, R6, qw, zst, zinq, -, -, -, zcons, fΩ, fT, fN, w6, -, -, hSPz, tFz⟩ := M6p'
  have M3 := M5.1.1
  have slots := main_y3_slots O OU U hsl hr ha M3
  obtain ⟨P, post, -, exit3, inv, nx3⟩ := M3
  obtain ⟨-, exit5, R5, w45, M6, -, -⟩ := M5.2
  obtain ⟨hOS, hUq, hIP⟩ := usrFacts_y2 P
  obtain ⟨⟨-, -, hwr, R3, hp3⟩, -, -, hg3⟩ := post
  have hk2 : bL.ksb y2 = KB := P.2.2.1
  have hc2 : bL.cpu y2 = 0#u64 := P.2.2.2.1
  have wU : WritesIn bst y2 (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (UsrAW tcbBl tcbRl RT) :=
    usr_writes (runCtx_y2 P).taddr tcb_bl_al tcb_rl_lt y2
  have hk3 : bL.ksb y3 = KB := hwr.1.trans (wU.1.trans hk2)
  have hc3 : bL.cpu y3 = 0#u64 := hwr.2.1.trans (wU.2.1.trans hc2)
  have vT := vTT
  have ht : UTb + 128 ≤ (TT).val := by rw [vT]; omega
  have U4 : UsrApart g3 (mainBootP TT sl) y3 IP 255#u64 :=
    usrApart_of (g := g') (H' := H3) (q := q3) (t := TT) (sl := sl) (mcp := 255#u64) hg3 hOS hUq hIP hp3.heap.2.2 ht R3 hk3 hc3
  have V4 : SspWOS g3 (mainBootP TT sl) y3 IP 255#u64 :=
    sspWOS_of_exit (p := mainBootP TT sl) exit3 R3 inv (by rw [hc3]; simp)
  have inOS : ∀ x ∈ w1OS KB IB 1, x ∈ g3.OS := fun x hx => by
    rw [hg3]; exact s1aRtSlots_sub _ _ (hOS ▸ hx)
  have mT : bwv (UTb + 4096 + 64) ∈ g3.OS := by
    have hb : (TT).val < 2 ^ 64 := by rw [vT]; norm_num
    have eb : (bjA TT (zA (1#u64 : U64).val 0#u64) 0).val = (TT).val := by
      rw [bjA_val (by rw [Nat.zero_mul, Nat.add_zero]; exact hb), Nat.zero_mul, Nat.add_zero]
    rw [hg3]
    refine Or.inr ⟨rfl, 0, by simp, 2, Or.inl ⟨rfl, by omega⟩, ?_⟩
    rw [eb, vT, bwv_val (by norm_num)]
  have k45 := keep45_c8 (sl := sl) w45 hk3 hc3 U4.os V4.os
    (inOS _ (Or.inr ⟨53, by norm_num, bwv_val (by norm_num)⟩)) (inOS _ (Or.inr ⟨1002, by norm_num, bwv_val (by norm_num)⟩)) mT
  -- the words of `C8W` at `y5`
  have sv : ∀ (K : U64) (n : Nat), K.val = n → n < 8192 → (mainSlot (bwv RRb) K).val = RRb + 32 * n := fun K n e h => by
    have : RRb + 32 * 8192 < 2 ^ 64 := by norm_num
    rw [mainSlot_val (by rw [vRR, e]; omega) (by rw [e]; omega), vRR, e]
  have s53 := sv 53#u64 53 (by simp) (by omega)
  have s1002 := sv 1002#u64 1002 (by simp) (by omega)
  have sT : (slotIdx TT 2#u64).val = UTb + 4096 + 64 := by
    have e2 : (2#u64 : U64).val = 2 := by simp
    rw [slotIdx_val (by rw [vT, e2]; norm_num) (by rw [e2]; omega), vT, e2]
  have wd : ∀ (x K : U64) (n : Nat), K.val = n → x.val + n < 2 ^ 64 → (wa x K).val = x.val + n := fun x K n e h => by
    rw [waV (by rw [e]; exact h), e]
  have kc : ∀ x : U64, x.val % 8 = 0 → x.val + 32 < 2 ^ 64 → C8W x → C8W (wa x 8#u64) → capA bst y5 x = capA bst y3 x := by
    intro x h8 hf c0 c1
    have v8 := wd x 8#u64 8 (by simp) (by omega)
    unfold capA
    rw [k45 _ h8 c0, k45 _ (show Aligned (wa x 8#u64) by unfold Aligned; omega) c1]
  have al : RRb % 8 = 0 ∧ (UTb + 4096 + 64) % 8 = 0 ∧ RRb + 2 ^ 18 < 2 ^ 64 ∧ UTb + 4096 + 96 < 2 ^ 64 := by norm_num
  have slUt5 : capA bst y5 (mainSlot (bwv RRb) 53#u64) = .Untyped (bwv UTb) 20#u64 8192#u64 false := by
    have v8 := wd (mainSlot (bwv RRb) 53#u64) 8#u64 8 (by simp) (by rw [s53]; omega)
    exact (kc _ (by omega) (by omega) (by unfold C8W; omega) (by unfold C8W; omega)).trans slots.1
  have slFree5 : capA bst y5 (mainSlot (bwv RRb) 1002#u64) = .Null := by
    have v8 := wd (mainSlot (bwv RRb) 1002#u64) 8#u64 8 (by simp) (by rw [s1002]; omega)
    exact (kc _ (by omega) (by omega) (by unfold C8W; omega) (by unfold C8W; omega)).trans slots.2.1
  have tNoBuf5 : capA bst y5 (slotIdx TT 2#u64) = .Null := by
    have v8 := wd (slotIdx TT 2#u64) 8#u64 8 (by simp) (by rw [sT]; omega)
    exact (kc _ (by omega) (by omega) (by unfold C8W; omega) (by unfold C8W; omega)).trans slots.2.2
  have nx5 : nxA bst y5 (mainSlot (bwv RRb) 53#u64) = mainSlot (bwv RRb) 1001#u64 := by
    have v24 := wd (mainSlot (bwv RRb) 53#u64) 24#u64 24 (by simp) (by rw [s53]; omega)
    have e := k45 _ (show Aligned (wa (mainSlot (bwv RRb) 53#u64) 24#u64) by unfold Aligned; omega) (by unfold C8W; omega)
    unfold nxA at nx3 ⊢
    rw [e]; exact nx3
  -- `Main8Carry` at `y5`
  obtain ⟨p, hp⟩ : ∃ p, p = mainP7 sl y5 := ⟨_, rfl⟩
  have M6' : Main6 g3.H p y5 := hp ▸ M6
  have c5 : Main8Carry g3.H p y5 :=
    { old := M6'.old, tSc := M6'.tSc, tPrio := M6'.tPrio, tAff := M6'.tAff, tDom := M6'.tDom, tYield := M6'.tYield
      tFlags := M6'.tFlags, tCn := M6'.tCn, tNoBuf := by rw [hp]; exact tNoBuf5
      rDom := M6'.old.rDom, rBntfn := M6'.old.rBntfn, slUt := by rw [hp]; exact slUt5, slNew := M6'.slNew
      nx53 := by rw [hp]; exact nx5, slFree := by rw [hp]; exact slFree5 }
  have G5 : Geo8 p y5 :=
    { dRsc := M6'.dRsc, dSc := M6'.dSc, dI := by rw [hp]; exact inv.dIdlR.node_congr w45.1 w45.2.1, ksDT := M6'.ksDT, ksCD := M6'.ksCD
      placed := { align := R5.placed.align, fits := R5.placed.fits, disj := fun _ h => h.elim } }
  have fit : MainFit p :=
    { tr := G5.dRsc.tr, ti := G5.dI.ti, scFit := G5.dSc.scFit, rscFit := G5.dRsc.scFit, cnFit := G5.dRsc.cnFit }
  have hsc := G5.dSc.scFit
  have fitq : ∀ v : U64, MainFit (p.withV { p.vals with vQ255 := v }) := fun _ =>
    { tr := fit.tr, ti := fit.ti, scFit := fit.scFit, rscFit := fit.rscFit, cnFit := fit.cnFit }
  -- step 6
  have m7 : Main7 g3.H p z := hp ▸ (main_seam67_of exit5 M6 w6 qw zst zinq zcons fΩ fT fN).1
  have R6p : RunCtx bst g3.H.tcbs p.r p.rsc p.cn IP z := hp ▸ R6
  have w6p : WritesIn bst y5 z (fun b => UsrAW [] (rl6 main6Ip main6Sp) p.r b ∨
      WrResW bst (rcPre (usrS4 p.r y5 [] (rl6 main6Ip main6Sp)) p.r) p.r p.t b) := hp ▸ w6
  have c6 := c5.of_keep (keep8_step6 G5 (rl6_lt _ _) w6p) w6p.1 w6p.2.1 R5.placed fit G5.dRsc.tt hsc
    (q := p.t) (by rw [w6p.2.1, hp]; exact qw.head)
  have G6 := G5.congr w6p.1 w6p.2.1
  -- step 7
  have w7p : WritesIn bst z y (Step7W p.r p.t p.rsc 0#u64 1#u64 z) := by rw [hp]; exact w7
  have V7p : Step7Vals p.sc p.rsc p.hi p.ti z y := hp ▸ V7
  have F7 := fip_frame8 (core.num.U64.wrapping_sub (bL.mem z (regWA p.r layout.reg.NEXT_IP)) 4#u64) R6p.taddr G6.placed
    G6.dRsc.nR R6p.cur m7.rAff
  have ehi : p.hi = 0#u64 := by rw [hp]; rfl
  have eti : p.ti = 1#u64 := by rw [hp]; rfl
  have ea : p.hA = sl := by rw [hp]; rfl
  have k7 := keep8_step7 (p := p) G6 R6p.cur m7.rAff F7.1 F7.2 V7p (by rw [ehi, eti]; exact w7p)
    (show bL.mem z (raA p.rsc p.ti) = 0#u64 from m7.rscRt.trans (by rw [hp]; rfl)) m7.consumed
  have mz : bL.mem z (maxA p.rsc) ≠ 0#u64 := by rw [m7.rscMax]; exact m7.rscMax0
  have ks7 : p.rsc.val + 16 ≤ (bL.ksb z).val ∨ (bL.ksb z).val + 223488 ≤ p.rsc.val + 8 := by
    have v : (wa p.rsc 8#u64).val = p.rsc.val + 8 := wd _ _ 8 (by simp) (by have := G6.dRsc.scFit; omega)
    have h := (sc_words exit6 m7.rscIn mz (b := wa p.rsc 8#u64) (by unfold Aligned; have := m7.rscAl; omega)
      (by omega) (by omega)).2
    omega
  have c7 := c6.of_keep (y' := y) (q := p.r) (fun b ab h => k7 b ab ⟨h, pin8_ne_rsc8 G6 m7.dScs ks7 h⟩) w7p.1 w7p.2.1
    R6p.placed (fitq p.t) G6.dRsc.tt hsc (by rw [hp]; exact rQ.head)
  have G7 := G6.congr w7p.1 w7p.2.1
  -- the root thread's words at `y`
  have kr : ∀ (b : U64) (k : Nat), k < 4096 → k % 8 = 0 → ¬ W7Off k → b.val = p.r.val + k → bL.mem y b = bL.mem z b :=
    fun b k h1 h2 h3 e => w7_word G6.dRsc m7.rscAl (Or.inl ⟨rfl, rfl⟩) G6.placed R6p.cur m7.rAff w7p (Or.inl rfl) h1 h2 h3 e
  have rf := G6.dRsc.tr.fits
  have ra : p.r.val % 4096 = 0 := by simpa using G6.dRsc.tr.align
  have rw' : ∀ (K : U64) (k : Nat), K.val = k → k < 4096 → k % 8 = 0 → ¬ W7Off k → bL.mem y (wa p.r K) = bL.mem z (wa p.r K) :=
    fun K k e h1 h2 h3 => kr _ k h1 h2 h3 (wd _ _ k e (by omega))
  have rcap : ∀ (i : U64) (n : Nat), i.val = n → (n = 0 ∨ n = 2) → capA bst y (slotIdx p.r i) = capA bst z (slotIdx p.r i) := by
    intro i n e hn
    have v : (slotIdx p.r i).val = p.r.val + 32 * n := by rw [slotIdx_val (by omega) (by omega), e]
    have v8 := wd (slotIdx p.r i) 8#u64 8 (by simp) (by omega)
    unfold capA
    rw [kr _ (32 * n) (by omega) (by omega) (by unfold W7Off; omega) v,
      kr _ (32 * n + 8) (by omega) (by omega) (by unfold W7Off; omega) (by omega)]
  have rYld : bL.mem y (yieldA p.r) = 0#u64 :=
    (rw' 3472#u64 3472 (by simp) (by omega) (by omega) (by unfold W7Off; omega)).trans R6p.yld
  have rSc : bL.mem y (scA p.r) = p.rsc :=
    (rw' 3464#u64 3464 (by simp) (by omega) (by omega) (by unfold W7Off; omega)).trans R6p.scw
  have rFlags : bL.mem y (wa p.r 3456#u64) = 0#u64 :=
    (rw' 3456#u64 3456 (by simp) (by omega) (by omega) (by unfold W7Off; omega)).trans R6p.flags
  have rCn : capA bst y (slotIdx p.r 0#u64) = .CNode p.cn 13#u64 51#u64 0#u64 :=
    (rcap 0#u64 0 (by simp) (Or.inl rfl)).trans R6p.cnode
  obtain ⟨iv, hiv, hiv0⟩ := R6p.ibv
  have rIbv : bL.mem y (wa p.r 3512#u64) = iv :=
    (rw' 3512#u64 3512 (by simp) (by omega) (by omega) (by unfold W7Off; omega)).trans hiv
  have rIbc := (rcap 2#u64 2 (by simp) (Or.inr rfl)).trans R6p.ibcap
  -- `SysPlace` at `y`: the root thread's `Yield` keeps it
  have hSP7 : SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS y (rcExtra (tcbExt (bwv RRb) mainCf)) SL53 := by
    have ni : bL.idleW z ≠ bL.curW z := by rw [R6p.cur]; exact R6p.nidle
    have hWe : ∀ b ∈ (∅ : Set U64), b ∈ g3.Uq ∧ FrBw g3.H g3.OS b ∧ FrCw bst g3.OS z b := fun b hb => hb.elim
    have we : WritesIn bst z z (fun b => b ∈ (∅ : Set U64)) := WritesIn.refl _ _
    have hclkz : ClockStill (st := bst) AR1 a z := hclk5.of_curTime (m7.curTime.trans M6'.old.curTime.symm)
    have hpre : S1aPre bst AR1 z a (fun _ _ => True) := by
      obtain ⟨a1x, hn⟩ := hclkz
      obtain ⟨mb, hmb, hv⟩ := specEx (Wit2.ar1_minBudget a1x)
      have hmbs : mb.val ≤ sl.val := by rw [← hv] at hsl; exact BitVec.le_def.1 hsl
      have fv : (Endp.regA p.r layout.reg.FAULT_IP).val = p.r.val + 528 := by
        have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
        rw [Endp.regA_val G6.dRsc.tr (i := layout.reg.FAULT_IP) (by omega), h34]
      have kx : ∀ (v b : U64), Aligned b → (b.val < p.r.val ∨ p.r.val + 4096 ≤ b.val) →
          bL.mem (bL.wr z (Endp.regA p.r layout.reg.FAULT_IP) v) b = bL.mem z b :=
        fun v b ab hb => bL.mem_wr_ne (by unfold Aligned; omega) ab (fun e => by omega)
      have kn : ∀ (v o : U64), o.val < 4288 → o.val % 8 = 0 →
          bL.mem (bL.wr z (Endp.regA p.r layout.reg.FAULT_IP) v) (bL.nodeAt z (bL.cpu z) o) = bL.mem z (bL.nodeA z o) :=
        fun v o ho h8 => kx v _ (nodeAt_aligned G6.placed ho h8) (G6.dRsc.nR o ho)
      have ksc : ∀ (v b : U64) (n : Nat), n < 128 → n % 8 = 0 → b.val = p.rsc.val + n →
          bL.mem (bL.wr z (Endp.regA p.r layout.reg.FAULT_IP) v) b = bL.mem z b := fun v b n hn h8 e => by
        have := m7.rscAl
        have := G6.dRsc.scR
        exact kx v b (by unfold Aligned; omega) (by omega)
      have eh : (headA p.rsc).val % 8 = 0 ∧ p.rsc.val ≤ (headA p.rsc).val ∧ (headA p.rsc).val < p.rsc.val + 128 := by
        have := m7.rscAl
        have := G6.dRsc.scFit
        have c : layout.sc.REFILL_HEAD.val < 128 ∧ layout.sc.REFILL_HEAD.val % 8 = 0 := by simp [layout.sc.REFILL_HEAD]
        have v : (headA p.rsc).val = p.rsc.val + layout.sc.REFILL_HEAD.val := wd _ _ _ rfl (by omega)
        omega
      have er := (rtA_raA_val (i := 0#u64) m7.rscAl G6.dRsc.scFit (by simp)).2
      refine rc_prefix0 (h := 0#u64) (amt := sl) (mb := mb) R6p.toRunCtx0 hn
        (kn _ _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])) ?_ ?_ hmb ?_ ?_ (fun _ _ => True) trivial
      · have := m7.rscAl
        exact (ksc _ (headA p.rsc) ((headA p.rsc).val - p.rsc.val) (by omega) (by omega) (by omega)).trans
          (m7.rscHead.trans ehi)
      · refine (ksc _ (raA p.rsc 0#u64) 104 (by omega) (by omega) (by rw [er]; simp)).trans ?_
        rw [← ehi, m7.rscRh.2, ea]
      · rw [kn _ _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]), m7.consumed]; simp
      · rw [kn _ _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]), m7.consumed]; simpa using hmbs
    have E0 := S1aExitState.user exit6 ni hWe we hSPz
    obtain ⟨⟨Ac2, Ub2, D⟩, hP, hU, hC, ni', hRV⟩ := E0
    have pl := syscall.syscall.yield.place (st := bst) Wit2.ar1_total a D hP hU hC ni' hRV
      (WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
        ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
          obtain ⟨s2, a2⟩ := r
          simp only [WP.uncurry'_pair] at hr ⊢
          exact hr.1⟩)
    have e0 : usrS4 RT z [] [] = z := rfl
    rw [e0] at hsys7
    rw [hsys7] at pl
    simpa only [WP.spec_ok, WP.uncurry'_pair] using pl
  -- step 8
  have R0p : RunCtx0 bst g3.H.tcbs p.t p.sc p.cp y := hp ▸ R0
  have hclk7 : ClockStill (st := bst) AR1 a y := hclk5.of_curTime (c7.old.curTime.trans M6'.old.curTime.symm)
  have hIdle : bL.idleW y ≠ p.r := fun e => by
    have h := G7.dI.ir
    rw [show p.idl = p.r from c7.old.idleW.symm.trans e] at h
    omega
  have ea0 : p.a0 = 20000#u64 := by rw [hp]; rfl
  have ea1 : p.a1 = 0#u64 := by rw [hp]; rfl
  have et0 : p.t0.val ≤ p.now.val := by rw [hp]; exact Nat.le_refl _
  obtain ⟨y8, run8, exit8, R8, hsys8, tRun, tInq, q8, w8, V8, sc8, SP8⟩ :=
    main_step8 (p := p.withV { p.vals with vQ255 := p.r }) (ib := IP) (iv := iv) run7 exit7 R0p c7.old G7.dRsc G7.dSc a hclk7
      (fun mb h => by show mb.val ≤ p.a0.val; rw [ea0]; exact minBudget_le_20000 O mb h) ea1 et0 c7.old.idleScNew hIdle hSP7
      c7.tPrio c7.tAff R6p.inT (by rw [hp]; exact rSt) (by rw [hp]; exact rInq) (by rw [hp]; exact rQ) rYld rSc rFlags rCn
      ⟨rIbv, hiv0⟩ rIbc
  have G7' : Geo8 (p.withV { p.vals with vQ255 := p.r }) y :=
    { dRsc := G7.dRsc, dSc := G7.dSc, dI := G7.dI, ksDT := G7.ksDT, ksCD := G7.ksCD, placed := G7.placed }
  have k8 := keep8_step8 G7' c7.old.scAl R0p.cur c7.tAff V8 w8 sc8 (c7.old.scR1.2.trans ea1) c7.old.consumed
  have c8 := c7.of_keep k8 w8.1 w8.2.1 R0p.placed (fitq p.r) G7.dRsc.tt hsc (q := p.t) q8.head
  have G8 := G7.congr w8.1 w8.2.1
  -- `t`'s `FAULT_TYPE`
  have tf := G7.dRsc.tt.fits
  have fv : (faultA p.t).val = p.t.val + 3376 := wd _ _ 3376 (by simp) (by omega)
  have f7 : bL.mem y (faultA p.t) = bL.mem z (faultA p.t) :=
    w7_word G6.dRsc m7.rscAl (Or.inl ⟨rfl, rfl⟩) G6.placed R6p.cur m7.rAff w7p (Or.inr rfl) (k := 3376) (by omega) (by omega)
      (by unfold W7Off; omega) fv
  have f8 : bL.mem y8 (faultA p.t) = bL.mem y (faultA p.t) :=
    w7_word (p := p) G7.dSc c7.old.scAl (Or.inr ⟨rfl, rfl⟩) G7.placed R0p.cur c7.tAff w8 (Or.inr rfl) (k := 3376) (by omega)
      (by omega) (by unfold W7Off; omega) fv
  have tFault : bL.mem y8 (faultA p.t) = 0#u64 := f8.trans (f7.trans (by rw [hp]; exact tFz))
  refine ⟨y8, M7, run8, exit8, ?_, ?_, ?_, ?_, SP8, ?_⟩
  · rw [hp] at R8; exact R8
  · rw [hp] at hsys8; exact hsys8
  · rw [hp] at V8; exact V8
  · rw [hp] at w8; exact w8
  have m8 : Main8 g3.H (p.withV { p.vals with vQ255 := p.t }) y8 :=
    { old := c8.old, tState := tRun, tInq := tInq, q255 := q8, tSc := c8.tSc, tPrio := c8.tPrio, tAff := c8.tAff, tDom := c8.tDom
      tYield := c8.tYield, tFlags := c8.tFlags, tCn := c8.tCn, tNoBuf := c8.tNoBuf, tFault := tFault, rDom := c8.rDom
      rBntfn := c8.rBntfn, slUt := c8.slUt, slNew := c8.slNew, nx53 := c8.nx53, slFree := c8.slFree
      ksb := w8.1.trans (w7p.1.trans (w6p.1.trans (w45.1.trans hk3)))
      cpu0 := w8.2.1.trans (w7p.2.1.trans (w6p.2.1.trans (w45.2.1.trans hc3)))
      tIn := M6'.tIn, tcbs := by rw [hp]; exact inv.tcbs, dRsc := G8.dRsc, dSc := G8.dSc, ksDT := G8.ksDT, ksCD := G8.ksCD }
  rw [hp] at m8
  exact m8

/-- **The eight-step main line** (module docstring). -/
theorem main_run_8 (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 : BS),
      ∃ (z y y8 : BS),
        MainRun8Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8 := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, y, M⟩ :=
    main_run_7 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits a ha
  obtain ⟨y8, h⟩ := main_run_8_of O OU U hsl hr ha M
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, y, y8, h⟩

end

end Fl4ProofsA64.P3.Wit

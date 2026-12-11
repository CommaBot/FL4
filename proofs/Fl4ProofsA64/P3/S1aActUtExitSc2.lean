import Fl4ProofsA64.P3.S1aActUtExitSc
import Fl4ProofsA64.P3.A64UtHyWit

/-!
P3 (aarch64, Wave 36 slot 1): **the words at the exit state `y` of the Scheduling Context Retype** (`ut_yWordsSc`, `ut_decode_keepWSc`).

The `witSuN 5 7` twins of `ut_decode_keepW` (`A64UtDecKeepA`) and `ut_yWords` (`A64UtHyWit`): the decode keeps the core's time / consumed / current-SC / reprogram / armed / timer-min / release-head words and the root SC's 16 words; `y`
(the state the syscall returns) has the state block and core of the entry, `CUR_TIME = wNow`, `CONSUMED = 0`, `CUR_SC = SCb`, every word of the root SC is the boot SC's (`rscW wNow sl`), and the root thread's `IN_QUEUES` is `0`.

Premises: those of `utRetype_run_sc`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "wa" => core.num.U64.wrapping_add

/-- **The words the decode leaves alone at the Retype witness** (module docstring). -/
def UtKeepWSc (r mt sl : U64) (uw : U64 → U64) (b : U64) : Prop :=
  (∃ o : U64, (o = layout.node.CUR_TIME ∨ o = layout.node.CONSUMED ∨ o = layout.node.CUR_SC ∨ o = layout.node.REPROGRAM ∨
      o = layout.node.ARMED ∨ o = layout.node.TIMER_MIN ∨ o = layout.node.RELEASE_HEAD) ∧
    b = bL.nodeAt (witSuN 5#u64 7#u64 r wNow mt sl uw) (bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw)) o) ∨
  (∃ k : Nat, k < 16 ∧ b.val = SCb + 8 * k)

set_option maxHeartbeats 16000000 in
/-- **A Retype decode at the witness keeps `UtKeepW`** (module docstring). -/
theorem ut_decode_keepWSc (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    {a1 ad : WA} {q : BS}
    (hdec : untyped.decode bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a1 1#u64 6#u64 (bwv (RRb + 32 * 53))
      (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, ad)) :
    bL.ksb q = bL.ksb (witSuN 5#u64 7#u64 r wNow mt sl uw) ∧ bL.cpu q = bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw) ∧
    ∀ b, UtKeepWSc r mt sl uw b → bL.mem q b = bL.mem (witSuN 5#u64 7#u64 r wNow mt sl uw) b := by
  set s : BS := witSuN 5#u64 7#u64 r wNow mt sl uw with hs
  obtain ⟨Pp, D0⟩ := ut_chainKUN (mn := 5#u64) (mu := 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have X0 := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have source : obj.Slot.cap bst (bwv (RRb + 32 * 53)) s = ok (.Untyped (bwv UTb) 20#u64 0#u64 false) :=
    (capA_eq _ _).trans (congrArg ok wit_capU)
  have F := untyped.decode.frame0 (ar := AR1) Wit2.ar1_total ut_decPreK ut_sysPlaceK D0.ch.sys source wit_frameMasksU
    a1 1#u64 6#u64 (bwv IPb)
  obtain ⟨⟨res, q', ad'⟩, ev, W⟩ := spec_exists_dut F
  rw [hdec] at ev
  obtain ⟨-, e2⟩ := Prod.mk.inj (ok_inj_ff ev.symm)
  obtain ⟨eq, -⟩ := Prod.mk.inj e2
  subst eq
  simp only [WP.uncurry'_pair] at W
  obtain ⟨hk, hc, hw⟩ := W
  have q0 := D0.ch.blk.1.choose_spec.choose_spec
  have cur0 : bL.curW s = RT := by rw [hs]; exact curW2
  have hcT : RT ∈ (HK).tcbs := cur0 ▸ q0.curT
  have ht : TcbAddr RT := q0.tcbs _ hcT
  have np := q0.nodes _ q0.cur
  have vUTn : (bwv UTb).val = UTb := vUT
  refine ⟨hk, hc, fun b hb => ?_⟩
  -- shared: a word that is aligned, off the thread/node/`CapW`/`dpA` footprints and below `UTb` is not in `Fr0`
  have noFr : ∀ b : U64, b.val < UTb → b ≠ stA RT → b ≠ bL.nodeAt s (bL.cpu s) layout.node.SCHED_ACTION →
      ¬ W7.CapW (HK).tcbs (HK).omega (HK).frame b → (∀ t ∈ (HK).tcbs, b ≠ dpA t) →
      b.val ≠ (bL.nodeAt s 0#u64 layout.node.DEBUG_TCBS).val → ¬ Fr0 bst HK (bwv UTb) 20#u64 s b := by
    intro b hub h1 h2 h3 h4 h5
    rintro (h | h | ⟨s2, aligned, nt, us, dest, off, win, hC, e, hR⟩)
    · exact h1 (cur0 ▸ h)
    · exact h2 h
    · rcases hR with h | ⟨-, l, u⟩ | h | ⟨t, ht', h⟩
      · exact h3 h
      · have := hC.pa
        have := hC.aw
        rw [vUTn] at *
        simp only [show (20#u64 : U64).val = 20 from rfl] at *
        omega
      · obtain ⟨-, w⟩ := restart_frame (s := s) (ut_sysPlaceK (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)).os q0 e
        exact h5 (congrArg UScalar.val (h.trans (nodeAt_of_ksb w.1 _ _)))
      · exact h4 t ht' h
  have kS : bL.ksb s = KB := rfl
  have cS : bL.cpu s = 0#u64 := by rw [hs]; exact cpu2
  have nv : ∀ o : U64, o.val < 4288 → (bL.nodeAt s (bL.cpu s) o).val = KBn + 223488 + o.val := fun o ho => by
    rw [nodeAt_val np ho]
    have kS' : bL.ksb (witSuN 5#u64 7#u64 r wNow mt sl uw) = KB := rfl
    have cS' : bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw) = 0#u64 := cpu2
    simp [LawfulStore.nodeBase, kS', cS']
  have nv0 : ∀ o : U64, o.val < 4288 → (bL.nodeAt s 0#u64 o).val = KBn + 223488 + o.val := fun o ho => by
    rw [← cS]; exact nv o ho
  rcases hb with ⟨o, ho, rfl⟩ | ⟨k, hk', hv⟩
  · have ov : o.val < 4288 ∧ o.val % 8 = 0 ∧ o.val ≠ layout.node.SCHED_ACTION.val ∧ o.val ≠ layout.node.DEBUG_TCBS.val := by
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [layout.node.CUR_TIME, layout.node.CONSUMED, layout.node.CUR_SC, layout.node.REPROGRAM, layout.node.ARMED,
          layout.node.TIMER_MIN, layout.node.RELEASE_HEAD, layout.node.SCHED_ACTION, layout.node.DEBUG_TCBS]
    have sa := nv layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
    have dbg := nv0 layout.node.DEBUG_TCBS (by simp [layout.node.DEBUG_TCBS])
    refine hw _ (nodeAt_aligned np ov.1 ov.2.1) (noFr _ (by rw [nv o ov.1]; omega) (fun e => ?_) (fun e => ?_) ?_
      (fun t htt e => node_ne_field np ov.1 htt (q0.tcbs t htt) (by simp) e) (fun e => ?_))
    · rw [stA_eq] at e
      exact node_ne_field np ov.1 hcT ht (K := 3328#u64) (by simp) e
    · have := congrArg UScalar.val e
      rw [nv o ov.1, sa] at this
      exact ov.2.2.1 (by omega)
    · rintro (h | ⟨hm, -⟩)
      · exact W7.tlow_ne_node q0.tcbs np ov.1 h rfl
      · exact out_ne_node (q0.omega _ hm) q0.cur np ov.1 rfl
    · rw [nv o ov.1, dbg] at e
      exact ov.2.2.2 (by omega)
  · have hsc : HK (bwv SCb) = some (.sc 7) := X0.hg _ _ w1H_sc
    have hal : Aligned b := by
      show b.val % 8 = 0
      omega
    have hF : b ∈ (HK).frame := ⟨hal, bwv SCb, .sc 7, hsc, Or.inr (Or.inl ⟨7, rfl⟩), by
      simp only [InObj, HKind.bits]
      rw [vSC]
      omega⟩
    have hΩ : b ∈ (HK).omega := Heap.frame_omega hF
    have out := q0.omega _ hΩ
    refine hw _ hal (noFr _ (by omega) (fun e => ?_) (fun e => ?_) ?_ (fun t htt e => ?_) (fun e => ?_))
    · rw [stA_eq] at e
      exact out_ne_field out hcT ht (K := 3328#u64) (by simp) (congrArg UScalar.val e).symm
    · exact out_ne_node out q0.cur np (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
        (congrArg UScalar.val e).symm
    · rintro (h | ⟨-, hn⟩)
      · exact W7.tlow_ne_out q0.tcbs out h
      · exact hn hF
    · exact out_ne_field out htt (q0.tcbs t htt) (K := 3584#u64) (by simp) (congrArg UScalar.val e).symm
    · exact out_ne_node out D0.ch.hc0 (q0.nodes _ D0.ch.hc0) (o := layout.node.DEBUG_TCBS)
        (by simp [layout.node.DEBUG_TCBS]) e.symm


variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw
local notation "ND" o:max => bL.nodeAt (witSuN 5#u64 7#u64 r wNow mt sl uw) (bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw)) o

/-- `CUR_TIME` (48) and `REPROGRAM` (56) of core 0 at the Retype state are the boot node's. -/
theorem ut_nodeBootSc (K : U64) (k : Nat) (hk : K.val = k) (h : k = 48 ∨ k = 56) :
    bL.mem SU (ND K) = nodeW IB 0 wNow k := by
  have n21 : ND K = bL.nodeAt (w1S KB IB 1 r wNow mt sl uw) 0#u64 K := by
    rw [show bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw) = 0#u64 from cpu2, nodeAt21]
  have keep := node_keep (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (c := 0#u64) (o := K) (by simp) (by omega) (fun _ => by omega)
  rw [n21]
  refine keep.trans ?_
  rw [w1_node lay1 (c := 0#u64) (K := K) (by simp) (by omega) (by omega)]
  have v : (bL.nodeAt (bootS KB IB 1 r wNow mt) 0#u64 K).val = (KB : U64).val + (223488 + k) := by
    have e := nodeAt_bv (r := r) (now := wNow) (mt := mt) lay1.w0 (c := 0#u64) (o := K) (by simp) (by omega)
    rw [e, hk]
    simp
    omega
  refine (bootS_mem lay1.w0 _).trans ?_
  show bootM KB IB 1 r wNow mt (bL.nodeAt (bootS KB IB 1 r wNow mt) 0#u64 K) = nodeW IB 0 wNow k
  rw [bootM_ks lay1.w0.kbw (o := 223488 + k) (by omega) v]
  rcases h with rfl | rfl <;> simp [ksW]

/-- Two node words of the Retype state's core at different offsets are different. -/
theorem ut_nodeNeSc {T : Set U64} (np : NodePlaced bst T SU (bL.cpu SU)) (o p : U64) (ho : o.val < 4288) (hp : p.val < 4288)
    (d : o.val ≠ p.val) : ND o ≠ ND p := fun e => by
  have h := congrArg UScalar.val e
  rw [nodeAt_val np ho, nodeAt_val np hp] at h
  omega

set_option maxHeartbeats 16000000 in
/-- **The words at the exit state of the witness's Retype** (module docstring). -/
theorem ut_yWordsSc (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) {y : BS} {a' : WA}
    (esys : syscall.syscall bst AR1 SU a fl4_abi.syscall.SysSend false = ok (false, y, a')) :
    bL.ksb y = bL.ksb SU ∧ bL.cpu y = bL.cpu SU ∧
    bL.mem y (ND layout.node.CUR_TIME) = wNow ∧ bL.mem y (ND layout.node.CONSUMED) = 0#u64 ∧
    bL.mem y (ND layout.node.CUR_SC) = bwv SCb ∧
    (∀ K : U64, K.val < 128 → K.val % 8 = 0 → bL.mem y (wa (bwv SCb) K) = rscW wNow sl K.val) ∧
    bL.mem y (wa RT 3592#u64) = 0#u64 ∧ bL.mem y (ND layout.node.REPROGRAM) = 0#u64 ∧
    bL.mem y (ND layout.node.IDLE_THREAD) = bwv (IB : U64).val ∧
    ∃ (a1 : WA) (q : BS) (ad : WA),
      syscall.budget_ok bst AR1 SU a = ok (true, SU, a1) ∧
      untyped.decode bst AR1 SU a1 1#u64 6#u64 (bwv (RRb + 32 * 53)) (.Untyped (bwv UTb) 20#u64 0#u64 false)
        (bwv IPb) witExtra = ok (core.result.Result.Ok (), q, ad) ∧
      WritesIn bst q y (fun b => b = stA RT ∨ SchedResW SU b) := by
  obtain ⟨a1, a2, a'', X, y', hbud, -, hfin, esys', -, -, -, -, -, -, -, ⟨-, -, -, -, -, q, ad, hdec, wX, curX, actX, stX,
    yX, scX, inqX⟩, -, -, -, -, -, idleX, -⟩ := ut_exitSc O OU U hsl hr a ha
  have e := ok_inj_ff (esys'.symm.trans esys)
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨kq, cq, keep⟩ := ut_decode_keepWSc O OU U hsl hr hdec
  obtain ⟨_, D0⟩ := ut_chainKUN (mn := 5#u64) (mu := 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have X0 := ut_ktOut (mn := 5#u64) (mu := 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have q0 := D0.ch.blk.1.choose_spec.choose_spec
  have cur0 : bL.curW SU = RT := curW2
  have hcT : RT ∈ (HK).tcbs := cur0 ▸ q0.curT
  have ta : TcbAddr RT := q0.tcbs _ hcT
  have np := q0.nodes _ q0.cur
  have kX : bL.ksb X = bL.ksb SU := wX.1.trans kq
  have cX : bL.cpu X = bL.cpu SU := wX.2.1.trans cq
  have nX : ∀ o : U64, bL.nodeAt X (bL.cpu X) o = ND o := fun o => by rw [cX, nodeAt_of_ksb kX]
  have nodeKeep : ∀ o : U64, (o = layout.node.CUR_TIME ∨ o = layout.node.CONSUMED ∨ o = layout.node.CUR_SC ∨
      o = layout.node.REPROGRAM ∨ o = layout.node.ARMED ∨ o = layout.node.TIMER_MIN ∨ o = layout.node.RELEASE_HEAD) →
      o.val < 4288 → o.val % 8 = 0 → bL.mem X (ND o) = bL.mem SU (ND o) := fun o ho h1 h2 => by
    refine (wX.mem_eq (nodeAt_aligned np h1 h2) (fun e => ?_)).trans (keep _ (Or.inl ⟨o, ho, rfl⟩))
    rw [stA_eq] at e
    exact node_ne_field np h1 hcT ta (K := 3328#u64) (by simp) e
  -- SC words: aligned, outside the thread and node words, and `X` has the Retype state's
  have scOut : ∀ K : U64, K.val < 128 → K.val % 8 = 0 →
      Aligned (wa (bwv SCb) K) ∧ OutsideObjs bst (HK).tcbs (bootCs 1) SU (wa (bwv SCb) K) ∧ (wa (bwv SCb) K).val = SCb + K.val := by
    intro K hK h8
    have v : (wa (bwv SCb) K).val = SCb + K.val := by
      rw [wa_valm, vSC]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have al : Aligned (wa (bwv SCb) K) := by
      unfold Aligned; rw [v]; omega
    have hsc : HK (bwv SCb) = some (.sc 7) := X0.hg _ _ w1H_sc
    have hF : wa (bwv SCb) K ∈ (HK).frame := ⟨al, bwv SCb, .sc 7, hsc, Or.inr (Or.inl ⟨7, rfl⟩), by
      simp only [InObj, HKind.bits]
      rw [v, vSC]
      omega⟩
    exact ⟨al, q0.omega _ (Heap.frame_omega hF), v⟩
  have scKeep : ∀ K : U64, K.val < 128 → K.val % 8 = 0 → bL.mem X (wa (bwv SCb) K) = rscW wNow sl K.val := by
    intro K hK h8
    obtain ⟨al, out, v⟩ := scOut K hK h8
    refine (wX.mem_eq al (fun e => ?_)).trans ((keep _ (Or.inr ⟨K.val / 8, by omega, by rw [v]; omega⟩)).trans
      ((scW_keep (c0 := WitMsg.retypeN 5#u64 7#u64) w1_rsc hK).trans (w1_sR lay1 hK)))
    rw [stA_eq] at e
    exact out_ne_field out hcT ta (K := 3328#u64) (by simp) (congrArg UScalar.val e).symm
  have zero : ∀ (o : U64) (k : Nat), o.val = k → k = 40 ∨ k = 112 ∨ k = 64 → bL.mem SU (ND o) = 0#u64 := fun o k hk h =>
    ut_nodeZeroSc o k hk (by omega) (by unfold NZ; omega) (by omega) (by omega) (by omega) (by omega)
  have vCT : layout.node.CUR_TIME.val = 48 := by simp [layout.node.CUR_TIME]
  have vCN : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have vSC' : layout.node.CUR_SC.val < 4288 ∧ layout.node.CUR_SC.val % 8 = 0 := by simp [layout.node.CUR_SC]
  have vRP : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have vTM : layout.node.TIMER_MIN.val = 112 := by simp [layout.node.TIMER_MIN]
  have vRH : layout.node.RELEASE_HEAD.val = 64 := by simp [layout.node.RELEASE_HEAD]
  have csc0 : bL.mem SU (ND layout.node.CUR_SC) = bwv SCb :=
    (s2_root_current (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).2.2
  have cons : bL.mem X (ND layout.node.CONSUMED) = 0#u64 :=
    (nodeKeep _ (Or.inr (Or.inl rfl)) (by omega) (by omega)).trans (zero _ 40 vCN (Or.inl rfl))
  have cscX : bL.mem X (ND layout.node.CUR_SC) = bwv SCb :=
    (nodeKeep _ (Or.inr (Or.inr (Or.inl rfl))) vSC'.1 vSC'.2).trans csc0
  have tmX : bL.mem X (ND layout.node.TIMER_MIN) = 0#u64 :=
    (nodeKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by omega) (by omega)).trans
      (zero _ 112 vTM (Or.inr (Or.inl rfl)))
  have rhX : bL.mem X (ND layout.node.RELEASE_HEAD) = 0#u64 :=
    (nodeKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (by omega) (by omega)).trans
      (zero _ 64 vRH (Or.inr (Or.inr rfl)))
  have V := finish_resume_vals Wit2.ar1_total X y' a2 a'' (sc := bwv SCb) (T := (HK).tcbs)
    (by rw [cX]; exact np.ksb kX) (curX ▸ hcT) (curX ▸ ta)
    (by rw [actX]; unfold sched.ACTION_RESUME_CURRENT; rfl)
    (by rw [nX]; exact tmX)
    (by rw [nX]; exact rhX)
    (by rw [curX]; exact yX) (by rw [curX]; exact stX)
    (by show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CONSUMED) = 0#u64
        rw [nX]; exact cons)
    (by show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CUR_SC) = bwv SCb
        rw [nX]; exact cscX)
    (by rw [curX, eq_of_spec_fd (obj.Tcb.sc.spec (L := bL) X _)]; exact congrArg ok scX)
    (by show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.REPROGRAM) ≠ 0#u64
        rw [nX, nodeKeep _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by omega) (by omega),
          ut_nodeBootSc _ 56 vRP (Or.inr rfl)]
        simp [nodeW])
    hfin
  obtain ⟨W, -, -, reprY, consY, cscY, -⟩ := V
  have nA : ∀ o : U64, bL.nodeA X o = ND o := nX
  rw [nA] at reprY consY cscY
  have vW : layout.node.SCHED_ACTION.val = 16 ∧ layout.node.ARMED.val = 80 ∧ layout.node.IPI_PENDING.val < 4288 ∧
      layout.node.IPI_PENDING_HI.val < 4288 ∧ layout.node.IPI_PENDING.val ≠ 48 ∧ layout.node.IPI_PENDING_HI.val ≠ 48 := by
    simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]
  have timeY : bL.mem y' (ND layout.node.CUR_TIME) = wNow := by
    have off : ¬ SchedResW X (ND layout.node.CUR_TIME) := by
      unfold SchedResW
      simp only [nA]
      rintro (h | h | h | h | h)
      · exact ut_nodeNeSc np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNeSc np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNeSc np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNeSc np _ _ (by omega) vW.2.2.1 (by omega) h
      · exact ut_nodeNeSc np _ _ (by omega) vW.2.2.2.1 (by omega) h
    refine (W.mem_eq (nodeAt_aligned np (by omega) (by omega)) off).trans ?_
    rw [nodeKeep _ (Or.inl rfl) (by omega) (by omega), ut_nodeBootSc _ 48 vCT (Or.inl rfl)]
    simp [nodeW]
  have scY : ∀ K : U64, K.val < 128 → K.val % 8 = 0 → bL.mem y' (wa (bwv SCb) K) = rscW wNow sl K.val := by
    intro K hK h8
    obtain ⟨al, out, -⟩ := scOut K hK h8
    have no : ∀ o : U64, o.val < 4288 → wa (bwv SCb) K ≠ ND o := fun o ho e =>
      out_ne_node out q0.cur np (o := o) ho (congrArg UScalar.val e).symm
    refine (W.mem_eq al ?_).trans (scKeep K hK h8)
    unfold SchedResW
    simp only [nA]
    rintro (h | h | h | h | h)
    · exact no _ (by omega) h
    · exact no _ (by omega) h
    · exact no _ (by omega) h
    · exact no _ vW.2.2.1 h
    · exact no _ vW.2.2.2.1 h
  have inqY : bL.mem y' (wa RT 3592#u64) = 0#u64 := by
    have no : ∀ o : U64, o.val < 4288 → wa RT 3592#u64 ≠ ND o := fun o ho e =>
      node_ne_field np ho hcT ta (K := 3592#u64) (by simp) e.symm
    refine (W.mem_eq (field_aligned ta (K := 3592#u64) (by simp) (by simp)) ?_).trans inqX
    unfold SchedResW
    simp only [nA]
    rintro (h | h | h | h | h)
    · exact no _ (by omega) h
    · exact no _ (by omega) h
    · exact no _ (by omega) h
    · exact no _ vW.2.2.1 h
    · exact no _ vW.2.2.2.1 h
  have idleY : bL.mem y' (ND layout.node.IDLE_THREAD) = bwv (IB : U64).val := by
    have vI : layout.node.IDLE_THREAD.val = 8 := idle8
    have v8 : layout.node.IPI_PENDING.val ≠ 8 ∧ layout.node.IPI_PENDING_HI.val ≠ 8 := by
      simp [layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]
    have off : ¬ SchedResW X (ND layout.node.IDLE_THREAD) := by
      unfold SchedResW
      simp only [nA]
      rintro (h | h | h | h | h)
      · exact ut_nodeNeSc np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNeSc np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNeSc np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNeSc np _ _ (by omega) vW.2.2.1 (by omega) h
      · exact ut_nodeNeSc np _ _ (by omega) vW.2.2.2.1 (by omega) h
    refine (W.mem_eq (nodeAt_aligned np (by omega) (by omega)) off).trans ?_
    have h := idleX
    unfold LawfulStore.idleW at h
    rw [nX] at h
    exact h
  have nS : ∀ o : U64, bL.nodeA SU o = ND o := fun o => rfl
  have sw : ∀ b, SchedResW X b → SchedResW SU b := fun b h => by
    unfold SchedResW at h ⊢
    simp only [nA] at h
    simp only [nS]
    exact h
  have wq : ∀ b, (b = stA RT ∨ SchedResW X b) → (b = stA RT ∨ SchedResW SU b) := fun b h => h.imp id (sw b)
  exact ⟨W.1.trans kX, W.2.1.trans cX, timeY, consY, cscY, scY, inqY, reprY, idleY, a1, q, ad, hbud, hdec,
    (wX.trans W).mono fun b h => wq b h⟩


end

end Fl4ProofsA64.P3.Wit

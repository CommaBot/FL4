import Fl4ProofsA64.P3.S1aActUtRetypeClosed
import Fl4ProofsA64.P1.S1aActUtDecFr0

/-!
P3 (aarch64, Wave 35 slot 1): **the words the Retype decode at the witness leaves alone** (`ut_decode_keepW`).

At the Retype witness `witSu` (the RAM Untyped, free index `0`), every decode result `q` (`untyped.decode … = ok (.Ok (), q, ad)`) agrees with the start state on the words of `UtKeepW`:
the core's `CUR_TIME`, `CONSUMED`, `CUR_SC`, `REPROGRAM`, `ARMED`, `TIMER_MIN` and `RELEASE_HEAD` words, and the 16 words of the root thread's SC object (`SCb + 8k`, `k < 16`; the SC has `2^7` bytes);
and the state-block address and the core are unchanged.

Proof: `untyped.decode.frame0` gives `WritesIn st s q (Fr0 st HK p sb s)`; every `UtKeepW` word is aligned and outside `Fr0`: not the root thread's `STATE` word, not `SCHED_ACTION`, not a `CapW` word
(node words: `tlow_ne_node`, `out_ne_node`; SC words are frame words, so not `CapW`, and `OutsideObjs` of the chain keeps them off the TCBs and nodes), not `nwA`, not `dpA t`, and outside the window
`[aligned, aligned + win 2^z) ⊆ [UTb, UTb + 2^20)` (`CrtA.pa`/`CrtA.aw`: node words and the SC lie below `UTb`).

Premises: [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`. No [S]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)

/-- **The words the decode leaves alone at the Retype witness** (module docstring). -/
def UtKeepW (r mt sl : U64) (uw : U64 → U64) (b : U64) : Prop :=
  (∃ o : U64, (o = layout.node.CUR_TIME ∨ o = layout.node.CONSUMED ∨ o = layout.node.CUR_SC ∨ o = layout.node.REPROGRAM ∨
      o = layout.node.ARMED ∨ o = layout.node.TIMER_MIN ∨ o = layout.node.RELEASE_HEAD) ∧
    b = bL.nodeAt (witSu r wNow mt sl uw) (bL.cpu (witSu r wNow mt sl uw)) o) ∨
  (∃ k : Nat, k < 16 ∧ b.val = SCb + 8 * k)

set_option maxHeartbeats 16000000 in
/-- **A Retype decode at the witness keeps `UtKeepW`** (module docstring). -/
theorem ut_decode_keepW (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    {a1 ad : WA} {q : BS}
    (hdec : untyped.decode bst AR1 (witSu r wNow mt sl uw) a1 1#u64 6#u64 (bwv (RRb + 32 * 53))
      (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, ad)) :
    bL.ksb q = bL.ksb (witSu r wNow mt sl uw) ∧ bL.cpu q = bL.cpu (witSu r wNow mt sl uw) ∧
    ∀ b, UtKeepW r mt sl uw b → bL.mem q b = bL.mem (witSu r wNow mt sl uw) b := by
  set s : BS := witSu r wNow mt sl uw with hs
  obtain ⟨Pp, D0⟩ := ut_chainKU (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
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
    have kS' : bL.ksb (witSu r wNow mt sl uw) = KB := rfl
    have cS' : bL.cpu (witSu r wNow mt sl uw) = 0#u64 := cpu2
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

end

end Fl4ProofsA64.P3.Wit

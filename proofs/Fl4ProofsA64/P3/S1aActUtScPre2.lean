import Fl4ProofsA64.P3.S1aActUtExitSc

/-!
P3 (aarch64, Wave 36 slot 3, for slot 1's main-line step 3): **four evaluations at the literal state of the Scheduling Context Retype**, `witSuN 5 7`.

* `sc_empty1000`: root slot `1000` is empty (`ensure_empty_slots`).
* `sc_noChildren`: the RAM Untyped in root slot `53` has no CDT child (`ensure_no_children`; its `NEXT` word is `0` since boot).
* `sc_stsRestart`: `set_thread_state` of the root thread to `Restart` is the write of its `STATE` word.
* `sc_capRestart`: after that write, root slot `53` still holds the Untyped cap.

**Copied body** (approved exception): `sc_stsRestart` repeats, at the entry state, the local `have sts` of `ut_exitSc` (S1aActUtExitSc). Cleanup when that file is next changed or split: make `sts` a named lemma and have `sc_stsRestart` call it.

Premises: none. No [S]/[J]/[W]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "wa" => core.num.U64.wrapping_add

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

/-- Root slot `1000`, the Retype's destination window, is empty. -/
theorem sc_empty1000 :
    untyped.ensure_empty_slots bst SU (bwv RRb) 1000#u64 (core.num.U64.wrapping_add 1000#u64 1#u64) =
      ok (core.result.Result.Ok ()) := by
  have e1 : wa 1000#u64 1#u64 = 1001#u64 := rfl
  rw [e1, ensure_empty_slots_eqA _ _ _ _ (by simp), if_pos]
  intro i h1 h2
  have hi : i = 1000 := by
    simp at h1 h2
    omega
  subst hi
  have v : (slotAddrA (specPtr (bwv RRb)) (BitVec.ofNat 64 1000)).val = RRb + 32 * 1000 := by
    have b : (bwv RRb).bv.toNat = RRb := vRR
    have m : (BitVec.ofNat 64 1000 * 32#64).toNat = 32 * 1000 := by decide
    rw [slotAddrA_sp]
    show ((bwv RRb).bv + BitVec.ofNat 64 1000 * 32#64).toNat = _
    rw [BitVec.toNat_add, b, m]
  rw [capS2_rs (c0 := WitMsg.retypeN 5#u64 7#u64) (i := 1000) (by norm_num) v]
  exact (capOf_null 1 1000).2 (capOf_big (by norm_num))

/-- The RAM Untyped in root slot `53` has no CDT child. -/
theorem sc_noChildren :
    cdt.ensure_no_children bst SU (bwv (RRb + 32 * 53)) = ok (core.result.Result.Ok ()) := by
  have v : (wa (rs 53) 24#u64).val = RRb + 32 * 53 + 24 := by
    rw [wa_valm, rs_val (by omega)]
    simp
  have keep : bL.mem SU (wa (rs 53) 24#u64) = bL.mem (w1S KB IB 1 r wNow mt sl uw) (wa (rs 53) 24#u64) :=
    ks_keep (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have used : cw0 1 53 ≠ 0 := fun h => by
    have e := (capOf_null 1 53).2 h
    have c : capOf 1 53 = .Untyped (bwv UTb) 20#u64 0#u64 false := by
      unfold capOf
      rw [slotC_hi (by omega)]
      rfl
    rw [c] at e
    cases e
  have nx : NxA bst SU (rs 53) = 0#u64 := by
    have boot := nx_single (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1
      (w1Single_mem.2 ⟨by norm_num, used, by norm_num, by norm_num, by norm_num⟩)
    unfold NxA at boot ⊢
    rw [keep]
    exact boot
  show cdt.ensure_no_children bst SU (rs 53) = _
  unfold cdt.ensure_no_children
  rw [next_eq, nx, bind_ok]
  simp [obj.Slot.is_null]

/-- `set_thread_state` of the root thread to `Restart` is the write of its `STATE` word. -/
theorem sc_stsRestart :
    sched.set_thread_state bst SU (bwv RTb) sched.TS_RESTART =
      ok (bL.wr SU (stA (bwv RTb)) sched.TS_RESTART) := by
  set s : BS := witSuN 5#u64 7#u64 r wNow mt sl uw with hs
  obtain ⟨Pp, Ub', -, D0⟩ := ut_chainK (mn := 5#u64) (mu := 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
    (fun _ => 0) (fun _ => 0) 0#u64
  simp only [← hs] at D0
  have q0 := D0.ch.blk.1.choose_spec.choose_spec
  have cur : bL.curW s = RT := by rw [hs]; exact curW2
  have rc := s2_root_current (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have act0 : bL.actionW s = 0#u64 := by rw [hs]; exact rc.2.1
  have csc0 : bL.cscW s = bwv SCb := by rw [hs]; exact rc.2.2
  have hcT : RT ∈ (HK).tcbs := cur ▸ q0.curT
  have ht : TcbAddr RT := q0.tcbs _ hcT
  have np := q0.nodes _ q0.cur
  have rtw : ∀ (K : U64) (k : Nat), K.val = k → k < 4096 → k ≠ 3576 →
      bL.mem s (wa RT K) = witRtW (WitMsg.retypeN 5#u64 7#u64) k := fun K k hk h4 h8 => by
    have v : (wa RT K).val = (bwv RTb).val + k := by
      rw [wa_valm, vRT, hk]; exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [hs]
    exact wit_rtWords (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ k h4 h8 v
  have sc0 : bL.mem s (wa RT 3464#u64) = bwv SCb := by
    rw [rtw 3464#u64 3464 rfl (by omega) (by omega)]; simp [witRtW, rtW]
  have inq0 : bL.mem s (wa RT 3592#u64) = 0#u64 := by
    rw [rtw 3592#u64 3592 rfl (by omega) (by omega)]; simp [witRtW, rtW]
  have scEq : bL.mem s (scA (bL.curW s)) = bL.cscW s := by rw [cur, csc0, scA]; exact sc0
  have hAc0 := (cur_ac D0.ch.blk.2.1 q0.curT act0 (fun _ => scEq.symm)).2
  have F0 := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) (BlkOK.bxi D0.ch.blk) hAc0 scEq (ut_io s _ _)
  have max0 := F0.act
  have amax := F0.q.2.2.2.2
  have inmax := F0.q.2.1 _ amax F0.q.2.2.2.1
  rw [csc0] at max0 amax inmax
  have nmax : maxA (bwv SCb) ≠ stA RT := fun e => by
    rw [stA_eq] at e
    exact out_ne_field (q0.omega _ inmax) hcT ht (by simp) (congrArg UScalar.val e.symm)
  have aS : Aligned (stA RT) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have nodes : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem (bL.wr s (stA RT) sched.TS_RESTART)
          (bL.nodeAt (bL.wr s (stA RT) sched.TS_RESTART) (bL.cpu (bL.wr s (stA RT) sched.TS_RESTART)) o) =
        bL.mem s (bL.nodeAt s (bL.cpu s) o) := fun o h1 h2 => by
    have e1 : bL.nodeAt (bL.wr s (stA RT) sched.TS_RESTART) (bL.cpu (bL.wr s (stA RT) sched.TS_RESTART)) o =
        bL.nodeAt s (bL.cpu s) o := by
      rw [show bL.cpu (bL.wr s (stA RT) sched.TS_RESTART) = bL.cpu s by simp]
      exact nodeAt_of_ksb (by simp) _ _
    rw [e1]
    refine LawfulStore.mem_wr_off aS (nodeAt_aligned np h1 h2) (fun e => ?_)
    rw [stA_eq] at e
    exact node_ne_field np h1 hcT ht (by simp) e
  have fld : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      bL.mem (bL.wr s (stA RT) sched.TS_RESTART) (wa RT K) = bL.mem s (wa RT K) := fun K k2 k3 k4 =>
    LawfulStore.mem_wr_off aS (field_aligned ht k2 k3) (by
      rw [stA_eq]; exact field_ne ht ht k2 (by simp) (fun _ => by simpa using k4))
  refine sched.set_thread_state.curRun (c := bwv SCb) ?_ ?_ (Or.inr rfl) (LawfulStore.mem_wr_on aS) ?_ ?_ ?_ ?_
  · exact (nodes layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans cur
  · exact (nodes layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans act0
  · exact (fld 3464#u64 (by simp) (by simp) (by simp)).trans sc0
  · intro e
    have := congrArg UScalar.val e
    rw [vSC] at this
    simp at this
  · exact (LawfulStore.mem_wr_off aS amax nmax).trans_ne max0
  · rw [inqA, fld 3592#u64 (by simp) (by simp) (by simp), inq0]; simp

/-- After that write, root slot `53` still holds the Untyped cap. -/
theorem sc_capRestart :
    obj.Slot.cap bst (bwv (RRb + 32 * 53)) (bL.wr SU (stA (bwv RTb)) sched.TS_RESTART) =
      ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := by
  have v : (bwv (RRb + 32 * 53)).val = RRb + 32 * 53 := bwv_val (by omega)
  have v8 : (wa (bwv (RRb + 32 * 53)) 8#u64).val = RRb + 32 * 53 + 8 := by
    rw [wa_valm, v]; simp
  have st : (stA RT).val = RTb + 3328 := by
    rw [stA_eq, field_val rtAddr (by simp), vRT]; simp
  have aS : Aligned (stA RT) := by rw [stA_eq]; exact field_aligned rtAddr (by simp) (by simp)
  have off : ∀ b : U64, (b.val = RRb + 32 * 53 ∨ b.val = RRb + 32 * 53 + 8) →
      bL.mem (bL.wr SU (stA RT) sched.TS_RESTART) b = bL.mem SU b := fun b hb => by
    have al : Aligned b := by
      unfold Aligned
      rcases hb with h | h <;> rw [h]
    refine LawfulStore.mem_wr_off aS al (fun e => ?_)
    have := congrArg UScalar.val e
    rw [st] at this
    have ne : RRb + 32 * 53 ≠ RTb + 3328 ∧ RRb + 32 * 53 + 8 ≠ RTb + 3328 := by decide
    rcases hb with h | h <;> rw [h] at this
    · exact ne.1 this
    · exact ne.2 this
  have same : capA bst (bL.wr SU (stA RT) sched.TS_RESTART) (bwv (RRb + 32 * 53)) = capA bst SU (bwv (RRb + 32 * 53)) := by
    unfold capA
    rw [off _ (Or.inl v), off _ (Or.inr v8)]
  exact (capA_eq _ _).trans (congrArg ok (same.trans wit_capU))

end

end Fl4ProofsA64.P3.Wit

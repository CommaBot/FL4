import Fl4ProofsA64.P3.S1aActUtScRun
import Fl4ProofsA64.P3.S1aActUtEp3

/-!
P3 (aarch64, Wave 36 slot 1): **the Scheduling Context Retype through the whole `syscall`, to its exit state** (`ut_exitSc`).

The `witSuN 5 7` twin of `ut_exit` (`S1aActUtEp3`; the `[S] hsa` discharged by `untyped.decode.saKeep` as in `ut_exit_closed`): `syscall … SysSend` is `finish` after the decode and `set_thread_state`; it ends in a state `y` in which the root
thread is current and `TS_RUNNING`, root slot `1000` is the new Scheduling Context cap's slot, the root CNode cap of the root TCB is intact, and the core's `TIMER_MIN` / `RELEASE_HEAD`, the root thread's yield word and `SC` field and `SCHED_ACTION`
are as at the entry. The decode's end state `q`, the state `X` the dispatch returns and the write frames `q → X` (`STATE` only) and `X → y` (`finish`, `SwB`) are part of the conclusion, so every word the retype and the epilogue do not write is the same at `y`.

Premises: those of `utRetype_run_sc` ([P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`). No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "wa" => core.num.U64.wrapping_add

/-- **The SC witness's Untyped lies in the kernel window.** -/
theorem rtWin_sc {mt : U64} {uw : U64 → U64} {r sl : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA) : RtWin (bwv UTb) 20#u64 := by
  have v : (bwv (RRb + 32 * 53)).val = RRb + 32 * 53 := bwv_val (by omega)
  have mem : bwv (RRb + 32 * 53) ∈ w1OS KB IB 1 := Or.inr ⟨53, by norm_num, v⟩
  exact rtWin_of_utWinCapA ((wit_JU (mn := 5#u64) (mu := 7#u64) (mt := mt) (uw := uw) O hsl hr a).utWin) mem wit_capU

theorem ut_nodeZeroSc {r mt sl : U64} {uw : U64 → U64} (K : U64) (k : Nat) (hk : K.val = k) (hK : k < 4288) (hz : NZ k)
    (h16 : k ≠ 16) (h0 : k ≠ 0) (h24 : k ≠ 24) (h8 : k % 8 = 0) :
    bL.mem (witSuN 5#u64 7#u64 r wNow mt sl uw) (bL.nodeAt (witSuN 5#u64 7#u64 r wNow mt sl uw)
      (bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw)) K) = 0#u64 := by
  have h1 := nz1 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (c := 0#u64) (by simp [bootCs])
    (K := K) hk hK hz h16
  have h2 := node_keep (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    (c := 0#u64) (o := K) (by simp) (by omega) (fun _ => by omega)
  rw [show bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw) = 0#u64 from cpu2, nodeAt21]
  exact h2.trans h1

set_option maxHeartbeats 32000000 in
/-- **Closed** (success path): the Scheduling Context Retype syscall's exit state at the witness (module docstring). -/
theorem ut_exitSc (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (a1 a2 a' : WA) (X y : BS),
      syscall.budget_ok bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a = ok (true, witSuN 5#u64 7#u64 r wNow mt sl uw, a1) ∧
      syscall.dispatch_syscall bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a1 fl4_abi.syscall.SysSend = ok (X, a2) ∧
      syscall.finish bst AR1 X a2 = ok (y, a') ∧
      syscall.syscall bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      bL.curW y = bwv RTb ∧ bL.mem y (stA (bwv RTb)) = sched.TS_RUNNING ∧
      bL.mem y (core.num.U64.wrapping_add (bwv RTb) 3456#u64) = 0#u64 ∧
      cspace.lookup_slot bst y (bwv RTb) 1000#u64 = ok (.Ok { slot := bwv (RRb + 32 * 1000), bits_left := 0#u64 }) ∧
      capA bst y (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 ∧
      bL.ksb y = bL.ksb (witSuN 5#u64 7#u64 r wNow mt sl uw) ∧ bL.cpu y = bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw) ∧
      (bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.TIMER_MIN) = 0#u64 ∧
        bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.RELEASE_HEAD) = 0#u64 ∧
        bL.mem y (wa RT 3472#u64) = 0#u64 ∧ bL.mem y (wa RT 3464#u64) = bwv SCb ∧
        bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.SCHED_ACTION) = sched.ACTION_RESUME_CURRENT ∧
        ∃ (q : BS) (ad : WA),
          untyped.decode bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a1 1#u64 6#u64 (bwv (RRb + 32 * 53))
            (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, ad) ∧
          WritesIn bst q X (fun b => b = stA RT) ∧ bL.curW X = RT ∧ bL.actionW X = 0#u64 ∧
          bL.mem X (stA RT) = sched.TS_RUNNING ∧ bL.mem X (wa RT 3472#u64) = 0#u64 ∧
          bL.mem X (wa RT 3464#u64) = bwv SCb ∧ bL.mem X (wa RT 3592#u64) = 0#u64) ∧
      -- facts for the next step's `RunCtx` (S4) and the new Scheduling Context
      (∀ b : U64, Aligned b → UTb ≤ b.val → b.val < UTb + 128 → bL.mem y b = 0#u64) ∧
      (∃ nfi, capA bst y (bwv (RRb + 32 * 53)) = .Untyped (bwv UTb) 20#u64 nfi false) ∧
      (∀ x ∈ w1OS KB IB 1, x ≠ bwv (RRb + 32 * 1000) → x ≠ bwv (RRb + 32 * 53) →
        capA bst y x = capA bst (witSuN 5#u64 7#u64 r wNow mt sl uw) x) ∧
      capA bst y (slotIdx (bwv RTb) 2#u64) = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) ∧
      bL.mem y (wa RT 3512#u64) = bwv 4198400 ∧ bL.idleW X = bwv (IB : U64).val ∧
      NodePlaced bst (HK).tcbs y (bL.cpu y) ∧ RT ∈ (HK).tcbs ∧ TcbAddr RT ∧
      capA bst y (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 ∧
      (∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3584 →
        bL.mem y (wa RT K) = bL.mem (witSuN 5#u64 7#u64 r wNow mt sl uw) (wa RT K)) ∧
      -- the decode's end state `q` and the transport of the source slot's cap from `q` to `y`
      ∃ (q : BS) (ad : WA),
        untyped.decode bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a1 1#u64 6#u64 (bwv (RRb + 32 * 53))
          (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, ad) ∧
        capA bst y (bwv (RRb + 32 * 53)) = capA bst q (bwv (RRb + 32 * 53)) := by
  set s : BS := witSuN 5#u64 7#u64 r wNow mt sl uw with hs
  obtain ⟨a1, hb, -⟩ := wit_budget_id (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  -- the decode, its creation record and the chain at its end
  obtain ⟨q, a2, cc, run, absent, null1000, hcc, hnn, hnu, hty⟩ :=
    ut_retype_closedN ut_pin_sc O OU U hsl hr (fun _ => 0) (fun _ => 0) 0#u64 a1
  rw [← hs] at run null1000
  obtain ⟨Pp, Ub', hUb, D0⟩ := ut_chainK (mn := 5#u64) (mu := 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  simp only [← hs] at D0
  have X0 := ut_ktOut (mn := 5#u64) (mu := 7#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have source : obj.Slot.cap bst (bwv (RRb + 32 * 53)) s =
      ok (.Untyped (bwv UTb) 20#u64 0#u64 false) := (capA_eq _ _).trans (congrArg ok wit_capU)
  have hfresh : false = false →
      cdt.ensure_no_children bst s (bwv (RRb + 32 * 53)) = ok (.Ok ()) → (0#u64 : U64) = 0#u64 := fun _ _ => rfl
  have hal : ∀ b ∈ Ub', Aligned b := fun b hb => (hUb hb).1
  have v1000 : (bwv (RRb + 32 * 1000)).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : bwv (RRb + 32 * 1000) ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  rcases S1aRtEnd.ofExec Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 (ut_decPreK (mn := 5#u64) (mu := 7#u64))
    (ut_sysPlaceK (mn := 5#u64) (mu := 7#u64)) source rfl (ut_poolNamed (mn := 5#u64) (mu := 7#u64)) hal hfresh run with
    ⟨H', OS1, Ac', s1, lo, hi, aligned, nt, us, dest, off, win, E⟩ | same
  swap
  · rw [same, null1000] at hcc
    exact absurd hcc.symm hnn
  have rootObj : HK (bwv RRb) = some (.other 18) := X0.hg _ _ (w1H_cn vRR)
  have offHole : (bwv (RRb + 32 * 1000)).val + 32 ≤ lo ∨ hi ≤ (bwv (RRb + 32 * 1000)).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR, p18] at h
    rw [v1000]
    omega
  have member : bwv (RRb + 32 * 1000) ∈ s1aRtSlots OS1 false nt us aligned win :=
    Or.inl (E.rt.creation.kin _ mem1000 offHole)
  obtain ⟨j, hj, at1000, new⟩ : ∃ j, j < win.val ∧ bwv (RRb + 32 * 1000) = djA dest off j ∧
      cc = newCapA nt.val (bjA aligned (zA nt.val us) j) us false := by
    rcases E.rt.capAt member hcc hnn hnu with ⟨-, -, old⟩ | new
    · exact absurd (null1000.symm.trans old).symm hnn
    · exact new
  obtain ⟨five, base, usI⟩ := hty new E.rt.creation.A.sc
  have five' : nt.val = 5 := by simpa using five
  have hwin : RtWin (bwv UTb) 20#u64 := rtWin_sc (mt := mt) (uw := uw) O hsl hr a
  have hfam : RtFam nt (bwv UTb) 20#u64 := Or.inr ⟨five', hwin⟩
  have C := E.chainD_sc Wit2.ar1_total (w1Ar_ktab Wit2.witArA) D0 rfl D0.ch.col.«case».slot hfresh run five'
  have q0 := D0.ch.blk.1.choose_spec.choose_spec
  have cur : bL.curW s = RT := by rw [hs]; exact curW2
  have act0 : bL.actionW s = 0#u64 := by
    rw [hs]; exact (s2_root_current (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).2.1
  have csc0 : bL.cscW s = bwv SCb := by
    rw [hs]; exact (s2_root_current (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).2.2
  have hcT : RT ∈ (HK).tcbs := cur ▸ q0.curT
  have ht : TcbAddr RT := q0.tcbs _ hcT
  have np := q0.nodes _ q0.cur
  have rtw : ∀ (K : U64) (k : Nat), K.val = k → k < 4096 → k ≠ 3576 → bL.mem s (wa RT K) = witRtW (WitMsg.retypeN 5#u64 7#u64) k := by
    intro K k hk h4 h8
    have v : (wa RT K).val = (bwv RTb).val + k := by
      rw [wa_valm, vRT, hk]; exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [hs]
    exact wit_rtWords (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ k h4 h8 v
  have st0 : bL.mem s (stA RT) = sched.TS_RUNNING := by
    rw [hs]; exact s2c_rt_running (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have sc0 : bL.mem s (wa RT 3464#u64) = bwv SCb := by
    rw [rtw 3464#u64 3464 rfl (by omega) (by omega)]; simp [witRtW, rtW, WitMsg.retypeN]
  have inq0 : bL.mem s (wa RT 3592#u64) = 0#u64 := by
    rw [rtw 3592#u64 3592 rfl (by omega) (by omega)]; simp [witRtW, rtW, WitMsg.retypeN]
  have y00 : bL.mem s (wa RT 3472#u64) = 0#u64 := by
    rw [rtw 3472#u64 3472 rfl (by omega) (by omega)]; simp [witRtW, rtW, WitMsg.retypeN]
  have fl0 : bL.mem s (wa RT 3456#u64) = 0#u64 := by
    rw [hs]; exact s2_flags0 (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have frm : ∀ b, Aligned b → ¬ W7.CapW (HK).tcbs (HK).omega (HK).frame b → b ≠ stA RT →
      b ≠ bL.nodeAt s (bL.cpu s) layout.node.SCHED_ACTION → b ≠ bL.nodeAt s (bL.cpu s) layout.node.CUR_TIME →
      b ≠ bL.nodeAt s (bL.cpu s) layout.node.CONSUMED → b ≠ bL.nodeAt s 0#u64 layout.node.DEBUG_TCBS →
      (b.val < lo ∨ hi ≤ b.val) → (∀ t ∈ (HK).tcbs, b ≠ dpA t) → bL.mem q b = bL.mem s b := by
    intro b al c1 c2 c3 c4 c5 c6 c7 c8
    have first : bL.mem s1 b = bL.mem s b := by
      refine E.rt.creation.w1.mem_eq al ?_
      rintro (h | ⟨l, u⟩ | h)
      · rcases h with h | h | h
        · exact c1 h
        · exact c2 (cur ▸ h)
        · exact c3 h
      · omega
      · rcases h with h | h | h
        · obtain ⟨-, hm, hn⟩ := ks_work_units D0.ch.blk
          exact c1 (Or.inr ⟨h ▸ hm, h ▸ hn⟩)
        · exact c4 h
        · exact c5 h
    have second : bL.mem q b = bL.mem s1 b := by
      refine E.rt.creation.E.fr.mem_eq al ?_
      rintro (h | ⟨wk, -, -⟩ | h | ⟨t, ht', h⟩)
      · exact c1 h
      · unfold WKA at wk
        omega
      · exact c6 (h.trans (nodeAt_of_ksb E.rt.creation.w1.1 _ _))
      · exact c8 t ht' h
    exact second.trans first
  have tw : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3584 →
      bL.mem q (wa RT K) = bL.mem s (wa RT K) := by
    intro K k1 k2 k3 k4 k5
    have nn : ∀ (c o : U64), c ∈ bootCs 1 → o.val < 4288 → wa RT K ≠ bL.nodeAt s c o := fun c o hc ho e =>
      node_ne_field (q0.nodes c hc) ho hcT ht k2 e.symm
    have hole := E.rt.creation.hole RT .tcb hcT
    have bits : HKind.tcb.bits = 12 := by simp [HKind.bits]
    rw [bits] at hole
    have v : (wa RT K).val = (RT).val + K.val := field_val ht k2
    refine frm _ (field_aligned ht k2 k3) (fun h => capw_ne_hi q0 h hcT k1 k2 rfl) ?_ (nn _ _ q0.cur (by simp [layout.node.SCHED_ACTION]))
      (nn _ _ q0.cur (by simp [layout.node.CUR_TIME])) (nn _ _ q0.cur (by simp [layout.node.CONSUMED]))
      (nn _ _ D0.ch.hc0 (by simp [layout.node.DEBUG_TCBS])) (by omega) (fun t htt => ?_)
    · rw [stA_eq]
      exact field_ne ht ht k2 (by simp) (fun _ => by simpa using k4)
    · exact field_ne ht (q0.tcbs t htt) k2 (by simp) (fun _ => by simpa using k5)
  have nw : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.SCHED_ACTION.val →
      o.val ≠ layout.node.CUR_TIME.val → o.val ≠ layout.node.CONSUMED.val → o.val ≠ layout.node.DEBUG_TCBS.val →
      bL.mem q (bL.nodeAt s (bL.cpu s) o) = bL.mem s (bL.nodeAt s (bL.cpu s) o) := by
    intro o h1 h2 n1 n2 n3 n4
    have other : ∀ (c o' : U64), c ∈ bootCs 1 → o'.val < 4288 → o.val ≠ o'.val →
        bL.nodeAt s (bL.cpu s) o ≠ bL.nodeAt s c o' := fun c o' hc ho' ne e =>
      node_ne_node np (q0.nodes c hc) h1 ho' (fun _ => ne) (congrArg UScalar.val e)
    have region := E.rt.creation.reg.1 _ q0.cur
    have v := nodeAt_val np h1
    refine frm _ (nodeAt_aligned np h1 h2) ?_ (fun e => ?_)
      (other _ _ q0.cur (by simp [layout.node.SCHED_ACTION]) n1) (other _ _ q0.cur (by simp [layout.node.CUR_TIME]) n2)
      (other _ _ q0.cur (by simp [layout.node.CONSUMED]) n3) (other _ _ D0.ch.hc0 (by simp [layout.node.DEBUG_TCBS]) n4)
      (by omega) (fun t htt => node_ne_field np h1 htt (q0.tcbs t htt) (by simp))
    · rintro (h | ⟨hm, -⟩)
      · exact W7.tlow_ne_node q0.tcbs np h1 h rfl
      · exact out_ne_node (q0.omega _ hm) q0.cur np h1 rfl
    · rw [stA_eq] at e
      exact node_ne_field np h1 hcT ht (by simp) e
  -- `set_thread_state` of the root thread is the write of its `STATE` word
  have stv : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → wa RT K ≠ stA RT := fun K k2 _ k4 => by
    rw [stA_eq]; exact field_ne ht ht k2 (by simp) (fun _ => by simpa using k4)
  have aS : Aligned (stA RT) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have sts : ∀ (z : BS) (v : U64), (v = sched.TS_RUNNING ∨ v = sched.TS_RESTART) → bL.ksb z = bL.ksb s →
      bL.cpu z = bL.cpu s → bL.curW z = RT → bL.actionW z = 0#u64 → bL.mem z (wa RT 3464#u64) = bwv SCb →
      bL.mem z (maxA (bwv SCb)) ≠ 0#u64 → Aligned (maxA (bwv SCb)) → maxA (bwv SCb) ≠ stA RT →
      bL.mem z (wa RT 3592#u64) = 0#u64 → sched.set_thread_state bst z RT v = ok (bL.wr z (stA RT) v) := by
    intro z v hv kz cz cu ac hsc hmax amax nmax hinq
    have nodes : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
        bL.mem (bL.wr z (stA RT) v) (bL.nodeAt (bL.wr z (stA RT) v) (bL.cpu (bL.wr z (stA RT) v)) o) =
          bL.mem z (bL.nodeAt z (bL.cpu z) o) := fun o h1 h2 => by
      have e1 : bL.nodeAt (bL.wr z (stA RT) v) (bL.cpu (bL.wr z (stA RT) v)) o = bL.nodeAt z (bL.cpu z) o := by
        rw [show bL.cpu (bL.wr z (stA RT) v) = bL.cpu z by simp]
        exact nodeAt_of_ksb (by simp) _ _
      have e2 : bL.nodeAt z (bL.cpu z) o = bL.nodeAt s (bL.cpu s) o := by rw [cz]; exact nodeAt_of_ksb kz _ _
      rw [e1, e2]
      refine LawfulStore.mem_wr_off aS (nodeAt_aligned np h1 h2) (fun e => ?_)
      rw [stA_eq] at e
      exact node_ne_field np h1 hcT ht (by simp) e
    have fld : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
        bL.mem (bL.wr z (stA RT) v) (wa RT K) = bL.mem z (wa RT K) := fun K k2 k3 k4 =>
      LawfulStore.mem_wr_off aS (field_aligned ht k2 k3) (stv K k2 k3 k4)
    refine sched.set_thread_state.curRun (c := bwv SCb) ?_ ?_ hv (LawfulStore.mem_wr_on aS) ?_ ?_ ?_ ?_
    · exact (nodes layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans cu
    · exact (nodes layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans ac
    · exact (fld 3464#u64 (by simp) (by simp) (by simp)).trans hsc
    · intro e
      have := congrArg UScalar.val e
      rw [vSC] at this
      simp at this
    · exact (LawfulStore.mem_wr_off aS amax nmax).trans_ne hmax
    · rw [inqA, fld 3592#u64 (by simp) (by simp) (by simp), hinq]; simp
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
  have hsa : ∀ (a1 : WA) (I : BS → Prop), I s →
      (∀ s2, sched.set_thread_state bst s (bwv RTb) sched.TS_RESTART = ok s2 → I s2) →
      (∀ (s3 s4 : BS) (W : U64 → Prop), I s3 → WritesIn bst s3 s4 W → (∀ b, UtSaW s3 b → ¬ W b) → I s4) →
      untyped.decode bst AR1 s a1 1#u64 6#u64 (bwv (RRb + 32 * 53)) (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb)
        witExtra ⦃ _ q _ => I q ⦄ := fun a1 I h0 restart keep =>
    untyped.decode.saKeep Wit2.ar1_total (ut_decPreK (mn := 5#u64) (mu := 7#u64)) (ut_sysPlaceK (mn := 5#u64) (mu := 7#u64))
      D0.ch.sys source rfl (fun _ _ => rfl) (W := I) (fun w _ wr av => keep _ _ _ w wr av)
      (fun s2 e => restart s2 (by rwa [curW2] at e)) h0 a1 1#u64 6#u64 (bwv IPb)
  have keepAll := hsa a1 (fun z => bL.ksb z = bL.ksb s ∧ bL.cpu z = bL.cpu s ∧ bL.curW z = RT ∧
      bL.actionW z = 0#u64 ∧ (bL.mem z (stA RT) = sched.TS_RUNNING ∨ bL.mem z (stA RT) = sched.TS_RESTART))
    ⟨rfl, rfl, cur, act0, Or.inl st0⟩ (fun s2 e => by
      have eq := sts s sched.TS_RESTART (Or.inr rfl) rfl rfl cur act0 sc0 max0 amax nmax inq0
      have e2 : s2 = bL.wr s (stA RT) sched.TS_RESTART := ok_inj_ff (e.symm.trans eq)
      have nodes : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
          bL.mem s2 (bL.nodeAt s2 (bL.cpu s2) o) = bL.mem s (bL.nodeAt s (bL.cpu s) o) := fun o h1 h2 => by
        have e1 : bL.nodeAt s2 (bL.cpu s2) o = bL.nodeAt s (bL.cpu s) o := by
          rw [e2, show bL.cpu (bL.wr s (stA RT) sched.TS_RESTART) = bL.cpu s by simp]
          exact nodeAt_of_ksb (by simp) _ _
        rw [e1, e2]
        refine LawfulStore.mem_wr_off aS (nodeAt_aligned np h1 h2) (fun e => ?_)
        rw [stA_eq] at e
        exact node_ne_field np h1 hcT ht (by simp) e
      refine ⟨by rw [e2]; simp, by rw [e2]; simp, ?_, ?_, Or.inr (by rw [e2]; exact LawfulStore.mem_wr_on aS)⟩
      · exact (nodes layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans cur
      · exact (nodes layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans act0)
    (fun s3 s4 W h3 w av => by
      obtain ⟨k3, c3, cu3, ac3, st3⟩ := h3
      have nodes : ∀ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16) →
          bL.mem s4 (bL.nodeAt s4 (bL.cpu s4) o) = bL.mem s3 (bL.nodeAt s3 (bL.cpu s3) o) := fun o ho => by
        have e1 : bL.nodeAt s4 (bL.cpu s4) o = bL.nodeAt s3 (bL.cpu s3) o := by
          rw [w.2.1]; exact nodeAt_of_ksb w.1 _ _
        have e2 : bL.nodeAt s3 (bL.cpu s3) o = bL.nodeAt s (bL.cpu s) o := by rw [c3]; exact nodeAt_of_ksb k3 _ _
        rw [e1]
        refine w.mem_eq (by rw [e2]; exact nodeAt_aligned np (by omega) (by omega)) (av _ (Or.inl ⟨o, ho, rfl⟩))
      have state : bL.mem s4 (stA RT) = bL.mem s3 (stA RT) :=
        w.mem_eq aS (av _ (Or.inr ⟨3328#u64, Or.inl rfl, by rw [cu3, stA_eq]⟩))
      refine ⟨w.1.trans k3, w.2.1.trans c3, ?_, ?_, by rw [state]; exact st3⟩
      · exact (nodes layout.node.CUR_THREAD (Or.inl (by simp [layout.node.CUR_THREAD]))).trans cu3
      · exact (nodes layout.node.SCHED_ACTION (Or.inr (Or.inr (by simp [layout.node.SCHED_ACTION])))).trans ac3)
  rw [run, WP.spec_ok] at keepAll
  obtain ⟨kq, cq, curq, actq, stq⟩ := keepAll
  have nq : ∀ o : U64, bL.nodeAt q (bL.cpu q) o = bL.nodeAt s (bL.cpu s) o := fun o => by
    rw [cq]; exact nodeAt_of_ksb kq _ _
  have scq : bL.mem q (wa RT 3464#u64) = bwv SCb :=
    (tw 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp)).trans sc0
  have inqq : bL.mem q (wa RT 3592#u64) = 0#u64 :=
    (tw 3592#u64 (by simp) (by simp) (by simp) (by simp) (by simp)).trans inq0
  have flq : bL.mem q (wa RT 3456#u64) = 0#u64 :=
    (tw 3456#u64 (by simp) (by simp) (by simp) (by simp) (by simp)).trans fl0
  have yq : bL.mem q (wa RT 3472#u64) = 0#u64 :=
    (tw 3472#u64 (by simp) (by simp) (by simp) (by simp) (by simp)).trans y00
  have cscq : bL.cscW q = bwv SCb := by
    have h := nw layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC, layout.node.SCHED_ACTION]) (by simp [layout.node.CUR_SC, layout.node.CUR_TIME])
      (by simp [layout.node.CUR_SC, layout.node.CONSUMED]) (by simp [layout.node.CUR_SC, layout.node.DEBUG_TCBS])
    rw [← nq layout.node.CUR_SC] at h
    rw [nq] at h
    show bL.mem q (bL.nodeAt q (bL.cpu q) layout.node.CUR_SC) = bwv SCb
    rw [nq]; exact h.trans csc0
  have tmq : bL.mem q (bL.nodeAt q (bL.cpu q) layout.node.TIMER_MIN) = 0#u64 := by
    rw [nq]
    refine (nw layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN, layout.node.SCHED_ACTION]) (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME])
      (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED]) (by simp [layout.node.TIMER_MIN, layout.node.DEBUG_TCBS])).trans ?_
    rw [hs]
    exact ut_nodeZeroSc layout.node.TIMER_MIN 112 (by simp [layout.node.TIMER_MIN]) (by omega) (by unfold NZ; decide)
      (by omega) (by omega) (by omega) (by omega)
  have rhq : bL.mem q (bL.nodeAt q (bL.cpu q) layout.node.RELEASE_HEAD) = 0#u64 := by
    rw [nq]
    refine (nw layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD, layout.node.SCHED_ACTION]) (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED]) (by simp [layout.node.RELEASE_HEAD, layout.node.DEBUG_TCBS])).trans ?_
    rw [hs]
    exact ut_nodeZeroSc layout.node.RELEASE_HEAD 64 (by simp [layout.node.RELEASE_HEAD]) (by omega) (by unfold NZ; decide)
      (by omega) (by omega) (by omega) (by omega)
  have einfo : msg.msg_info bst s (bL.curW s) = ok witInfoU := by rw [cur, hs]; exact wit_msgInfoU
  have ebuf : msg.lookup_ipc_buffer bst s false (bL.curW s) = ok (bwv IPb) := by
    rw [cur, hs]; exact wit_ipcBuffer (c0 := WitMsg.retypeN 5#u64 7#u64)
  have elr : cspace.lookup_slot bst s (bL.curW s) 53#u64 =
      ok (.Ok { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 }) := by rw [cur, hs]; exact wit_slotU
  have eex : ipc.lookup_extra_caps bst s (bL.curW s) (bwv IPb) witInfoU = ok (.Ok witExtra) := by
    rw [cur, hs]; exact wit_extraCapsU U
  have elen := ut_msgLen
  have edec : syscall.decode_invocation bst AR1 s a1 witInfoU.label 6#u64
      (bwv (RRb + 32 * 53)) (.Untyped (bwv UTb) 20#u64 0#u64 false) true false false false (bwv IPb) witExtra =
      ok (.Ok (), q, a2) := by
    rw [syscall.decode_invocation.untyped_eq]
    exact run
  have hct : RT ∈ H'.tcbs := by rw [E.rt.tcbs_sc five' rfl]; exact hcT
  have hand : ∃ X, syscall.handle_invocation bst AR1 s a1 false true false false 53#u64 =
        ok (.Ok (), X, a2) ∧ WritesIn bst q X (fun b => b = stA RT) ∧ bL.mem X (stA RT) = sched.TS_RUNNING ∧
      (∃ Ub3 Ac3, S1aChainD bst AR1 H' (bootCs 1) (s1aRtSlots OS1 false nt us aligned win) ∅ w1Ub Ub3
        (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) (HvRt bst (s1aRtSlots OS1 false nt us aligned win) q) ∅ {bwv KTb}
        (Function.update w1Lv (bwv KTb) 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) 0#u64 (IB : U64).val
        ((IB : U64).val + 1 * 8192) Ac3 S2Q (utTyK r mt sl uw (fun _ => 0) (fun _ => 0)) X) := by
    have state : obj.Tcb.state bst (bL.curW s) q = ok (bL.mem q (stA RT)) := by
      obtain ⟨i, ei, hi⟩ := specEx (obj.Tcb.state.spec (st := bst) q (bL.curW s))
      rw [ei, hi, cur]
    have start : syscall.handle_invocation bst AR1 s a1 false true false false 53#u64 =
        (do
          let i ← obj.Tcb.state bst (bL.curW s) q
          if i = sched.TS_RESTART then do
            let s3 ← sched.set_thread_state bst q (bL.curW s) sched.TS_RUNNING
            ok (core.result.Result.Ok (), s3, a2)
          else ok (core.result.Result.Ok (), q, a2)) := by
      unfold syscall.handle_invocation
      rw [cur_thread_ok, bind_ok, einfo, bind_ok, elr, bind_ok]
      dsimp only
      rw [source, bind_ok, ebuf, bind_ok, eex, bind_ok]
      dsimp only
      rw [elen, bind_ok, edec, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      rfl
    rw [start, state, bind_ok]
    rcases stq with running | restart
    · have ne : bL.mem q (stA RT) ≠ sched.TS_RESTART := by
        rw [running]; simp [sched.TS_RUNNING, sched.TS_RESTART]
      refine ⟨q, by rw [ite_eq_right ne], WritesIn.refl _ _, running, ⟨_, _, C⟩⟩
    · have maxq : bL.mem q (maxA (bwv SCb)) ≠ 0#u64 := by
        have hsc : bL.mem q (scA (bL.curW q)) = bL.cscW q := by rw [curq, cscq, scA]; exact scq
        have hAc := (cur_ac C.ch.blk.2.1 (curq ▸ hct) actq (fun _ => hsc.symm)).2
        have F := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) (BlkOK.bxi C.ch.blk) hAc hsc (ut_io q _ _)
        have h := F.act
        rw [cscq] at h
        exact h
      have eq := sts q sched.TS_RUNNING (Or.inl rfl) kq cq curq actq scq maxq amax nmax inqq
      have k := sched.set_thread_state.running.chainDK C (t := RT) hct restart
      rw [eq, WP.spec_ok] at k
      obtain ⟨Ub3, -, D3, -⟩ := k
      refine ⟨bL.wr q (stA RT) sched.TS_RUNNING, ?_, writesIn_wr aS, LawfulStore.mem_wr_on aS, ⟨_, _, D3⟩⟩
      rw [ite_eq_left restart, cur, eq, bind_ok]
  obtain ⟨X, ehand, wX, stX, ⟨Ub3, Ac3, D3⟩⟩ := hand
  have hRV : RunVcpuInv bst (HK).tcbs s := fun t htt h => absurd ((D0.I.vty.run t htt).resolve_right id) h
  have hRVX : RunVcpuInv bst H'.tcbs X := by
    have h := syscall.handle_invocation.untyped.runG (r1 := { slot := bwv (RRb + 32 * 53), bits_left := 0#u64 })
      E D0 (E.sysPlace_fam D0 hfam rfl) (E.rvi_fam D0 hfam hRV) (E.tcbs_sub D0 hfam) (E.tcbZero D0 hfam hRV)
      elr source einfo ebuf eex elen edec
    rw [ehand, WP.spec_ok] at h
    exact h.2.2
  have creg : obj.Tcb.reg bst RT s layout.reg.CAP = ok 53#u64 := by
    have h := s2_cap_reg (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [curW2] at h
    rw [hs]; exact h
  have dsp : syscall.dispatch_syscall bst AR1 s a1 fl4_abi.syscall.SysSend = ok (X, a2) := by
    unfold syscall.dispatch_syscall
    rw [cur_thread_ok, cur, bind_ok, creg, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [ite_true, if_true, ↓reduceIte]
    rw [ehand, bind_ok]
    have e : syscall.after_invocation bst AR1 X a2 (core.result.Result.Ok ()) = ok (true, X, a2) := rfl
    show (syscall.after_invocation bst AR1 X a2 (core.result.Result.Ok ()) >>= fun x => ok (x.2.1, x.2.2)) = ok (X, a2)
    rw [e]
    simp only [bind_tc_ok, bind_ok]
  have pre : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false =
      (do let (s4, a3) ← syscall.finish bst AR1 X a2; ok (false, s4, a3)) := by
    have fid := wit_faultIP_id (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    rw [show witSc (WitMsg.retypeN 5#u64 7#u64) r wNow mt sl uw = s from hs.symm, cur] at fid
    have trap0 : ((0#u64 : U64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = false := by
      simp only [fl4_abi.consts.tcb_flag.TRAP_SYSCALLS]; rfl
    have mn : ¬ fl4_abi.syscall.SysSend < fl4_abi.syscall.SYSCALL_MIN := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MIN]
    have mx' : ¬ fl4_abi.syscall.SysSend > fl4_abi.syscall.SYSCALL_MAX := by
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SYSCALL_MAX]
    unfold syscall.syscall
    rw [cur_thread_ok, cur, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [lift, bind_ok]
    rw [ut_set_regA, bind_ok, fid, flags_ok, bind_ok, fl0]
    simp only [lift, bind_ok, trap0, Bool.false_eq_true, if_false, if_neg mn, if_neg mx']
    rw [show syscall.budget_ok bst AR1 s a = ok (true, s, a1) from hb, bind_ok]
    simp only [uncurry_apply_pair, if_true, Bool.false_eq_true, if_false]
    rw [dsp, bind_ok]
    simp only [uncurry_apply_pair]
  obtain ⟨⟨y, a'⟩, hfin, keepY⟩ := specEx (syscall.finish.osKeep Wit2.ar1_total a2 D3 hRVX)
  have esys : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') := by
    rw [pre, hfin]; simp only [bind_ok, uncurry_apply_pair]
  have naX : ∀ o : U64, bL.nodeAt X (bL.cpu X) o = bL.nodeAt s (bL.cpu s) o := fun o => by
    rw [wX.2.1, cq]; exact nodeAt_of_ksb (wX.1.trans kq) _ _
  have nodeX : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      bL.mem X (bL.nodeAt X (bL.cpu X) o) = bL.mem q (bL.nodeAt q (bL.cpu q) o) := fun o h1 h2 => by
    rw [naX, nq]
    refine wX.mem_eq (nodeAt_aligned np h1 h2) (fun e => ?_)
    rw [stA_eq] at e
    exact node_ne_field np h1 hcT ht (by simp) e
  have fldX : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → bL.mem X (wa RT K) = bL.mem q (wa RT K) :=
    fun K k2 k3 k4 => wX.mem_eq (field_aligned ht k2 k3) (stv K k2 k3 k4)
  have curX : bL.curW X = RT :=
    (nodeX layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).trans curq
  have actX : bL.actionW X = 0#u64 :=
    (nodeX layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).trans actq
  have cscX : bL.cscW X = bwv SCb :=
    (nodeX layout.node.CUR_SC (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).trans cscq
  have hscX : bL.mem X (scA (bL.curW X)) = bL.cscW X := by
    rw [curX, cscX, scA]; exact (fldX 3464#u64 (by simp) (by simp) (by simp)).trans scq
  have hAcX := (cur_ac D3.ch.blk.2.1 (curX ▸ hct) actX (fun _ => hscX.symm)).2
  have FX := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) (BlkOK.bxi D3.ch.blk) hAcX hscX (ut_io X _ _)
  have actR : bL.actionW X = sched.ACTION_RESUME_CURRENT := by rw [actX]; unfold sched.ACTION_RESUME_CURRENT; rfl
  have tmX : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64 :=
    (nodeX layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])).trans tmq
  have rhX : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64 :=
    (nodeX layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])).trans rhq
  have yX : bL.mem X (yieldA (bL.curW X)) = 0#u64 := by
    rw [curX]; exact (fldX 3472#u64 (by simp) (by simp) (by simp)).trans yq
  have stX' : bL.mem X (stA (bL.curW X)) = sched.TS_RUNNING := by rw [curX]; exact stX
  have wY := syscall.finish.resumeW (st := bst) (ar := AR1) Wit2.ar1_total FX actR tmX rhX yX stX' hfin
  have rtMem : slotIdx (bwv RTb) 0#u64 ∈ w1OS KB IB 1 := Or.inl (Or.inr ⟨0#u64, by simp, rfl⟩)
  have root0 : capA bst s (slotIdx RT 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
    rw [hs, ut_osKeep rtMem, cap_rt lay1 (i := 0#u64) (by simp)]
    simp
  have notSrc : slotIdx RT 0#u64 ≠ bwv (RRb + 32 * 53) := fun e => by
    have h := root0
    rw [e, hs, wit_capU] at h
    cases h
  have atQ := E.rt.capKeep rtMem (by rw [root0]; simp) notSrc
  obtain ⟨⟨Q3, R3, sq⟩, -⟩ := E.blk
  have os := E.rt.osokEnd (fun _ => E.rt.sys.ly.ut0 _ E.rt.place.src _ _ _ E.rt.sourceCap)
  have keepX := stt_osk os sq hct (wX.mono fun b h => Or.inl h)
  have rootY : capA bst y (slotIdx RT 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 :=
    (keepY.1.capA atQ.1).trans ((keepX.capA atQ.1).trans (atQ.2.trans root0))
  have look := ut_lookupAny y rootY (cptr := 1000#u64) (by simp) (slot := bwv (RRb + 32 * 1000)) (by rw [v1000]; simp)
  -- ===== facts for S4 =====
  obtain ⟨hmod, hRF⟩ := ut_rtEnd_heapN ut_pin_sc O OU U hsl hr a1 run E five'
  obtain ⟨hal0, win1, capNew, -, zeroQ⟩ := hRF
  have us7 : us.val = 7 := by simpa using usI (Or.inr five')
  have hz : (zA nt.val us).val = 7 := by
    have : zA nt.val us = us := by simp [zA, five']
    rw [this, us7]
  have vU : (bwv UTb).val = UTb := bwv_val (by omega)
  have whR := E.rt.creation.whR rfl
  rw [hal0, win1, hz, vU] at whR
  have holeRT := E.rt.creation.hole RT .tcb hcT
  have bitsT : HKind.tcb.bits = 12 := by simp [HKind.bits]
  rw [bitsT] at holeRT
  have regN := E.rt.creation.reg.1 _ q0.cur
  have winY : ∀ b : U64, Aligned b → UTb ≤ b.val → b.val < UTb + 128 → bL.mem y b = 0#u64 := by
    intro b al h1 h2
    have zq := zeroQ (by simp [WKA, five']) b al (by rw [vU]; exact h1) (by rw [vU, hz]; norm_num; omega)
    have nst : b ≠ stA RT := fun e => by
      rw [stA_eq] at e
      have := congrArg UScalar.val e
      rw [field_val ht (by simp)] at this
      simp at this
      omega
    have e1 : bL.mem X b = bL.mem q b := wX.mem_eq al nst
    have e2 : bL.mem y b = bL.mem X b := by
      refine wY.mem_eq al ?_
      rintro (⟨o, ho, e⟩ | hsc)
      · have lt := (SwNode.lt ho).1
        have v := nodeAt_val np lt
        rw [naX] at e
        have := congrArg UScalar.val e
        omega
      · have hH : H' (bwv SCb) = some (.sc 7) := by
          rw [hmod _ (fun e => by have := congrArg UScalar.val e; rw [vSC, vU] at this; omega)]
          exact X0.hg _ _ w1H_sc
        unfold InSC at hsc
        rw [cscX, Heap.scBits_eq hH, vSC] at hsc
        norm_num at hsc
        omega
    rw [e2, e1, zq]
  have v53 : (bwv (RRb + 32 * 53)).val = RRb + 32 * 53 := bwv_val (by omega)
  have mem53 : bwv (RRb + 32 * 53) ∈ w1OS KB IB 1 := Or.inr ⟨53, by norm_num, v53⟩
  have slotsEq := E.rt.slots_sc five' rfl D0.ch.col.«case».slot
  have inSl : ∀ x ∈ w1OS KB IB 1, x ∈ s1aRtSlots OS1 false nt us aligned win := fun x hx => by rw [slotsEq]; exact hx
  have atY : ∀ x, x ∈ s1aRtSlots OS1 false nt us aligned win → capA bst y x = capA bst q x := fun x hx =>
    (keepY.1.capA hx).trans (keepX.capA hx)
  have usE : us = 7#u64 := UScalar.eq_of_val_eq (by simpa using us7)
  have cap1000y : capA bst y (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 := by
    rw [atY _ (inSl _ mem1000), capNew, five', usE]
    simp [newCapA]
  have tcbSame : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3584 →
      bL.mem y (wa RT K) = bL.mem s (wa RT K) := by
    intro K k1 k2 k3 k5
    by_cases k4 : K.val = 3328
    · have eK : K = 3328#u64 := UScalar.eq_of_val_eq (by simpa using k4)
      subst eK
      have yS : bL.mem y (stA RT) = sched.TS_RUNNING := by
        rw [stA_eq]
        exact (FX.tcbM wY hct (K := 3328#u64) (by simp) (by simp)).trans (by rw [← stA_eq]; exact stX)
      rw [← stA_eq]
      exact yS.trans st0.symm
    · exact (FX.tcbM wY hct (K := K) k2 k3).trans ((fldX K k2 k3 k4).trans (tw K k1 k2 k3 k4 k5))
  have e3 : ∃ nfi, capA bst y (bwv (RRb + 32 * 53)) = .Untyped (bwv UTb) 20#u64 nfi false := by
    obtain ⟨idx, write⟩ := E.rt.creation.E.src
    exact ⟨idx, (atY _ (inSl _ mem53)).trans write⟩
  have capE : ∀ x ∈ w1OS KB IB 1, x ≠ bwv (RRb + 32 * 1000) → x ≠ bwv (RRb + 32 * 53) →
      capA bst y x = capA bst s x := by
    intro x hx h1000 h53
    have hmem := inSl x hx
    have hOS1 : x ∈ OS1 := by
      rcases hmem with h | h
      · exact h
      · exact (NewSl.sc_false five' h).elim
    have nwin : ∀ j', j' < win.val → x ≠ djA dest off j' := by
      intro j' hj' e
      have j0 : j = 0 := by omega
      have j1 : j' = 0 := by omega
      exact h1000 (by rw [at1000, e, j0, j1])
    have kq : capA bst q x = capA bst s x := by
      rw [E.rt.creation.E.keep x hOS1 h53 nwin, E.rt.creation.k1 x hOS1 h53]
    exact (atY x hmem).trans kq
  have rtMem2 : slotIdx (bwv RTb) 2#u64 ∈ w1OS KB IB 1 := Or.inl (Or.inr ⟨2#u64, by simp, rfl⟩)
  have cap2 : capA bst s (slotIdx RT 2#u64) = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) := by
    rw [hs, ut_osKeep rtMem2, cap_rt lay1 (i := 2#u64) (by simp)]
    simp
  have notSrc2 : slotIdx RT 2#u64 ≠ bwv (RRb + 32 * 53) := fun e => by
    have h := cap2
    rw [e, hs, wit_capU] at h
    cases h
  have at2 := E.rt.capKeep rtMem2 (by rw [cap2]; simp) notSrc2
  have cap2y : capA bst y (slotIdx RT 2#u64) = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) :=
    (atY _ at2.1).trans (at2.2.trans cap2)
  have idleS : bL.mem s (bL.nodeAt s (bL.cpu s) layout.node.IDLE_THREAD) = bwv (IB : U64).val := by
    have vI : layout.node.IDLE_THREAD.val = 8 := idle8
    have n21 : bL.nodeAt s (bL.cpu s) layout.node.IDLE_THREAD =
        bL.nodeAt (w1S KB IB 1 r wNow mt sl uw) 0#u64 layout.node.IDLE_THREAD := by
      rw [show bL.cpu s = 0#u64 from cpu2]; exact nodeAt21 _ _
    have keep := node_keep (c0 := WitMsg.retypeN 5#u64 7#u64) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
      (c := 0#u64) (o := layout.node.IDLE_THREAD) (by simp) (by omega) (fun _ => by omega)
    rw [n21]
    refine keep.trans ?_
    rw [w1_node lay1 (c := 0#u64) (K := layout.node.IDLE_THREAD) (by simp) (by omega) (by omega)]
    simpa using node_t lay1.w0 (zero_cs lay1.w0) (K := layout.node.IDLE_THREAD) (k := 8) vI (Or.inr (Or.inl rfl))
  have idleX : bL.idleW X = bwv (IB : U64).val := by
    have h := nw layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
      (by simp [layout.node.IDLE_THREAD, layout.node.SCHED_ACTION]) (by simp [layout.node.IDLE_THREAD, layout.node.CUR_TIME])
      (by simp [layout.node.IDLE_THREAD, layout.node.CONSUMED]) (by simp [layout.node.IDLE_THREAD, layout.node.DEBUG_TCBS])
    show bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.IDLE_THREAD) = _
    rw [nodeX _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]), nq]
    exact h.trans idleS
  have plY : NodePlaced bst (HK).tcbs y (bL.cpu y) := by
    have hk : bL.ksb y = bL.ksb s := wY.1.trans (wX.1.trans kq)
    have hc : bL.cpu y = bL.cpu s := wY.2.1.trans (wX.2.1.trans cq)
    obtain ⟨a1', a2', a3'⟩ := np
    have e : bL.nodeBase y (bL.cpu y) = bL.nodeBase s (bL.cpu s) := by simp [LawfulStore.nodeBase, hk, hc]
    exact ⟨by rw [e]; exact a1', by rw [e]; exact a2', by rw [e]; exact a3'⟩
  have ibq : bL.mem s (wa RT 3512#u64) = bwv 4198400 := by
    rw [rtw 3512#u64 3512 rfl (by omega) (by omega)]
    simp [witRtW, rtW, WitMsg.retypeN]
  have ibY : bL.mem y (wa RT 3512#u64) = bwv 4198400 :=
    (FX.tcbM wY hct (K := 3512#u64) (by simp) (by simp)).trans ((fldX 3512#u64 (by simp) (by simp) (by simp)).trans
      ((tw 3512#u64 (by simp) (by simp) (by simp) (by simp) (by simp)).trans ibq))
  refine ⟨a1, a2, a', X, y, hb, dsp, hfin, esys, (FX.curM wY).trans curX, ?_, ?_, look, rootY,
    wY.1.trans (wX.1.trans kq), wY.2.1.trans (wX.2.1.trans cq), ⟨?_, ?_, ?_, ?_, ?_, q, a2, run, wX, curX, actX, stX,
      (fldX 3472#u64 (by simp) (by simp) (by simp)).trans yq, (fldX 3464#u64 (by simp) (by simp) (by simp)).trans scq,
      (fldX 3592#u64 (by simp) (by simp) (by simp)).trans inqq⟩, winY, e3, capE, cap2y, ibY, idleX, plY, hcT, ht, cap1000y, tcbSame,
    q, a2, run, atY _ (inSl _ mem53)⟩
  · rw [stA_eq]
    exact (FX.tcbM wY hct (K := 3328#u64) (by simp) (by simp)).trans (by rw [← stA_eq]; exact stX)
  · exact (FX.tcbM wY hct (K := 3456#u64) (by simp) (by simp)).trans
      ((fldX 3456#u64 (by simp) (by simp) (by simp)).trans flq)
  · exact (FX.nodeM wY _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [SwNode, layout.node.TIMER_MIN])).trans tmX
  · exact (FX.nodeM wY _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [SwNode, layout.node.RELEASE_HEAD])).trans rhX
  · exact (FX.tcbM wY hct (K := 3472#u64) (by simp) (by simp)).trans
      ((fldX 3472#u64 (by simp) (by simp) (by simp)).trans yq)
  · exact (FX.tcbM wY hct (K := 3464#u64) (by simp) (by simp)).trans
      ((fldX 3464#u64 (by simp) (by simp) (by simp)).trans scq)
  · exact syscall.finish.act Wit2.ar1_total FX actR tmX rhX yX stX' hfin


end

end Fl4ProofsA64.P3.Wit

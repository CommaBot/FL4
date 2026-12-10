import Fl4ProofsA64.P3.A64FinishValA
import Fl4ProofsA64.P3.A64UtDecKeepA
import Fl4ProofsA64.P3.A64BudgetWordsA
import Fl4ProofsA64.P3.S1aActUtSendRun

/-!
P3 (aarch64, Wave 35 slot 3): **the words at the exit state `y` of the witness's Retype, and the budget check of the second syscall.**

* **`ut_yWords`**: for the `y` the first syscall (`Send` of `Untyped_Retype` from `witSu`) returns: the state block and core are `witSu`'s; `CUR_TIME = wNow`, `CONSUMED = 0`, `CUR_SC` = the root SC;
  every word of the root SC object is the boot SC's (`rscW wNow sl`); the root thread's `IN_QUEUES` word is `0`.
  Route: the decode keeps those words (`ut_decode_keepW`), the dispatch result `X` differs from the decode's end state only in the root thread's `STATE` (`ut_exit_closed`),
  and `finish` from `X` writes only five node words, none of them these (`finish_resume_vals`).
* **`ut_Hy`**: the hypothesis `Hy` of `ut_retype_then_send_hop`.
* **`ut_secondBudget`**: after a user step from `y` to `u` and the second syscall's `FAULT_IP` write (state `f`), **if the clock reads `wNow`**, `update_timestamp` leaves `f` and `check_budget_restart` is `true`.

`ut_secondBudget` holds for any arch state `a2` whose clock reads `wNow` (a plain hypothesis); **`ut_clockEntry`** shows the first entry's arch state `a` is one.
So in this witness no time passes between the two entries; the witness model does not thread the arch state from one entry of a run to the next.
Premises: [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; the witness arch clock `WClock`. No [S].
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

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSu r wNow mt sl uw
local notation "ND" o:max => bL.nodeAt (witSu r wNow mt sl uw) (bL.cpu (witSu r wNow mt sl uw)) o

/-- `CUR_TIME` (48) and `REPROGRAM` (56) of core 0 at the Retype state are the boot node's. -/
theorem ut_nodeBoot (K : U64) (k : Nat) (hk : K.val = k) (h : k = 48 ∨ k = 56) :
    bL.mem SU (ND K) = nodeW IB 0 wNow k := by
  have n21 : ND K = bL.nodeAt (w1S KB IB 1 r wNow mt sl uw) 0#u64 K := by
    rw [show bL.cpu (witSu r wNow mt sl uw) = 0#u64 from cpu2, nodeAt21]
  have keep := node_keep (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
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
theorem ut_nodeNe {T : Set U64} (np : NodePlaced bst T SU (bL.cpu SU)) (o p : U64) (ho : o.val < 4288) (hp : p.val < 4288)
    (d : o.val ≠ p.val) : ND o ≠ ND p := fun e => by
  have h := congrArg UScalar.val e
  rw [nodeAt_val np ho, nodeAt_val np hp] at h
  omega

set_option maxHeartbeats 16000000 in
/-- **The words at the exit state of the witness's Retype** (module docstring). -/
theorem ut_yWords (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) {y : BS} {a' : WA}
    (esys : syscall.syscall bst AR1 SU a fl4_abi.syscall.SysSend false = ok (false, y, a')) :
    bL.ksb y = bL.ksb SU ∧ bL.cpu y = bL.cpu SU ∧
    bL.mem y (ND layout.node.CUR_TIME) = wNow ∧ bL.mem y (ND layout.node.CONSUMED) = 0#u64 ∧
    bL.mem y (ND layout.node.CUR_SC) = bwv SCb ∧
    (∀ K : U64, K.val < 128 → K.val % 8 = 0 → bL.mem y (wa (bwv SCb) K) = rscW wNow sl K.val) ∧
    bL.mem y (wa RT 3592#u64) = 0#u64 := by
  obtain ⟨a1, a2, a'', X, y', -, -, hfin, esys', -, -, -, -, -, -, -, -, -, -, -, -, -, q, ad, hdec, wX, curX, actX, stX,
    yX, scX, inqX⟩ := ut_exit_closed O OU U hsl hr a ha
  have e := ok_inj_ff (esys'.symm.trans esys)
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨kq, cq, keep⟩ := ut_decode_keepW O OU U hsl hr hdec
  obtain ⟨_, D0⟩ := ut_chainKU (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have X0 := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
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
      ((scW_keep (c0 := WitMsg.retype) w1_rsc hK).trans (w1_sR lay1 hK)))
    rw [stA_eq] at e
    exact out_ne_field out hcT ta (K := 3328#u64) (by simp) (congrArg UScalar.val e).symm
  have zero : ∀ (o : U64) (k : Nat), o.val = k → k = 40 ∨ k = 112 ∨ k = 64 → bL.mem SU (ND o) = 0#u64 := fun o k hk h =>
    ut_nodeZero o k hk (by omega) (by unfold NZ; omega) (by omega) (by omega) (by omega) (by omega)
  have vCT : layout.node.CUR_TIME.val = 48 := by simp [layout.node.CUR_TIME]
  have vCN : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have vSC' : layout.node.CUR_SC.val < 4288 ∧ layout.node.CUR_SC.val % 8 = 0 := by simp [layout.node.CUR_SC]
  have vRP : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have vTM : layout.node.TIMER_MIN.val = 112 := by simp [layout.node.TIMER_MIN]
  have vRH : layout.node.RELEASE_HEAD.val = 64 := by simp [layout.node.RELEASE_HEAD]
  have csc0 : bL.mem SU (ND layout.node.CUR_SC) = bwv SCb :=
    (s2_root_current (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).2.2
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
          ut_nodeBoot _ 56 vRP (Or.inr rfl)]
        simp [nodeW])
    hfin
  obtain ⟨W, -, -, -, consY, cscY, -⟩ := V
  have nA : ∀ o : U64, bL.nodeA X o = ND o := nX
  rw [nA] at consY cscY
  have vW : layout.node.SCHED_ACTION.val = 16 ∧ layout.node.ARMED.val = 80 ∧ layout.node.IPI_PENDING.val < 4288 ∧
      layout.node.IPI_PENDING_HI.val < 4288 ∧ layout.node.IPI_PENDING.val ≠ 48 ∧ layout.node.IPI_PENDING_HI.val ≠ 48 := by
    simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]
  have timeY : bL.mem y' (ND layout.node.CUR_TIME) = wNow := by
    have off : ¬ SchedResW X (ND layout.node.CUR_TIME) := by
      unfold SchedResW
      simp only [nA]
      rintro (h | h | h | h | h)
      · exact ut_nodeNe np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNe np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNe np _ _ (by omega) (by omega) (by omega) h
      · exact ut_nodeNe np _ _ (by omega) vW.2.2.1 (by omega) h
      · exact ut_nodeNe np _ _ (by omega) vW.2.2.2.1 (by omega) h
    refine (W.mem_eq (nodeAt_aligned np (by omega) (by omega)) off).trans ?_
    rw [nodeKeep _ (Or.inl rfl) (by omega) (by omega), ut_nodeBoot _ 48 vCT (Or.inl rfl)]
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
  exact ⟨W.1.trans kX, W.2.1.trans cX, timeY, consY, cscY, scY, inqY⟩

/-- **The `y` values `ut_retype_then_send_hop` takes as `Hy`.** -/
theorem ut_Hy (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) :
    ∀ (y : BS) (a' : WA), syscall.syscall bst AR1 SU a fl4_abi.syscall.SysSend false = ok (false, y, a') →
      bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.CUR_SC) = bwv SCb ∧
        bL.mem y (wa (bwv SCb) layout.sc.REFILL_MAX) ≠ 0#u64 ∧ bL.mem y (inqA RT) &&& sched.Q_RELEASE = 0#u64 := by
  intro y a' esys
  obtain ⟨ky, cy, -, -, csc, scw, inq⟩ := ut_yWords O OU U hsl hr a ha esys
  refine ⟨?_, ?_, ?_⟩
  · rw [cy, nodeAt_of_ksb ky]; exact csc
  · have e : layout.sc.REFILL_MAX = 72#u64 := by simp [layout.sc.REFILL_MAX]
    rw [e, scw 72#u64 (by simp) (by simp)]
    simp [rscW]
  · have e : bL.mem y (inqA RT) = 0#u64 := inq
    rw [e]
    apply UScalar.eq_of_val_eq
    simp

/-- **The clock premise of `ut_secondBudget` is met by the first entry's arch state**: it reads `wNow`. -/
theorem ut_clockEntry (a : WA) (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) :
    ∃ a1' : WA, AR1.now a = ok (wNow, a1') := by
  obtain ⟨⟨n, a1'⟩, e, hn⟩ := specEx (Wit2.ar1_now a _ ha)
  simp only [WP.uncurry'_pair] at hn
  have en : n = wNow := UScalar.eq_of_val_eq (congrArg BitVec.toNat (hn.1.trans wit_rawNext))
  exact ⟨a1', en ▸ e⟩

set_option maxHeartbeats 8000000 in
/-- **The budget check of the second syscall, when the clock reads `wNow`** (module docstring). -/
theorem ut_secondBudget (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) {y u : BS} {a' a2 a1' : WA}
    (esys : syscall.syscall bst AR1 SU a fl4_abi.syscall.SysSend false = ok (false, y, a'))
    (user : UserRegs bst (HK).tcbs y u) (hnow : AR1.now a2 = ok (wNow, a1')) (v : U64) :
    sched.update_timestamp bst AR1 (bL.wr u (Endp.regA RT layout.reg.FAULT_IP) v) a2 =
        ok (bL.wr u (Endp.regA RT layout.reg.FAULT_IP) v, a1') ∧
      sched.check_budget_restart bst AR1 (bL.wr u (Endp.regA RT layout.reg.FAULT_IP) v) a1' =
        ok (true, bL.wr u (Endp.regA RT layout.reg.FAULT_IP) v, a1') := by
  obtain ⟨ky, cy, time, cons, csc, scw, -⟩ := ut_yWords O OU U hsl hr a ha esys
  obtain ⟨_, D0⟩ := ut_chainKU (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have X0 := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have q0 := D0.ch.blk.1.choose_spec.choose_spec
  have cur0 : bL.curW SU = RT := curW2
  have hcT : RT ∈ (HK).tcbs := cur0 ▸ q0.curT
  have np := q0.nodes _ q0.cur
  have aF : Aligned (Endp.regA RT layout.reg.FAULT_IP) := by
    unfold Aligned
    rw [ut_regVal _ (by simp)]
    omega
  have wf : WritesIn bst u (bL.wr u (Endp.regA RT layout.reg.FAULT_IP) v) (UtRegW (HK).tcbs) :=
    (writesIn_wr aF).mono fun b hb => ⟨RT, hcT, layout.reg.FAULT_IP, by simp, hb⟩
  have w : WritesIn bst y (bL.wr u (Endp.regA RT layout.reg.FAULT_IP) v) (UtRegW (HK).tcbs) :=
    ((ut_userRegs_wr q0.tcbs user).trans wf).mono fun b hb => hb.elim id id
  generalize bL.wr u (Endp.regA RT layout.reg.FAULT_IP) v = f at w ⊢
  have kf : bL.ksb f = bL.ksb SU := w.1.trans ky
  have cf : bL.cpu f = bL.cpu SU := w.2.1.trans cy
  have nf : ∀ o : U64, bL.nodeAt f (bL.cpu f) o = ND o := fun o => by rw [cf, nodeAt_of_ksb kf]
  have node : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem f (ND o) = bL.mem y (ND o) := fun o h1 h2 => by
    refine w.mem_eq (nodeAt_aligned np h1 h2) ?_
    rintro ⟨t, htT, rg, hrg, e⟩
    obtain ⟨K, hK, eK⟩ := regA_eq (q0.tcbs t htT) (show rg.val < 384 by omega)
    rw [eK] at e
    exact node_ne_field np h1 htT (q0.tcbs t htT) (show K.val < 4096 by omega) e
  have sc : ∀ K : U64, K.val < 128 → K.val % 8 = 0 → bL.mem f (wa (bwv SCb) K) = rscW wNow sl K.val := by
    intro K hK h8
    have vK : (wa (bwv SCb) K).val = SCb + K.val := by
      rw [wa_valm, vSC]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have al : Aligned (wa (bwv SCb) K) := by
      unfold Aligned; rw [vK]; omega
    have hF : wa (bwv SCb) K ∈ (HK).frame := ⟨al, bwv SCb, .sc 7, X0.hg _ _ w1H_sc, Or.inr (Or.inl ⟨7, rfl⟩), by
      simp only [InObj, HKind.bits]
      rw [vK, vSC]
      omega⟩
    have out := q0.omega _ (Heap.frame_omega hF)
    refine (w.mem_eq al ?_).trans (scw K hK h8)
    rintro ⟨t, htT, rg, hrg, e⟩
    obtain ⟨K', hK', eK⟩ := regA_eq (q0.tcbs t htT) (show rg.val < 384 by omega)
    rw [eK] at e
    exact out_ne_field out htT (q0.tcbs t htT) (K := K') (by omega) (congrArg UScalar.val e).symm
  have npf : NodePlaced bst (HK).tcbs f (bL.cpu f) := by rw [cf]; exact np.ksb kf
  have vCT : layout.node.CUR_TIME.val < 4288 ∧ layout.node.CUR_TIME.val % 8 = 0 := by simp [layout.node.CUR_TIME]
  have vCN : layout.node.CONSUMED.val < 4288 ∧ layout.node.CONSUMED.val % 8 = 0 := by simp [layout.node.CONSUMED]
  have vCS : layout.node.CUR_SC.val < 4288 ∧ layout.node.CUR_SC.val % 8 = 0 := by simp [layout.node.CUR_SC]
  have consF : bL.mem f (bL.nodeAt f (bL.cpu f) layout.node.CONSUMED) = 0#u64 := by
    rw [nf, node _ vCN.1 vCN.2]; exact cons
  obtain ⟨mb, emb, hmb⟩ := specEx (Wit2.ar1_minBudget a1')
  have le : mb.val ≤ sl.val := by
    have h : mb.bv ≤ sl.bv := hmb ▸ hsl
    simpa [BitVec.le_def] using h
  have B := budget_ok_true_of_words (T := (HK).tcbs) (s := f) (a := a2) (a1 := a1') (n := wNow) (sc := bwv SCb)
    (h := 0#u64) (amt := sl) (mb := mb) npf hnow
    (by rw [nf, node _ vCT.1 vCT.2]; exact time)
    (by rw [nf, node _ vCS.1 vCS.2]; exact csc)
    (by have e : layout.sc.REFILL_HEAD = 80#u64 := by simp [layout.sc.REFILL_HEAD]
        rw [e, sc 80#u64 (by simp) (by simp)]
        simp [rscW])
    (by have e : wa (wa (wa (bwv SCb) layout.sc.REFILLS) (core.num.U64.wrapping_mul 0#u64 layout.sc.REFILL_SIZE)) 8#u64 =
          wa (bwv SCb) 104#u64 := by
          apply UScalar.eq_of_val_eq
          simp [wa_valm, vSC, layout.sc.REFILLS, layout.sc.REFILL_SIZE]
        rw [e, sc 104#u64 (by simp) (by simp)]
        simp [rscW])
    emb (by rw [consF]; simp) (by rw [consF]; simpa using le)
  unfold syscall.budget_ok at B
  rw [update_timestamp_ok (st := bst) AR1 npf hnow, bind_ok] at B
  simp only [uncurry_apply_pair] at B
  rcases ut_restartCases (utW (L := bL) f wNow) a1' with h | ⟨t', a4, h⟩
  · have e := ok_inj_ff (h.symm.trans B)
    simp only [Prod.mk.injEq, true_and, and_true] at e
    rw [e] at h
    exact ⟨by rw [update_timestamp_ok (st := bst) AR1 npf hnow, e], h⟩
  · have e := ok_inj_ff (h.symm.trans B)
    cases (Prod.mk.inj e).1

end

end Fl4ProofsA64.P3.Wit

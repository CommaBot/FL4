import Fl4ProofsA64.P3.S1aActUtThenSend
import Fl4ProofsA64.P1.S1aActUtFin2

/-!
P3 (aarch64, Wave 35 slot 5): **from the exit state `y` of the witness's Retype to the state `X` the second `NBSend` hands to its `finish`** (`ut_hop`).

Between `y` (`ut_exit_closed`) and `X` (`ut_retype_then_send`, sufficient-budget branch) the root thread's saved registers are written (the user step and the `FAULT_IP` write:
`WritesIn … (RegW)`), `update_timestamp` writes `PPW` (`WORK_UNITS`, `CUR_TIME`, `CONSUMED`), and `set_thread_state RESTART` then `RUNNING` on the current thread is exactly two writes of its `STATE` word
(`sched.set_thread_state.curRun`, whose premises are the `y` facts below). So every aligned word that is no saved register of the root thread, not its `STATE` word and none of those three keeps its value.

**`ut_hop`** states, for the words `finish.resumeW` / `SwOK.of_bxi` read at `X`: `SCHED_ACTION = 0`, `TIMER_MIN = 0`, `RELEASE_HEAD = 0`, `CUR_SC = SCb`, the root thread's yield word `0`, its `SC` field `SCb`, and `curW X = RT`.
Premises: the witness steps as write frames and the two `set_thread_state` equations (`ests`, and `eX`, which `ut_retype_then_send` does not export: Slot 3 adds it); the `y` values of the same words and, for `curRun`, `REFILL_MAX ≠ 0` of the root SC and `IN_QUEUES & Q_RELEASE = 0`
(`CUR_SC y = SCb`, `REFILL_MAX`, `IN_QUEUES` at `y` are the `finish` value lemmas of Slot 2). No [S].

* **`ut_userRegs_wr`**: `UserRegs` as a write frame over the saved registers of the threads `T` (`UtRegW`).
* **`ut_retype_then_send_hop`**: `ut_retype_then_send`'s sufficient-budget branch with the `ut_hop` words at `X` added, **conditional on `Hy`**: the three `y` values above, for the `y` the first syscall returns. `Hy` is a hypothesis of this lemma; it is witnessed by `ut_Hy` (`P3/A64UtHyWit`).
* **`Fin2Ch X`** / **`ut_finish2_of_chain`**: from the chain facts at `X` (`Fin2Ch`, the instance of `dispatch_syscall.sendE.chainD`; given for the witness by `ut_retype_send_run`'s sufficient-budget conclusion) and the words above, the second `finish` returns, the root thread stays current and `TS_RUNNING`, and the new endpoint stays fresh (`syscall.finish.again`).
The closed theorem is the composition of these with Slot 2's `Hy` and `Fin2Ch` instances. New file only.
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

/-- The saved registers of the threads `T`. -/
def UtRegW (T : Set U64) (b : U64) : Prop := ∃ t ∈ T, ∃ r : U64, r.val < 37 ∧ b = regA t r

set_option maxHeartbeats 8000000 in
/-- **The words `finish` reads at `X`** (module docstring). -/
theorem ut_hop {T : Set U64} {y u f t s1 X : BS} (hcT : RT ∈ T) (ht : TcbAddr RT)
    (hTA : ∀ t ∈ T, TcbAddr t) (hT : ∀ t ∈ T, t = RT ∨ t.val + 4096 ≤ RRb)
    (np : NodePlaced bst T y (bL.cpu y)) (ky : bL.ksb y = KB) (cy : bL.cpu y = 0#u64)
    (wu : WritesIn bst y u (UtRegW T)) (wf : WritesIn bst u f (UtRegW T)) (wt : WritesIn bst f t (PPW bst f))
    (ests : sched.set_thread_state bst t RT sched.TS_RESTART = ok s1)
    (eX : sched.set_thread_state bst s1 RT sched.TS_RUNNING = ok X)
    (cury : bL.curW y = RT) (act : bL.actionW y = 0#u64)
    (tm : bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.TIMER_MIN) = 0#u64)
    (rh : bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.RELEASE_HEAD) = 0#u64)
    (csc : bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.CUR_SC) = bwv SCb)
    (yl : bL.mem y (wa RT 3472#u64) = 0#u64) (scf : bL.mem y (wa RT 3464#u64) = bwv SCb)
    (rmax : bL.mem y (wa (bwv SCb) layout.sc.REFILL_MAX) ≠ 0#u64)
    (inq : bL.mem y (inqA RT) &&& sched.Q_RELEASE = 0#u64) :
    bL.curW X = RT ∧ bL.actionW X = 0#u64 ∧
      bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64 ∧
      bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64 ∧
      bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CUR_SC) = bwv SCb ∧
      bL.mem X (wa RT 3472#u64) = 0#u64 ∧ bL.mem X (wa RT 3464#u64) = bwv SCb := by
  have fv : ∀ K : U64, K.val < 4096 → (wa RT K).val = RTb + K.val := fun K h => by rw [field_val ht h, vRT]
  have stV : (stA RT).val = RTb + 3328 := by
    rw [stA_eq, fv _ (by simp)]
    simp
  have aS : Aligned (stA RT) := by
    rw [stA_eq]
    exact field_aligned ht (by simp) (by simp)
  have nodeV : ∀ o : U64, o.val < 4288 → (bL.nodeAt y (bL.cpu y) o).val = KBn + 223488 + o.val := fun o ho => by
    rw [nodeAt_val np ho]
    simp [LawfulStore.nodeBase, ky, cy]
  have regLow : ∀ t ∈ T, ∀ r : U64, r.val < 37 → (regA t r).val < RTb + 552 := fun t htT r hr => by
    rw [regA_val (hTA t htT) (by omega)]
    rcases hT t htT with e | e
    · rw [e, vRT]; omega
    · omega
  have notRegHi : ∀ b : U64, RTb + 552 ≤ b.val → ¬ UtRegW T b := fun b h ⟨t, htT, r, hr, e⟩ => by
    have := regLow t htT r hr
    rw [← e] at this
    omega
  have notRegNode : ∀ o : U64, o.val < 4288 → ¬ UtRegW T (bL.nodeAt y (bL.cpu y) o) := fun o ho ⟨t, htT, r, hr, e⟩ => by
    obtain ⟨K, hK, eK⟩ := regA_eq (hTA t htT) (show r.val < 384 by omega)
    rw [eK] at e
    exact node_ne_field np ho htT (hTA t htT) (show K.val < 4096 by omega) e
  have wuv : layout.ks.WORK_UNITS.val = 40 := by simp
  have n48 : layout.node.CUR_TIME.val = 48 := by simp
  have n40 : layout.node.CONSUMED.val = 40 := by simp
  -- no write of the steps below touches a word outside `NotW`
  let NotW : U64 → Prop := fun b => ¬ UtRegW T b ∧ b.val ≠ KBn + 40 ∧
    b.val ≠ KBn + 223536 ∧ b.val ≠ KBn + 223528
  let KeepZ : BS → Prop := fun z => bL.ksb z = bL.ksb y ∧ bL.cpu z = bL.cpu y ∧
    ∀ b, Aligned b → b ≠ stA RT → NotW b → bL.mem z b = bL.mem y b
  have kf : bL.ksb f = bL.ksb y := wf.1.trans wu.1
  have cf : bL.cpu f = bL.cpu y := wf.2.1.trans wu.2.1
  have keepT : KeepZ t := by
    refine ⟨wt.1.trans kf, wt.2.1.trans cf, fun b al _ nw => ?_⟩
    have nr : ¬ UtRegW T b := nw.1
    refine (wt.mem_eq al fun h => ?_).trans ((wf.mem_eq al nr).trans (wu.mem_eq al nr))
    have nA : ∀ o : U64, bL.nodeA f o = bL.nodeAt y (bL.cpu y) o := fun o => by
      unfold LawfulStore.nodeA; rw [cf, nodeAt_of_ksb kf]
    rcases h with h | h | h
    · exact nw.2.1 (by rw [h, wa_valm, kf, ky, kbv, wuv]; norm_num)
    · exact nw.2.2.1 (by rw [h, nA, nodeV _ (by omega), n48])
    · exact nw.2.2.2 (by rw [h, nA, nodeV _ (by omega), n40])
  have curAt : ∀ z : BS, bL.ksb z = bL.ksb y → bL.cpu z = bL.cpu y →
      bL.curW z = bL.mem z (bL.nodeAt y (bL.cpu y) layout.node.CUR_THREAD) := fun z k c => by
    unfold LawfulStore.curW
    rw [c, nodeAt_of_ksb k]
  have actAt : ∀ z : BS, bL.ksb z = bL.ksb y → bL.cpu z = bL.cpu y →
      bL.actionW z = bL.mem z (bL.nodeAt y (bL.cpu y) layout.node.SCHED_ACTION) := fun z k c => by
    unfold LawfulStore.actionW
    rw [c, nodeAt_of_ksb k]
  have ndAt : ∀ z : BS, bL.ksb z = bL.ksb y → bL.cpu z = bL.cpu y → ∀ o : U64,
      bL.nodeAt z (bL.cpu z) o = bL.nodeAt y (bL.cpu y) o := fun z k c o => by rw [c, nodeAt_of_ksb k]
  -- a node word, a thread word or an SC word of a `KeepZ` state is that of `y`
  have nodeK : ∀ z, KeepZ z → ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 40 → o.val ≠ 48 →
      bL.mem z (bL.nodeAt y (bL.cpu y) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o) := fun z K o h1 h2 h3 h4 => by
    have v := nodeV o h1
    refine K.2.2 _ (nodeAt_aligned np h1 h2) (fun e => ?_) ⟨notRegNode o h1, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := congrArg UScalar.val e; rw [v, stV] at this; omega
    all_goals omega
  have tcbK : ∀ z, KeepZ z → ∀ w : U64, ∀ K : U64, w = wa RT K → K.val < 4096 → K.val % 8 = 0 → 552 ≤ K.val → K.val ≠ 3328 →
      bL.mem z w = bL.mem y w := fun z Kz w K hw h1 h2 h3 h4 => by
    have v : w.val = RTb + K.val := by rw [hw]; exact fv K h1
    have al : Aligned w := by rw [hw]; exact field_aligned ht h1 h2
    refine Kz.2.2 _ al (fun e => ?_) ⟨notRegHi _ (by omega), fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := congrArg UScalar.val e; rw [v, stV] at this; omega
    all_goals omega
  have mw : ∀ (z : BS) (v b : U64), Aligned b → b ≠ stA RT → bL.mem (bL.wr z (stA RT) v) b = bL.mem z b :=
    fun z v b al ne => LawfulStore.mem_wr_off aS al ne
  have keepW : ∀ (z : BS) (v : U64), KeepZ z → KeepZ (bL.wr z (stA RT) v) := fun z v K =>
    ⟨(bL.ksb_wr _ _ _).trans K.1, (by rw [LawfulStore.cpu_wr]; exact K.2.1),
      fun b al ne nw => (mw z v b al ne).trans (K.2.2 b al ne nw)⟩
  have vsc : (wa (bwv SCb) layout.sc.REFILL_MAX).val = SCb + layout.sc.REFILL_MAX.val := by
    rw [wa_valm, vSC]
    simp [layout.sc.REFILL_MAX]
  have curY : bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.CUR_THREAD) = RT := by
    rw [← curAt y rfl rfl]; exact cury
  have actY : bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.SCHED_ACTION) = 0#u64 := by
    rw [← actAt y rfl rfl]; exact act
  have stepRun : ∀ (z : BS) (v : U64), KeepZ z → (v = sched.TS_RUNNING ∨ v = sched.TS_RESTART) →
      sched.set_thread_state bst z RT v = ok (bL.wr z (stA RT) v) := by
    intro z v K hv
    have K' := keepW z v K
    have nd := nodeK _ K'
    have scw : bL.mem (bL.wr z (stA RT) v) (wa (bwv SCb) layout.sc.REFILL_MAX) =
        bL.mem y (wa (bwv SCb) layout.sc.REFILL_MAX) := by
      have al : Aligned (wa (bwv SCb) layout.sc.REFILL_MAX) := by
        unfold Aligned; rw [vsc]; simp [layout.sc.REFILL_MAX]
      refine K'.2.2 _ al (fun e => ?_) ⟨notRegHi _ (by rw [vsc]; simp [layout.sc.REFILL_MAX]), fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have := congrArg UScalar.val e; rw [vsc, stV] at this; simp [layout.sc.REFILL_MAX] at this
      all_goals (rw [vsc] at e; simp [layout.sc.REFILL_MAX] at e)
    refine sched.set_thread_state.curRun (c := bwv SCb) ?_ ?_ hv (LawfulStore.mem_wr_on aS) ?_ ?_ ?_ ?_
    · rw [curAt _ K'.1 K'.2.1, nd _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
        (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])]
      exact curY
    · rw [actAt _ K'.1 K'.2.1, nd _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])]
      exact actY
    · exact (tcbK _ K' (scA RT) 3464#u64 rfl (by simp) (by simp) (by simp) (by simp)).trans scf
    · intro h
      have := congrArg UScalar.val h
      rw [vSC] at this
      simp at this
    · rw [scw]; exact rmax
    · rw [show inqA RT = wa RT 3592#u64 from rfl, tcbK _ K' (wa RT 3592#u64) 3592#u64 rfl (by simp) (by simp) (by simp) (by simp)]
      exact inq
  have e1 := stepRun t sched.TS_RESTART keepT (Or.inr rfl)
  have hs1 : s1 = bL.wr t (stA RT) sched.TS_RESTART := ok_inj_ff (ests.symm.trans e1)
  subst hs1
  have K1 := keepW t sched.TS_RESTART keepT
  have e2 := stepRun _ sched.TS_RUNNING K1 (Or.inl rfl)
  have hX : X = bL.wr (bL.wr t (stA RT) sched.TS_RESTART) (stA RT) sched.TS_RUNNING := ok_inj_ff (eX.symm.trans e2)
  subst hX
  have KX := keepW _ sched.TS_RUNNING K1
  have nd := nodeK _ KX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [curAt _ KX.1 KX.2.1, nd _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])]
    exact curY
  · rw [actAt _ KX.1 KX.2.1, nd _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])]
    exact actY
  · rw [ndAt _ KX.1 KX.2.1, nd _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])]
    exact tm
  · rw [ndAt _ KX.1 KX.2.1, nd _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])]
    exact rh
  · rw [ndAt _ KX.1 KX.2.1, nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
    exact csc
  · rw [tcbK _ KX (wa RT 3472#u64) 3472#u64 rfl (by simp) (by simp) (by simp) (by simp)]; exact yl
  · rw [tcbK _ KX (wa RT 3464#u64) 3464#u64 rfl (by simp) (by simp) (by simp) (by simp)]; exact scf

/-- **A user step writes the saved registers of the threads `T`** (`UserRegs` as a write frame). -/
theorem ut_userRegs_wr {T : Set U64} {y u : BS} (hTA : ∀ t ∈ T, TcbAddr t) (h : UserRegs bst T y u) :
    WritesIn bst y u (UtRegW T) := by
  induction h with
  | refl => exact WritesIn.refl _ _
  | @step s1 s2 t r v _ htT hr e ih =>
    obtain ⟨K, hK, e2⟩ := spec_of_eq (obj.Tcb.set_reg.wrK (st := bst) s1 t r v (hTA t htT) (by omega)) e
    obtain ⟨K0, hK0, eK⟩ := regA_eq (hTA t htT) (show r.val < 384 by omega)
    have eK' : K0 = K := UScalar.eq_of_val_eq (by rw [hK0, hK])
    have w1 : WritesIn bst s1 s2 (UtRegW T) := by
      rw [e2]
      exact (writesIn_wr (field_aligned (hTA t htT) (by omega) (by omega))).mono fun b hb =>
        ⟨t, htT, r, hr, hb.trans (by rw [eK, eK'])⟩
    exact (ih.trans w1).mono fun b hb => hb.elim id id

set_option maxHeartbeats 16000000 in
/-- **`ut_hop` at the states of any run** (module docstring): for the `y`, `u`, `t`, `s1`, `X` a run of the second `NBSend` goes through (`esys`, `user`, `hut`, `hs1`, `hX`), the words `finish` reads at `X`; conditional on `Hy`. -/
theorem ut_hop_at (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState)
    (Hy : ∀ (y : BS) (a' : WA), syscall.syscall bst AR1 (witSu r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, y, a') →
      bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.CUR_SC) = bwv SCb ∧
        bL.mem y (wa (bwv SCb) layout.sc.REFILL_MAX) ≠ 0#u64 ∧ bL.mem y (inqA RT) &&& sched.Q_RELEASE = 0#u64)
    {y u : BS} {a' : WA}
    (esys : syscall.syscall bst AR1 (witSu r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, y, a'))
    (user : UserRegs bst (HK).tcbs y u) {a2 : WA} {t : BS} {a3 : WA} {s1 X : BS}
    (eut : sched.update_timestamp bst AR1 (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64)) a2 = ok (t, a3))
    (ests : sched.set_thread_state bst t RT sched.TS_RESTART = ok s1)
    (eX : sched.set_thread_state bst s1 RT sched.TS_RUNNING = ok X) :
    bL.actionW X = 0#u64 ∧ bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64 ∧
      bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64 ∧
      bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CUR_SC) = bwv SCb ∧
      bL.mem X (wa RT 3472#u64) = 0#u64 ∧ bL.mem X (wa RT 3464#u64) = bwv SCb := by
  obtain ⟨-, -, a'', -, y', -, -, -, esys', cury, -, -, -, -, -, ky, cy, tm, rh, yl, scf, actY, -⟩ :=
    ut_exit_closed O OU U hsl hr a ha
  have hy : (false, y', a'') = (false, y, a') := esys'.symm.trans esys |> ok_inj_ff
  simp only [Prod.mk.injEq, true_and] at hy
  obtain ⟨hy1, hy2⟩ := hy
  subst hy1 hy2
  obtain ⟨cscY, rmax, inq⟩ := Hy y' a'' esys
  obtain ⟨_, _, _, D0⟩ := ut_chainK (r := r) (mt := mt) (sl := sl) (uw := uw) (fun _ => 0) (fun _ => 0) 0#u64
  have q0 := D0.ch.blk.1.choose_spec.choose_spec
  have hcT : RT ∈ (HK).tcbs := (curW2 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)) ▸ q0.curT
  have hTA : ∀ t ∈ (HK).tcbs, TcbAddr t := q0.tcbs
  have ht : TcbAddr RT := hTA _ hcT
  have hT : ∀ t ∈ (HK).tcbs, t = RT ∨ t.val + 4096 ≤ RRb := fun t htT => by
    have h1 : t ∈ (w1H KB IB 1).tcbs := by
      have h : KtH (w1H KB IB 1) {bwv KTb} t = some .tcb := htT
      by_cases hm : t ∈ ({bwv KTb} : Set U64)
      · rw [KtH.kt t hm] at h
        cases h
      · unfold KtH at h
        rw [Heap.add_of_not (show ¬ (t ∈ ({bwv KTb} : Set U64)) from hm)] at h
        exact h
    rcases w1_tcbV lay1 h1 with h | h
    · exact Or.inr h
    · exact Or.inl (UScalar.eq_of_val_eq (by rw [h, vRT]))
  have np : NodePlaced bst (HK).tcbs y' (bL.cpu y') := by
    rw [cy]
    exact (q0.nodes _ q0.cur).ksb ky
  have ky' : bL.ksb y' = KB := ky.trans rfl
  have cy' : bL.cpu y' = 0#u64 := cy.trans (cpu2 (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw))
  have regAl : ∀ x : U64, x.val < 37 → Aligned (Endp.regA RT x) := fun x hx => by
    unfold Aligned; rw [ut_regVal x hx]; omega
  have wu := ut_userRegs_wr hTA user
  have wf : WritesIn bst u (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64)) (UtRegW (HK).tcbs) :=
    (writesIn_wr (regAl layout.reg.FAULT_IP (by simp))).mono fun b hb => ⟨RT, hcT, layout.reg.FAULT_IP, by simp, hb⟩
  have kf := wf.1.trans wu.1
  have cf := wf.2.1.trans wu.2.1
  have npf : NodePlaced bst (HK).tcbs (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64))
      (bL.cpu (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64))) := by
    rw [cf]
    exact np.ksb kf
  obtain ⟨⟨t', a3'⟩, eut', wt⟩ := specEx (sched.update_timestamp.w (st := bst) Wit2.ar1_total _ a2 npf)
  have et : (t, a3) = (t', a3') := ok_inj_ff (eut.symm.trans eut')
  simp only [Prod.mk.injEq] at et
  obtain ⟨rfl, rfl⟩ := et
  have H := ut_hop hcT ht hTA hT np ky' cy' wu wf wt ests eX cury
    (show bL.mem y' (bL.nodeAt y' (bL.cpu y') layout.node.SCHED_ACTION) = 0#u64 by simpa [sched.ACTION_RESUME_CURRENT] using actY) tm rh cscY yl scf rmax inq
  exact ⟨H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2⟩

set_option maxHeartbeats 16000000 in
/-- **The second `NBSend` of `ut_retype_then_send`, with the words `finish` reads at `X`** (module docstring), conditional on the `y` values `Hy`. -/
theorem ut_retype_then_send_hop (O : OpaqueWA) (OU : OpaqueUtWA) {r mt sl : U64} {uw : U64 → U64} (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState)
    (Hy : ∀ (y : BS) (a' : WA), syscall.syscall bst AR1 (witSu r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, y, a') →
      bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.CUR_SC) = bwv SCb ∧
        bL.mem y (wa (bwv SCb) layout.sc.REFILL_MAX) ≠ 0#u64 ∧ bL.mem y (inqA RT) &&& sched.Q_RELEASE = 0#u64) :
    ∃ (a' : WA) (y u : BS),
      syscall.syscall bst AR1 (witSu r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      ∀ a2 : WA, ∃ (t : BS) (a3 : WA),
        sched.update_timestamp bst AR1 (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
          (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64)) a2 = ok (t, a3) ∧
        (sched.check_budget_restart bst AR1 t a3 = ok (true, t, a3) →
          ∃ s1 X : BS,
            sched.set_thread_state bst t RT sched.TS_RESTART = ok s1 ∧
            endpoint.send_ipc bst AR1 s1 a3 false false 0#u64 true true false RT (bwv UTb) = ok (s1, a3) ∧
            sched.set_thread_state bst s1 RT sched.TS_RUNNING = ok X ∧
            syscall.dispatch_syscall bst AR1 t a3 fl4_abi.syscall.SysNBSend = ok (X, a3) ∧
            syscall.syscall bst AR1 u a2 fl4_abi.syscall.SysNBSend false =
              (do let (y2, a4) ← syscall.finish bst AR1 X a3; ok (false, y2, a4)) ∧
            bL.curW X = RT ∧ bL.mem X (stA RT) = sched.TS_RUNNING ∧
            FreshEp bst (bwv (RRb + 32 * 1000)) (bwv UTb) X ∧
            bL.actionW X = 0#u64 ∧ bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64 ∧
            bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64 ∧
            bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CUR_SC) = bwv SCb ∧
            bL.mem X (wa RT 3472#u64) = 0#u64 ∧ bL.mem X (wa RT 3464#u64) = bwv SCb) := by
  obtain ⟨a', y, u, esys, user, -, -, -, -, -, hrest⟩ := ut_retype_then_send O OU U hsl hr a ha
  refine ⟨a', y, u, esys, fun a2 => ?_⟩
  obtain ⟨t, a3, eut, -, -, -, -, -, hb⟩ := hrest a2
  refine ⟨t, a3, eut, fun hc => ?_⟩
  obtain ⟨s1, X, ests, send, eX, dsp, sysE, curX, stX, freshX⟩ := hb hc
  have H := ut_hop_at O OU U hsl hr a ha Hy esys user eut ests eX
  exact ⟨s1, X, ests, send, eX, dsp, sysE, curX, stX, freshX, H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2⟩

/-- **The chain facts at `X`** that `finish` needs (what Slot 2's `dispatch_syscall.sendE.chainD` instance gives, with its parameters existential): the chain, [J] `RunVcpuInv`, the root thread a TCB of the heap,
the new endpoint's slot an `OS` slot and its words outside the objects. -/
def Fin2Ch (X : BS) : Prop :=
  ∃ (H2 : Heap) (Cs OS2 Vc2 Uq Ub2 Pt Pp Tb Hr Te Kt Ac2 : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (K : capability.Cap → Prop) (Ty : BS → Prop),
    S1aChainD bst AR1 H2 Cs OS2 Vc2 Uq Ub2 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 K Ty X ∧
    RunVcpuInv bst H2.tcbs X ∧ RT ∈ H2.tcbs ∧ bwv (RRb + 32 * 1000) ∈ OS2 ∧
    ∀ b, Aligned b → InObj (bwv UTb) .ep b → OutsideObjs bst H2.tcbs Cs X b ∧ b ∉ H2.omega

set_option maxHeartbeats 8000000 in
/-- **The second `finish` of the witness** (module docstring): from the chain facts at `X` and the words `ut_retype_then_send_hop` gives, `finish X` returns, the root thread is still current and running, and the new endpoint is still fresh. -/
theorem ut_finish2_of_chain {X : BS} (a3 : WA) (hf : Fin2Ch X) (curX : bL.curW X = RT)
    (stX : bL.mem X (stA RT) = sched.TS_RUNNING) (fresh : FreshEp bst (bwv (RRb + 32 * 1000)) (bwv UTb) X)
    (act : bL.actionW X = 0#u64)
    (tm : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.TIMER_MIN) = 0#u64)
    (rh : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.RELEASE_HEAD) = 0#u64)
    (csc : bL.mem X (bL.nodeAt X (bL.cpu X) layout.node.CUR_SC) = bwv SCb)
    (yl : bL.mem X (wa RT 3472#u64) = 0#u64) (scf : bL.mem X (wa RT 3464#u64) = bwv SCb) :
    ∃ (y2 : BS) (a4 : WA), syscall.finish bst AR1 X a3 = ok (y2, a4) ∧ bL.curW y2 = RT ∧
      bL.mem y2 (stA RT) = sched.TS_RUNNING ∧ FreshEp bst (bwv (RRb + 32 * 1000)) (bwv UTb) y2 ∧
      bL.ksb y2 = bL.ksb X ∧ bL.cpu y2 = bL.cpu X := by
  obtain ⟨H2, Cs, OS2, Vc2, Uq, Ub2, Pt, Pp, Tb, Hr, Te, Kt, Ac2, Lv, Re, bits, KLv, n, ia, ie, K, Ty, D3, hRV, hcT, hx, out⟩ := hf
  have hscX : bL.mem X (scA (bL.curW X)) = bL.cscW X := by
    rw [curX]
    exact scf.trans csc.symm
  have hAc := (cur_ac D3.ch.blk.2.1 (show bL.curW X ∈ H2.tcbs by rw [curX]; exact hcT) act (fun _ => hscX.symm)).2
  have FX := SwOK.of_bxi (R := fun _ => True) (W := fun _ => True) (BlkOK.bxi D3.ch.blk) hAc hscX (ut_io X _ _)
  obtain ⟨y2, a4, hfin, c2, s2, fr, k2, cp2⟩ := syscall.finish.again Wit2.ar1_total a3 D3 hRV FX
    (by simpa [sched.ACTION_RESUME_CURRENT] using act) tm rh (by rw [curX]; exact yl) (by rw [curX]; exact stX)
    fresh hx out
  refine ⟨y2, a4, hfin, c2.trans curX, ?_, fr, k2, cp2⟩
  rw [curX] at s2
  exact s2

end

end Fl4ProofsA64.P3.Wit

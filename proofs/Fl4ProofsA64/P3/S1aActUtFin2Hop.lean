import Fl4ProofsA64.P3.S1aActUtSendLem
import Fl4ProofsA64.P1.S1aActUtFin2

/-!
P3 (aarch64, Wave 35 slot 5): **from the exit state `y` of the witness's Retype to the state `X` the second `NBSend` hands to its `finish`** (`ut_hop`).

Between `y` (`ut_exit_closed`) and `X` (`ut_retype_then_send`, sufficient-budget branch) the root thread's saved registers are written (the user step and the `FAULT_IP` write:
`WritesIn … (RegW)`), `update_timestamp` writes `PPW` (`WORK_UNITS`, `CUR_TIME`, `CONSUMED`), and `set_thread_state RESTART` then `RUNNING` on the current thread is exactly two writes of its `STATE` word
(`sched.set_thread_state.curRun`, whose premises are the `y` facts below). So every aligned word that is no saved register of the root thread, not its `STATE` word and none of those three keeps its value.

**`ut_hop`** states, for the words `finish.resumeW` / `SwOK.of_bxi` read at `X`: `SCHED_ACTION = 0`, `TIMER_MIN = 0`, `RELEASE_HEAD = 0`, `CUR_SC = SCb`, the root thread's yield word `0`, its `SC` field `SCb`, and `curW X = RT`.
Premises: the witness steps as write frames and the two `set_thread_state` equations (`ests`, and `eX`, which `ut_retype_then_send` does not export: Slot 3 adds it); the `y` values of the same words and, for `curRun`, `REFILL_MAX ≠ 0` of the root SC and `IN_QUEUES & Q_RELEASE = 0`
(`CUR_SC y = SCb`, `REFILL_MAX`, `IN_QUEUES` at `y` are the `finish` value lemmas of Slot 2). No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

local notation "RT" => (bwv RTb)
local notation "wa" => core.num.U64.wrapping_add

/-- The saved registers of the root thread. -/
def UtRegW (b : U64) : Prop := ∃ r : U64, r.val < 37 ∧ b = Endp.regA RT r

set_option maxHeartbeats 8000000 in
/-- **The words `finish` reads at `X`** (module docstring). -/
theorem ut_hop {T : Set U64} {y u f t s1 X : BS} (hcT : RT ∈ T) (ht : TcbAddr RT)
    (np : NodePlaced bst T y (bL.cpu y)) (ky : bL.ksb y = KB) (cy : bL.cpu y = 0#u64)
    (wu : WritesIn bst y u UtRegW) (wf : WritesIn bst u f UtRegW) (wt : WritesIn bst f t (PPW bst f))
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
  have regV : ∀ r : U64, r.val < 37 → (Endp.regA RT r).val = RTb + 256 + 8 * r.val := ut_regVal
  have wuv : layout.ks.WORK_UNITS.val = 40 := by simp
  have n48 : layout.node.CUR_TIME.val = 48 := by simp
  have n40 : layout.node.CONSUMED.val = 40 := by simp
  -- no write of the steps below touches a word outside `NotW`
  let NotW : U64 → Prop := fun b => (∀ r : U64, r.val < 37 → b ≠ Endp.regA RT r) ∧ b.val ≠ KBn + 40 ∧
    b.val ≠ KBn + 223536 ∧ b.val ≠ KBn + 223528
  let KeepZ : BS → Prop := fun z => bL.ksb z = bL.ksb y ∧ bL.cpu z = bL.cpu y ∧
    ∀ b, Aligned b → b ≠ stA RT → NotW b → bL.mem z b = bL.mem y b
  have kf : bL.ksb f = bL.ksb y := wf.1.trans wu.1
  have cf : bL.cpu f = bL.cpu y := wf.2.1.trans wu.2.1
  have keepT : KeepZ t := by
    refine ⟨wt.1.trans kf, wt.2.1.trans cf, fun b al _ nw => ?_⟩
    have nr : ¬ UtRegW b := fun ⟨r, hr, e⟩ => nw.1 r hr e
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
    refine K.2.2 _ (nodeAt_aligned np h1 h2) (fun e => ?_) ⟨fun r hr e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := congrArg UScalar.val e; rw [v, stV] at this; omega
    · have := congrArg UScalar.val e; rw [v, regV r hr] at this; omega
    all_goals omega
  have tcbK : ∀ z, KeepZ z → ∀ w : U64, ∀ K : U64, w = wa RT K → K.val < 4096 → K.val % 8 = 0 → 552 ≤ K.val → K.val ≠ 3328 →
      bL.mem z w = bL.mem y w := fun z Kz w K hw h1 h2 h3 h4 => by
    have v : w.val = RTb + K.val := by rw [hw]; exact fv K h1
    have al : Aligned w := by rw [hw]; exact field_aligned ht h1 h2
    refine Kz.2.2 _ al (fun e => ?_) ⟨fun r hr e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := congrArg UScalar.val e; rw [v, stV] at this; omega
    · have := congrArg UScalar.val e; rw [v, regV r hr] at this; omega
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
      refine K'.2.2 _ al (fun e => ?_) ⟨fun r hr e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have := congrArg UScalar.val e; rw [vsc, stV] at this; simp [layout.sc.REFILL_MAX] at this
      · have := congrArg UScalar.val e; rw [vsc, regV r hr] at this; simp [layout.sc.REFILL_MAX] at this; omega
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

end

end Fl4ProofsA64.P3.Wit

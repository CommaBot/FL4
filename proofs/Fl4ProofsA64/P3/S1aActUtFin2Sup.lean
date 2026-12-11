import Fl4ProofsA64.P3.S1aActUtFin2Hop
import Fl4ProofsA64.P1.S1aActUtFin2Ch

/-!
P3 (aarch64, Wave 35 slot 5): **what the witness supplies for `Fin2Ch X`** (the helpers `P3/S1aActUtSendRun` calls).

* **`ut_suffOfRestart`**: `check_budget_restart t a = ok (true, t, a)` gives `BudgetSuff t a` (the sufficient branch of `ut_retype_then_send`; the unfolding of `ut_restartCases`).
* **`ut_ksbX`**: the writes between `y` and `X` (the user step, `FAULT_IP`, `update_timestamp`, the two `set_thread_state`s) keep the state-block base and the core.
* **`ut_epFacts`**: from the first step's creation record `E` (a `S1aRtEnd` of the decode `ut_retype_closed` speaks of), slot 1000 is a slot of `s1aRtSlots …`, and the new endpoint's words are outside the TCBs, the nodes (at `q`) and `Ω` of the grown heap.

Premises: the hypotheses of each lemma. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P2.PathObl

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "SL" => (bwv (RRb + 32 * 1000))
local notation "EP" => (bwv UTb)

/-- **A `true` result of `check_budget_restart` is a sufficient budget** (module docstring). -/
theorem ut_suffOfRestart {t : BS} {a : WA} (h : sched.check_budget_restart bst AR1 t a = ok (true, t, a)) :
    BudgetSuff bst AR1 t a := by
  have h0 := h
  unfold sched.check_budget_restart at h0
  obtain ⟨⟨c, s1, a1⟩, e1, h0⟩ := bind_eq_ok h0
  simp only [uncurry_apply_pair] at h0
  obtain ⟨ct, -, h0⟩ := bind_eq_ok h0
  cases c
  · simp only [Bool.false_eq_true, ite_false] at h0
    obtain ⟨b1, -, h0⟩ := bind_eq_ok h0
    split at h0
    · obtain ⟨s2, -, h0⟩ := bind_eq_ok h0
      cases (Prod.mk.inj (ok_inj_ff h0)).1
    · cases (Prod.mk.inj (ok_inj_ff h0)).1
  unfold sched.check_budget at e1
  obtain ⟨sc, esc, e1⟩ := bind_eq_ok e1
  obtain ⟨cons, econs, e1⟩ := bind_eq_ok e1
  obtain ⟨suff, esuff, e1⟩ := bind_eq_ok e1
  cases suff
  · simp only [Bool.false_eq_true, ite_false] at e1
    obtain ⟨⟨s2, a2⟩, -, e1⟩ := bind_eq_ok e1
    simp only [uncurry_apply_pair] at e1
    cases (Prod.mk.inj (ok_inj_ff e1)).1
  exact ⟨sc, cons, esc, econs, esuff⟩

/-- **The state block and the core after the second `NBSend`'s writes** (module docstring). -/
theorem ut_ksbX {T : Set U64} {y u t s1 X : BS} {a2 a3 : WA} (hcT : RT ∈ T) (ht : TcbAddr RT)
    (hTA : ∀ t ∈ T, TcbAddr t) (np : NodePlaced bst T y (bL.cpu y)) (user : UserRegs bst T y u)
    (eut : sched.update_timestamp bst AR1 (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64)) a2 = ok (t, a3))
    (ests : sched.set_thread_state bst t RT sched.TS_RESTART = ok s1)
    (eX : sched.set_thread_state bst s1 RT sched.TS_RUNNING = ok X) :
    bL.ksb X = bL.ksb y ∧ bL.cpu X = bL.cpu y := by
  have wu := ut_userRegs_wr hTA user
  have regAl : Aligned (Endp.regA RT layout.reg.FAULT_IP) := by
    unfold Aligned; rw [ut_regVal _ (by simp)]; simp [layout.reg.FAULT_IP]
  have wf : WritesIn bst u (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64)) (UtRegW T) :=
    (writesIn_wr regAl).mono fun b hb => ⟨RT, hcT, layout.reg.FAULT_IP, by simp, hb⟩
  have kf := wf.1.trans wu.1
  have cf := wf.2.1.trans wu.2.1
  have npf : NodePlaced bst T (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64))
      (bL.cpu (bL.wr u (Endp.regA RT layout.reg.FAULT_IP)
        (core.num.U64.wrapping_sub (bL.mem u (regWA RT layout.reg.NEXT_IP)) 4#u64))) := by
    rw [cf]; exact np.ksb kf
  obtain ⟨⟨t', a3'⟩, eut', wt⟩ := specEx (sched.update_timestamp.w (st := bst) Wit2.ar1_total _ a2 npf)
  have et : (t, a3) = (t', a3') := ok_inj_ff (eut.symm.trans eut')
  simp only [Prod.mk.injEq] at et
  obtain ⟨rfl, rfl⟩ := et
  have kt : bL.ksb t = bL.ksb y := wt.1.trans kf
  have ct : bL.cpu t = bL.cpu y := wt.2.1.trans cf
  have npt : NodePlaced bst T t (bL.cpu t) := by rw [ct]; exact np.ksb kt
  obtain ⟨s1', e1, w1, -⟩ := specEx (ut_stsState t RT sched.TS_RESTART npt ht hcT)
  have hs1 : s1 = s1' := ok_inj_ff (ests.symm.trans e1)
  subst hs1
  have k1 : bL.ksb s1 = bL.ksb y := w1.1.trans kt
  have c1 : bL.cpu s1 = bL.cpu y := w1.2.1.trans ct
  have nps : NodePlaced bst T s1 (bL.cpu s1) := by rw [c1]; exact np.ksb k1
  obtain ⟨X', e2, w2, -⟩ := specEx (ut_stsState s1 RT sched.TS_RUNNING nps ht hcT)
  have hX : X = X' := ok_inj_ff (eX.symm.trans e2)
  subst hX
  exact ⟨w2.1.trans k1, w2.2.1.trans c1⟩

/-- **Slot 1000 is a slot of the first step's end, and the new endpoint's words are off the objects** (module docstring). -/
theorem ut_epFacts {r mt sl : U64} {uw : U64 → U64} {H' : Heap} {OS1 U0 Ac0 Ac' : Set U64} {s1r q : BS} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (E : S1aRtEnd bst HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub U0 Ac0 (witSu r wNow mt sl uw) (IB : U64).val
      ((IB : U64).val + 1 * 8192) (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false witExtra H' OS1 Ac' s1r q lo hi aligned nt us
      dest off win)
    (null1000 : capA bst (witSu r wNow mt sl uw) SL = .Null) {badge : U64} {x y0 z w0 : Bool}
    (cap : capA bst q SL = .Endpoint EP badge x y0 z w0) :
    SL ∈ s1aRtSlots OS1 false nt us aligned win ∧
      ∀ b, Aligned b → InObj EP .ep b → OutsideObjs bst H'.tcbs (bootCs 1) q b ∧ b ∉ H'.omega := by
  have X0 := ut_ktOut (mn := 2#u64) (mu := 0#u64) (r := r) (mt := mt) (sl := sl) (uw := uw)
  have v1000 : (SL).val = RRb + 32 * 1000 := bwv_val (by omega)
  have mem1000 : SL ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, v1000⟩
  have rootObj : HK (bwv RRb) = some (.other 18) := X0.hg _ _ (w1H_cn vRR)
  have offHole : (SL).val + 32 ≤ lo ∨ hi ≤ (SL).val := by
    have h := E.rt.creation.hole _ _ rootObj
    rw [vRR, p18] at h
    rw [v1000]
    omega
  obtain ⟨two, -⟩ := E.rt.endpointOf rfl mem1000 offHole null1000 cap
  have member : SL ∈ s1aRtSlots OS1 false nt us aligned win := Or.inl (E.rt.creation.kin _ mem1000 offHole)
  obtain ⟨j, hj, at1000, new⟩ : ∃ j, j < win.val ∧ SL = djA dest off j ∧
      (capability.Cap.Endpoint EP badge x y0 z w0) = newCapA nt.val (bjA aligned (zA nt.val us) j) us false := by
    rcases E.rt.capAt member cap (by simp) (by intros; simp) with ⟨-, -, old⟩ | new
    · rw [null1000] at old; cases old
    · exact new
  have base : EP = bjA aligned (zA nt.val us) j := (newCapA_endpoint new.symm).2
  refine ⟨member, fun b al inside => ?_⟩
  rw [base] at inside
  exact E.epOff two hj b al inside

end

end Fl4ProofsA64.P3.Wit

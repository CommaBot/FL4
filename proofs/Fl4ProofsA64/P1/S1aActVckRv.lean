/-
P1 (aarch64, A64-P1 Wave-31 slot 4): **`vcpu::check` of the current thread keeps [J] `RunVcpuInv` without `TimerOK`**.

`vcpu.check.rv` (`VcpuCheckInv`) asks `EntryInv` (queues, bound SCs, `TimerOK`, current SC in `Ac`, action); `TimerOK` is not available
in the middle of a decode. **`vcpu.check.rvB`** asks `BlkOK` and the facts `vcpu.check.schedAct` (`S1aActVck`) takes instead:
the current-SC fact, no action naming a thread, the VCPU words, the user words, the run VCPU in `Vc` and the run frame (a caller with
`DelIn` gets the last four from `vty` and `runBuf_of`). Off `TS_RUNNING_VM` nothing is written; with no run VCPU the thread becomes
`TS_RUNNING` (`running_ub`); with an active bound notification `complete_run` runs, whose `UbF.rvi` keeps the invariant. The walk of the
notification branch parallels `vcpu.check.ub` (`QueueDecVcpuRunB`), whose conclusion has no `RunVcpuInv`.

**Premises**: [J] `RunVcpuInv` at the start; the per-state facts above, those of `vcpu.check.schedAct` ([W] `hW`, `hU`; [P] `hBuf`);
[P] `P0.ArchTotal`. No new predicate, no `[S]`. `hBuf` is guarded by `WritesIn` from `s`. New file only.
-/
import Fl4ProofsA64.P1.S1aActVck
import Fl4ProofsA64.P1.RunVcpuKeep

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs Vc U Ac : Set U64} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 16000000 in
/-- **`vcpu::check` of the current thread keeps `RunVcpuInv`** (module docstring). -/
theorem vcpu.check.rvB (hA : P0.ArchTotal ar) {s : S} (a : A)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y)
    (hW : ∀ v ∈ Vc, VcWords H.omega H.frame v) (hU : ∀ b ∈ U, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b)
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64 ∨ L.mem s (runVcpuA (L.curW s)) ∈ Vc)
    (hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U (L.curW s) (L.ksb s)) → RunBuf st U x' (L.curW s))
    (hRV : RunVcpuInv st H.tcbs s) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => RunVcpuInv st H.tcbs s' ⦄ := by
  have hb0 := h
  obtain ⟨⟨Q, R, hq⟩, hB, hX, hS, hSg⟩ := h
  have hT := hq.tcbs
  have hct : L.curW s ∈ H.tcbs := hq.curT
  have hN := hq.nodes _ hq.cur
  have rvm : Runnable sched.TS_RUNNING_VM := Or.inr (Or.inr rfl)
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  split
  · exact (WP.spec_ok _).2 hRV
  rename_i hvm0
  have hvm : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM := by
    rw [← ei]; by_contra hne; exact hvm0 (bne_iff_ne.mpr hne)
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq]
  by_cases hv0 : L.mem s (wa (L.curW s) 3672#u64) = 0#u64
  · rw [if_pos hv0]
    have c0 : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s :=
      ⟨hcsc, Ac, BlkOK.bxi hb0, rfl, rfl, Or.inl rfl, hna, by rw [hvm]; exact nbr_runnable rvm, WritesIn.refl _ _⟩
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st _ s _ L.total) fun ip _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.regW s (hT _ hct) (by simp [layout.reg.FAULT_IP]) (WritesIn.refl _ _))
      fun s1 w1 => ?_
    obtain ⟨F1, -, S1⟩ := UbF.regs c0 hct w1
    refine WP.spec_bind (sched.set_thread_state.running_ub F1.cur hct (by rw [S1 _ hct]; exact hvm)
      (F1.rv0 _ hct hv0)) fun s2 hh => ?_
    exact (WP.spec_ok _).2 (hh.1.rvi (F1.rvi hRV))
  rw [if_neg hv0]
  refine WP.spec_bind (obj.Tcb.bound_ntfn.val s _) fun n en => ?_
  split
  swap
  · exact (WP.spec_ok _).2 hRV
  rename_i hn
  refine WP.spec_bind (obj.Ntfn.state.spec s n) fun i3 ei3 => ?_
  split
  swap
  · exact (WP.spec_ok _).2 hRV
  rename_i hact0
  have hn0 : n ≠ 0#u64 := by simpa using hn
  have hact : L.epState s n = obj.NTFN_ACTIVE := by rw [← ei3]; exact hact0
  have hnH : H n = some .ntfn := by rw [en]; exact hX.2.2.bnd _ hct (by rw [← en]; exact hn0)
  obtain ⟨E, EQ, hEW⟩ := hq.eps
  have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hnH)
  obtain ⟨hE, hEN, -⟩ := hEW.1 n he
  have hTS := epTSA_val hE
  have a2 : Aligned (epTSA n) := (ep_aligned hE).2
  refine WP.spec_bind (obj.Ntfn.badge.any s n) fun bd _ => ?_
  refine WP.spec_bind (obj.Ntfn.set_state.val s n _) fun s1 e1 => ?_
  subst e1
  obtain ⟨h2, hB2, hX2, hS2, hSg2, f2, -, -, -, -⟩ :=
    ntfn_idle_all hq hB hX hS hSg hnH (by rw [hact, ntfn_active_val]; decide)
  have hout : OutsideObjs st H.tcbs Cs s (epTSA n) := by
    refine ⟨a2, fun t ht => ?_, fun c hc => ?_⟩
    · have := hE.disj t ht; rw [hTS]; omega
    · have := hEN.1 c hc; rw [hTS]; omega
  have hw := writesIn_wr (st := st) (s := s)
    (v := (L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) a2
  obtain ⟨an, ecs⟩ := ani_of_wi hw hN hq.cur hT fun b e => Or.inl (by rw [e]; exact hout)
  have hw' : WritesIn st s (L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)))
      (RnN st H Cs Vc U (L.curW s) (L.ksb s)) := hw.mono fun b e => Or.inr ⟨n, hnH, e⟩
  have rvW := hRV.rvSt (RvSt.wr_out
    (v := (L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) hT hout)
  generalize hs1e : L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) = s1 at *
  have ec1 : L.curW s1 = L.curW s := an.2.2
  have st1 : L.mem s1 (stA (L.curW s)) = sched.TS_RUNNING_VM := by
    rw [stA_eq, f2 _ hct _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact hvm
  have rv1 : L.mem s1 (runVcpuA (L.curW s)) = L.mem s (runVcpuA (L.curW s)) := by
    unfold runVcpuA; rw [f2 _ hct _ (by simp) (by simp) (by simp) (by simp)]
  have sc1 : L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
    rw [scA_eq]; exact f2 _ hct _ (by simp) (by simp) (by simp) (by simp)
  have hk1 : L.ksb s1 = L.ksb s := hw'.1
  have c1 : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 s1 :=
    ⟨by rw [ec1, sc1, ecs]; exact hcsc, Ac, BlkOK.bxi ⟨⟨Q, R, h2⟩, hB2, hX2, hS2, hSg2⟩, rfl, rfl, Or.inl rfl,
      fun y hy => by rw [an.1]; exact hna y hy, by rw [ec1, st1]; exact nbr_runnable rvm, WritesIn.refl _ _⟩
  refine WP.spec_mono (vcpu.complete_run.ub hA c1 a (L.curW s) _ _ _ _ hct st1
    (fun hne => by rw [rv1] at hne ⊢; exact hW _ (hrv.resolve_left hne))
    (fun b hb => (hU b hb).ksb hk1) (hBuf _ hw')) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  exact hr.1.rvi rvW

end Fl4ProofsA64.P1.W7.R.ST

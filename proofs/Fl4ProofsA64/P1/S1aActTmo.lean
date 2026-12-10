import Fl4ProofsA64.P1.S1aActComp

/-!
P1 (aarch64, A64-P1 Wave-26 slot 4): **`SchedAct` through `charge_budget` with either value of `can_timeout_fault`** (so the timeout
path of `end_timeslice` / `check_budget` too).

* **`sched.charge_budget.part1`**: the walk of `charge_budget` up to the `is_schedulable` test (the refill ring and the SC's `CONSUMED`
  word, then the node's `CONSUMED` word), for any `can_timeout_fault`, in continuation form: the rest of the program is run from a state
  `s3` that keeps `BlkOK`, is a `DMD 0` step from `s`, and keeps the action, current-thread and current-SC words and every thread's
  `SC`, `STATE`, `IN_QUEUES` and `RUN_VCPU` words. The walk is `sched.charge_budget.rpwC`'s (S1aCBudget, frozen);
  `sched.charge_budget.schedAct` (S1aActComp, frozen) can use this lemma later.
* **`sched.charge_budget.schedActT`**: `SchedAct s → charge_budget cto ⦃ SchedAct ⦄`, with the hypotheses of `sched.charge_budget.rpwC`
  plus `SchedAct s`. If the current thread is schedulable, `end_timeslice` (including `handle_timeout`) need not keep `SchedAct`: only its
  invariants are used (`end_timeslice.rpw`), because the `reschedule_required` that follows establishes it.

Premises: those of `sched.charge_budget.rpwC`, among them [J] `RunVcpuInv`. No new one.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **`charge_budget` up to the `is_schedulable` test** (module docstring). -/
theorem sched.charge_budget.part1 (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (cto : Bool) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hcA : L.cscW s ∈ Ac) {Φ : S → A → Prop}
    (k : ∀ s3 : S, (BK s3) → DMD st H Cs 0#u64 s s3 → L.actionW s3 = L.actionW s → L.curW s3 = L.curW s →
      L.cscW s3 = L.cscW s →
      (∀ y ∈ H.tcbs, L.mem s3 (scA y) = L.mem s (scA y) ∧ L.mem s3 (stA y) = L.mem s (stA y) ∧
        L.mem s3 (inqA y) = L.mem s (inqA y)) →
      (∀ y ∈ H.tcbs, L.mem s3 (runVcpuA y) = L.mem s (runVcpuA y)) →
      (do
        let ct ← sched.cur_thread st s3
        let b1 ← sched.is_schedulable st s3 ct
        if b1
        then
          let (s4, a1) ← sched.end_timeslice st ar s3 a cto
          let s5 ← sched.reschedule_required st s4
          let s6 ← sched.set_reprogram st s5
          ok (s6, a1)
        else ok (s3, a)) ⦃ s' a' => Φ s' a' ⦄) :
    sched.charge_budget st ar s a used cto ⦃ s' a' => Φ s' a' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcS : L.cscW s ∈ H.scs := hX.2.2.cur
  have hW : RefillsWF st s (L.cscW s) (H.scBits (L.cscW s)) := hS.wf hcS hcA
  obtain ⟨hP, hz⟩ := hX.1.sc _ hcS
  unfold sched.charge_budget
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  have e1 : sc = L.cscW s := sc_post
  subst e1
  step with sched.idle_sc.spec as ⟨s1⟩
  step with sc_ne.spec as ⟨b⟩
  -- the ring and the SC's `CONSUMED` word
  refine WP.spec_bind (Pₘ := fun s2 => WritesIn st s s2 (fun b => InRing (L.cscW s) (H.scBits (L.cscW s)) b ∨
      b = core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) ∧
        RefillsWF st s2 (L.cscW s) (H.scBits (L.cscW s))) ?_ ?_
  · split
    · step with sporadic.is_round_robin.spec as ⟨b1⟩
      refine WP.spec_bind (Pₘ := fun s3 => RefillsWF st s3 (L.cscW s) (H.scBits (L.cscW s)) ∧
          WritesIn st s s3 (InRing (L.cscW s) (H.scBits (L.cscW s)))) ?_ ?_
      · split
        · step with obj.Sc.refill_head.spec as ⟨hi, hi_post⟩
          step with obj.Sc.refill_tail.spec as ⟨ti, ti_post⟩
          step with sporadic.get.spec as ⟨hh, hh_post⟩
          step with sporadic.get.spec as ⟨tt, tt_post⟩
          step as ⟨i, _⟩
          step with sporadic.put.spec as ⟨s4, s4_post⟩
          subst hi_post ti_post s4_post
          have h4 := hW.putS (r := { hh with amount := i }) hW.head_lt
          have w4 := hW.frame_putS (r := { hh with amount := i }) hW.head_lt
          obtain ⟨h8, -, -⟩ := hW.bounds
          have hfit : (L.cscW s).val + 96 + 16 * (L.rhead s (L.cscW s)).val + 16 ≤ 2 ^ 64 := by
            have := hW.bounds.2.2; have := hW.inside; have := hW.head_lt; have := hW.le_abs
            have := absMax_lt (H.scBits (L.cscW s)); obtain ⟨-, hm, -⟩ := hW.bounds; omega
          have htl : (L.rtail s (L.cscW s)).val < (L.rmax (L.putS s (L.cscW s) (L.rhead s (L.cscW s))
              { hh with amount := i }) (L.cscW s)).val := by
            rw [rmax_putS h8 hfit]; exact hW.tail_lt
          step with sporadic.put.spec as ⟨s5, s5_post⟩
          subst s5_post
          exact ⟨h4.putS htl, w4.trans1 (h4.frame_putS htl)⟩
        · exact WP.spec_mono (WP.spec_and (sporadic.budget_check.wf hA a used hW rfl)
            (sporadic.budget_check.fr hA a used hW rfl)) fun s3 hh3 => hh3
      · rintro s3 ⟨h3, w3⟩
        step with obj.Sc.consumed.spec as ⟨ci⟩
        step as ⟨total, _⟩
        step with obj.Sc.set_consumed.spec as ⟨s4, s4_post⟩
        subst s4_post
        have hal : Aligned (core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) := by
          obtain ⟨h8, -, -⟩ := sc_lo hP hz
          unfold Aligned; rw [sc_word_val hP hz (by simp [layout.sc.CONSUMED])]; simp [layout.sc.CONSUMED]; omega
        exact ⟨(w3.trans (writesIn_wr hal)).mono fun b hb => by
          rcases hb with hb | hb
          · exact Or.inl hb
          · exact Or.inr hb, h3.wr_cons⟩
    · simp only [WP.spec_ok]; exact ⟨WritesIn.refl _ _, hW⟩
  rintro s2 ⟨w2, wf2⟩
  have hS2 := SCsOK.ringc q hS hX hcS w2 wf2
  obtain ⟨h2, hB2, hX2, hSg2, ea2, ec2, ecs2, f2⟩ := ring_bx q hB hX hSg hcS w2
  have b2 : BK s2 := ⟨⟨Q, R, h2⟩, hB2, hX2, hS2, hSg2⟩
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  obtain ⟨-, h128, -⟩ := sc_lo hP hz
  have inC : InSC (L.cscW s) (H.scBits (L.cscW s)) (core.num.U64.wrapping_add (L.cscW s) layout.sc.CONSUMED) :=
    ⟨by rw [hv]; simp, by rw [hv]; simp [layout.sc.CONSUMED]; omega⟩
  have d2 : DMD st H Cs 0#u64 s s2 := DMD.ofNSc h h0 Y VR (w2.mono fun b hb => by
    rcases hb with hr | e
    · have hv80 := hr.1
      exact NScW.ofSC hcS hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
    · rw [e]
      exact NScW.ofSCo hcS hP hz (by simp [layout.sc.CONSUMED])
        ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
          by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩)
  have rv2 : ∀ y ∈ H.tcbs, L.mem s2 (runVcpuA y) = L.mem s (runVcpuA y) := fun y hy =>
    w2.mem_eq (field_aligned (K := 3672#u64) (q.tcbs y hy) (by simp) (by simp)) fun hb => by
      have hal := field_aligned (K := 3672#u64) (q.tcbs y hy) (by simp) (by simp)
      rcases hb with hr | e
      · exact out_ne_field (q.omega _ (hX.1.scW _ hcS _ hal hr.inSC)) hy (q.tcbs y hy) (K := 3672#u64) (by simp) rfl
      · exact out_ne_field (q.omega _ (hX.1.scW _ hcS _ hal (by rw [show wa y 3672#u64 = _ from e]; exact inC))) hy (q.tcbs y hy) (K := 3672#u64)
          (by simp) rfl
  -- the node's `CONSUMED`
  step with sched.set_consumed.spec as ⟨s3, s3_post⟩
  rw [show L.nodeA s2 layout.node.CONSUMED = L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED from rfl] at s3_post
  obtain ⟨h3, hB3, hX3, hSg3, ea3, ec3, ecs3, f3⟩ := node_bx (o := layout.node.CONSUMED) (v := 0#u64) h2 hB2 hX2 hSg2
    (by simp [layout.node.CONSUMED, LowFree]) (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  have hN2 := h2.nodes _ h2.cur
  have hco : (layout.node.CONSUMED).val = 40 := by simp [layout.node.CONSUMED]
  have hS3 : SCsOK st H.tcbs H.omega H.frame H.scs H.scBits Ac
      (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) := by
    obtain ⟨-, hc⟩ := objs_omega hX2.1 hS2.sub
    refine SCsOK.wr h2 hS2 hX2 (nodeAt_aligned hN2 (by rw [hco]; omega) (by rw [hco])) (fun y hy => ?_) ?_
      (fun c hc' => ?_) (fun c hc' => out_ne_node (h2.omega _ (spor_omega hX2.1 hc')) h2.cur hN2 (by rw [hco]; omega))
      (fun c hc' e => absurd e (out_ne_node (h2.omega _ (hS2.sub _ (hX2.1.repW c hc'))) h2.cur hN2 (by rw [hco]; omega)))
    · rw [scA_eq]; exact fun e => node_ne_field hN2 (by rw [hco]; omega) hy (h2.tcbs y hy) (by simp)
        (UScalar.eq_of_val_eq e)
    · intro e
      simp only [LawfulStore.nodeA] at e
      rw [nodeAt_val hN2 (by rw [hco]; omega), nodeAt_val hN2 (by simp [layout.node.CUR_SC]), hco] at e
      simp [layout.node.CUR_SC] at e
    · obtain ⟨-, -, c3, c4, c5⟩ := hc c hc'
      exact ⟨out_ne_node (h2.omega _ c3) h2.cur hN2 (by rw [hco]; omega),
        out_ne_node (h2.omega _ c4) h2.cur hN2 (by rw [hco]; omega),
        out_ne_node (h2.omega _ c5) h2.cur hN2 (by rw [hco]; omega)⟩
  have d3 : DMD st H Cs 0#u64 s2 (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) :=
    nodew_dmd b2 h0 d2.sym d2.vr h2.cur (by rw [hco]; omega) (by rw [hco]) (by rw [hco]; omega)
      (fun _ => by rw [hco]; omega)
  have rv3 : ∀ y ∈ H.tcbs, L.mem (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) (runVcpuA y) =
      L.mem s2 (runVcpuA y) := fun y hy =>
    L.mem_wr_ne (nodeAt_aligned hN2 (by rw [hco]; omega) (by rw [hco]))
      (field_aligned (K := 3672#u64) (h2.tcbs y hy) (by simp) (by simp))
      (fun e => node_ne_field hN2 (by rw [hco]; omega) hy (h2.tcbs y hy) (K := 3672#u64) (by simp)
        (UScalar.eq_of_val_eq e))
  rw [← s3_post] at h3 hB3 hX3 hSg3 ea3 ec3 ecs3 f3 hS3 d3 rv3
  exact k s3 ⟨⟨Q, R, h3⟩, hB3, hX3, hS3, hSg3⟩ (d2.trans d3) (ea3.trans ea2) (ec3.trans ec2) (ecs3.trans ecs2)
    (fun y hy => ⟨(f3 y hy).1.trans (f2 y hy).1, (f3 y hy).2.1.trans (f2 y hy).2.1, (f3 y hy).2.2.trans (f2 y hy).2.2⟩)
    (fun y hy => (rv3 y hy).trans (rv2 y hy))

set_option maxHeartbeats 8000000 in
/-- **`charge_budget` keeps `SchedAct`, with or without a timeout fault** (module docstring). -/
theorem sched.charge_budget.schedActT (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (used : U64) (cto : Bool)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt')
    (hcsc : Runnable (L.mem s (stA (L.curW s))) →
      L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : Runnable (L.mem s (stA (L.curW s))) → CanBlock st H.tcbs Ac s (L.curW s))
    (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => SchedAct st s' ⦄ := by
  have h0 := B.ly.h0
  have hcT : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  refine sched.charge_budget.part1 (Φ := fun s' _ => SchedAct st s') hA a used cto h h0 Y B.vr hcA
    fun s3 b3 d ea ec ecs f rv => ?_
  have R0 : RpW st H Cs OS ∅ ia ie Ac s s := RpW.start B Y h
  have R3 : RpW st H Cs OS ∅ ia ie Ac s s3 :=
    (R0.dmdK Pz.heap Pz.os hSA Pz.core0 hvr hks (fun k hk => by rw [h0] at hk; cases hk) d b3).1
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by rw [ec, (f _ hcT).1]
    have est : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := (f _ hcT).2.1
    have hrunS : Runnable (L.mem s (stA (L.curW s))) := by
      have e := hrun
      rw [ec, est] at e
      exact e
    have hc : CurOK st H.tcbs s3 :=
      { run := hrun, bnd := hbd, rel := hrl, rmx := hrm
        csc := by rw [ecs, esc]; exact hcsc hrunS (by rw [← esc]; exact hbd)
        act := by rw [ea, ec]; exact hna }
    have hcb := hcb hrunS
    have eq' : L.mem s3 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := (f _ hcT).2.2
    have hcb3 : CanBlock st H.tcbs Ac s3 (L.curW s3) := by
      rw [ec]
      exact
        { mem := hcb.mem, nb := by rw [est]; exact hcb.nb, nrp := by rw [est]; exact hcb.nrp
          nq := by rw [eq']; exact hcb.nq, nr := by rw [eq']; exact hcb.nr
          na := by rw [ea]; exact hcb.na, ni := by rw [d.idle]; exact hcb.ni
          ac := by rw [(f _ hcT).1]; exact hcb.ac }
    have hRV3 : RunVcpuInv st H.tcbs s3 := hRV.keep (fun y hy => (f y hy).2.1) rv
    refine WP.spec_bind (sched.end_timeslice.rpw hA a cto R3 Pz hSA hTS hks hvr hc hcb3 hRV3) ?_
    rintro ⟨s4, a1⟩ P4
    simp only [WP.uncurry'_pair] at P4
    try simp only [WP.uncurry'_pair]
    obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id P4.2.2.1
    refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s4 Q4 R4 h4 hB4 hSg4)
      (sched.reschedule_required.schedAct s4 Q4 R4 h4 hB4 hSg4)) ?_
    rintro s5 ⟨⟨⟨⟨Q5, R5, h5⟩, hB5, f5⟩, -, -, -⟩, hs5⟩
    refine WP.spec_bind (sched.set_reprogram.spec s5) fun s6 e6 => ?_
    subst e6
    refine (WP.spec_ok _).2 ?_
    exact hs5.wrReprogram h5.tcbs h5.curT (h5.nodes _ h5.cur) (h5.nodes _ h5.cur)
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    refine hs.ofKey ?_
    simp only [ActKey, Prod.mk.injEq]
    refine ⟨ea, ec, d.idle, ?_, ?_⟩
    · rw [ec]; exact (f _ hcT).2.1
    · rw [ec]; exact (f _ hcT).2.2

end Fl4ProofsA64.P1.W7.R.ST

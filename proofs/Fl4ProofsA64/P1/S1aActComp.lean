import Fl4ProofsA64.P1.S1aActPrim2
import Fl4ProofsA64.P1.S1aEntrySysYieldA

/-!
P1 (aarch64, A64-P1 Wave-25 slot 4): **`SchedAct` through `charge_budget`** (the composite step whose middle breaks the invariant and
`reschedule_required` restores it).

* **`sched.charge_budget.schedAct`** (`can_timeout_fault = false`, the `Yield` path): `SchedAct s → charge_budget ⦃ SchedAct ⦄`, with the hypotheses of
  `sched.charge_budget.dmdFld` (S1aEntrySysYieldA) plus `SchedAct s`. If the current thread is schedulable the call ends with
  `end_timeslice; reschedule_required; set_reprogram`: the invariants after `end_timeslice` (`.dmdFld`'s `BK`) feed
  `reschedule_required.schedAct` (action `1`), and `SchedAct.wrReprogram` carries it over the `REPROGRAM` write. Otherwise the call is the ring / SC `CONSUMED`
  writes and the node `CONSUMED` write only (`ring_bx`, `node_bx` keep the action, current and idle words and every thread's `STATE` / `IN_QUEUES`),
  so the key is unchanged.
* **Copied**: the first ~60 lines of the proof (the ring / `CONSUMED` walk up to `is_schedulable`) are `sched.charge_budget.dmdFld`'s, which does not expose them
  as a lemma and is frozen. Extracting that walk (`charge_budget.part1`) would remove the copy; recorded for W26.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **`charge_budget` without a timeout fault keeps `SchedAct`** (module docstring). -/
theorem sched.charge_budget.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (hcsc : Runnable (L.mem s (stA (L.curW s))) →
      L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) (hs : SchedAct st s) :
    sched.charge_budget st ar s a used false ⦃ s' _ => SchedAct st s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcS : L.cscW s ∈ H.scs := hX.2.2.cur
  have hcT0 : L.curW s ∈ H.tcbs := q.curT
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
  obtain ⟨-, h128, -⟩ := sc_lo hP hz
  have d2 : DMD st H Cs 0#u64 s s2 := DMD.ofNSc h h0 Y VR (w2.mono fun b hb => by
    rcases hb with hr | e
    · have hv80 := hr.1
      exact NScW.ofSC hcS hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
    · rw [e]
      exact NScW.ofSCo hcS hP hz (by simp [layout.sc.CONSUMED])
        ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
          by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩)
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
  rw [← s3_post] at h3 hB3 hX3 hSg3 ea3 ec3 ecs3 f3 hS3 d3
  have b3 : BK s3 := ⟨⟨Q, R, h3⟩, hB3, hX3, hS3, hSg3⟩
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have hcT : L.curW s ∈ H.tcbs := hcT0
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by
      rw [ec3, ec2, (f3 _ hcT).1, (f2 _ hcT).1]
    have est : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := (f3 _ hcT).2.1.trans (f2 _ hcT).2.1
    have hrunS : Runnable (L.mem s (stA (L.curW s))) := by
      have e := hrun
      rw [ec3, ec2, est] at e
      exact e
    have hc : CurOK st H.tcbs s3 :=
      { run := hrun, bnd := hbd, rel := hrl, rmx := hrm
        csc := by rw [ecs3, ecs2, esc]; exact hcsc hrunS (by rw [← esc]; exact hbd)
        act := by rw [ea3, ea2, ec3, ec2]; exact hna }
    refine WP.spec_bind (sched.end_timeslice.dmdFld hA a b3 h0 d3.sym d3.vr hc (F := 3328#u64) (by simp) (by simp)
      (by simp) (by simp)) ?_
    rintro ⟨s4, a1⟩ P4
    simp only [WP.uncurry'_pair] at P4
    try simp only [WP.uncurry'_pair]
    obtain ⟨d4, b4, -⟩ := P4
    obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id b4
    refine WP.spec_bind (WP.spec_and (sched.reschedule_required.sch s4 Q4 R4 h4 hB4 hSg4)
      (sched.reschedule_required.schedAct s4 Q4 R4 h4 hB4 hSg4)) ?_
    rintro s5 ⟨⟨⟨⟨Q5, R5, h5⟩, hB5, f5⟩, -, -, -⟩, hs5⟩
    refine WP.spec_bind (sched.set_reprogram.spec s5) fun s6 e6 => ?_
    subst e6
    refine (WP.spec_ok _).2 ?_
    exact hs5.wrReprogram h5.tcbs h5.curT (h5.nodes _ h5.cur) (h5.nodes _ h5.cur)
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    refine hs.ofKey ?_
    have ei3 : L.idleW s3 = L.idleW s := (d2.trans d3).idle
    simp only [ActKey, Prod.mk.injEq]
    refine ⟨ea3.trans ea2, ec3.trans ec2, ei3, ?_, ?_⟩
    · rw [ec3, ec2]; exact (f3 _ hcT0).2.1.trans (f2 _ hcT0).2.1
    · rw [ec3, ec2]; exact (f3 _ hcT0).2.2.trans (f2 _ hcT0).2.2

/-- **`handle_yield` keeps `SchedAct`** (`charge_budget false` by `.schedAct`, then the SC's `CONSUMED` write: a word of an SC, outside every TCB and node). -/
theorem syscall.handle_yield.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) (hs : SchedAct st s) :
    syscall.handle_yield st ar s a ⦃ s' _ => SchedAct st s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, -, hX, -, -⟩ := id h
  have hcS : L.cscW s ∈ H.scs := hX.2.2.cur
  obtain ⟨hP, hz⟩ := hX.1.sc _ hcS
  unfold syscall.handle_yield
  step with sched.cur_sc.spec as ⟨csc, ecsc⟩
  have e1 : csc = L.cscW s := ecsc
  subst e1
  step with obj.Sc.consumed.spec as ⟨i⟩
  step with sched.consumed.spec as ⟨i1⟩
  step as ⟨total, _⟩
  step with sporadic.head.spec as ⟨hd, ehd⟩
  refine WP.spec_bind (WP.spec_and
    (sched.charge_budget.schedAct hA a hd.amount h B.ly.h0 Y B.vr (fun _ => hcsc) hna hcA hs)
    (sched.charge_budget.dmdFld hA a hd.amount h B.ly.h0 Y B.vr (fun _ => hcsc) hna hcA (F := 3328#u64) (by simp)
      (by simp) (by simp) (by simp))) ?_
  rintro ⟨s1, a1⟩ ⟨hs1, d1, b1, -⟩
  simp only [WP.uncurry'_pair] at hs1 b1 ⊢
  step with obj.Sc.set_consumed.spec as ⟨s2, e2⟩
  subst e2
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hal : Aligned (wa (L.cscW s) layout.sc.CONSUMED) := by
    unfold Aligned; rw [hv]; simp [layout.sc.CONSUMED]; omega
  have inC : InSC (L.cscW s) (H.scBits (L.cscW s)) (wa (L.cscW s) layout.sc.CONSUMED) :=
    ⟨by rw [hv]; simp, by rw [hv]; simp [layout.sc.CONSUMED]; omega⟩
  obtain ⟨⟨Q1, R1, h1⟩, -, -, -, -⟩ := id b1
  exact hs1.wrOut h1.tcbs h1.curT (h1.nodes _ h1.cur) h1.cur (h1.omega _ (hX.1.scW _ hcS _ hal inC))

end Fl4ProofsA64.P1.W7.R.ST

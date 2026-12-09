/-
P1 (aarch64, A64-P1 Wave-22 slot 3): **`handle_yield` keeps every thread's `STATE` and `RUN_VCPU` words**, so the `Yield` entry needs no
per-run `RunVcpuInv` fact after `handle_yield`.

`handle_yield` is `charge_budget … false` between two reads and the SC's `CONSUMED` write. Without a timeout fault it writes only the refill ring and
`CONSUMED` of the current SC, node words, and the scheduler links of `append` / `postpone` / `reschedule_required`: every TCB field outside the link
offsets is kept. `VKeep` (the post of `handle_yield.sw`) keeps `RUN_VCPU` but not `STATE`.
**Duplication**: `charge_budget.noTmoFld` repeats the walk of `charge_budget.sw` (`S1aEntrySysYieldA`), because that post does not export that
`STATE` is kept; merging the two is left to rule R.
* `sched.append.fld`: the field frame of `tcbSchedAppend` (as `enqueue.fld`).
* `sched.end_timeslice.noTmoFld`, `sched.charge_budget.noTmoFld`, `syscall.handle_yield.fld`: the same frame up to `handle_yield`.
* **`sched.charge_budget.rvSt`**, **`syscall.handle_yield.rvSt`**: both are `RvSt` steps, at any state with the invariants.
* **`syscall.syscall.yield.entK'`**: `yield.entK` without the premise `handle_yield … ⦃ RunVcpuInv ⦄`, by `RunVcpuInv.rvSt` at the state's own chain
  (`fault_ip_set.chainDK`, `update_timestamp.chainDK`).
Named premises: [P] `P0.ArchTotal`; the other per-run facts of `yield.entK`, unchanged. No new [S]/[J]/[W]; no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbGen

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **`tcbSchedAppend` keeps every TCB field outside the scheduler links.** -/
theorem sched.append.fld {T Ω X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S) (t : obj.Tcb)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0)
    (hFl : F.val ≠ 3480 ∧ F.val ≠ 3488 ∧ F.val ≠ 3496 ∧ F.val ≠ 3504) (hFq : F.val ≠ 3592) :
    sched.append st s t ⦃ s' => ∀ y ∈ T, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  refine WP.spec_mono (sched.append.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur)
    ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ ht h0 hc hp)) fun s1 hh => ?_
  have hW : ∀ w ∈ t :: Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := by
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h.memT hc hp hw
  exact fun y hy => field_qfoot h.tcbs hW (h.nodes _ hc) (h.nodes _ h.cur) ht hh.1 hy hF hF8 hFl (fun _ => hFq)

set_option maxHeartbeats 8000000 in
/-- **`end_timeslice` without a timeout fault** keeps the invariants and those fields. -/
theorem sched.end_timeslice.noTmoFld (hA : P0.ArchTotal ar) {s : S} (a : A) {Q : U64 → U64 → List U64}
    {R : U64 → List U64} (q : SchedQueuesInv st H.tcbs Cs H.omega H s Q R) (hB : BoundInv st H.tcbs Ac s)
    (hX : XInv st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s) (hSg : SgOK st H.omega H.frame s)
    (hS : SCsOK st H.tcbs H.omega H.frame H.scs H.scBits Ac s) (hc : CurOK st H.tcbs s)
    {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0)
    (hFl : F.val ≠ 3480 ∧ F.val ≠ 3488 ∧ F.val ≠ 3496 ∧ F.val ≠ 3504) (hFq : F.val ≠ 3592) :
    sched.end_timeslice st ar s a false ⦃ s' _ =>
      BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
  have hcT : L.curW s ∈ H.tcbs := q.curT
  have E : (do
      let b ← sporadic.ready st s (L.cscW s)
      if b = true then do
        let b1 ← sporadic.sufficient st ar s a (L.cscW s) 0#u64
        if b1 = true then do let s1 ← sched.append st s (L.curW s); ok (s1, a)
        else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)
      else do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ =>
        ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
    obtain ⟨hSc, htc, hcore⟩ := hX.2.2.bound (L.curW s) hcT hc.bnd
    rw [← hc.csc] at hSc htc hcore
    have hco : OutsideObjs st H.tcbs Cs s (scCoreA (L.cscW s)) :=
      q.omega _ ((objs_omega hX.1 hSg.sub).2 _ hSc).2.1
    have P : (do let s1 ← sched.postpone st s (L.cscW s); ok (s1, a)) ⦃ s' _ =>
        ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ :=
      WP.spec_bind (sched.postpone.fld s _ Q R q (by rw [htc]; exact hcT) (by rw [htc]; exact hc.rel) hco hcore
        hF hF8 hFl hFq) fun s1 f1 => by simp only [WP.spec_ok, WP.uncurry'_pair]; exact f1
    have Ap : (do let s1 ← sched.append st s (L.curW s); ok (s1, a)) ⦃ s' _ =>
        ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ :=
      WP.spec_bind (sched.append.fld s _ q hcT hF hF8 hFl hFq) fun s1 f1 => by
        simp only [WP.spec_ok, WP.uncurry'_pair]; exact f1
    step with sporadic.ready.spec as ⟨b⟩
    split
    · step with sporadic.sufficient.ok (st := st) hA as ⟨b1⟩
      split
      · exact Ap
      · exact P
    · exact P
  have E' := WP.spec_and (end_suff hA s a Q R q hB hX hSg hS hc) E
  unfold sched.end_timeslice
  step with sched.cur_sc.spec as ⟨sc, sc_post⟩
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e1 : sc = L.cscW s := sc_post
  have e2 : ct = L.curW s := ct_post
  subst e1 e2
  step with sporadic.is_round_robin.spec as ⟨rr⟩
  step with obj.Tcb.state.spec
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun valid _ => ?_
  · split
    · exact P0.faults.valid_timeout_handler.p0 st s _ L.total
    · simp
  simp only [Bool.false_eq_true, if_false]
  refine WP.spec_mono E' fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact h

set_option maxHeartbeats 16000000 in
/-- **`charge_budget` without a timeout fault keeps those fields.** -/
theorem sched.charge_budget.noTmoFld (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (h : BK s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0)
    (hFl : F.val ≠ 3480 ∧ F.val ≠ 3488 ∧ F.val ≠ 3496 ∧ F.val ≠ 3504) (hFq : F.val ≠ 3592) :
    sched.charge_budget st ar s a used false ⦃ s' _ => ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcS : L.cscW s ∈ H.scs := hX.2.2.cur
  have hcT : L.curW s ∈ H.tcbs := q.curT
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
      b = wa (L.cscW s) layout.sc.CONSUMED) ∧ RefillsWF st s2 (L.cscW s) (H.scBits (L.cscW s))) ?_ ?_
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
        have hal : Aligned (wa (L.cscW s) layout.sc.CONSUMED) := by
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
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  obtain ⟨-, h128, -⟩ := sc_lo hP hz
  have inC : InSC (L.cscW s) (H.scBits (L.cscW s)) (wa (L.cscW s) layout.sc.CONSUMED) :=
    ⟨by rw [hv]; simp, by rw [hv]; simp [layout.sc.CONSUMED]; omega⟩
  have fr2 : ∀ y ∈ H.tcbs, L.mem s2 (wa y F) = L.mem s (wa y F) := fun y hy =>
    w2.mem_eq (field_aligned (q.tcbs y hy) hF hF8) fun hb => by
      have hal := field_aligned (q.tcbs y hy) hF hF8
      rcases hb with hr | e
      · exact out_ne_field (q.omega _ (hX.1.scW _ hcS _ hal hr.inSC)) hy (q.tcbs y hy) hF rfl
      · exact out_ne_field (q.omega _ (hX.1.scW _ hcS _ hal (by rw [e]; exact inC))) hy (q.tcbs y hy) hF rfl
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
  have fr3 : ∀ y ∈ H.tcbs, L.mem (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) (wa y F) =
      L.mem s (wa y F) := fun y hy =>
    (field_wr_node h2 h2.cur (by rw [hco]; omega) (by rw [hco]) hy hF hF8).trans (fr2 y hy)
  rw [← s3_post] at h3 hB3 hX3 hSg3 ea3 ec3 ecs3 f3 hS3 fr3
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by
      rw [ec3, ec2, (f3 _ hcT).1, (f2 _ hcT).1]
    have hc : CurOK st H.tcbs s3 :=
      { run := hrun, bnd := hbd, rel := hrl, rmx := hrm
        csc := by rw [ecs3, ecs2, esc]; exact hcsc (by rw [← esc]; exact hbd)
        act := by rw [ea3, ea2, ec3, ec2]; exact hna }
    refine WP.spec_bind (sched.end_timeslice.noTmoFld hA a h3 hB3 hX3 hSg3 hS3 hc hF hF8 hFl hFq) ?_
    rintro ⟨s4, a1⟩ P4
    simp only [WP.uncurry'_pair] at P4
    try simp only [WP.uncurry'_pair]
    obtain ⟨⟨⟨Q4, R4, h4⟩, hB4, -, hSg4, -⟩, fr4⟩ := P4
    refine WP.spec_bind (WP.spec_and (sched.reschedule_required.schX s4 Q4 R4 h4 hB4 hSg4)
      (sched.reschedule_required.fldX s4 Q4 R4 h4 hB4 hSg4 hF hF8 hFl hFq)) ?_
    rintro s5 ⟨⟨⟨Q5, R5, h5⟩, -⟩, fr5⟩
    refine WP.spec_bind (sched.set_reprogram.spec s5) fun s6 e6 => ?_
    subst e6
    have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    refine (WP.spec_ok _).2 ?_
    intro y hy
    exact (field_wr_node h5 h5.cur (by rw [rp]; omega) (by rw [rp]) hy hF hF8).trans
      ((fr5 y hy).trans ((fr4 y hy).trans (fr3 y hy)))
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact fr3

/-- **`charge_budget` without a timeout fault keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem sched.charge_budget.rvSt (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (h : BK s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) :
    sched.charge_budget st ar s a used false ⦃ s' _ => RvSt st H.tcbs s s' ⦄ :=
  WP.spec_mono (WP.spec_and
    (sched.charge_budget.noTmoFld hA a used h hcsc hna hcA (F := 3328#u64) (by simp) (by simp) (by simp) (by simp))
    (sched.charge_budget.noTmoFld hA a used h hcsc hna hcA (F := 3672#u64) (by simp) (by simp) (by simp) (by simp)))
    fun r f => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at f ⊢
      exact fun y hy => ⟨by rw [stA_eq]; exact f.1 y hy, f.2 y hy⟩

set_option maxHeartbeats 8000000 in
/-- **`handle_yield` keeps those fields.** -/
theorem syscall.handle_yield.fld (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0)
    (hFl : F.val ≠ 3480 ∧ F.val ≠ 3488 ∧ F.val ≠ 3496 ∧ F.val ≠ 3504) (hFq : F.val ≠ 3592) :
    syscall.handle_yield st ar s a ⦃ s' _ => ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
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
  refine WP.spec_bind (sched.charge_budget.noTmoFld hA a hd.amount h hcsc hna hcA hF hF8 hFl hFq) ?_
  rintro ⟨s1, a1⟩ fr1
  simp only [WP.uncurry'_pair] at fr1 ⊢
  step with obj.Sc.set_consumed.spec as ⟨s2, e2⟩
  subst e2
  intro y hy
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hal : Aligned (wa (L.cscW s) layout.sc.CONSUMED) := by
    unfold Aligned; rw [hv]; simp [layout.sc.CONSUMED]; omega
  have inC : InSC (L.cscW s) (H.scBits (L.cscW s)) (wa (L.cscW s) layout.sc.CONSUMED) :=
    ⟨by rw [hv]; simp, by rw [hv]; simp [layout.sc.CONSUMED]; omega⟩
  have hfa := field_aligned (q.tcbs y hy) hF hF8
  refine (L.mem_wr_ne hal hfa fun e => ?_).trans (fr1 y hy)
  have e' : wa y F = wa (L.cscW s) layout.sc.CONSUMED := (UScalar.eq_of_val_eq e).symm
  exact out_ne_field (q.omega _ (hX.1.scW _ hcS _ hfa (by rw [e']; exact inC))) hy (q.tcbs y hy) hF rfl

/-- **`handle_yield` keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem syscall.handle_yield.rvSt (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac) :
    syscall.handle_yield st ar s a ⦃ s' _ => RvSt st H.tcbs s s' ⦄ :=
  WP.spec_mono (WP.spec_and
    (syscall.handle_yield.fld hA a h hcsc hna hcA (F := 3328#u64) (by simp) (by simp) (by simp) (by simp))
    (syscall.handle_yield.fld hA a h hcsc hna hcA (F := 3672#u64) (by simp) (by simp) (by simp) (by simp)))
    fun r f => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at f ⊢
      exact fun y hy => ⟨by rw [stA_eq]; exact f.1 y hy, f.2 y hy⟩

/-- **The `Yield` arm without the per-run `RunVcpuInv` fact after `handle_yield`** (`yield.entK`, that premise derived). -/
theorem syscall.syscall.yield.entK' (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
            (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
            L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            RunVcpuInv st H.tcbs s2 ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ := by
  refine syscall.syscall.yield.entK hA a D Pz (WP.spec_mono hpre fun next hn => ?_) hU
  refine WP.spec_mono (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
  rintro s1 ⟨⟨Ub1, -, D1, -⟩, -, h1⟩
  refine WP.spec_mono h1 fun f hf => ⟨hf.1, ?_⟩
  refine WP.spec_mono (WP.spec_and (sched.update_timestamp.chainDK hA a D1) hf.2) fun r h => ?_
  obtain ⟨s2, a2⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨⟨Ub2, -, D2, -⟩, hb, Pz2, hcsc, hna, hcA, hcb, hRV⟩ := h
  refine ⟨hb, Pz2, hcsc, hna, hcA, hcb, hRV, ?_⟩
  refine WP.spec_mono (syscall.handle_yield.rvSt hA a2 D2.ch.blk hcsc hna hcA) fun r f => ?_
  obtain ⟨s3, a3⟩ := r
  simp only [WP.uncurry'_pair] at f ⊢
  exact hRV.rvSt f

end Fl4ProofsA64.P1.W7.R.ST

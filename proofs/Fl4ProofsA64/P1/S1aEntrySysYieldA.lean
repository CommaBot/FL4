/-
P1 (aarch64, A64-P1 entry composition, Wave 13 slot 1, stage 1c): **`syscall.syscall` (`fast = false`) on the `Yield` arm**, `.chain` and `.ent`.

`handle_yield` ends in the Reply-walk post `RpPost` (S1aCYield), which lacks `VKeep`, so `DelIn` cannot be rebuilt from it. Here the walk is redone with
the bundle `SW` (`RpW ∧ OSKeep ∧ VKeep`, `SW.dmd0` per `DMD` step) on the `can_timeout_fault = false` path of `charge_budget` (the one `Yield` takes, so
`end_timeslice` is its append / postpone block):
* `sched.charge_budget.part1` (W27: moved here from the W26 branch's S1aActTmo, generalised by a TCB word `F`): the walk of `charge_budget` up to the
  `is_schedulable` test for any `can_timeout_fault`, in continuation form; `charge_budget.dmdFld` is its corollary. No new premise.
* `sched.end_timeslice.dmdFld`, `sched.charge_budget.dmdFld` (S1aCBudget's `charge_budget.rpwC` body): the one walk, posting a `DMD 0` step, the
  invariants, and the frame of every TCB field outside the scheduler links (`sched.append.fld` for `tcbSchedAppend`);
* `sched.end_timeslice.sw`, `sched.charge_budget.sw` (their `SW` forms, by `SW.dmd0`), `syscall.handle_yield.sw` (S1aCYield's `handle_yield.rpw` body);
* `syscall.syscall.yield.chain` (`FAULT_IP` write, `TRAP_SYSCALLS` clear, `budget_ok.chainD`, `handle_yield.sw`, `S1aChainD.ofRpWV` with `IrqN.ofK`,
  `finish.chain`) and `.ent`.
Named premises: [P] `P0.ArchTotal`; per-run nested `⦃ ⦄` facts about the states this very run reaches (as `S1aEntrySysRecvA`); `.ent` additionally [S] the run
keeps `ksb`. No new [S] / [J] / [W]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aEntrySysRecvA
import Fl4ProofsA64.P1.S1aCYield

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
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
/-- **`end_timeslice` without a timeout fault**: a `DMD 0` step that keeps the invariants and every TCB field outside the scheduler links. -/
theorem sched.end_timeslice.dmdFld (hA : P0.ArchTotal ar) {s : S} (a : A) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hc : CurOK st H.tcbs s)
    {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0)
    (hFl : F.val ≠ 3480 ∧ F.val ≠ 3488 ∧ F.val ≠ 3496 ∧ F.val ≠ 3504) (hFq : F.val ≠ 3592) :
    sched.end_timeslice st ar s a false ⦃ s' _ => DMD st H Cs 0#u64 s s' ∧ (BK s') ∧
      ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
  obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := id h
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
  refine WP.spec_mono (WP.spec_and (end_suff.dmd hA 0#u64 a h h0 Y VR hc) E) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **`end_timeslice` without a timeout fault, from a walk-bundle state** (the append / postpone block as a `DMD 0` step). -/
theorem sched.end_timeslice.sw (hA : P0.ArchTotal ar) {s0 s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot)
    (hks : HeapKsOff H (L.ksb s0)) (hc : CurOK st H.tcbs s) :
    sched.end_timeslice st ar s a false ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s0 s' ⦄ :=
  WP.spec_mono (sched.end_timeslice.dmdFld hA a W.1.blk W.1.sys.ly.h0 W.1.sym W.1.sys.vr hc
    (F := 3328#u64) (by simp) (by simp) (by simp) (by simp)) fun r h => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact SW.dmd0 I Pz.core0 hks W h.1 h.2.1

set_option maxHeartbeats 16000000 in
/-- **`charge_budget` up to the `is_schedulable` test** (for any `can_timeout_fault`): the refill ring and the SC's `CONSUMED` word, then
the node's `CONSUMED` word, in continuation form. The rest of the program runs from a state `s3` that keeps `BlkOK`, is a `DMD 0` step from `s`,
keeps the action, current-thread and current-SC words, every thread's `SC`, `STATE`, `IN_QUEUES` word and its TCB word at `F`
(`F` below `4096`, aligned). The walk of `charge_budget.dmdFld` / S1aCBudget's `charge_budget.rpwC`; no new premise. -/
theorem sched.charge_budget.part1 (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (cto : Bool) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hcA : L.cscW s ∈ Ac)
    {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0) {Φ : S → A → Prop}
    (k : ∀ s3 : S, (BK s3) → DMD st H Cs 0#u64 s s3 → L.actionW s3 = L.actionW s → L.curW s3 = L.curW s →
      L.cscW s3 = L.cscW s →
      (∀ y ∈ H.tcbs, L.mem s3 (scA y) = L.mem s (scA y) ∧ L.mem s3 (stA y) = L.mem s (stA y) ∧
        L.mem s3 (inqA y) = L.mem s (inqA y)) →
      (∀ y ∈ H.tcbs, L.mem s3 (wa y F) = L.mem s (wa y F)) →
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
  have d3 : DMD st H Cs 0#u64 s2 (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) :=
    nodew_dmd b2 h0 d2.sym d2.vr h2.cur (by rw [hco]; omega) (by rw [hco]) (by rw [hco]; omega)
      (fun _ => by rw [hco]; omega)
  have fr3 : ∀ y ∈ H.tcbs, L.mem (L.wr s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) 0#u64) (wa y F) =
      L.mem s (wa y F) := fun y hy =>
    (field_wr_node h2 h2.cur (by rw [hco]; omega) (by rw [hco]) hy hF hF8).trans (fr2 y hy)
  rw [← s3_post] at h3 hB3 hX3 hSg3 ea3 ec3 ecs3 f3 hS3 d3 fr3
  have b3 : BK s3 := ⟨⟨Q, R, h3⟩, hB3, hX3, hS3, hSg3⟩
  exact k s3 b3 (d2.trans d3) (ea3.trans ea2) (ec3.trans ec2) (ecs3.trans ecs2)
    (fun y hy => ⟨(f3 y hy).1.trans (f2 y hy).1, (f3 y hy).2.1.trans (f2 y hy).2.1, (f3 y hy).2.2.trans (f2 y hy).2.2⟩)
    fr3

set_option maxHeartbeats 16000000 in
/-- **`charge_budget` without a timeout fault**: a `DMD 0` step that keeps the invariants and every TCB field outside the scheduler links. -/
theorem sched.charge_budget.dmdFld (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (hcsc : Runnable (L.mem s (stA (L.curW s))) →
      L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    {F : U64} (hF : F.val < 4096) (hF8 : F.val % 8 = 0)
    (hFl : F.val ≠ 3480 ∧ F.val ≠ 3488 ∧ F.val ≠ 3496 ∧ F.val ≠ 3504) (hFq : F.val ≠ 3592) :
    sched.charge_budget st ar s a used false ⦃ s' _ => DMD st H Cs 0#u64 s s' ∧ (BK s') ∧
      ∀ y ∈ H.tcbs, L.mem s' (wa y F) = L.mem s (wa y F) ⦄ := by
  have hcT0 : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  refine sched.charge_budget.part1 (F := F) hA a used false h h0 Y VR hcA hF hF8
    fun s3 b3 d3 ea ec ecs f fr3 => ?_
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, hbd, hrl, hrm⟩ := b1_post hb1
    have hcT : L.curW s ∈ H.tcbs := hcT0
    have esc : L.mem s3 (scA (L.curW s3)) = L.mem s (scA (L.curW s)) := by
      rw [ec, (f _ hcT).1]
    have est : L.mem s3 (stA (L.curW s)) = L.mem s (stA (L.curW s)) := (f _ hcT).2.1
    have hrunS : Runnable (L.mem s (stA (L.curW s))) := by
      have e := hrun
      rw [ec, est] at e
      exact e
    have hc : CurOK st H.tcbs s3 :=
      { run := hrun, bnd := hbd, rel := hrl, rmx := hrm
        csc := by rw [ecs, esc]; exact hcsc hrunS (by rw [← esc]; exact hbd)
        act := by rw [ea, ec]; exact hna }
    refine WP.spec_bind (sched.end_timeslice.dmdFld hA a b3 h0 d3.sym d3.vr hc hF hF8 hFl hFq) ?_
    rintro ⟨s4, a1⟩ P4
    simp only [WP.uncurry'_pair] at P4
    try simp only [WP.uncurry'_pair]
    obtain ⟨d4, b4, fr4⟩ := P4
    obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id b4
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.reschedule_required.sch s4 Q4 R4 h4 hB4 hSg4)
      (K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s4 h4))
      (sched.reschedule_required.fldX s4 Q4 R4 h4 hB4 hSg4 hF hF8 hFl hFq)) ?_
    rintro s5 ⟨⟨⟨p5, -, -, -⟩, f5⟩, fr5⟩
    obtain ⟨b5, -, d5⟩ := qstep 0#u64 b4 h0 d4.sym d4.vr p5 f5
    obtain ⟨⟨Q5, R5, h5⟩, hB5, hX5, hS5, hSg5⟩ := id b5
    refine WP.spec_bind (sched.set_reprogram.spec s5) fun s6 e6 => ?_
    subst e6
    have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    obtain ⟨b6, -⟩ := node_any_blk b5 h5.cur (by rw [rp]; unfold LowFree; omega) (by rw [rp]; omega) (by rw [rp]; omega)
    have d6 := nodew_dmd (p := 0#u64) (v := 1#u64) b5 h0 d5.sym d5.vr h5.cur (o := layout.node.REPROGRAM)
      (by rw [rp]; omega) (by rw [rp]) (by rw [rp]; omega) (fun _ => by rw [rp]; omega)
    refine (WP.spec_ok _).2 ⟨((d3.trans d4).trans d5).trans d6, b6, fun y hy => ?_⟩
    exact (field_wr_node h5 h5.cur (by rw [rp]; omega) (by rw [rp]) hy hF hF8).trans
      ((fr5 y hy).trans ((fr4 y hy).trans (fr3 y hy)))
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨d3, b3, fr3⟩

/-- **`charge_budget` without a timeout fault, to the walk bundle** (S1aCBudget's `charge_budget.rpwC` with `SW`). -/
theorem sched.charge_budget.sw (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (a : A) (used : U64)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hks : HeapKsOff H (L.ksb s))
    (hcsc : Runnable (L.mem s (stA (L.curW s))) →
      L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : Runnable (L.mem s (stA (L.curW s))) → CanBlock st H.tcbs Ac s (L.curW s))
    (hRV : RunVcpuInv st H.tcbs s) :
    sched.charge_budget st ar s a used false ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s s' ⦄ :=
  WP.spec_mono (sched.charge_budget.dmdFld hA a used h B.ly.h0 Y B.vr hcsc hna hcA
    (F := 3328#u64) (by simp) (by simp) (by simp) (by simp)) fun r f => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at f ⊢
    exact SW.dmd0 I Pz.core0 hks (SW.start B Y h) f.1 f.2.1

set_option maxHeartbeats 8000000 in
/-- **`Yield` to the walk bundle** (S1aCYield's `handle_yield.rpw` with `SW`). -/
theorem syscall.handle_yield.sw (hA : P0.ArchTotal ar)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (h : BK s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hks : HeapKsOff H (L.ksb s))
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : L.actionW s ≠ L.curW s) (hcA : L.cscW s ∈ Ac)
    (hcb : CanBlock st H.tcbs Ac s (L.curW s)) (hRV : RunVcpuInv st H.tcbs s) :
    syscall.handle_yield st ar s a ⦃ s' _ => SW st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have h0 := B.ly.h0
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  have hcS : L.cscW s ∈ H.scs := hX.2.2.cur
  unfold syscall.handle_yield
  step with sched.cur_sc.spec as ⟨csc, ecsc⟩
  have e1 : csc = L.cscW s := ecsc
  subst e1
  step with obj.Sc.consumed.spec as ⟨i⟩
  step with sched.consumed.spec as ⟨i1⟩
  step as ⟨total, _⟩
  step with sporadic.head.spec as ⟨hd, ehd⟩
  refine WP.spec_bind (sched.charge_budget.sw hA a hd.amount I B Y h Pz hks (fun _ => hcsc) hna hcA (fun _ => hcb) hRV) ?_
  rintro ⟨s1, a1⟩ P1
  simp only [WP.uncurry'_pair] at P1 ⊢
  step with obj.Sc.set_consumed.spec as ⟨s2, e2⟩
  subst e2
  obtain ⟨⟨Q1, R1, h1⟩, hB1, hX1, hS1, hSg1⟩ := id P1.1.blk
  have hW1 : RefillsWF st s1 (L.cscW s) (H.scBits (L.cscW s)) := hS1.wf hcS hcA
  obtain ⟨hP, hz⟩ := hX1.1.sc _ hcS
  have hal : Aligned (wa (L.cscW s) layout.sc.CONSUMED) := by
    obtain ⟨h8, -, -⟩ := sc_lo hP hz
    unfold Aligned; rw [sc_word_val hP hz (by simp [layout.sc.CONSUMED])]; simp [layout.sc.CONSUMED]; omega
  have w : WritesIn st s1 (L.wr s1 (wa (L.cscW s) layout.sc.CONSUMED) total)
      (fun b => InRing (L.cscW s) (H.scBits (L.cscW s)) b ∨ b = wa (L.cscW s) layout.sc.CONSUMED) :=
    (writesIn_wr hal).mono fun b hb => Or.inr hb
  have hS2 := SCsOK.ringc h1 hS1 hX1 hcS w hW1.wr_cons
  obtain ⟨h2, hB2, hX2, hSg2, -⟩ := ring_bx h1 hB1 hX1 hSg1 hcS w
  have b2 : BK (L.wr s1 (wa (L.cscW s) layout.sc.CONSUMED) total) := ⟨⟨Q1, R1, h2⟩, hB2, hX2, hS2, hSg2⟩
  have d2 : DMD st H Cs 0#u64 s1 (L.wr s1 (wa (L.cscW s) layout.sc.CONSUMED) total) :=
    scw_dmd P1.1.blk h0 P1.1.sym P1.1.sys.vr hcS (by simp [layout.sc.CONSUMED]) (by simp [layout.sc.CONSUMED])
      ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
        by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩
  exact SW.dmd0 I Pz.core0 hks P1 d2 b2

set_option maxHeartbeats 16000000 in
/-- **`syscall` (`fast = false`) on the `Yield` arm maps a chain state with `DelIn` to a chain state** (module docstring; premises as
`syscall.syscall.recv.chain`, here at the state after `update_timestamp` the facts `handle_yield.sw` reads and `handle_yield` keeps `RunVcpuInv`). -/
theorem syscall.syscall.yield.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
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
            RunVcpuInv st H.tcbs s2 ∧
            syscall.handle_yield st ar s2 a2 ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  have hmm : ¬ fl4_abi.syscall.SysYield < fl4_abi.syscall.SYSCALL_MIN ∧
      ¬ fl4_abi.syscall.SysYield > fl4_abi.syscall.SYSCALL_MAX := by
    simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainD _ D Pz hn) ?_
  rintro s1 ⟨Ub1, hs1, D1, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  refine WP.spec_bind (syscall.budget_ok.chainD hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, Ub2, hs2, D2, Pz2, hcsc, hna, hcA, hcb, hRV, hhi⟩
  subst hb
  have hd : syscall.dispatch_syscall st ar s2 a2 fl4_abi.syscall.SysYield ⦃ s3 a3 => ∃ Ac3, ∃ Ub3, Ub3 ⊆ Ub2 ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
    unfold syscall.dispatch_syscall
    step with sched.cur_thread.spec as ⟨t2, e2⟩
    step with obj.Tcb.reg.spec as ⟨cptr⟩
    step with obj.Tcb.reg.spec as ⟨reply⟩
    have key : syscall.handle_yield st ar s2 a2 ⦃ s3 a3 => ∃ Ac3, ∃ Ub3, Ub3 ⊆ Ub2 ∧
        S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac3 K Ty s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ :=
      WP.spec_mono (WP.spec_and (syscall.handle_yield.sw hA a2 D2.I D2.ch.sys D2.ch.sym D2.ch.blk Pz2 D2.ch.hks
        hcsc hna hcA hcb hRV) hhi) fun r h => by
        obtain ⟨s3, a3⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        obtain ⟨W, hR⟩ := h
        obtain ⟨Ub3, hs3, D3⟩ := S1aChainD.ofRpWV D2 (SW.toV W) (IrqN.ofK D2.I rfl W.1.ksb D2.I.irq W.2.1)
        exact ⟨Ac, Ub3, hs3, D3, hR⟩
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
      fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysYield]
    exact key
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd ?_
  rintro ⟨s3, a3⟩ ⟨Ac3, Ub3, hs3, D3, hRV3⟩
  refine WP.spec_bind (syscall.finish.chainKD hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c, -⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c⟩

set_option maxHeartbeats 16000000 in
/-- **`syscall` (`fast = false`) on the `Yield` arm maps a chain state with `DelIn` to a chain state** (the corollary of `yield.chainD`). -/
theorem syscall.syscall.yield.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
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
            RunVcpuInv st H.tcbs s2 ∧
            syscall.handle_yield st ar s2 a2 ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
  WP.spec_mono (syscall.syscall.yield.chainD hA a D Pz hpre) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', hs, c⟩ := h
    exact ⟨Ac', Ub', hs, c.ch⟩

set_option maxHeartbeats 16000000 in
/-- **The `Yield`-arm `syscall`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on `syscall.syscall.yield.chain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.yield.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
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
            RunVcpuInv st H.tcbs s2 ∧
            syscall.handle_yield st ar s2 a2 ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.yield.chain hA a D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST

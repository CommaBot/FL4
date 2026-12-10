import Fl4ProofsA64.P1.S1aActSw2
import Fl4ProofsA64.P1.S1aActPrim

/-!
P1 (aarch64, A64-P1 Wave-26 slot 1): **`SchedAct` through `sched::schedule`** (first block of the `Yield` vertical slice; the architecture is the
parallel predicate: `SchedAct` is carried beside `BoundInv`, never inside it, so mid-step states may break it).

* **`sched.schedule.schedAct`**: `schedule` leaves `SchedAct`. The three ways `schedule` picks a new current thread (`S1aActSw`, `S1aActSw2`)
  leave `CurFacts` from the queue invariant alone; the resume branch keeps the entry `SchedAct` over `awaken`. After the branch the tail
  (`set_action 0`, `switch_sched_context`, `set_next_interrupt`, `node_set REPROGRAM`, `send_pending`) writes only free words:
  `CurFacts.free` per step.

**Premise `hawk` [S]**: `SchedAct s → awaken ⦃ SchedAct ⦄` for this very `s` (Slot 4's `sched.awaken.schedAct`, which in turn carries the
named `hSig` [S] "`send_signal` keeps `SchedAct`", removed in W27). Instantiated at integration.

**Copied (one-time exemption, Architect)**: about 110 lines re-walk `schedule.inv`'s action dispatch and its tail-hypothesis construction
(`hcq`/`htin` etc.; `sched.schedule.inv` in `QueueSchedule`, frozen, exposes neither), the tail reduced to its footprints (no `XInv`/`SCsOK` upkeep).
W27 replaces this after `schedule.inv` is split.

**[S] `hawk`**: the premise `SchedAct s → awaken ⦃SchedAct⦄` is instantiated by Slot 4's `sched.awaken.schedAct`, which still carries `hSig` [S]
("`send_signal` keeps `SchedAct`"); W27 removes it through the Rule-R split of `send_signal`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

set_option hygiene false in
local macro "pickCF" : tactic =>
  `(tactic| (obtain ⟨s', a'⟩ := r; simp only [WP.uncurry'_pair] at hr; exact ⟨hr.1.1, hr.1.2.1, hr.1.2.2, hr.2.2⟩))

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {A : Type _} {ar : machine.Arch A}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **`schedule` leaves `SchedAct`** (module docstring); `hawk` is the `[S]` premise. -/
theorem sched.schedule.schedAct (hA : P0.ArchTotal ar) (s : S) (a : A)
    (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hS : SCsOK st T Ω Sg Scs Z Ac s)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hfire : timer.fire st ar s a ⦃ s1 _ => Good st T Cs Ω H Sg Rp Scs Nt Z Ac s1 ⦄)
    (hsa : SchedAct st s) (hawk : SchedAct st s → sched.awaken st ar s a ⦃ s' _ => SchedAct st s' ⦄) :
    sched.schedule st ar s a ⦃ s' _ => SchedAct st s' ⦄ := by
  have hgood : sched.awaken st ar s a ⦃ r => Good st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ⦄ := by
    unfold sched.awaken
    refine WP.spec_bind hfire ?_
    rintro ⟨s1, a1⟩ ⟨⟨Q1, R1, h1⟩, hB1, hS1, hX1⟩
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (sched.awaken_loop.sch s1 _ Q1 R1 h1 hB1 hS1.sg) ?_
    rintro s2 ⟨P2, -⟩
    exact (WP.spec_ok _).2 (P2.good hS1 hX1)
  unfold sched.schedule
  refine WP.spec_bind (Pₘ := fun r => Good st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ SchedAct st r.1)
    (WP.spec_and hgood (hawk hsa)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨⟨Q1, R1, h1⟩, hB1, hS1, hX1⟩, hsa1⟩
  unfold sched.check_domain_time sched.is_cur_domain_expired
  simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  have hnd : ¬ ((1#u64) > (1#u64)) := by simp
  simp only [hnd, ↓reduceIte, bind_ok, Bool.false_eq_true]
  step with sched.action.spec as ⟨act, act_post⟩
  refine WP.spec_bind (Pₘ := fun r => (Good st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ L.mem r.1 (scA (L.curW r.1)) ≠ 0#u64 ∧
      L.mem r.1 (scA (L.curW r.1)) ∈ Ac) ∧ CurFacts st r.1) ?_ ?_
  · split
    · rename_i hnr
      step with sched.cur_thread.spec as ⟨ct, ct_post⟩
      have hctT : ct ∈ T := by rw [ct_post]; exact h1.curT
      step with sched.is_schedulable.spec' as ⟨wr, wr_post⟩
      refine WP.spec_bind (Pₘ := fun s4 => Post st T Cs Ω H Sg Ac s1 s4 ∧ L.actionW s4 = L.actionW s1) ?_ ?_
      · split
        · exact WP.spec_mono (sched.enqueue.sch s1 ct Q1 R1 h1 hB1 hS1.sg hctT (fun _ => (wr_post ‹_›).2.2.1)
            (fun _ => (wr_post ‹_›).1) (fun _ => (wr_post ‹_›).2.1)
            (fun _ => (hS1.act _ (hX1.2.2.bound _ hctT (wr_post ‹_›).2.1).1).2 (wr_post ‹_›).2.2.2))
            fun s4 h4 => ⟨h4.1, h4.2.1⟩
        · exact (WP.spec_ok _).2 ⟨⟨⟨Q1, R1, h1⟩, hB1, Fr.refl _ _⟩, rfl⟩
      rintro s4 ⟨⟨⟨Q4, R4, h4⟩, hB4, f4⟩, ea4⟩
      have hS4 := hS1.fr f4
      have hX4 := hX1.fr f4
      have hact4 : L.actionW s4 = act := ea4.trans act_post.symm
      split
      · exact WP.spec_mono (WP.spec_and (sched.schedule_choose_new_thread.sch hA s4 a1 Q4 R4 h4 hB4 hS4 hX4)
          (sched.schedule_choose_new_thread.curFacts hA s4 a1 Q4 R4 h4 hB4 hS4)) fun r hr => by pickCF
      rename_i hnc
      have hT : act ∈ T := by
        rcases h4.action with e | e | e
        · exfalso; rw [hact4] at e; rw [e, resume_val] at hnr; simp at hnr
        · exfalso; rw [hact4] at e; rw [e, choose_val] at hnc; simp at hnc
        · rw [hact4] at e; exact e
      have hbd : L.mem s4 (scA act) ≠ 0#u64 := by have := hB4.act (hact4 ▸ hT); rw [hact4] at this; exact this
      have hta : L.mem s4 (scA act) ∈ Ac := by have := hB4.actA (hact4 ▸ hT); rwa [hact4] at this
      have hok := h4.actOK (hact4 ▸ hT)
      rw [hact4] at hok
      have L1 := WP.spec_and (cand_choose hA s4 a1 act Q4 R4 h4 hB4 hS4 hX4 hact4 hT true)
        (cand_choose.curFacts hA s4 a1 act Q4 R4 h4 hB4 hS4 hact4 hT true)
      have L3 := WP.spec_and (cand_choose hA s4 a1 act Q4 R4 h4 hB4 hS4 hX4 hact4 hT false)
        (cand_choose.curFacts hA s4 a1 act Q4 R4 h4 hB4 hS4 hact4 hT false)
      simp only [↓reduceIte, Bool.false_eq_true] at L1 L3
      have L2 : sched.switch_to_thread st ar s4 a1 act ⦃ s' _ => Good st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
          L.mem s' (scA (L.curW s')) ≠ 0#u64 ∧ L.mem s' (scA (L.curW s')) ∈ Ac ⦄ :=
        WP.spec_mono (sched.switch_to_thread.sch hA s4 a1 act Q4 R4 h4 hB4 hS4.sg hT hbd hta) fun r hr => by
          obtain ⟨s', a'⟩ := r
          exact ⟨hr.1.good hS4 hX4, by rw [hr.2.1, hr.1.fr.sc act hT]; exact hbd, by
            rw [hr.2.1, hr.1.fr.sc act hT]; exact hta⟩
      have L2b := WP.spec_and L2
        (sched.switch_to_thread.curFactsAct hA s4 a1 act Q4 R4 h4 hB4 hS4.sg hT hok.1 hok.2 hbd hta)
      step with sched.cur_thread.spec as ⟨ct1, _⟩
      step with sched.idle_thread.spec' as ⟨t, _⟩
      step with tcb_eq.spec as ⟨b⟩
      refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun fastfail _ => ?_
      · split
        · simp
        · step with obj.Tcb.prio.spec as ⟨i, _⟩
          step with obj.Tcb.prio.spec as ⟨i1, _⟩
          split <;> simp
      split
      · step with sched.cur_domain.spec' as ⟨i⟩
        step with obj.Tcb.prio.spec as ⟨i1, _⟩
        step with sched.is_highest_prio.ok s4 Q4 R4 h4 as ⟨b1⟩
        split
        · split
          · step with obj.Tcb.prio.spec as ⟨i2, _⟩
            split
            · exact WP.spec_mono L1 fun r hr => by pickCF
            · exact WP.spec_mono L2b fun r hr => by pickCF
          · exact WP.spec_mono L2b fun r hr => by pickCF
        · exact WP.spec_mono L3 fun r hr => by pickCF
      · split
        · step with obj.Tcb.prio.spec as ⟨i, _⟩
          step with obj.Tcb.prio.spec as ⟨i1, _⟩
          split
          · exact WP.spec_mono L1 fun r hr => by pickCF
          · exact WP.spec_mono L2b fun r hr => by pickCF
        · exact WP.spec_mono L2b fun r hr => by pickCF
    · rename_i hr0
      have e0 : L.actionW s1 = 0#u64 := by
        rw [← act_post]; rw [resume_val] at hr0
        apply UScalar.eq_of_val_eq; simpa using hr0
      exact (WP.spec_ok _).2 ⟨⟨⟨⟨Q1, R1, h1⟩, hB1, hS1, hX1⟩, hB1.resume e0, hB1.curA h1.curT e0⟩,
        fun hne => hsa1 e0 hne⟩
  rintro ⟨s3, a2⟩ ⟨⟨⟨⟨Q3, R3, h3⟩, hB3, hS3, hX3⟩, hcb⟩, cf3⟩
  try simp only [WP.uncurry'_pair]
  rw [resume_val]
  refine WP.spec_bind (WP.spec_and (sched.set_action.sch s3 0#u64 Q3 R3 h3 hB3 hS3.sg (Or.inl rfl)
    (fun hT => absurd hT (notT_small h3.tcbs (by simp))) (fun hT => absurd hT (notT_small h3.tcbs (by simp)))
    (fun _ => hcb) (fun hT => absurd hT (notT_small h3.tcbs (by simp))))
    (sched.set_action.curFacts s3 0#u64 h3 cf3)) ?_
  rintro s4 ⟨⟨P4, ea4, -, -⟩, cf4, -⟩
  obtain ⟨⟨Q4, R4, h4⟩, hB4, hS4, hX4⟩ := P4.good hS3 hX3
  have hcT := h4.curT
  have hb4 : L.mem s4 (scA (L.curW s4)) ≠ 0#u64 := hB4.resume ea4
  have hO4 := hX4.1
  have hsub4 := hS4.sub
  have hts : L.mem s4 (scA (L.curW s4)) ∈ Scs := (hX4.2.2.bound _ hcT hb4).1
  have hcs : L.cscW s4 ∈ Scs := hX4.2.2.cur
  have hcq : SCq st s4 Ω (L.cscW s4) (Z (L.cscW s4)) := by
    obtain ⟨hP, hz⟩ := hO4.sc _ hcs
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
    have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    obtain ⟨a1, a2, a3⟩ := maxA_facts hO4 hcs
    exact ⟨(hS4.all _ hcs).1, fun b hb hi => hsub4 _ ((hS4.all _ hcs).2.2 b hb hi),
      ⟨⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩, by unfold Aligned; rw [hv, hcv]; omega⟩, ⟨a2, a3⟩, a1⟩
  have htin : SCin st s4 Ω (L.mem s4 (scA (L.curW s4))) (Z (L.mem s4 (scA (L.curW s4)))) :=
    (hS4.scin hts (hB4.curA hcT ea4)).mono hsub4
  refine WP.spec_bind (sched.switch_sched_context.free hA s4 a2 (zt := Z (L.mem s4 (scA (L.curW s4))))
    (zc := Z (L.cscW s4)) h4.cur (h4.nodes _ h4.cur) h4.omega hcq
    (fun hne => ⟨htin, hS4.disj _ hcT hb4 hne⟩)) ?_
  rintro ⟨s5, a3⟩ w5
  simp only [WP.uncurry'_pair] at w5 ⊢
  obtain ⟨h5, hB5⟩ := free_step h4 hB4 w5
  have cf5 := (CurFacts.free h4 w5 cf4).1
  step with LawfulStore.cur_cpu_spec as ⟨c, c_post⟩
  step with obj.node_get.spec as ⟨i, _⟩
  refine WP.spec_bind (Pₘ := fun r => SchedQueuesInv st T Cs Ω H r.1 Q4 R4 ∧ BoundInv st T Ac r.1 ∧
      CurFacts st r.1) ?_ ?_
  · split
    · refine WP.spec_bind (sched.set_next_interrupt.free (Ω := Ω) hA s5 a3 h5.cur (h5.nodes _ h5.cur)) ?_
      rintro ⟨s7, a5⟩ w7
      simp only [WP.uncurry'_pair] at w7 ⊢
      step with obj.node_set.spec as ⟨s8, s8_post⟩
      try simp only [WP.spec_ok]
      have w8 : WritesIn st s5 s8 (L.Free s5 Ω Cs) := by
        rw [s8_post, c_post]
        exact w7.free_trans (free_node_write w7.1 h5.cur (h5.nodes _ h5.cur)
          (by simp [layout.node.REPROGRAM, LowFree]))
      exact ⟨(free_step h5 hB5 w8).1, (free_step h5 hB5 w8).2, (CurFacts.free h5 w8 cf5).1⟩
    · exact (WP.spec_ok _).2 ⟨h5, hB5, cf5⟩
  rintro ⟨s6, a4⟩ ⟨h6, hB6, cf6⟩
  try simp only [WP.uncurry'_pair]
  try dsimp only at h6 hB6 cf6
  refine WP.spec_mono (smp.send_pending.two hA s6 a4 (h6.nodes _ h6.cur)) fun r w' => ?_
  obtain ⟨s', a'⟩ := r
  rcases w' with e | ⟨s1, w1, w2⟩
  · subst e; exact SchedAct.ofFacts cf6
  have wf1 : WritesIn st s6 s1 (L.Free s6 Ω Cs) :=
    w1.mono fun b hb => hb ▸ free_cur_node h6.cur (by simp [layout.node.IPI_PENDING, LowFree])
  obtain ⟨h1', hB1'⟩ := free_step h6 hB6 wf1
  have wf2 : WritesIn st s1 s' (L.Free s1 Ω Cs) :=
    w2.mono fun b hb => hb ▸ free_cur_node h1'.cur (by simp [layout.node.IPI_PENDING_HI, LowFree])
  exact SchedAct.ofFacts (CurFacts.free h1' wf2 (CurFacts.free h6 wf1 cf6).1).1

end

end Fl4ProofsA64.P1

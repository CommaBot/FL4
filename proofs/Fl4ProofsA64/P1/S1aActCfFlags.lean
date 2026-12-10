import Fl4ProofsA64.P1.S1aActCfPrim
import Fl4ProofsA64.P1.S1aActSig
import Fl4ProofsA64.P1.S1aActPrim
import Fl4ProofsA64.P1.S1aActPrim2

/-!
P1 (aarch64, W36 slot 4): **`schedcontext.configure_flags` keeps `SchedAct`** (the exit state of `SchedControl_ConfigureFlags`).

The walk is `configure_flags.blkV`'s (QueueScBindV) with `SchedAct` carried next to `BlkOK`:

* **first block** (stall, `release_remove`, `dequeue`, `commit_time`): `cfA'` keeps the action, current and idle words, every `STATE`
  word and every `IN_QUEUES` word but the thread's, and clears the thread's `QUEUED` / `RELEASE` bits; so `SchedAct` holds after it
  for the thread being the current one (its flags are clear) and for any other.
* **refills, `set_cpu`, `set_badge`, `set_sporadic`**: writes of SC words (`SchedAct.scW`, `SchedAct.scWr`): none is one of the five
  `ActKey` words (a node word or a TCB word of the current thread), as an SC word is outside every TCB and node.
* **the thread's tail (`cfDS`)**: `migrate_tcb` (`smp.migrate_tcb.actKey`) keeps `ActKey`; `resume` keeps `SchedAct` for a thread other
  than the current one (`resume.schedAct`; for the current one the bound thread may be postponed: not kept at the resume action);
  `possible_switch_to` (thread other than the current one), `enqueue`, `set_reprogram_on` and `remote_reschedule` keep it; the closing
  `if thread == cur_thread { reschedule_required }` absorbs the case of the thread being the current one (action `1`).

Named premises: none new; the hypotheses are those of `configure_flags.blkV` / `cfDV` plus `SchedAct`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {P3Ok : S → Prop}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {s : S}

/-- **A write inside an SC's words keeps `SchedAct`**: an SC word is no `ActKey` word. -/
theorem SchedAct.scW {s s' : S} {c : U64} {B : U64 → Prop} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hc : c ∈ Scs)
    (w : WritesIn st s s' B) (hB : ∀ b, B b → InSC c (Z c) b) (hs : SchedAct st s) : SchedAct st s' := by
  have q := h.1.choose_spec.choose_spec
  have hO : ∀ b, B b → Aligned b → OutsideObjs st T Cs s b := fun b hb ha =>
    q.omega _ (h.2.2.1.1.scW c hc b ha (hB b hb))
  have hcT : L.curW s ∈ T := q.curT
  have hcta := q.tcbs _ hcT
  have hN := q.nodes _ q.cur
  have nn : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → ¬ B (L.nodeAt s (L.cpu s) o) := fun o ho h8 hb => by
    have ho' := hO _ hb (nodeAt_aligned hN ho h8)
    have hv := nodeAt_val hN ho
    rcases ho'.2.2 _ q.cur with h | h <;> omega
  have nf : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → ¬ B (core.num.U64.wrapping_add (L.curW s) K) := fun K hK h8 hb =>
    out_ne_field (hO _ hb (field_aligned hcta hK h8)) hcT hcta hK rfl
  refine hs.of_writesIn w (nodeAt_aligned hN (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))
    (nn _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))
    (nodeAt_aligned hN (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))
    (nn _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))
    (nodeAt_aligned hN (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]))
    (nn _ (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])) ?_ ?_ ?_ ?_
  · rw [stA_eq]; exact field_aligned hcta (by simp) (by simp)
  · rw [stA_eq]; exact nf _ (by simp) (by simp)
  · rw [inqA_eq]; exact field_aligned hcta (by simp) (by simp)
  · rw [inqA_eq]; exact nf _ (by simp) (by simp)

/-- **A write of one of an SC's `CORE` / `BADGE` / `SPORADIC` words keeps `SchedAct`.** -/
theorem SchedAct.scWr {s : S} {c a v : U64} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hc : c ∈ Scs)
    (ha : a.val = c.val + 16 ∨ a.val = c.val + 48 ∨ a.val = c.val + 64) (hs : SchedAct st s) :
    SchedAct st (L.wr s a v) := by
  obtain ⟨hP, hz⟩ := h.2.2.1.1.sc c hc
  obtain ⟨h8, h128, hfit⟩ := sc_lo hP hz
  have hal : Aligned a := by unfold Aligned; omega
  exact SchedAct.scW h hc (writesIn_wr hal) (fun b hb => by
    subst hb; exact ⟨by omega, by omega⟩) hs

/-- `NodeK` (a node-word-only step) keeps `SchedAct`. -/
theorem NodeK.schedAct {s s' : S} (k : NodeK st T s s') (hcT : L.curW s ∈ T) (hs : SchedAct st s) : SchedAct st s' :=
  hs.keep' (Or.inl k.1) k.2.1 k.2.2.2.1
    (by rw [stA_eq]; exact k.2.2.2.2 _ hcT 3328#u64 (by simp) (by simp))
    (by rw [inqA_eq]; exact k.2.2.2.2 _ hcT 3592#u64 (by simp) (by simp))

set_option maxHeartbeats 8000000 in
/-- **`configure_flags`' last block keeps `BlkOK` and `SchedAct`** (`cfDV` with `SchedAct` carried; `hs` at the state before the
migration). For the thread being the current one the closing `reschedule_required` runs and sets the action to `1`. -/
theorem cfDS {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s3 : S) (a1 : A) (i target cpu : U64)
    (h : BlkOKW st T Cs Ω H Sg Rp Scs Nt Z Ac ∅ i s3) (hi : i ∈ T)
    (htq : (L.mem s3 (inqA i) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s3 (inqA i) &&& sched.Q_RELEASE) = 0#u64)
    (hsc : L.mem s3 (scA i) = target) (ht0 : target ≠ 0#u64) (htS : target ∈ Scs) (htA : target ∈ Ac)
    (hcpu : cpu ∈ Cs) (hna : ∀ y ∈ T, L.actionW s3 ≠ y) (hco3 : L.mem s3 (scCoreA target) = cpu)
    (hpo : L.mem s3 (runVcpuA i) ≠ 0#u64 → VcWords Ω Sg (L.mem s3 (runVcpuA i))) (hs : SchedAct st s3) :
    (do
  let (s5, a3) ←
    smp.migrate_tcb st ar s3 a1 i cpu
  let (s6, a4) ←
    schedcontext.resume st ar s5 a3 target
  let i1 ← st.cur_cpu s6
  let (s7, a5) ←
    if cpu = i1
    then
      do
      let b1 ← sched.is_runnable st s6 i
      let t ←
        if b1
        then
          do
          let t1 ← sched.cur_thread st s6
          let b2 ←
            core.cmp.PartialEq.ne.trait_default
              obj.Tcb.Insts.CoreCmpPartialEqTcb i t1
          if b2
          then sched.possible_switch_to st s6 i
          else ok s6
        else ok s6
      ok (t, a4)
    else
      do
      let b1 ← sched.is_schedulable st s6 i
      if b1
      then
        let s8 ← sched.enqueue st s6 i
        smp.remote_reschedule st ar s8 a4 cpu
      else
        let s8 ← sched.set_reprogram_on st s6 cpu
        smp.remote_reschedule st ar s8 a4 cpu
  let t ← sched.cur_thread st s7
  let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq i t
  let t1 ←
    if b1
    then sched.reschedule_required st s7
    else ok s7
  ok (t1, a5)) ⦃ r => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ SchedAct st r.1 ∧
      (∀ y ∈ T, L.mem r.1 (stA y) = L.mem s3 (stA y)) ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have hDz : DbgTz st T Cs s3 := ⟨hX.1.2.2.tm.dn, hX.1.2.2.tm.dp, hX.1.2.2.tm.dh⟩
  have hcT : L.curW s3 ∈ T := h0.curT
  have hc3 : L.mem s3 (affA i) ∈ Cs := h0.aff i hi
  refine WP.spec_bind (WP.spec_and (migrate_tail_fV hA s3 a1 target i cpu Q R h0 hB hX hS hSg hi htq htr hcpu htS
    (fun _ => by rw [hsc]; exact hco3) hpo)
    (smp.migrate_tcb.actKey hA s3 a1 i cpu h0.tcbs h0.nodes hDz hc3 hcpu hi h0.omega hpo h0.cur hcT)) ?_
  rintro ⟨s5, a3⟩ ⟨hh, hk⟩
  simp only [WP.uncurry'_pair] at hh hk ⊢
  obtain ⟨⟨⟨Q5, R5, h5⟩, hB5, hX5, hS5, hSg5⟩, hst5, -, -, ⟨sc5, -, ea5⟩⟩ := hh
  have hk' := hk
  simp only [ActKey, Prod.mk.injEq] at hk'
  have ec5 : L.curW s5 = L.curW s3 := hk'.2.1
  have hs5 : L.curW s3 ≠ i → SchedAct st s5 := fun _ => hs.ofKey hk
  have sc5' : L.mem s5 (scA i) = target := sc5.trans hsc
  have tc5 : L.mem s5 (scTcbA target) = i := by
    have := (hX5.2.2.bound i hi (by rw [sc5']; exact ht0)).2.1; rwa [sc5'] at this
  have hsc5 : target ≠ 0#u64 → L.mem s5 (scTcbA target) ≠ 0#u64 →
      L.mem s5 (scTcbA target) ∈ T ∧ OutsideObjs st T Cs s5 (scCoreA target) ∧ L.mem s5 (scCoreA target) ∈ Cs ∧
        L.actionW s5 ≠ L.mem s5 (scTcbA target) := fun _ _ => by
    rw [tc5]
    exact ⟨hi, h5.omega _ ((objs_omega hX5.1 hSg5.sub).2 target htS).2.1, hX5.2.2.core target htS,
      by rw [ea5]; exact hna i hi⟩
  -- `resume`: keeps `SchedAct` for a thread other than the current one
  have hres : schedcontext.resume st ar s5 a3 target ⦃ s6 _ => (∃ Q' R', SchedQueuesInv st T Cs Ω H s6 Q' R' ∧
      BoundInv st T Ac s6 ∧ XInv st T Cs Ω Sg Rp Scs Nt Z s6 ∧ SgOK st Ω Sg s6 ∧ Fr st T Sg s5 s6 ∧
      L.actionW s6 = L.actionW s5 ∧ L.curW s6 = L.curW s5 ∧
      ∀ y ∈ T, y ≠ L.mem s5 (scTcbA target) → L.mem s6 (inqA y) = L.mem s5 (inqA y)) ∧
      (L.curW s3 ≠ i → SchedAct st s6) ⦄ := by
    have hA5 := schedcontext.resume.allF hA s5 a3 target Q5 R5 h5 hB5 hX5 hSg5 hS5 hsc5
    by_cases hci : L.curW s3 = i
    · exact WP.spec_mono hA5 fun r hr => ⟨hr, fun hne => absurd hci hne⟩
    · refine WP.spec_mono (WP.spec_and hA5 (schedcontext.resume.schedAct hA s5 a3 target Q5 R5 h5 hSg5 hsc5 (hs5 hci)
        (fun _ => by rw [ec5, tc5]; exact hci))) fun r hr => ⟨hr.1, fun _ => hr.2⟩
  refine WP.spec_bind hres ?_
  rintro ⟨s6, a4⟩ ⟨⟨Q6, R6, h6, hB6, hX6, hSg6, f6, ea6, ec6, -⟩, hs6⟩
  try simp only [WP.uncurry'_pair] at hs6 ⊢
  have hS6 := hS5.fr f6
  have hst6 : ∀ y ∈ T, L.mem s6 (stA y) = L.mem s3 (stA y) := fun y hy => (f6.st y hy).trans (hst5 y hy)
  have ec6' : L.curW s6 = L.curW s3 := ec6.trans ec5
  have sc6 : L.mem s6 (scA i) = target := (f6.sc i hi).trans sc5'
  have hb6 : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s6 := ⟨⟨Q6, R6, h6⟩, hB6, hX6, hS6, hSg6⟩
  have hcT6 : L.curW s6 ∈ T := h6.curT
  step with LawfulStore.cur_cpu_spec as ⟨i1, ei1⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ L.curW r.1 = L.curW s3 ∧
    (L.curW s3 ≠ i → SchedAct st r.1) ∧ (∀ y ∈ T, L.mem r.1 (stA y) = L.mem s3 (stA y))) ?_ ?_
  · split
    · step with sched.is_runnable.spec' as ⟨b1, hb1⟩
      refine WP.spec_bind (Pₘ := fun t => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac t ∧ L.curW t = L.curW s3 ∧
        (L.curW s3 ≠ i → SchedAct st t) ∧ (∀ y ∈ T, L.mem t (stA y) = L.mem s3 (stA y))) ?_ fun t ht => (WP.spec_ok _).2 ht
      split
      · rename_i hb1t
        step with sched.cur_thread.spec as ⟨t1, e1⟩
        step with tcb_ne.blk as ⟨b2, e2⟩
        split
        · rename_i hb2
          have hne : L.curW s3 ≠ i := fun e => (e2.1 hb2) (e.symm.trans (ec6'.symm.trans e1.symm))
          exact WP.spec_mono (WP.spec_and (sched.possible_switch_to.sch s6 i Q6 R6 h6 hB6 hSg6 hi (hb1 hb1t)
            (fun _ => by rw [sc6]; exact htA))
            (sched.possible_switch_to.schedAct s6 i Q6 R6 h6 hB6 hSg6 hi (hb1 hb1t) (fun _ => by rw [sc6]; exact htA)
              (hs6 hne) (by rw [ec6']; exact hne)))
            fun s7 ⟨⟨⟨⟨Q7, R7, h7⟩, hB7, f7⟩, ec7, kp7⟩, hs7⟩ =>
              ⟨⟨⟨Q7, R7, h7⟩, hB7, hX6.fr f7, hS6.fr f7, hSg6.fr f7⟩, ec7.trans ec6', fun _ => hs7,
                fun y hy => (kp7.1 y hy).trans (hst6 y hy)⟩
        · exact (WP.spec_ok _).2 ⟨hb6, ec6', hs6, hst6⟩
      · exact (WP.spec_ok _).2 ⟨hb6, ec6', hs6, hst6⟩
    · step with sched.is_schedulable.spec' as ⟨b1, eb1⟩
      split
      · rename_i hb1
        obtain ⟨hrun, hbd, hrl, hrm⟩ := eb1 hb1
        have hA6 : L.mem s6 (scA i) ∈ Ac := (hS6.act _ (hX6.2.2.bound i hi hbd).1).2 hrm
        have hE : sched.enqueue st s6 i ⦃ s8 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s8 ∧ L.curW s8 = L.curW s3 ∧
            (L.curW s3 ≠ i → SchedAct st s8) ∧ (∀ y ∈ T, L.mem s8 (stA y) = L.mem s3 (stA y)) ⦄ := by
          have hE0 := sched.enqueue.sch s6 i Q6 R6 h6 hB6 hSg6 hi (fun _ => hrl) (fun _ => hrun) (fun _ => hbd) (fun _ => hA6)
          by_cases hci : L.curW s3 = i
          · exact WP.spec_mono hE0 fun s8 ⟨⟨⟨Q8, R8, h8⟩, hB8, f8⟩, _, ec8, kp8⟩ =>
              ⟨⟨⟨Q8, R8, h8⟩, hB8, hX6.fr f8, hS6.fr f8, hSg6.fr f8⟩, ec8.trans ec6', fun hne => absurd hci hne,
                fun y hy => (kp8.1 y hy).trans (hst6 y hy)⟩
          · exact WP.spec_mono (WP.spec_and hE0 (sched.enqueue.schedAct s6 i Q6 R6 h6 hSg6 hi (hs6 hci)
              (fun e => absurd (ec6'.symm.trans e) hci)))
              fun s8 ⟨⟨⟨⟨Q8, R8, h8⟩, hB8, f8⟩, _, ec8, kp8⟩, hs8⟩ =>
                ⟨⟨⟨Q8, R8, h8⟩, hB8, hX6.fr f8, hS6.fr f8, hSg6.fr f8⟩, ec8.trans ec6', fun _ => hs8,
                  fun y hy => (kp8.1 y hy).trans (hst6 y hy)⟩
        refine WP.spec_bind hE ?_
        rintro s8 ⟨hb8, ec8, hs8, hst8⟩
        exact WP.spec_mono (smp.remote_reschedule.blk a4 cpu hb8) fun r hr => by
          obtain ⟨s', a'⟩ := r
          simp only [WP.uncurry'_pair] at hr ⊢
          exact ⟨hr.1, hr.2.2.1.trans ec8, fun hne => hr.2.schedAct (by rw [ec8]; exact hcT) (hs8 hne),
            fun y hy => by
              rw [stA_eq, hr.2.2.2.2.2 _ hy 3328#u64 (by simp) (by simp), ← stA_eq]; exact hst8 y hy⟩
      · refine WP.spec_bind (sched.set_reprogram_on.blk cpu hb6 hcpu) fun s8 hh8 => ?_
        exact WP.spec_mono (smp.remote_reschedule.blk a4 cpu hh8.1) fun r hr => by
          obtain ⟨s', a'⟩ := r
          simp only [WP.uncurry'_pair] at hr ⊢
          exact ⟨hr.1, hr.2.2.1.trans (hh8.2.2.1.trans ec6'), fun hne =>
            hr.2.schedAct (by rw [hh8.2.2.1]; exact hcT6) (hh8.2.schedAct hcT6 (hs6 hne)),
            fun y hy => by
              rw [stA_eq, hr.2.2.2.2.2 _ hy 3328#u64 (by simp) (by simp), hh8.2.2.2.2.2 _ hy 3328#u64 (by simp) (by simp),
                ← stA_eq]; exact hst6 y hy⟩
  rintro ⟨s7, a5⟩ ⟨h7, ec7, hs7, hst7⟩
  try simp only [WP.uncurry'_pair] at h7 ec7 hs7 hst7 ⊢
  step with sched.cur_thread.spec as ⟨t, et⟩
  step with tcb_eq.blk as ⟨b1, eb1⟩
  refine WP.spec_bind (Pₘ := fun t1 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac t1 ∧ SchedAct st t1 ∧
    (∀ y ∈ T, L.mem t1 (stA y) = L.mem s3 (stA y))) ?_ fun t1 h => (WP.spec_ok _).2 h
  split
  · obtain ⟨⟨Q7, R7, q7⟩, hB7, hX7, hS7, hSg7⟩ := h7
    exact WP.spec_mono (WP.spec_and (sched.reschedule_required.sch s7 Q7 R7 q7 hB7 hSg7)
      (sched.reschedule_required.schedAct s7 Q7 R7 q7 hB7 hSg7))
      fun s' ⟨⟨⟨⟨Q', R', q'⟩, hB', f'⟩, _, _, kp'⟩, hs'⟩ =>
        ⟨⟨⟨Q', R', q'⟩, hB', hX7.fr f', hS7.fr f', hSg7.fr f'⟩, hs', fun y hy => (kp'.1 y hy).trans (hst7 y hy)⟩
  · rename_i hb1f
    have hne : L.curW s3 ≠ i := fun e => hb1f (by
      have hit : i = t := by rw [et]; exact e.symm.trans ec7.symm
      rw [eb1]; exact decide_eq_true hit)
    exact (WP.spec_ok _).2 ⟨h7, hs7 hne, hst7⟩

end

end Fl4ProofsA64.P1

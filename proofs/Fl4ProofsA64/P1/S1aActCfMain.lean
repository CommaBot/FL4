import Fl4ProofsA64.P1.S1aActCfFlags

/-!
P1 (aarch64, W36 slot 4): **`schedcontext.configure_flags.schedAct`**, the exit state of `SchedControl_ConfigureFlags`.

`configure_flags.blkV`'s walk (QueueScBindV) with `SchedAct` carried (module docstring of `S1aActCfFlags`): the first block's `SchedAct` is
read off `cfA'`'s post (action, current and idle words and every `STATE` word kept, the thread's `QUEUED` / `RELEASE` bits clear), the
SC-word writes keep it (`SchedAct.scW`, `SchedAct.scWr`), the thread's tail is `cfDS`.

Named premises: none new; the hypotheses are those of `configure_flags.blkV` plus `SchedAct`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {s : S}

set_option maxHeartbeats 8000000 in
/-- **`configure_flags` keeps `BlkOK` (the SC made active) and `SchedAct`.** For a thread other than the current one the steps are
kept one by one; for the current one the closing `reschedule_required` sets the action to `1`; with no thread nothing but SC words
is written. -/
theorem schedcontext.configure_flags.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (a : A)
    (target cpu budget period max_refills badge flags : U64)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (htS : target ∈ Scs) (ht0 : target ≠ 0#u64) (hcpu : cpu ∈ Cs)
    (h2 : sporadic.MIN_REFILLS.val ≤ max_refills.val) (hm : max_refills.val ≤ absMax (Z target))
    (hna : ∀ y ∈ T, L.actionW s ≠ y)
    (hpo : ∀ p ∈ T, L.mem s (runVcpuA p) ≠ 0#u64 → VcWords Ω Sg (L.mem s (runVcpuA p))) (hs : SchedAct st s) :
    schedcontext.configure_flags st ar s a target cpu budget period max_refills badge flags ⦃ r =>
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z (insert target Ac) r.1 ∧ SchedAct st r.1 ∧
        (∀ y ∈ T, L.mem r.1 (stA y) = L.mem s (stA y)) ⦄ := by
  have hX := h.2.2.1
  have hO := hX.1
  obtain ⟨hP, hz⟩ := hO.sc target htS
  have hTA : target ∈ insert target Ac := Set.mem_insert _ _
  have hcT : L.curW s ∈ T := h.1.choose_spec.choose_spec.curT
  unfold schedcontext.configure_flags
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  have hiT : i ≠ 0#u64 → i ∈ T := fun h0 => by rw [ei]; exact hX.2.2.yt.1 target htS (by rw [← ei]; exact h0)
  have hsci : i ≠ 0#u64 → L.mem s (scA i) = target := fun h0 => by
    rw [ei]; exact hX.2.2.tsc target htS ht0 (by rw [← ei]; exact h0)
  have hbi : b = false → i ≠ 0#u64 := fun hf e => by rw [eb, e] at hf; simp at hf
  -- the thread out of the queues
  refine WP.spec_bind (Pₘ := fun r : S × A => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧
      (b = false → (L.mem r.1 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem r.1 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.mem r.1 (scA i) = target) ∧ (∀ y ∈ T, L.actionW r.1 ≠ y) ∧
        (∀ y ∈ T, L.mem r.1 (scA y) = target → y = i) ∧
        (b = false → L.mem r.1 (runVcpuA i) = L.mem s (runVcpuA i)) ∧ L.ksb r.1 = L.ksb s ∧ SchedAct st r.1 ∧
        (∀ y ∈ T, L.mem r.1 (stA y) = L.mem s (stA y))) ?_ ?_
  · split
    · rename_i hb
      exact (WP.spec_ok _).2 ⟨h, fun hf => absurd (hf.symm.trans hb) (by simp), hna, fun y hy e => by
        have := (hX.2.2.bound y hy (by rw [e]; exact ht0)).2.1
        rw [e, ← ei] at this; exact this.symm, fun hf => absurd (hf.symm.trans hb) (by simp), rfl, hs, fun _ _ => rfl⟩
    · rename_i hb
      have hi0 : i ≠ 0#u64 := hbi (by simpa using hb)
      exact WP.spec_mono (cfA' hA a i target h (hiT hi0) hna) fun r ⟨h1, q1, r1, a1, s1, iw1, rv1, kb1, ea1, ec1, st1, iq1⟩ =>
        ⟨h1, fun _ => ⟨q1, r1, s1.trans (hsci hi0)⟩, a1, fun y hy e => by
          have b1 := (h1.2.2.1.2.2.bound y hy (by rw [e]; exact ht0)).2.1
          have b2 := (h1.2.2.1.2.2.bound i (hiT hi0) (by rw [s1.trans (hsci hi0)]; exact ht0)).2.1
          rw [e] at b1; rw [s1.trans (hsci hi0)] at b2; exact b1.symm.trans b2, fun _ => rv1, kb1,
          fun h0 hn => by
            have h0' : L.actionW s = 0#u64 := by rw [← ea1]; exact h0
            obtain ⟨hr, hq, hrl⟩ := hs h0' (by rw [← iw1, ← ec1]; exact hn)
            rw [ec1, st1 _ hcT]
            refine ⟨hr, ?_⟩
            by_cases hcur : L.curW s = i
            · rw [hcur]; exact ⟨q1, r1⟩
            · rw [iq1 _ hcT hcur]; exact ⟨hq, hrl⟩, st1⟩
  rintro ⟨s1, a1⟩ ⟨h1, hq1, ha1, hu1, rv1, kb1, hs1, hst1⟩
  try simp only [WP.uncurry'_pair]
  -- the refills
  have keep : ∀ s2 : S, BlkOK st T Cs Ω H Sg Rp Scs Nt Z (insert target Ac) s2 →
      L.actionW s2 = L.actionW s1 →
      (∀ y ∈ T, L.mem s2 (scA y) = L.mem s1 (scA y) ∧ L.mem s2 (stA y) = L.mem s1 (stA y) ∧
        L.mem s2 (inqA y) = L.mem s1 (inqA y)) →
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z (insert target Ac) s2 ∧
      (b = false → (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.mem s2 (scA i) = target) ∧ (∀ y ∈ T, L.actionW s2 ≠ y) ∧
        (∀ y ∈ T, L.mem s2 (scA y) = target → y = i) ∧ (∀ y ∈ T, L.mem s2 (stA y) = L.mem s1 (stA y)) := fun s2 h2' ea fl =>
    ⟨h2', fun hf => by
      have hiT' := hiT (hbi hf)
      obtain ⟨q, r, sc⟩ := hq1 hf
      rw [(fl i hiT').2.2, (fl i hiT').1]; exact ⟨q, r, sc⟩, fun y hy => by rw [ea]; exact ha1 y hy,
      fun y hy e => hu1 y hy (by rw [← (fl y hy).1]; exact e), fun y hy => (fl y hy).2.1⟩
  have RN : ∀ m bud per : U64, sporadic.MIN_REFILLS.val ≤ m.val → m.val ≤ absMax (Z target) →
      sporadic.refill_new st s1 target m bud per ⦃ s2 =>
        BlkOK st T Cs Ω H Sg Rp Scs Nt Z (insert target Ac) s2 ∧
        (b = false → (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
          L.mem s2 (scA i) = target) ∧ (∀ y ∈ T, L.actionW s2 ≠ y) ∧
        (∀ y ∈ T, L.mem s2 (scA y) = target → y = i) ∧ (∀ y ∈ T, L.mem s2 (stA y) = L.mem s1 (stA y)) ∧
        WritesIn st s1 s2 (RFW target (Z target)) ⦄ := fun m bud per hm2 hmm =>
    WP.spec_mono (sporadic.refill_new.fr m bud per hP hz hm2 hmm) fun s2 ⟨wf, w⟩ => by
      obtain ⟨h2', ea, -, -, fl⟩ := refill_blk h1 htS w wf
      obtain ⟨k1, k2, k3, k4, k5⟩ := keep s2 h2' ea fl
      exact ⟨k1, k2, k3, k4, k5, w⟩
  have RU : ∀ per bud m : U64, sporadic.MIN_REFILLS.val ≤ m.val → m.val ≤ absMax (Z target) →
      sporadic.refill_update st s1 target per bud m ⦃ s2 =>
        BlkOK st T Cs Ω H Sg Rp Scs Nt Z (insert target Ac) s2 ∧
        (b = false → (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
          L.mem s2 (scA i) = target) ∧ (∀ y ∈ T, L.actionW s2 ≠ y) ∧
        (∀ y ∈ T, L.mem s2 (scA y) = target → y = i) ∧ (∀ y ∈ T, L.mem s2 (stA y) = L.mem s1 (stA y)) ∧
        WritesIn st s1 s2 (RFW target (Z target)) ⦄ := fun per bud m hm2 hmm =>
    WP.spec_mono (sporadic.refill_update.fr per bud m hP hz hm2 hmm) fun s2 ⟨wf, w⟩ => by
      obtain ⟨h2', ea, -, -, fl⟩ := refill_blk h1 htS w wf
      obtain ⟨k1, k2, k3, k4, k5⟩ := keep s2 h2' ea fl
      exact ⟨k1, k2, k3, k4, k5, w⟩
  have hmin : sporadic.MIN_REFILLS.val ≤ absMax (Z target) := h2.trans hm
  refine WP.spec_bind (Pₘ := fun s2 => BlkOK st T Cs Ω H Sg Rp Scs Nt Z (insert target Ac) s2 ∧
      (b = false → (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.mem s2 (scA i) = target) ∧ (∀ y ∈ T, L.actionW s2 ≠ y) ∧
        (∀ y ∈ T, L.mem s2 (scA y) = target → y = i) ∧ (∀ y ∈ T, L.mem s2 (stA y) = L.mem s1 (stA y)) ∧
        WritesIn st s1 s2 (RFW target (Z target))) ?_ ?_
  · split
    · exact RN _ _ _ (le_refl _) hmin
    · step with obj.Sc.cpu.spec as ⟨i1, _⟩
      split
      · step with sporadic.sc_active.val as ⟨b1, _⟩
        split
        · split
          · exact RN _ _ _ h2 hm
          · step with sched.is_runnable.spec' as ⟨b2, _⟩
            split
            · exact RU _ _ _ h2 hm
            · exact RN _ _ _ h2 hm
        · exact RN _ _ _ h2 hm
      · exact RN _ _ _ h2 hm
  rintro s2 ⟨h2', hq2, ha2, hu2, hst2, w2⟩
  have hs2 : SchedAct st s2 := SchedAct.scW h1 htS w2 (fun b hb => RFW.insc hP hz hb) hs1
  -- the core
  refine WP.spec_bind (obj.Sc.set_cpu.wr s2 target cpu) fun s3 e3 => ?_
  subst e3
  obtain ⟨h3, ea3, -, -, fl3⟩ := scword_blkW (d := i) h2' htS hTA (Or.inl (scCoreA_val hP hz))
    (fun _ => ⟨hcpu, fun t ht hne e => hne (hu2 t ht e)⟩)
  have hs3 : SchedAct st (L.wr s2 (scCoreA target) cpu) := SchedAct.scWr h2' htS (Or.inl (scCoreA_val hP hz)) hs2
  have hco3 : L.mem (L.wr s2 (scCoreA target) cpu) (scCoreA target) = cpu :=
    L.mem_wr_same (by obtain ⟨h8', -, -⟩ := sc_lo hP hz; have := scCoreA_val hP hz; unfold Aligned; omega)
  -- a64: the thread's `RUN_VCPU` word and the kernel base are kept from `s` (for `migrate_tcb`'s `hpo`)
  have rv3 : b = false → L.mem (L.wr s2 (scCoreA target) cpu) (runVcpuA i) = L.mem s (runVcpuA i) := fun hf => by
    have hiT' := hiT (hbi hf)
    have q1 := h1.1.choose_spec.choose_spec
    have q2 := h2'.1.choose_spec.choose_spec
    have hfa : Aligned (runVcpuA i) := field_aligned (K := 3672#u64) (q2.tcbs i hiT') (by simp) (by simp)
    have hcO : scCoreA target ∈ Ω := ((objs_omega h2'.2.2.1.1 h2'.2.2.2.2.sub).2 target htS).2.1
    have hrv2 : L.mem s2 (runVcpuA i) = L.mem s1 (runVcpuA i) :=
      w2.mem_eq hfa fun hh => out_ne_field (q1.omega _ (h1.2.2.1.1.scW target htS _ hfa (RFW.insc hP hz hh)))
        hiT' (q1.tcbs i hiT') (K := 3672#u64) (by simp) rfl
    rw [L.mem_wr_ne (by obtain ⟨h8', -, -⟩ := sc_lo hP hz; have := scCoreA_val hP hz; unfold Aligned; omega) hfa
      (fun e => out_ne_field (q2.omega _ hcO) hiT' (q2.tcbs i hiT') (K := 3672#u64) (by simp) e.symm), hrv2]
    exact rv1 hf
  -- the thread
  refine WP.spec_bind (Pₘ := fun r : S × A => BlkOK st T Cs Ω H Sg Rp Scs Nt Z (insert target Ac) r.1 ∧ SchedAct st r.1 ∧
      (∀ y ∈ T, L.mem r.1 (stA y) = L.mem (L.wr s2 (scCoreA target) cpu) (stA y))) ?_ ?_
  · split
    · rename_i hb
      have hi0 : i = 0#u64 := by rw [eb] at hb; simpa using hb
      exact (WP.spec_ok _).2 ⟨⟨h3.1, h3.2.1, h3.2.2.1.1.x h3.2.2.1.2.1 (h3.2.2.1.2.2.full fun hiT0 _ =>
        ((h3.1.choose_spec.choose_spec.tcbs _ hiT0).ne0 (by rw [hi0]; simp)).elim), h3.2.2.2⟩, hs3, fun _ _ => rfl⟩
    · rename_i hb
      have hbf : b = false := by simpa using hb
      have hiT' := hiT (hbi hbf)
      obtain ⟨q2, r2, sc2⟩ := hq2 hbf
      exact cfDS hA _ a1 i target cpu h3 hiT' (by rw [(fl3 i hiT').2.2]; exact q2)
        (by rw [(fl3 i hiT').2.2]; exact r2) (by rw [(fl3 i hiT').1]; exact sc2) ht0 htS hTA hcpu
        (fun y hy => by rw [ea3]; exact ha2 y hy) hco3
        (fun hne => by rw [rv3 hbf] at hne ⊢; exact hpo i hiT' hne) hs3
  rintro ⟨s4, a2⟩ ⟨h4, hs4, hst4⟩
  try simp only [WP.uncurry'_pair] at h4 hs4 hst4 ⊢
  -- the badge and the sporadic flag
  have hbad : (core.num.U64.wrapping_add target layout.sc.BADGE).val = target.val + 48 := by
    rw [sc_word_val hP hz (o := layout.sc.BADGE) (by simp [layout.sc.BADGE])]; simp [layout.sc.BADGE]
  have hspo : (core.num.U64.wrapping_add target layout.sc.SPORADIC).val = target.val + 64 := by
    rw [sc_word_val hP hz (o := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC])]; simp [layout.sc.SPORADIC]
  refine WP.spec_bind (obj.Sc.set_badge.wr s4 target badge) fun s5 e5 => ?_
  subst e5
  have h5f := scword_blk (v := badge) h4 htS hTA (Or.inr (Or.inl hbad))
    (fun e => by
      have := congrArg UScalar.val e
      rw [hbad, scCoreA_val hP hz] at this; omega)
  have h5 := h5f.1
  have hs5 := SchedAct.scWr (v := badge) h4 htS (Or.inr (Or.inl hbad)) hs4
  simp only [lift, bind_ok]
  have spv : ∀ v : U64, BlkOK st T Cs Ω H Sg Rp Scs Nt Z (insert target Ac)
      (L.wr (L.wr s4 (core.num.U64.wrapping_add target layout.sc.BADGE) badge)
        (core.num.U64.wrapping_add target layout.sc.SPORADIC) v) ∧
      SchedAct st (L.wr (L.wr s4 (core.num.U64.wrapping_add target layout.sc.BADGE) badge)
        (core.num.U64.wrapping_add target layout.sc.SPORADIC) v) ∧
      (∀ y ∈ T, L.mem (L.wr (L.wr s4 (core.num.U64.wrapping_add target layout.sc.BADGE) badge)
        (core.num.U64.wrapping_add target layout.sc.SPORADIC) v) (stA y) = L.mem s (stA y)) := fun v =>
    have h6f := scword_blk (v := v) h5 htS hTA (Or.inr (Or.inr hspo))
      (fun e => by
        have := congrArg UScalar.val e
        rw [hspo, scCoreA_val hP hz] at this; omega)
    ⟨h6f.1, SchedAct.scWr h5 htS (Or.inr (Or.inr hspo)) hs5, fun y hy =>
      (((h6f.2.2.2.2 y hy).2.1.trans ((h5f.2.2.2.2 y hy).2.1)).trans (hst4 y hy)).trans
        (((fl3 y hy).2.1).trans ((hst2 y hy).trans (hst1 y hy)))⟩
  split
  · exact WP.spec_bind (obj.Sc.set_sporadic.wr _ target 1#u64) fun s6 e6 => (WP.spec_ok _).2 (by subst e6; exact spv _)
  · exact WP.spec_bind (obj.Sc.set_sporadic.wr _ target 0#u64) fun s6 e6 => (WP.spec_ok _).2 (by subst e6; exact spv _)

end

end Fl4ProofsA64.P1

/-
P1 (aarch64, A64-P1 completion, stage 1 (a13), part 4): **SchedControl `configure_flags` as one `DMR target target`
step**.

* **`cfT.dmd`**: `configure_flags`' tail for a bound SC after the migration (QueueScBindV's `cfDV` from `resume` on):
  `resume` (MdbSigL's `resume.dmd`), `possible_switch_to` (`possible_switch_to.dmd`), `enqueue` and
  `reschedule_required` (S1aCYieldTo's `qstep`), the reprogram flag and the remote reschedule (node words,
  S1aCNScW's `DMD.ofNSc`) is a `DMD target` step with `BlkOK` at its end.
* **`schedcontext.configure_flags.dmr`**: the whole of `configure_flags` (QueueScBindV's `configure_flags.blkV` walk):
  S1aCSchedCtlA's `cfA.dm`, the refills (`RFW` words, `DMD.ofNSc`), the core write and the migration (S1aCSchedCtlB's
  `cf_cpuMig.dmv`, the thread live by its `SC` word), `cfT.dmd`, the badge and sporadic words (`DMD.ofNSc`) is a
  `DMR target target` step.

Named premises: [P] `P0.ArchTotal`.
-/
import Fl4ProofsA64.P1.S1aCSchedCtlB

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- An SC word below 128 at an 8-aligned offset is aligned. -/
theorem scw_al {c o : U64} {z : Nat} (hP : Placed c z) (hz : 7 ≤ z) (ho : o.val < 128) (h8 : o.val % 8 = 0) :
    Aligned (wa c o) := by
  have hv := sc_word_val hP hz ho
  obtain ⟨h8', -, -⟩ := sc_lo hP hz
  unfold Aligned; rw [hv]; omega

/-- A write of an SC word off the liveness offsets (below 128) from a `BlkOK` state is a `DMD p` step. -/
theorem scw_dmd {p c o v : U64} {s : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (hc : c ∈ H.scs) (ho : o.val < 128) (h8 : o.val % 8 = 0)
    (hn : o.val ≠ 24 ∧ o.val ≠ 32 ∧ o.val ≠ 40 ∧ o.val ≠ 56 ∧ (o.val = 72 → c = p)) :
    DMD st H Cs p s (L.wr s (wa c o) v) := by
  obtain ⟨hP, hz⟩ := h.2.2.1.1.sc c hc
  exact DMD.ofNSc h h0 Y VR ((writesIn_wr (scw_al hP hz ho h8)).mono fun b hb => by
    rw [hb]; exact NScW.ofSCo hc hP hz ho hn)

/-- A write of a node word (below 4288, 8-aligned, not `DEBUG_TCBS`, not the current core's `IDLE_THREAD`) from a
`BlkOK` state is a `DMD p` step. -/
theorem nodew_dmd {p c o v : U64} {s : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (hc : c ∈ Cs) (ho : o.val < 4288) (h8 : o.val % 8 = 0) (h88 : o.val ≠ 88)
    (hi : c = L.cpu s → o.val ≠ 8) :
    DMD st H Cs p s (L.wr s (L.nodeAt s c o) v) := by
  have q := h.1.choose_spec.choose_spec
  exact DMD.ofNSc h h0 Y VR ((writesIn_wr (nodeAt_aligned (q.nodes c hc) ho h8)).mono fun b hb =>
    Or.inl ⟨c, hc, o, ho, h8, h88, hi, hb⟩)

set_option maxHeartbeats 8000000 in
/-- **`configure_flags`' tail after the migration is a `DMD target` step** (module docstring). -/
theorem cfT.dmd (hA : P0.ArchTotal ar) {s5 : S} (a3 : A) (i target cpu : U64) (h : BK s5) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s5) (VR : ValidReplies st H s5) (hi : i ∈ H.tcbs) (htS : target ∈ H.scs)
    (hsc : L.mem s5 (scA i) = target) (ht0 : target ≠ 0#u64) (htA : target ∈ Ac) (hcpu : cpu ∈ Cs)
    (hna : L.actionW s5 ≠ i) :
    (do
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
  ok (t1, a5)) ⦃ r => (BK r.1) ∧ DMD st H Cs target s5 r.1 ⦄ := by
  obtain ⟨⟨Q5, R5, h5⟩, hB5, hX5, hS5, hSg5⟩ := id h
  have tc5 : L.mem s5 (scTcbA target) = i := by
    have := (hX5.2.2.bound i hi (by rw [hsc]; exact ht0)).2.1; rwa [hsc] at this
  have hres : target ≠ 0#u64 → L.mem s5 (scTcbA target) ≠ 0#u64 →
      L.mem s5 (scTcbA target) ∈ H.tcbs ∧ OutsideObjs st H.tcbs Cs s5 (scCoreA target) ∧
        L.mem s5 (scCoreA target) ∈ Cs ∧ L.actionW s5 ≠ L.mem s5 (scTcbA target) := fun _ _ => by
    rw [tc5]
    exact ⟨hi, h5.omega _ ((objs_omega hX5.1 hSg5.sub).2 target htS).2.1, hX5.2.2.core target htS, hna⟩
  refine WP.spec_bind (WP.spec_and (schedcontext.resume.dmd hA target a3 target h h0 Y VR hres)
    (schedcontext.resume.all hA s5 a3 target Q5 R5 h5 hB5 hX5 hSg5 hS5 hres)) ?_
  rintro ⟨s6, a4⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨d6, BK6⟩, -, -, -, -, -, -, f6⟩ := hh
  have sc6 : L.mem s6 (scA i) = target := (f6.sc i hi).trans hsc
  step with LawfulStore.cur_cpu_spec as ⟨i1, ei1⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => (BK r.1) ∧ DMD st H Cs target s5 r.1) ?_ ?_
  · split
    · step with sched.is_runnable.spec' as ⟨b1, hb1⟩
      refine WP.spec_bind (Pₘ := fun t => (BK t) ∧ DMD st H Cs target s5 t) ?_ fun t ht => (WP.spec_ok _).2 ht
      split
      · rename_i hb1t
        step with sched.cur_thread.spec as ⟨t1, _⟩
        step with tcb_ne.blk as ⟨b2, _⟩
        split
        · exact WP.spec_mono (sched.possible_switch_to.dmd target i BK6 h0 d6.sym d6.vr hi (hb1 hb1t)
            (fun _ => by rw [sc6]; exact htA)) fun s7 ⟨d7, b7⟩ => ⟨b7, d6.trans d7⟩
        · exact (WP.spec_ok _).2 ⟨BK6, d6⟩
      · exact (WP.spec_ok _).2 ⟨BK6, d6⟩
    · step with sched.is_schedulable.spec' as ⟨b1, eb1⟩
      have RR : ∀ (s8 : S) (a8 : A), (BK s8) → DMD st H Cs target s5 s8 →
          smp.remote_reschedule st ar s8 a8 cpu ⦃ r => (BK r.1) ∧ DMD st H Cs target s5 r.1 ⦄ := by
        intro s8 a8 b8 d8
        refine WP.spec_mono (WP.spec_and (smp.remote_reschedule.blk a8 cpu b8)
          (smp.remote_reschedule.ipi s8 a8 cpu)) fun r hr => ?_
        obtain ⟨s9, a9⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        obtain ⟨⟨b9, -⟩, hw⟩ := hr
        refine ⟨b9, d8.trans ?_⟩
        rcases hw with e | ⟨o, v, ho, e⟩
        · subst e; exact DMD.refl target b8 h0 d8.sym d8.vr
        · subst e
          have q8 := b8.1.choose_spec.choose_spec
          exact nodew_dmd b8 h0 d8.sym d8.vr q8.cur (by rcases ho with e | e <;> omega)
            (by rcases ho with e | e <;> omega) (by rcases ho with e | e <;> omega)
            (fun _ => by rcases ho with e | e <;> omega)
      split
      · rename_i hb1
        obtain ⟨hrun, hbd, hrl, hrm⟩ := eb1 hb1
        obtain ⟨⟨Q6, R6, h6⟩, hB6, hX6, hS6, hSg6⟩ := id BK6
        have hA6 : L.mem s6 (scA i) ∈ Ac := (hS6.act _ (hX6.2.2.bound i hi hbd).1).2 hrm
        refine WP.spec_bind (WP.spec_and (sched.enqueue.sch s6 i Q6 R6 h6 hB6 hSg6 hi (fun _ => hrl)
          (fun _ => hrun) (fun _ => hbd) (fun _ => hA6)) (K8.sched.enqueue.kwB8 (Sg := H.frame) (Scs := H.scs)
            (Z := H.scBits) (Es := ∅) s6 i h6 hi)) ?_
        rintro s8 ⟨⟨p8, -, -, -⟩, fw8⟩
        obtain ⟨b8, -, d8⟩ := qstep target BK6 h0 d6.sym d6.vr p8 (K8.FootB.foot fw8)
        exact RR s8 a4 b8 (d6.trans d8)
      · refine WP.spec_bind (WP.spec_and (sched.set_reprogram_on.blk cpu BK6 hcpu)
          (sched.set_reprogram_on.spec s6 cpu)) fun s8 hh8 => ?_
        obtain ⟨⟨b8, -⟩, e8⟩ := hh8
        refine RR s8 a4 b8 (d6.trans ?_)
        rw [e8]
        exact nodew_dmd BK6 h0 d6.sym d6.vr hcpu (by rw [repr_val]; omega) (by rw [repr_val])
          (by rw [repr_val]; omega) (fun _ => by rw [repr_val]; omega)
  rintro ⟨s7, a5⟩ h7
  try simp only [WP.uncurry'_pair] at h7 ⊢
  obtain ⟨BK7, d7⟩ := h7
  step with sched.cur_thread.spec as ⟨t, _⟩
  step with tcb_eq.blk as ⟨b1, _⟩
  refine WP.spec_bind (Pₘ := fun t1 => (BK t1) ∧ DMD st H Cs target s5 t1) ?_ fun t1 h => (WP.spec_ok _).2 h
  split
  · obtain ⟨⟨Q7, R7, q7⟩, hB7, -, -, hSg7⟩ := id BK7
    refine WP.spec_mono (WP.spec_and (sched.reschedule_required.sch s7 Q7 R7 q7 hB7 hSg7)
      (K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s7 q7))
      fun s' hh => ?_
    obtain ⟨⟨p', -, -, -⟩, f'⟩ := hh
    obtain ⟨b', -, d'⟩ := qstep target BK7 h0 d7.sym d7.vr p' f'
    exact ⟨b', d7.trans d'⟩
  · exact (WP.spec_ok _).2 ⟨BK7, d7⟩

set_option maxHeartbeats 16000000 in
/-- **`configure_flags` is a `DMR target target` step** (module docstring). -/
theorem schedcontext.configure_flags.dmr (hA : P0.ArchTotal ar) {s : S} (a : A)
    (target cpu budget period max_refills badge flags : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (htS : target ∈ H.scs) (ht0 : target ≠ 0#u64)
    (hcpu : cpu ∈ Cs) (h2 : sporadic.MIN_REFILLS.val ≤ max_refills.val)
    (hm : max_refills.val ≤ absMax (H.scBits target)) (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y)
    (hrv : ∀ p ∈ H.tcbs, L.mem s (runVcpuA p) ≠ 0#u64 → L.mem s (runVcpuA p) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) :
    schedcontext.configure_flags st ar s a target cpu budget period max_refills badge flags ⦃ r =>
      DMR st H Cs Vc target target s r.1 ⦄ := by
  have hX := h.2.2.1
  have hO := hX.1
  obtain ⟨hP, hz⟩ := hO.sc target htS
  have hTA : target ∈ insert target Ac := Set.mem_insert _ _
  unfold schedcontext.configure_flags
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  have hiT : i ≠ 0#u64 → i ∈ H.tcbs := fun h0 => by rw [ei]; exact hX.2.2.yt.1 target htS (by rw [← ei]; exact h0)
  have hsci : i ≠ 0#u64 → L.mem s (scA i) = target := fun h0 => by
    rw [ei]; exact hX.2.2.tsc target htS ht0 (by rw [← ei]; exact h0)
  have hbi : b = false → i ≠ 0#u64 := fun hf e => by rw [eb, e] at hf; simp at hf
  -- the thread out of the queues
  refine WP.spec_bind (Pₘ := fun r : S × A => (BK r.1) ∧ DMD st H Cs target s r.1 ∧
      (b = false → (L.mem r.1 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem r.1 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.mem r.1 (scA i) = target) ∧ (∀ y ∈ H.tcbs, L.actionW r.1 ≠ y) ∧
        (∀ y ∈ H.tcbs, L.mem r.1 (scA y) = target → y = i) ∧
        (b = false → L.mem r.1 (runVcpuA i) = L.mem s (runVcpuA i)) ∧ L.ksb r.1 = L.ksb s) ?_ ?_
  · split
    · rename_i hb
      exact (WP.spec_ok _).2 ⟨h, DMD.refl target h h0 Y VR, fun hf => absurd (hf.symm.trans hb) (by simp), hna,
        fun y hy e => by
          have := (hX.2.2.bound y hy (by rw [e]; exact ht0)).2.1
          rw [e, ← ei] at this; exact this.symm, fun hf => absurd (hf.symm.trans hb) (by simp), rfl⟩
    · rename_i hb
      have hi0 : i ≠ 0#u64 := hbi (by simpa using hb)
      exact WP.spec_mono (WP.spec_and (cfA hA a i target h (hiT hi0) hna) (cfA.dm hA a i target h h0 Y VR (hiT hi0)))
        fun r ⟨⟨h1, q1, r1, a1, s1, _, rv1, kb1⟩, d1⟩ =>
        ⟨h1, d1, fun _ => ⟨q1, r1, s1.trans (hsci hi0)⟩, a1, fun y hy e => by
          have b1 := (h1.2.2.1.2.2.bound y hy (by rw [e]; exact ht0)).2.1
          have b2 := (h1.2.2.1.2.2.bound i (hiT hi0) (by rw [s1.trans (hsci hi0)]; exact ht0)).2.1
          rw [e] at b1; rw [s1.trans (hsci hi0)] at b2; exact b1.symm.trans b2, fun _ => rv1, kb1⟩
  rintro ⟨s1, a1⟩ ⟨h1, d1, hq1, ha1, hu1, rv1, kb1⟩
  try simp only [WP.uncurry'_pair]
  -- the refills
  have keep : ∀ s2 : S, BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits (insert target Ac) s2 →
      L.actionW s2 = L.actionW s1 →
      (∀ y ∈ H.tcbs, L.mem s2 (scA y) = L.mem s1 (scA y) ∧ L.mem s2 (stA y) = L.mem s1 (stA y) ∧
        L.mem s2 (inqA y) = L.mem s1 (inqA y)) →
      (b = false → (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.mem s2 (scA i) = target) ∧ (∀ y ∈ H.tcbs, L.actionW s2 ≠ y) ∧
        (∀ y ∈ H.tcbs, L.mem s2 (scA y) = target → y = i) := fun s2 h2' ea fl =>
    ⟨fun hf => by
      have hiT' := hiT (hbi hf)
      obtain ⟨q, r, sc⟩ := hq1 hf
      rw [(fl i hiT').2.2, (fl i hiT').1]; exact ⟨q, r, sc⟩, fun y hy => by rw [ea]; exact ha1 y hy,
      fun y hy e => hu1 y hy (by rw [← (fl y hy).1]; exact e)⟩
  have RD : ∀ s2 : S, WritesIn st s1 s2 (RFW target (H.scBits target)) → DMD st H Cs target s1 s2 := fun s2 w =>
    DMD.ofNSc h1 h0 d1.sym d1.vr (w.mono fun b hb => by
      obtain ⟨o1, o2, o3, o4⟩ := RFW.offs hP hz hb
      exact NScW.ofSC htS hP hz (RFW.insc hP hz hb) ⟨o1, o2, o3, o4, fun _ => rfl⟩)
  have RN : ∀ m bud per : U64, sporadic.MIN_REFILLS.val ≤ m.val → m.val ≤ absMax (H.scBits target) →
      sporadic.refill_new st s1 target m bud per ⦃ s2 =>
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits (insert target Ac) s2 ∧
        DMD st H Cs target s1 s2 ∧
        (b = false → (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
          L.mem s2 (scA i) = target) ∧ (∀ y ∈ H.tcbs, L.actionW s2 ≠ y) ∧
        (∀ y ∈ H.tcbs, L.mem s2 (scA y) = target → y = i) ∧ WritesIn st s1 s2 (RFW target (H.scBits target)) ⦄ :=
    fun m bud per hm2 hmm =>
    WP.spec_mono (sporadic.refill_new.fr m bud per hP hz hm2 hmm) fun s2 ⟨wf, w⟩ => by
      obtain ⟨h2', ea, -, -, fl⟩ := refill_blk h1 htS w wf
      obtain ⟨k2, k3, k4⟩ := keep s2 h2' ea fl
      exact ⟨h2', RD s2 w, k2, k3, k4, w⟩
  have RU : ∀ per bud m : U64, sporadic.MIN_REFILLS.val ≤ m.val → m.val ≤ absMax (H.scBits target) →
      sporadic.refill_update st s1 target per bud m ⦃ s2 =>
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits (insert target Ac) s2 ∧
        DMD st H Cs target s1 s2 ∧
        (b = false → (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
          L.mem s2 (scA i) = target) ∧ (∀ y ∈ H.tcbs, L.actionW s2 ≠ y) ∧
        (∀ y ∈ H.tcbs, L.mem s2 (scA y) = target → y = i) ∧ WritesIn st s1 s2 (RFW target (H.scBits target)) ⦄ :=
    fun per bud m hm2 hmm =>
    WP.spec_mono (sporadic.refill_update.fr per bud m hP hz hm2 hmm) fun s2 ⟨wf, w⟩ => by
      obtain ⟨h2', ea, -, -, fl⟩ := refill_blk h1 htS w wf
      obtain ⟨k2, k3, k4⟩ := keep s2 h2' ea fl
      exact ⟨h2', RD s2 w, k2, k3, k4, w⟩
  have hmin : sporadic.MIN_REFILLS.val ≤ absMax (H.scBits target) := h2.trans hm
  refine WP.spec_bind (Pₘ := fun s2 =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits (insert target Ac) s2 ∧
      DMD st H Cs target s1 s2 ∧
      (b = false → (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 ∧ (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 ∧
        L.mem s2 (scA i) = target) ∧ (∀ y ∈ H.tcbs, L.actionW s2 ≠ y) ∧
        (∀ y ∈ H.tcbs, L.mem s2 (scA y) = target → y = i) ∧ WritesIn st s1 s2 (RFW target (H.scBits target))) ?_ ?_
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
  rintro s2 ⟨h2', d2, hq2, ha2, hu2, w2⟩
  have d12 : DMD st H Cs target s s2 := d1.trans d2
  -- the core
  refine WP.spec_bind (obj.Sc.set_cpu.wr s2 target cpu) fun s3 e3 => ?_
  subst e3
  obtain ⟨h3, ea3, -, -, fl3⟩ := scword_blkW (d := i) h2' htS hTA (Or.inl (scCoreA_val hP hz))
    (fun _ => ⟨hcpu, fun t ht hne e => hne (hu2 t ht e)⟩)
  -- the thread
  refine WP.spec_bind (Pₘ := fun r : S × A =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits (insert target Ac) r.1 ∧
      DMR st H Cs Vc target target s r.1) ?_ ?_
  · split
    · rename_i hb
      have hi0 : i = 0#u64 := by rw [eb] at hb; simpa using hb
      have BK3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits (insert target Ac)
          (L.wr s2 (scCoreA target) cpu) := ⟨h3.1, h3.2.1, h3.2.2.1.1.x h3.2.2.1.2.1 (h3.2.2.1.2.2.full fun hiT0 _ =>
        ((h3.1.choose_spec.choose_spec.tcbs _ hiT0).ne0 (by rw [hi0]; simp)).elim), h3.2.2.2⟩
      exact (WP.spec_ok _).2 ⟨BK3, DMR.ofDMD (d12.trans (scw_dmd h2' h0 d12.sym d12.vr htS
        (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE])
        ⟨by simp [layout.sc.CORE], by simp [layout.sc.CORE], by simp [layout.sc.CORE], by simp [layout.sc.CORE],
          fun e => absurd e (by simp [layout.sc.CORE])⟩))⟩
    · rename_i hb
      have hbf : b = false := by simpa using hb
      have hiT' := hiT (hbi hbf)
      obtain ⟨q2, r2, sc2⟩ := hq2 hbf
      have q1 := h1.1.choose_spec.choose_spec
      have hfa : Aligned (runVcpuA i) := field_aligned (K := 3672#u64) (q1.tcbs i hiT') (by simp) (by simp)
      have hrv2 : L.mem s2 (runVcpuA i) = L.mem s1 (runVcpuA i) :=
        w2.mem_eq hfa fun hh => out_ne_field (q1.omega _ (h1.2.2.1.1.scW target htS _ hfa (RFW.insc hP hz hh)))
          hiT' (q1.tcbs i hiT') (K := 3672#u64) (by simp) rfl
      have hrvi : L.mem s2 (runVcpuA i) ≠ 0#u64 → L.mem s2 (runVcpuA i) ∈ Vc := fun hne => by
        rw [hrv2, rv1 hbf] at hne ⊢; exact hrv i hiT' hne
      have hl2 : LiveQ st H Cs s2 i := LiveQ.tcb hiT' (Or.inr (Or.inl (by rw [sc2]; exact ht0)))
      refine WP.spec_bind (cf_cpuMig.dmv hA a1 target i cpu h2' h0 d12.sym d12.vr hiT' htS hTA hcpu sc2 hu2 q2 r2
        hrvi hVc) ?_
      rintro ⟨s5, a3⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      obtain ⟨BK5, ea5, sc5, -, dv⟩ := hh
      exact WP.spec_mono (cfT.dmd hA a3 i target cpu BK5 h0 dv.sym dv.vr hiT' htS sc5 ht0 hTA hcpu
        (by rw [ea5]; exact ha2 i hiT')) fun r ⟨b', d'⟩ =>
        ⟨b', (DMR.ofDMD d12).trans ((DMR.ofDMVlive dv hl2).trans (DMR.ofDMD d'))⟩
  rintro ⟨s4, a2⟩ ⟨h4, d4⟩
  try simp only [WP.uncurry'_pair]
  -- the badge and the sporadic flag
  refine WP.spec_bind (obj.Sc.set_badge.wr s4 target badge) fun s5 e5 => ?_
  subst e5
  have h5 := (scword_blk (v := badge) h4 htS hTA (Or.inr (Or.inl (by
    rw [sc_word_val hP hz (o := layout.sc.BADGE) (by simp [layout.sc.BADGE])]; simp [layout.sc.BADGE])))
    (fun e => by
      have := congrArg UScalar.val e
      rw [sc_word_val hP hz (o := layout.sc.BADGE) (by simp [layout.sc.BADGE]), scCoreA_val hP hz] at this
      simp [layout.sc.BADGE] at this)).1
  have d5 : DMD st H Cs target s4 (L.wr s4 (wa target layout.sc.BADGE) badge) :=
    scw_dmd h4 h0 d4.sym d4.vr htS (by simp [layout.sc.BADGE]) (by simp [layout.sc.BADGE])
      ⟨by simp [layout.sc.BADGE], by simp [layout.sc.BADGE], by simp [layout.sc.BADGE], by simp [layout.sc.BADGE],
        fun e => absurd e (by simp [layout.sc.BADGE])⟩
  have spv : ∀ v : U64, DMR st H Cs Vc target target s
      (L.wr (L.wr s4 (wa target layout.sc.BADGE) badge) (wa target layout.sc.SPORADIC) v) := fun v =>
    d4.trans (DMR.ofDMD (d5.trans (scw_dmd h5 h0 d5.sym d5.vr htS (by simp [layout.sc.SPORADIC])
      (by simp [layout.sc.SPORADIC])
      ⟨by simp [layout.sc.SPORADIC], by simp [layout.sc.SPORADIC], by simp [layout.sc.SPORADIC],
        by simp [layout.sc.SPORADIC], fun e => absurd e (by simp [layout.sc.SPORADIC])⟩)))
  simp only [lift, bind_ok]
  split
  · exact WP.spec_bind (obj.Sc.set_sporadic.wr _ target 1#u64) fun s6 e6 => (WP.spec_ok _).2 (by subst e6; exact spv _)
  · exact WP.spec_bind (obj.Sc.set_sporadic.wr _ target 0#u64) fun s6 e6 => (WP.spec_ok _).2 (by subst e6; exact spv _)

end Fl4ProofsA64.P1.W7.R.ST

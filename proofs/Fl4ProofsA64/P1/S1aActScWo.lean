/-
P1 (aarch64, W36 slot 4): **`configure_flags` as a `DMR target target` step with the narrow footprint `SspWO`** (and `VcTy` kept).

`schedcontext.configure_flags.dmrwo` is S1aCSchedCtlC's `configure_flags.dmr` walk with the footprint `WritesIn s r.1 (SspWO …)` accumulated
next to the `DMR` (`DMD.w` is a `K8.FootD`, `SspWO.ofD`; the migration's `DMV.wo`): the VCPU words written are only the `OWNER_CPU` words,
and no `RUN_VCPU` word. **`schedcontext.configure_flags.vcty`**: so the VCPU typing `VcTy` is kept (`VKeepO.ofSspWO`, `VcTy.keepO`).

Named premises: [P] `P0.ArchTotal`. No new [S]/[J]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aCSchedCtlC

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 16000000 in
/-- **`configure_flags` is a `DMR target target` step** (module docstring). -/
theorem schedcontext.configure_flags.dmrwo (hA : P0.ArchTotal ar) {s : S} (a : A)
    (target cpu budget period max_refills badge flags : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (htS : target ∈ H.scs) (ht0 : target ≠ 0#u64)
    (hcpu : cpu ∈ Cs) (h2 : sporadic.MIN_REFILLS.val ≤ max_refills.val)
    (hm : max_refills.val ≤ absMax (H.scBits target)) (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y)
    (hrv : ∀ p ∈ H.tcbs, L.mem s (runVcpuA p) ≠ 0#u64 → L.mem s (runVcpuA p) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v) :
    schedcontext.configure_flags st ar s a target cpu budget period max_refills badge flags ⦃ r =>
      DMR st H Cs Vc target target s r.1 ∧ WritesIn st s r.1 (SspWO st H Cs Vc s) ⦄ := by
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
      DMR st H Cs Vc target target s r.1 ∧ WritesIn st s r.1 (SspWO st H Cs Vc s)) ?_ ?_
  · split
    · rename_i hb
      have hi0 : i = 0#u64 := by rw [eb] at hb; simpa using hb
      have BK3 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits (insert target Ac)
          (L.wr s2 (scCoreA target) cpu) := ⟨h3.1, h3.2.1, h3.2.2.1.1.x h3.2.2.1.2.1 (h3.2.2.1.2.2.full fun hiT0 _ =>
        ((h3.1.choose_spec.choose_spec.tcbs _ hiT0).ne0 (by rw [hi0]; simp)).elim), h3.2.2.2⟩
      have dN := d12.trans (scw_dmd (p := target) (o := layout.sc.CORE) (v := cpu) h2' h0 d12.sym d12.vr htS
        (by simp [layout.sc.CORE]) (by simp [layout.sc.CORE])
        ⟨by simp [layout.sc.CORE], by simp [layout.sc.CORE], by simp [layout.sc.CORE], by simp [layout.sc.CORE],
          fun e => absurd e (by simp [layout.sc.CORE])⟩)
      exact (WP.spec_ok _).2 ⟨BK3, DMR.ofDMD dN, SspWO.ofD dN.w⟩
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
        ⟨b', (DMR.ofDMD d12).trans ((DMR.ofDMVlive dv hl2).trans (DMR.ofDMD d')),
          SspWO.trans (SspWO.ofD d12.w) (SspWO.trans dv.wo (SspWO.ofD d'.w))⟩
  rintro ⟨s4, a2⟩ ⟨h4, d4, w4⟩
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
  have d6 := fun v : U64 => d5.trans (scw_dmd (p := target) (o := layout.sc.SPORADIC) (v := v) h5 h0 d5.sym d5.vr htS (by simp [layout.sc.SPORADIC])
      (by simp [layout.sc.SPORADIC])
      ⟨by simp [layout.sc.SPORADIC], by simp [layout.sc.SPORADIC], by simp [layout.sc.SPORADIC],
        by simp [layout.sc.SPORADIC], fun e => absurd e (by simp [layout.sc.SPORADIC])⟩)
  have spv : ∀ v : U64, DMR st H Cs Vc target target s
      (L.wr (L.wr s4 (wa target layout.sc.BADGE) badge) (wa target layout.sc.SPORADIC) v) ∧
      WritesIn st s (L.wr (L.wr s4 (wa target layout.sc.BADGE) badge) (wa target layout.sc.SPORADIC) v)
        (SspWO st H Cs Vc s) := fun v =>
    ⟨d4.trans (DMR.ofDMD (d6 v)), SspWO.trans w4 (SspWO.ofD (d6 v).w)⟩
  simp only [lift, bind_ok]
  split
  · exact WP.spec_bind (obj.Sc.set_sporadic.wr _ target 1#u64) fun s6 e6 => (WP.spec_ok _).2 (by subst e6; exact spv _)
  · exact WP.spec_bind (obj.Sc.set_sporadic.wr _ target 0#u64) fun s6 e6 => (WP.spec_ok _).2 (by subst e6; exact spv _)


set_option maxHeartbeats 4000000 in
/-- **`configure_flags` keeps the VCPU typing and every `RUN_VCPU` word** (the narrow footprint, `VKeepO.ofSspWO`). -/
theorem schedcontext.configure_flags.vcty (hA : P0.ArchTotal ar) {s : S} (a : A)
    (target cpu budget period max_refills badge flags : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (htS : target ∈ H.scs) (ht0 : target ≠ 0#u64)
    (hcpu : cpu ∈ Cs) (h2 : sporadic.MIN_REFILLS.val ≤ max_refills.val)
    (hm : max_refills.val ≤ absMax (H.scBits target)) (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y)
    (hrv : ∀ p ∈ H.tcbs, L.mem s (runVcpuA p) ≠ 0#u64 → L.mem s (runVcpuA p) ∈ Vc)
    (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hA' : ScApart H.scs H.scBits OS)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s) :
    schedcontext.configure_flags st ar s a target cpu budget period max_refills badge flags ⦃ r =>
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub r.1 ∧
        (∀ y ∈ H.tcbs, L.mem r.1 (runVcpuA y) = L.mem s (runVcpuA y)) ⦄ :=
  WP.spec_mono (schedcontext.configure_flags.dmrwo hA a target cpu budget period max_refills badge flags h h0 Y VR htS ht0
    hcpu h2 hm hna hrv hVc) fun r ⟨_, w⟩ =>
    have k := VKeepO.ofSspWO h hO hV hA' hv w
    ⟨hv.keepO k, k.run⟩

end Fl4ProofsA64.P1.W7.R.ST

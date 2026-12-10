/-
P4 (DESIGN.md §9), confidentiality **C11-W2 (`ConfWitTopKernelV2`)**: `sev_Pre`, `scheduleV_rr2` and `callKernel_rrV2 .interrupt` are not
vacuous with the active linked VCPU `6`, on the pair of `ConfWitTopKernelVA`/`VB` (no idle TCB, domain time not exhausted: `dz`/`irs`/`irt`
hold by emptiness). `schedule` returns its entry state and switches no VCPU. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitTopKernelVB
import Fl4ProofsA64.P4.ConfTopKernelV2

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

theorem c11k2_sev (q q' : Priority) : sev_Pre wAagS ExL.lo (c11k_s q) (c11k_s q') := by
  have idle : ∀ p x, (c11k_s p).kheap (c11k_s p).idleThread = some (.tcb x) → runnable x.tcbState = false := fun p x h => by
    have h' : (c10s_W loD 1 (some (6, true)) p).kheap idleThreadPtr = some (.tcb x) := h
    rcases c10s_obj h' with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> exact absurd e (by decide)
  exact
    { qs := c11k_chq q, qt := c11k_chq q', vr := c10s_vrel loD 1 (some (6, true)) q q', idle := rfl
      cds := (c11k_arm q q').cds, cdt := (c11k_arm q q').cdt
      dz := fun h => absurd (show maxTime = 0 from h) maxTime_ne, irs := idle q, irt := idle q' }

theorem c11k2_sc (q q' : Priority) : ∀ u ∈ ((awaken : SMonad DetExt Unit) (c11k_s q)).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) (c11k_s q')).1,
    ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
    ∀ z ∈ (armK (fun _ => pure ()) u'.2.curThread (schedulable u'.2.curThread u'.2) u'.2.schedulerAction u'.2).1,
    ∀ z' ∈ (armK (fun _ => pure ()) v'.2.curThread (schedulable v'.2.curThread v'.2) v'.2.schedulerAction v'.2).1,
      ScPre wAagS ExL.lo z.2 z'.2 := fun u hu v hv u' hu' v' hv' z hz z' hz' => by
  obtain rfl := (c11k_awk q u).1 hu
  obtain rfl := (c11k_awk q' v).1 hv
  obtain rfl := chk_out (c11k_slive q) hu'
  obtain rfl := chk_out (c11k_slive q') hv'
  obtain rfl := Set.mem_singleton_iff.mp hz
  obtain rfl := Set.mem_singleton_iff.mp hz'
  exact ⟨tLk, tLk, 7, 7, (c10s_k loD 1 (some (6, true)) q).1, (c10s_k loD 1 (some (6, true)) q').1, rfl, rfl,
    Or.inl ⟨rfl, canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩, Or.inl ⟨canRead_lo (Or.inr rfl), rfl⟩, Iff.rfl⟩

theorem c11k2_witness {q q' : Priority} (hne : q ≠ q') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (c11k_c q) ∧ PasRefined wAagS (c11k_c q') ∧ c11k_c q ≠ c11k_c q' ∧
    (c11k_c q).archState.armCurrentVcpu = some (6, true) ∧ sev_Pre wAagS ExL.lo (c11k_s q) (c11k_s q') ∧
    (∃ x ∈ ((schedule : SMonad DetExt Unit) (c11k_s q)).1, ∃ y ∈ ((schedule : SMonad DetExt Unit) (c11k_s q')).1,
      SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2) ∧
    ∃ a ∈ ((callKernel .interrupt : SMonad DetExt Unit) (c11k_c q)).1, ∃ b ∈ ((callKernel .interrupt : SMonad DetExt Unit) (c11k_c q')).1,
      a.2.archState.armCurrentVcpu = some (6, true) ∧ PasRefined wAagS a.2 ∧ PasRefined wAagS b.2 ∧
      ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 := by
  have pas : ∀ p, PasRefined wAagS (c11k_c p) ∧ PasRefined wAagS (c11k_s p) := fun p =>
    ⟨(c10s_ref loD 1 (some (6, true)) p).of_frame rfl rfl rfl rfl, (c10s_ref loD 1 (some (6, true)) p).of_frame rfl rfl rfl rfl⟩
  have ne : c11k_s q ≠ c11k_s q' := fun h => by
    have e := (c10s_k loD 1 (some (6, true)) q).2.1.symm.trans
      ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (c10s_k loD 1 (some (6, true)) q').2.1)
    exact hne (congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj e)))
  have R : AwRel wAagS ExL.lo (c11k_s q) (c11k_s q') :=
    ⟨(c11k_after hne).1.sched, (c11k_after hne).2, rfl, Or.inl rfl, c11k_aw q, c11k_aw q'⟩
  have S := scheduleV_rr2 wAagS ExL.lo R c10s_distinct hcls_w (c11k2_sev q q') (c11k2_sc q q') (c11k_schm q) (c11k_schm q')
  have act : ∀ p, ∀ x ∈ (evStage .interrupt (c11k_c p)).1, ∀ z ∈ ((schedule : SMonad DetExt Unit) x.2).1, ActOne wAagS z.2 := fun p x hx z hz => by
    rw [(c11k_evS p x).1 hx] at hz
    rw [c11k_sch p hz]
    exact ⟨tLk, (c10s_k loD 1 (some (6, true)) p).1, rfl, fun _ sc h => by cases h; exact canRead_lo (Or.inr rfl)⟩
  have key := callKernel_rrV2 wAagS ExL.lo .interrupt (c11k_hE hne) (fun s1 t1 h _ => by cases (Prod.mk.inj ((c11k_ev q _).1 h)).1)
    (fun x hx => by rw [(c11k_evS q x).1 hx]; exact c11k_aw q) (fun y hy => by rw [(c11k_evS q' y).1 hy]; exact c11k_aw q')
    c10s_distinct hcls_w
    (fun x hx y hy => by rw [(c11k_evS q x).1 hx, (c11k_evS q' y).1 hy]; exact c11k2_sev q q')
    (fun x hx y hy => by rw [(c11k_evS q x).1 hx, (c11k_evS q' y).1 hy]; exact c11k2_sc q q') (act q) (act q')
  have m : ∀ p, ((), c11k_s p) ∈ ((callKernel .interrupt : SMonad DetExt Unit) (c11k_c p)).1 := fun p => by
    rw [callKernel_eq]
    exact bm ⟨(Except.ok (), c11k_s p), (c11k_evS p _).2 rfl, bm ⟨((), c11k_s p), c11k_schm p, c11k_actm p⟩⟩
  have k := (key _ (m q) _ (m q')).reads ⟨rfl, rfl⟩
  exact ⟨wAagS_wfNI, (pas q).1, (pas q').1, (c11k_entry hne).2.2, rfl, c11k2_sev q q',
    ⟨_, c11k_schm q, _, c11k_schm q', S.1, S.2.1, ne⟩,
    _, m q, _, m q', rfl, (pas q).2, (pas q').2, k.1, k.2, ne⟩

end

end Fl4ProofsA64.P4

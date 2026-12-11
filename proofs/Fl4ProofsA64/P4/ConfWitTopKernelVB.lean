/-
P4 (DESIGN.md §9), confidentiality **C11-W1 slice A2 (`ConfWitTopKernelVB`)**: **`callKernel_rrV` is not vacuous with an active linked VCPU**.
On the pair of slice A1 (`.interrupt`, VCPU `6` current and active) all premises of `callKernel_rrV` hold together. The path takes
no IRQ, resumes the current thread and switches no VCPU. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitTopKernelVA

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

theorem c11k_awk (q : Priority) (x : Unit × State DetExt) : x ∈ ((awaken : SMonad DetExt Unit) (c11k_s q)).1 ↔ x = ((), c11k_s q) :=
  whileLoop_stop (cond_nil rfl)

theorem c11k_slive (q : Priority) : isCurDomainExpired (c11k_s q) = false := c11k_live q

/-- Every run of `switchSchedContext` after the event leaves the state: the thread's context is the current one. -/
theorem c11k_sw (q : Priority) {x : Unit × State DetExt} (hx : x ∈ ((switchSchedContext : SMonad DetExt Unit) (c11k_s q)).1) :
    x = ((), c11k_s q) := by
  have hk : (c11k_s q).kheap (c11k_s q).curThread = some (.tcb tLk) := (c10s_k loD 1 (some (6, true)) q).1
  have hd7 : ¬ ((7 : ObjRef) ≠ 7) := by simp
  unfold switchSchedContext at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (7, c11k_s q) := hy1
  rw [e1] at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (1, c11k_s q) := hy2
  rw [e2] at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨x3, hk3, e3⟩ := threadGet_memZ hy3
  have hx3 : x3 = tLk := KernelObject.tcb.inj (Option.some.inj (hk3.symm.trans hk))
  subst hx3
  rw [e3] at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨hv4, hs4⟩ := assertOpt_memZ hy4
  have e4 : y4 = (7, c11k_s q) := Prod.ext (Option.some.inj hv4).symm hs4
  rw [e4] at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have hs5 : y5.2 = c11k_s q := pres_getSC _ _ y5 hy5
  rw [hs5] at h5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 : y6 = ((), c11k_s q) := (whenF_mem hd7 _ _).1 hy6
  rw [e6] at h6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 : y7 = (false, c11k_s q) := hy7
  rw [e7] at h7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  have e8 : y8 = ((), c11k_s q) := (whenF_mem hfF' _ _).1 hy8
  rw [e8] at h8
  rw [(show x = ((), { c11k_s q with curSc := 7 }) from h8)]
  rfl

theorem c11k_swm (q : Priority) : ((), c11k_s q) ∈ ((switchSchedContext : SMonad DetExt Unit) (c11k_s q)).1 := by
  have hk : (c11k_s q).kheap 1 = some (.tcb tLk) := (c10s_k loD 1 (some (6, true)) q).1
  unfold switchSchedContext
  refine bm ⟨(7, c11k_s q), Set.mem_singleton _, bm ⟨(1, c11k_s q), Set.mem_singleton _, ?_⟩⟩
  refine bm ⟨(some 7, c11k_s q), show _ ∈ ((getTcbObjRef Tcb.tcbSchedContext 1 : SMonad DetExt _) (c11k_s q)).1 by
      rw [getTcbObjRef_eq hk]; exact Set.mem_singleton _, ?_⟩
  refine bm ⟨(7, c11k_s q), Set.mem_singleton _, bm ⟨(scT, c11k_s q), gSc_mem (c10s_D7 q), ?_⟩⟩
  refine bm ⟨((), c11k_s q), (whenF_mem (show ¬ ((7 : ObjRef) ≠ 7) by simp) _ _).2 rfl,
    bm ⟨(false, c11k_s q), Set.mem_singleton _, bm ⟨((), c11k_s q), (whenF_mem hfF' _ _).2 rfl, Set.mem_singleton _⟩⟩⟩

/-- `schedule` after the event has exactly the one outcome. -/
theorem c11k_sch (q : Priority) {x : Unit × State DetExt} (hx : x ∈ ((schedule : SMonad DetExt Unit) (c11k_s q)).1) : x = ((), c11k_s q) := by
  obtain ⟨a, ha, c, hc, h⟩ := schedule_split hx
  obtain rfl := (c11k_awk q a).1 ha
  obtain rfl := chk_out (c11k_slive q) hc
  have h' : x ∈ ((scAndTimer : SMonad DetExt Unit) (c11k_s q)).1 := h
  unfold scAndTimer at h'
  obtain ⟨y1, hy1, h1⟩ := bind_mem h'
  obtain rfl := c11k_sw q hy1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (false, c11k_s q) := hy2
  rw [e2] at h2
  exact (whenF_mem hfF' _ _).1 h2

theorem c11k_schm (q : Priority) : ((), c11k_s q) ∈ ((schedule : SMonad DetExt Unit) (c11k_s q)).1 := by
  have sat : ((), c11k_s q) ∈ ((scAndTimer : SMonad DetExt Unit) (c11k_s q)).1 := by
    unfold scAndTimer
    exact bm ⟨((), c11k_s q), c11k_swm q, bm ⟨(false, c11k_s q), Set.mem_singleton _, (whenF_mem hfF' _ _).2 rfl⟩⟩
  unfold schedule
  refine bm ⟨((), c11k_s q), (c11k_awk q _).2 rfl, bm ⟨((), c11k_s q), chk_mem' (c11k_slive q), ?_⟩⟩
  refine bm ⟨(1, c11k_s q), Set.mem_singleton _, bm ⟨(schedulable 1 (c11k_s q), c11k_s q), Set.mem_singleton _, ?_⟩⟩
  exact bm ⟨(.resumeCurThread, c11k_s q), Set.mem_singleton _, sat⟩

theorem c11k_actm (q : Priority) : ((), c11k_s q) ∈ ((activateThread : SMonad DetExt Unit) (c11k_s q)).1 := by
  have hk : (c11k_s q).kheap 1 = some (.tcb tLk) := (c10s_k loD 1 (some (6, true)) q).1
  unfold activateThread
  refine bm ⟨(1, c11k_s q), Set.mem_singleton _, bm ⟨(none, c11k_s q), ?_, bm ⟨((), c11k_s q), (whenF_mem (by simp) _ _).2 rfl,
    bm ⟨(.running, c11k_s q), ?_, Set.mem_singleton _⟩⟩⟩⟩
  · show (none, c11k_s q) ∈ (threadGet Tcb.tcbYieldTo 1 (c11k_s q)).1
    rw [threadGet_eqAD _ hk]
    exact Set.mem_singleton _
  · show (ThreadState.running, c11k_s q) ∈ (threadGet Tcb.tcbState 1 (c11k_s q)).1
    rw [threadGet_eqAD _ hk]
    exact Set.mem_singleton _

theorem c11k_aw (q : Priority) : AwInv wAagS ExL.lo (c11k_s q) where
  rqOk _ h := absurd h (List.not_mem_nil)
  sorted := List.Pairwise.nil
  dom := (c10s_Dinv q).dom
  swDom _ h := (nomatch h)
  cls _ h := absurd h (List.not_mem_nil)
  scRead := (c10s_Dinv q).scRead

theorem c11k_chq (q : Priority) : ChQV wAagS ExL.lo (c11k_s q) :=
  have h := c10s_Dq q
  { dom := h.dom, qdom := h.qdom, fpu := h.fpu, idle := h.idle
    v := { link := h.v.link, vdom := h.v.vdom, lab := h.v.lab, idleT := h.v.idleT, sil := h.v.sil, smask := h.v.smask } }

theorem c11k_arm (q q' : Priority) : ArmPreFV wAagS ExL.lo (c11k_s q) (c11k_s q') :=
  have h := c10s_Darm q q'
  { ct := h.ct, qs := c11k_chq q, qt := c11k_chq q', idle := rfl, vr := c10s_vrel loD 1 (some (6, true)) q q'
    cur := h.cur, bb := h.bb, cds := h.cds, cdt := h.cdt, sw := h.sw, swt := h.swt, nz := fun x => absurd rfl (x.elim id fun ⟨_, e⟩ => (nomatch e))
    diff := h.diff }

/-- **`callKernel_rrV` on a pair with the active linked VCPU `6`**: every premise holds, both runs have an outcome, and the outcomes are
related and different. -/
theorem c11k_callKernel_witness {q q' : Priority} (hne : q ≠ q') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (c11k_c q) ∧ PasRefined wAagS (c11k_c q') ∧ c11k_c q ≠ c11k_c q' ∧
    (c11k_c q).archState.armCurrentVcpu = some (6, true) ∧ (c11k_c q').archState.armCurrentVcpu = some (6, true) ∧
    ∃ a ∈ ((callKernel .interrupt : SMonad DetExt Unit) (c11k_c q)).1, ∃ b ∈ ((callKernel .interrupt : SMonad DetExt Unit) (c11k_c q')).1,
      a.2.archState.armCurrentVcpu = some (6, true) ∧ PasRefined wAagS a.2 ∧ PasRefined wAagS b.2 ∧
      ReadsEquiv wAagS a.2 b.2 ∧ AffectsEquiv wAagS ExL.lo a.2 b.2 ∧ a.2 ≠ b.2 := by
  have pas : ∀ p, PasRefined wAagS (c11k_c p) ∧ PasRefined wAagS (c11k_s p) := fun p =>
    ⟨(c10s_ref loD 1 (some (6, true)) p).of_frame rfl rfl rfl rfl, (c10s_ref loD 1 (some (6, true)) p).of_frame rfl rfl rfl rfl⟩
  have key := callKernel_rrV wAagS ExL.lo .interrupt (c11k_hE hne)
    (fun s1 t1 h _ => by cases (Prod.mk.inj ((c11k_ev q _).1 h)).1)
    (fun x hx => by rw [(c11k_evS q x).1 hx]; exact c11k_aw q) (fun y hy => by rw [(c11k_evS q' y).1 hy]; exact c11k_aw q')
    c10s_distinct hcls_w
    (fun x hx y hy u hu v hv => by
      obtain rfl := (c11k_evS q x).1 hx
      obtain rfl := (c11k_evS q' y).1 hy
      obtain rfl := (c11k_awk q u).1 hu
      obtain rfl := (c11k_awk q' v).1 hv
      exact ⟨(c11k_aw q).dom, (c11k_aw q').dom, fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩)
    (fun x hx y hy u hu v hv u' hu' v' hv' => by
      obtain rfl := (c11k_evS q x).1 hx
      obtain rfl := (c11k_evS q' y).1 hy
      obtain rfl := (c11k_awk q u).1 hu
      obtain rfl := (c11k_awk q' v).1 hv
      obtain rfl := chk_out (c11k_slive q) hu'
      obtain rfl := chk_out (c11k_slive q') hv'
      exact c11k_arm q q')
    (fun x hx y hy u hu v hv u' hu' v' hv' z hz z' hz' => by
      obtain rfl := (c11k_evS q x).1 hx
      obtain rfl := (c11k_evS q' y).1 hy
      obtain rfl := (c11k_awk q u).1 hu
      obtain rfl := (c11k_awk q' v).1 hv
      obtain rfl := chk_out (c11k_slive q) hu'
      obtain rfl := chk_out (c11k_slive q') hv'
      obtain rfl := Set.mem_singleton_iff.mp hz
      obtain rfl := Set.mem_singleton_iff.mp hz'
      exact ⟨tLk, tLk, 7, 7, (c10s_k loD 1 (some (6, true)) q).1, (c10s_k loD 1 (some (6, true)) q').1, rfl, rfl,
        Or.inl ⟨rfl, canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩, Or.inl ⟨canRead_lo (Or.inr rfl), rfl⟩, Iff.rfl⟩)
    (fun x hx z hz => by
      rw [(c11k_evS q x).1 hx] at hz
      rw [c11k_sch q hz]
      exact ⟨tLk, (c10s_k loD 1 (some (6, true)) q).1, rfl, fun _ sc h => by cases h; exact canRead_lo (Or.inr rfl)⟩)
    (fun y hy z hz => by
      rw [(c11k_evS q' y).1 hy] at hz
      rw [c11k_sch q' hz]
      exact ⟨tLk, (c10s_k loD 1 (some (6, true)) q').1, rfl, fun _ sc h => by cases h; exact canRead_lo (Or.inr rfl)⟩)
  have m : ∀ p, ((), c11k_s p) ∈ ((callKernel .interrupt : SMonad DetExt Unit) (c11k_c p)).1 := fun p => by
    rw [callKernel_eq]
    exact bm ⟨(Except.ok (), c11k_s p), (c11k_evS p _).2 rfl, bm ⟨((), c11k_s p), c11k_schm p, c11k_actm p⟩⟩
  have k := (key _ (m q) _ (m q')).reads ⟨rfl, rfl⟩
  have E := c11k_entry hne
  refine ⟨wAagS_wfNI, (pas q).1, (pas q').1, E.2.2, rfl, rfl, _, m q, _, m q', rfl, (pas q).2, (pas q').2, k.1, k.2, fun h => ?_⟩
  have e := (c10s_k loD 1 (some (6, true)) q).2.1.symm.trans
    ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (c10s_k loD 1 (some (6, true)) q').2.1)
  exact hne (congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj e)))

end

end Fl4ProofsA64.P4

/-
P4 (DESIGN.md §9), x86_64 confidentiality **W17 S5 (2/2): `SysCall` at the flag-set root-thread pair** (`ConfEntryCallX`, over `ConfEntryCallRX`; prefix `cewc_`).

The body of `SysCall` at the root is the explicit error reply `cewc_rep` (`cewc_body`): the root's `badge` and message-info registers change, nothing else. It keeps the pair `cewx2_R`-related
(`cewk_upd_R`, the same TCB written in both worlds) and the entry invariant (`cewk_E_upd`), and the finish is the interrupt entry's (`cewx4_stepD/E/G` only need `cewx4_K`). `cewc_event`, `cewc_call`,
`cewc_pair_all`: lockstep and all-pairs NI; the Rust run is `cewt_run_of` at `SysCall` (`hnat`).
* **`witPair_call_closed_x`**: input facts `PasRefined aagWX`, `ReadsEquivX`, `AffectsEquivX` of the two worlds and `w1ht ≠ w1t`; `∃` two Rust runs that return `ok` and end at spec outcomes (`RJ`); and
  **for all** pairs of spec outcomes `ReadsEquivX ∧ AffectsEquivX`.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf`. No [J]/[S]/[W]. New module.
-/
import Fl4Proofs.P4.ConfEntryCallRX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

theorem cewc_rep_eq {σ : State Unit} (h : σ.curThread = rT.bv) :
    cewc_rep σ = {σ with kheap := Function.update σ.kheap σ.curThread (some (.tcb cewc_rootRep))} := by
  unfold cewc_rep updK; rw [h]

theorem cewc_rep_R {s t : State Unit} (hR : cewx2_R s t) (hJs : cewt_J s) :
    cewx2_R (cewc_rep s) (cewc_rep t) := by
  have hJt := cewt_J_R hR hJs
  have hne : s.curThread ≠ idT.bv := by rw [hJs.2.1]; decide
  rw [cewc_rep_eq hJs.2.1, cewc_rep_eq hJt.2.1]
  exact cewk_upd_R hR hne _

theorem cewc_rep_E {s : State Unit} (hE : cewu_E s) (hJ : cewt_J s) : cewu_E (cewc_rep s) := by
  rw [cewc_rep_eq hJ.2.1]
  have hk : s.kheap s.curThread = some (.tcb cewt_rootFip) := by rw [hJ.2.1]; exact hJ.2.2.1
  exact cewk_E_upd hE hk cewc_rootRep.tcbArch

theorem cewc_run_mem (hnd : numDomains = 1) {s : State Unit} (hJ : cewt_J s) {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, ∃ x2 ∈ (checkBudgetRestart x1.2).1,
      (x2.1 = true ∧ x2.2 = x1.2 ∧ x = (Except.ok (), cewc_rep x2.2)) ∨ (x2.1 = false ∧ x = (Except.ok (), x2.2)) := by
  unfold NonDetE.handleE at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  unfold fl4HandleEvent at hy1
  rcases bindE_mem hy1 with ⟨a1, s1, h1, h1'⟩ | ⟨e, s1, h1, e1⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h1
    cases (Prod.mk.inj e').1
  obtain ⟨u1, s1, hts, e1⟩ := liftE_mem h1
  obtain ⟨-, rfl⟩ := Prod.mk.inj e1
  rcases bindE_mem h1' with ⟨restart, s2, h2, h2'⟩ | ⟨e, s2, h2, e2⟩
  swap
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h2
    cases (Prod.mk.inj e').1
  obtain ⟨r1, s2, hcb, e2⟩ := liftE_mem h2
  obtain ⟨er, rfl⟩ := Prod.mk.inj e2
  have er' : restart = r1 := Except.ok.inj er
  subst er'
  refine ⟨(u1, s1), hts, (restart, s2), hcb, ?_⟩
  by_cases hr : restart = true
  · left
    have hs2 : s2 = s1 := Fl4Proofs.P3.SInvB.checkBudgetRestart_true_eq (x := (restart, s2)) hcb hr
    refine ⟨hr, hs2, ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_pos hr] at h2'
    have hJ1 : cewt_J s1 := cewt_J_ts hnd hJ (u1, s1) hts
    have hJ2 : cewt_J s2 := by rw [hs2]; exact hJ1
    have e3 := cewc_body hJ2.1 hJ2.2 y1 h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx
  · right
    have hr' : restart = false := by simpa using hr
    refine ⟨hr', ?_⟩
    unfold NonDetE.whenE at h2'
    rw [if_neg hr] at h2'
    have e3 : y1 = (Except.ok (), s2) := h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx

theorem cewc_event (hnd : numDomains = 1) :
    Rl cewt_P (fun _ s => cewx4_K s ∧ s.reprogramTimer = true)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
        (fun _ => withoutPreemption preemptionPath))) := by
  intro s t hR hP x hx y hy
  obtain ⟨hPE, hJ, hrt⟩ := hP
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := cewc_run_mem hnd hJ hx
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ := cewc_run_mem hnd (cewt_J_R hR hJ) hy
  obtain ⟨-, hR1, hE1, hS1⟩ := cewu_stepA hnd s t hR hPE x1 hx1 y1 hy1
  obtain ⟨hxy, hR2, hr, hE2⟩ := cewu_stepBR hnd x1.2 y1.2 hR1 ⟨hE1, hS1⟩ x2 hx2 y2 hy2
  rcases hxx with ⟨-, e2, ex⟩ | ⟨hf, -⟩
  swap
  · exact absurd hr (by rw [hf]; decide)
  rcases hyy with ⟨-, e2', ey⟩ | ⟨hf, -⟩
  swap
  · exact absurd (hxy ▸ hr) (by rw [hf]; decide)
  subst ex
  subst ey
  obtain ⟨ms, c, k, e⟩ := cewu_ts_out hnd s x1 hx1
  have hJ1 : cewt_J x1.2 := cewt_J_ts hnd hJ x1 hx1
  have hJ2 : cewt_J x2.2 := by rw [e2]; exact hJ1
  have hE2' : cewu_E x2.2 := hE2
  have hEr := cewc_rep_E hE2' hJ2
  refine ⟨rfl, cewc_rep_R hR2 hJ2, hEr.K, ?_⟩
  show x2.2.reprogramTimer = true
  rw [e2, e]; exact hrt

theorem cewc_call (hnd : numDomains = 1) :
    Rl cewt_P (fun _ s => cewx4_K s) (fl4CallKernel true (.syscallEvent .sysCall) : SMonad Unit Unit) := by
  unfold fl4CallKernel
  refine Rl.bind (cewc_event hnd) fun _ => ?_
  exact Rl.bind cewx4_stepD fun _ => Rl.bind (cewx4_stepE hnd) fun _ => cewx4_stepG

/-- **All pairs of spec outcomes** of `SysCall` from the two worlds are `ReadsEquivX ∧ AffectsEquivX`. -/
theorem cewc_pair_all (hnd : numDomains = 1)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP cewt_s0.curThread cewt_s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall cewt_s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall cewt_t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) := by
  intro a ho₁ b ho₂
  unfold fl4KernelEntrySyscall at ho₁ ho₂
  obtain ⟨y1, hy1, w, hw, ho₁⟩ := ho₁
  obtain ⟨y2, hy2, w', hw', ho₂⟩ := ho₂
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewt_R cewt_E w hw w' hw'
  have hNw : cewi_NK w.2 := cewi_nk_fip cewt_NK hw
  have hk : cewt_s0.kheap cewt_s0.curThread = some (.tcb rootTcbV) := by
    show JBootQ.σ1.kheap JBootQ.σ1.curThread = _
    rw [σ1_cur, σ1_kheap]; exact kh1_rT
  have ew := cewk_fip_out hk w hw
  have hLw : cewt_L w.2 := by
    unfold cewt_L
    rw [ew]
    refine ⟨σ1_cur, ?_, ?_⟩
    · show Function.update cewt_s0.kheap cewt_s0.curThread _ rT.bv = _
      rw [show cewt_s0.curThread = rT.bv from σ1_cur, Function.update_self]
      rfl
    · show capOpt (Function.update cewt_s0.kheap cewt_s0.curThread (some (.tcb cewt_rootFip)) rC.bv) [false] = _
      rw [show cewt_s0.curThread = rT.bv from σ1_cur, Function.update_of_ne (show rC.bv ≠ rT.bv by decide)]
      exact cewt_C0
  have hrw : w.2.reprogramTimer = true := by rw [ew]; rfl
  obtain ⟨-, hR', hK⟩ := cewc_call hnd w.2 w'.2 hRw ⟨⟨hEw, hSuf w hw⟩, ⟨hNw, hLw⟩, hrw⟩ a ho₁ b ho₂
  exact ⟨cewxc_reads hR' xExt hK.2.2.1, cewxc_affects hR' xExt hK.2.2.1⟩

/-- **`SysCall` at the flag-set root-thread pair: a closed 0-`[J]`, 0-`[S]` Rust-level two-run non-interference theorem** (module docstring). -/
theorem witPair_call_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP cewt_s0.curThread cewt_s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    (PasRefined aagWX (liftX cewt_s0 xExt) ∧ PasRefined aagWX (liftX cewt_t0 xExt) ∧
      ReadsEquivX aagWX (liftX cewt_s0 xExt) (liftX cewt_t0 xExt) ∧
      AffectsEquivX aagWX ExL.lo (liftX cewt_s0 xExt) (liftX cewt_t0 xExt) ∧ w1ht ≠ w1t) ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 w1t cewt_s0.machineState fl4_abi.syscall.SysCall = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1ht cewt_t0.machineState fl4_abi.syscall.SysCall = ok r₂ ∧
      ((), σ₁') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall cewt_s0).1 ∧
      ((), σ₂') ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall cewt_t0).1 ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall cewt_s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall cewt_t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt)) := by
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  have hnat : NativeSys fl4_abi.syscall.SysCall .sysCall :=
    Or.inl ⟨true, true, true, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩), rfl⟩
  obtain ⟨r₁, σ₁', hr₁, hm₁, hj₁⟩ := cewt_run_of O hFpu hFW hCfg cewt_reach_s0 σ1_nonIdle (fun _ _ => rfl)
    (by show JBootQ.σ1.kheap rT.bv = _; rw [σ1_kheap]; exact kh1_rT) σ1_cur _ _ hnat cewt_hfl_s
  obtain ⟨r₂, σ₂', hr₂, hm₂, hj₂⟩ := cewt_run_of O hFpu hFW hCfg cewt_reach_t0 σ1_nonIdle cewi_hid_cap cewi_hid_rt σ1_cur _ _
    hnat cewt_hfl_t
  exact ⟨⟨cewt_refined, cewt_refinedH, cewt_reads, cewt_affects, cewt_ne⟩, ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, hm₁, hm₂, hj₁, hj₂⟩,
    cewc_pair_all hnd hSuf⟩

end

end Fl4Proofs.P4

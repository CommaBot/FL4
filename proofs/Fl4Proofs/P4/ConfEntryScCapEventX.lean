/-
P4 (DESIGN.md §9), x86_64 confidentiality **W23 S1 block C (2/2): the `SysCall` entry for any body, and the SC-cap `Call` pair** (`ConfEntryScCapEventX`, over `ConfEntryScCapWorldFX`; prefix `cwr_`).

**This is the spec-side half of a closed theorem, not a closed theorem** (the Rust run is Slot 2's).
`cewc_run_mem` / `cewc_event` / `cewc_call` / `cewc_pair_all` (`ConfEntryCallX`) hard-code the body `cewc_rep`. **They are repeated here (`cwx_run_mem`, `cwx_event`, `cwx_call`, `cwx_pair_all`) parameterised over the body**
(`CwBody J B`: the unique outcome `B σ` of `fl4HandleSyscall` under `J σ`, `R`-preservation, `cewu_E`-preservation, flag-preservation, `J` along the clock read); the existing `cewc_*` are the instance at `cewc_rep`.
The merge of the two copies is left to the rule-R refactor (frozen files are not edited).
* `cwr_body`: the SC-cap body (`J σ := ScbH σ cwr_xF rootScV 0`, `B σ := scb_out σ cwr_xF rootScV 0`, from `scb_sys` / `scb_R` / `sce_E`, `sce_out_eq`).
* **`cwr_pair_all`**: from `cwr_sf scl_c scl_m` / `cwr_shf scl_c scl_m` every outcome of the `SysCall` entry pair is `ReadsEquivX ∧ AffectsEquivX lo` after `liftX … xExt`.
Named premises: [P] the clock premise `hSuf` (as `witPair_call_closed_x`), `hnd : numDomains = 1`. No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryScCapWorldFX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

/-- **What the entry needs of a `SysCall` body**: invariant `J`, outcome function `B`. -/
structure CwBodyG (c : Syscall) (J : State Unit → Prop) (B : State Unit → State Unit) : Prop where
  res : ∀ σ, J σ → ∀ y ∈ ((fl4HandleSyscall (Z := Unit) true c : PMonad Unit Unit) σ).1, y = (Except.ok (), B σ)
  jR : ∀ {s t}, cewx2_R s t → J s → J t
  jts : ∀ σ, J σ → ∀ x ∈ (updateTimeStamp σ).1, J x.2
  bR : ∀ {s t}, cewx2_R s t → J s → cewx2_R (B s) (B t)
  bE : ∀ σ, cewu_E σ → J σ → cewu_E (B σ)
  bF : ∀ σ, cewu_E σ → J σ → (B σ).reprogramTimer = σ.reprogramTimer

/-- The `SysCall` body record (Rule R, W26 S5: `CwBodyG` at `.sysCall`). -/
abbrev CwBody (J : State Unit → Prop) (B : State Unit → State Unit) : Prop := CwBodyG .sysCall J B

section
variable {J : State Unit → Prop} {B : State Unit → State Unit}

theorem cwx_run_memG {c : Syscall} (hnd : numDomains = 1) (hB : CwBodyG c J B) {s : State Unit} (hJ : J s) {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, ∃ x2 ∈ (checkBudgetRestart x1.2).1,
      (x2.1 = true ∧ x2.2 = x1.2 ∧ x = (Except.ok (), B x2.2)) ∨ (x2.1 = false ∧ x = (Except.ok (), x2.2)) := by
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
    have hJ2 : J s2 := by rw [hs2]; exact hB.jts s hJ (u1, s1) hts
    have e3 := hB.res s2 hJ2 y1 h2'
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

theorem cwx_run_mem (hnd : numDomains = 1) (hB : CwBody J B) {s : State Unit} (hJ : J s) {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, ∃ x2 ∈ (checkBudgetRestart x1.2).1,
      (x2.1 = true ∧ x2.2 = x1.2 ∧ x = (Except.ok (), B x2.2)) ∨ (x2.1 = false ∧ x = (Except.ok (), x2.2)) :=
  cwx_run_memG hnd hB hJ hx

theorem cwx_eventG {c : Syscall} (hnd : numDomains = 1) (hB : CwBodyG c J B) :
    Rl (fun s => cewu_P s ∧ J s ∧ s.reprogramTimer = true) (fun _ s => cewx4_K s ∧ s.reprogramTimer = true)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
        (fun _ => withoutPreemption preemptionPath))) := by
  intro s t hR hP x hx y hy
  obtain ⟨hPE, hJ, hrt⟩ := hP
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := cwx_run_memG hnd hB hJ hx
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ := cwx_run_memG hnd hB (hB.jR hR hJ) hy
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
  have hJ2 : J x2.2 := by rw [e2]; exact hB.jts s hJ x1 hx1
  have hE2' : cewu_E x2.2 := hE2
  have hrt2 : x2.2.reprogramTimer = true := by rw [e2, e]; exact hrt
  exact ⟨rfl, hB.bR hR2 hJ2, (hB.bE _ hE2' hJ2).K, (hB.bF _ hE2' hJ2).trans hrt2⟩

theorem cwx_event (hnd : numDomains = 1) (hB : CwBody J B) :
    Rl (fun s => cewu_P s ∧ J s ∧ s.reprogramTimer = true) (fun _ s => cewx4_K s ∧ s.reprogramTimer = true)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
        (fun _ => withoutPreemption preemptionPath))) :=
  cwx_eventG hnd hB

theorem cwx_callG {c : Syscall} (hnd : numDomains = 1) (hB : CwBodyG c J B) :
    Rl (fun s => cewu_P s ∧ J s ∧ s.reprogramTimer = true) (fun _ s => cewx4_K s)
      (fl4CallKernel true (.syscallEvent c) : SMonad Unit Unit) := by
  unfold fl4CallKernel
  refine Rl.bind (cwx_eventG hnd hB) fun _ => ?_
  exact Rl.bind cewx4_stepD fun _ => Rl.bind (cewx4_stepE hnd) fun _ => cewx4_stepG

theorem cwx_call (hnd : numDomains = 1) (hB : CwBody J B) :
    Rl (fun s => cewu_P s ∧ J s ∧ s.reprogramTimer = true) (fun _ s => cewx4_K s)
      (fl4CallKernel true (.syscallEvent .sysCall) : SMonad Unit Unit) :=
  cwx_callG hnd hB

/-- **All pairs of outcomes of the `SysCall` entry** from an `R`-related pair with the entry invariant, a body-invariant state after the `FaultIP` write, and the flag. -/
theorem cwx_pair_allG {c : Syscall} (hnd : numDomains = 1) (hB : CwBodyG c J B) {s0 t0 : State Unit} (hR : cewx2_R s0 t0) (hE : cewu_E s0)
    (hrt : s0.reprogramTimer = true)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP s0.curThread s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2)
    (hJ : ∀ w ∈ (fl4SyscallFaultIP s0.curThread s0).1, J w.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true c s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true c t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) := by
  intro a ho₁ b ho₂
  unfold fl4KernelEntrySyscall at ho₁ ho₂
  obtain ⟨y1, hy1, w, hw, ho₁⟩ := ho₁
  obtain ⟨y2, hy2, w', hw', ho₂⟩ := ho₂
  obtain rfl := Set.mem_singleton_iff.1 hy1
  obtain rfl := Set.mem_singleton_iff.1 hy2
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair hR hE w hw w' hw'
  obtain ⟨T, hk, -⟩ := hE.root
  have hk' : s0.kheap s0.curThread = some (.tcb T) := by rw [hE.cur]; exact hk
  have hrw : w.2.reprogramTimer = true := by rw [cewk_fip_out hk' w hw]; exact hrt
  obtain ⟨-, hR', hK⟩ := cwx_callG hnd hB w.2 w'.2 hRw ⟨⟨hEw, hSuf w hw⟩, hJ w hw, hrw⟩ a ho₁ b ho₂
  exact ⟨cewxc_reads hR' xExt hK.2.2.1, cewxc_affects hR' xExt hK.2.2.1⟩

theorem cwx_pair_all (hnd : numDomains = 1) (hB : CwBody J B) {s0 t0 : State Unit} (hR : cewx2_R s0 t0) (hE : cewu_E s0)
    (hrt : s0.reprogramTimer = true)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP s0.curThread s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2)
    (hJ : ∀ w ∈ (fl4SyscallFaultIP s0.curThread s0).1, J w.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) :=
  cwx_pair_allG hnd hB hR hE hrt hSuf hJ

end

/-! ## The SC-cap `Call` body -/

theorem cwr_body (hnd : numDomains = 1) :
    CwBody (fun σ => ScbH σ cwr_xF rootScV 0) (fun σ => scb_out σ cwr_xF rootScV 0) :=
  { res := fun σ h y hy => (scb_sys h y).1 hy
    jR := fun hR h => cwr_J_R hR h
    jts := fun σ h x hx => cwr_J_ts hnd h x hx
    bR := fun hR h => scb_R hR _ _ _
    bE := fun σ hE h => sce_E hE h cwr_sc_hsc cwr_sc_act
    bF := fun σ hE h => by rw [sce_out_eq hE h cwr_sc_hsc cwr_sc_act] }

/-- **`SysCall` at the flag SC-cap pair: all pairs of spec outcomes are `ReadsEquivX ∧ AffectsEquivX lo`.** (The interface theorem of W23 S1.) -/
theorem cwr_pair_all (hnd : numDomains = 1)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf scl_c scl_m).curThread (cwr_sf scl_c scl_m)).1,
      ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_sf scl_c scl_m)).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall (cwr_shf scl_c scl_m)).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) :=
  cwx_pair_all hnd (cwr_body hnd) (cwr_Rf scl_c scl_m) (cwr_E scl_c scl_m) rfl hSuf (fun _ hw => cwr_J_fip cwr_H0 _ hw)

end

end Fl4Proofs.P4

/-
P4 (DESIGN.md §9), x86_64 confidentiality **W25 Slot 3 (3/4): the `SysCall` entry for a body that blocks the root thread, and the self-`Suspend` pair** (`ConfEntrySuspEventX`; prefix `sus_`).

`sus_run_mem` **has the same structure as `cwx_run_mem` (`ConfEntryScCapEventX`) with a different body record**: `CwBodyF` ends in `cewf_B` (the finish from a blocked thread) where `CwBody` asks `bE` (`cewu_E` kept) and `bF`.
The merge is left to the x86 rule-R refactor (frozen files are not edited). The tail is `cewr_call` (`ConfEntryFinIdleRtX`): the scheduler switches to the idle thread.
**Scope**: the performed invocation is the root thread suspending itself; **the kernel writes no reply**.
`sus_cwp_entry`: under `hSuf` every outcome of the entry is the scheduling tail `cwp_tail` run from the body's state (the budget branch is pinned).
Named premises: [P] the clock premise `hSuf`, `hnd : numDomains = 1`. No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntrySuspBodyX

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

/-- **What the entry needs of a blocking `SysCall` body**: invariant `J`, outcome function `B` ending in `cewf_B`. -/
structure CwBodyFG (c : Syscall) (J : State Unit → Prop) (B : State Unit → State Unit) : Prop where
  res : ∀ σ, J σ → ∀ y ∈ ((fl4HandleSyscall (Z := Unit) true c : PMonad Unit Unit) σ).1, y = (Except.ok (), B σ)
  jR : ∀ {s t}, cewx2_R s t → J s → J t
  jts : ∀ σ, J σ → ∀ x ∈ (updateTimeStamp σ).1, J x.2
  bR : ∀ {s t}, cewx2_R s t → J s → cewx2_R (B s) (B t)
  bB : ∀ σ, cewu_E σ → J σ → cewf_B (B σ)

/-- The `SysCall` body record (Rule R: `CwBodyFG` at `.sysCall`). -/
abbrev CwBodyF (J : State Unit → Prop) (B : State Unit → State Unit) : Prop := CwBodyFG .sysCall J B

section
variable {J : State Unit → Prop} {B : State Unit → State Unit}

theorem sus_run_memG {c : Syscall} (hB : CwBodyFG c J B) {s : State Unit} (hJ : J s) {x : Except Unit Unit × State Unit}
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
    rw [ite_eq_left hr] at h2'
    have hJ2 : J s2 := by rw [hs2]; exact hB.jts s hJ (u1, s1) hts
    have e3 := hB.res s2 hJ2 y1 h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx
  · right
    have hr' : restart = false := by simpa using hr
    refine ⟨hr', ?_⟩
    unfold NonDetE.whenE at h2'
    rw [ite_eq_right hr] at h2'
    have e3 : y1 = (Except.ok (), s2) := h2'
    rw [e3] at hx
    exact Set.mem_singleton_iff.1 hx

theorem sus_eventG {c : Syscall} (hnd : numDomains = 1) (hB : CwBodyFG c J B) :
    Rl (fun s => cewu_P s ∧ J s) (fun _ s => cewf_B s)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent c))
        (fun _ => withoutPreemption preemptionPath))) := by
  intro s t hR hP x hx y hy
  obtain ⟨hPE, hJ⟩ := hP
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := sus_run_memG hB hJ hx
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ := sus_run_memG hB (hB.jR hR hJ) hy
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
  have hJ2 : J x2.2 := by rw [e2]; exact hB.jts s hJ x1 hx1
  exact ⟨rfl, hB.bR hR2 hJ2, hB.bB _ hE2 hJ2⟩

/-- **All pairs of outcomes of the entry** from an `R`-related pair with the entry invariant. -/
theorem sus_pair_allG {c : Syscall} (hnd : numDomains = 1) (hB : CwBodyFG c J B) {s0 t0 : State Unit} (hR : cewx2_R s0 t0) (hE : cewu_E s0)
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
  obtain ⟨-, hR', hC⟩ := cewr_call hnd (sus_eventG hnd hB) w.2 w'.2 hRw ⟨⟨hEw, hSuf w hw⟩, hJ w hw⟩ a ho₁ b ho₂
  exact ⟨cewxc_reads hR' xExt hC.D.fpu, cewxc_affects hR' xExt hC.D.fpu⟩

/-- **Every outcome of the entry** is the scheduling tail run from the body's state. -/
theorem sus_cwp_entryG {c : Syscall} (hnd : numDomains = 1) (hB : CwBodyFG c J B) {s : State Unit} (hE : cewu_E s)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2)
    (hJ : ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, J w.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true c s).1,
      ∃ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∃ x1 ∈ (updateTimeStamp w.2).1, a ∈ (cwp_tail (B x1.2)).1 := by
  intro a ha
  unfold fl4KernelEntrySyscall at ha
  obtain ⟨y1, hy1, w, hw, ha⟩ := ha
  obtain rfl := Set.mem_singleton_iff.1 hy1
  unfold fl4CallKernel at ha
  obtain ⟨y, hy, ha⟩ := ha
  have hEw := (cewk_fip_pair (cwp_refl s) hE w hw w hw).2
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := sus_run_memG hB (hJ w hw) hy
  obtain ⟨-, -, hr, -⟩ := cewu_stepBR hnd x1.2 x1.2 (cwp_refl _) ⟨cewu_E_ts hnd hEw x1 hx1, hSuf w hw x1 hx1⟩ x2 hx2 x2 hx2
  rcases hxx with ⟨-, e2, ex⟩ | ⟨hf, -⟩
  swap
  · rw [hf] at hr; exact absurd hr (by decide)
  rw [ex, e2] at ha
  exact ⟨w, hw, x1, hx1, ha⟩


theorem sus_run_mem (hB : CwBodyF J B) {s : State Unit} (hJ : J s) {x : Except Unit Unit × State Unit}
    (hx : x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
      (fun _ => withoutPreemption preemptionPath)) s).1) :
    ∃ x1 ∈ (updateTimeStamp s).1, ∃ x2 ∈ (checkBudgetRestart x1.2).1,
      (x2.1 = true ∧ x2.2 = x1.2 ∧ x = (Except.ok (), B x2.2)) ∨ (x2.1 = false ∧ x = (Except.ok (), x2.2)) :=
  sus_run_memG hB hJ hx

theorem sus_event (hnd : numDomains = 1) (hB : CwBodyF J B) :
    Rl (fun s => cewu_P s ∧ J s) (fun _ s => cewf_B s)
      (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Unit) true (.syscallEvent .sysCall))
        (fun _ => withoutPreemption preemptionPath))) :=
  sus_eventG hnd hB

/-- **All pairs of outcomes of the entry** from an `R`-related pair with the entry invariant. -/
theorem sus_pair_all (hnd : numDomains = 1) (hB : CwBodyF J B) {s0 t0 : State Unit} (hR : cewx2_R s0 t0) (hE : cewu_E s0)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP s0.curThread s0).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2)
    (hJ : ∀ w ∈ (fl4SyscallFaultIP s0.curThread s0).1, J w.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall s0).1,
      ∀ b ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall t0).1,
      ReadsEquivX aagWX (liftX a.2 xExt) (liftX b.2 xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX a.2 xExt) (liftX b.2 xExt) :=
  sus_pair_allG hnd hB hR hE hSuf hJ

/-- **Every outcome of the entry** is the scheduling tail run from the body's state. -/
theorem sus_cwp_entry (hnd : numDomains = 1) (hB : CwBodyF J B) {s : State Unit} (hE : cewu_E s)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2)
    (hJ : ∀ w ∈ (fl4SyscallFaultIP s.curThread s).1, J w.2) :
    ∀ a ∈ (fl4KernelEntrySyscall (Z := Unit) true .sysCall s).1,
      ∃ w ∈ (fl4SyscallFaultIP s.curThread s).1, ∃ x1 ∈ (updateTimeStamp w.2).1, a ∈ (cwp_tail (B x1.2)).1 :=
  sus_cwp_entryG hnd hB hE hSuf hJ

end

/-! ## The self-`Suspend` instance -/

/-- **The root TCB of the two worlds after the entry's `FaultIP` write.** -/
def sus_xF : Tcb :=
  { cwr_xr sus_c sus_m with tcbArch := archTcbContextSet (cewk_fipUc (archTcbContextGet (cwr_xr sus_c sus_m).tcbArch)) (cwr_xr sus_c sus_m).tcbArch }

/-- `SusH` reads the heap, the current thread and the scheduler lists. -/
theorem sus_J_kc {σ σ' : State Unit} {x : Tcb} (h : SusH σ x) (hk : σ'.kheap = σ.kheap) (hc : σ'.curThread = σ.curThread)
    (h1 : σ'.releaseQueue = σ.releaseQueue) (h2 : σ'.readyQueues = σ.readyQueues)
    (h3 : σ'.schedulerAction = σ.schedulerAction) : SusH σ' x :=
  { cur := by rw [hc]; exact h.cur
    tcb := by rw [hk]; exact h.tcb
    ctab := h.ctab
    capReg := h.capReg
    msgReg := h.msgReg
    buf0 := h.buf0
    slot := by rw [hk]; exact h.slot
    fault := h.fault
    yld := h.yld
    rq := by rw [h1]; exact h.rq
    rqs := by rw [h2]; exact h.rqs
    act := by rw [h3]; exact h.act }

theorem sus_J_R {s t : State Unit} {x : Tcb} (hR : cewx2_R s t) (h : SusH s x) : SusH t x :=
  { cur := by obtain ⟨a, r, rfl⟩ := hR; exact h.cur
    tcb := by rw [cewxc_kh_ne hR (by decide)]; exact h.tcb
    ctab := h.ctab
    capReg := h.capReg
    msgReg := h.msgReg
    buf0 := h.buf0
    slot := by rw [cewxc_kh_ne hR (by decide)]; exact h.slot
    fault := h.fault
    yld := h.yld
    rq := by obtain ⟨a, r, rfl⟩ := hR; exact h.rq
    rqs := by obtain ⟨a, r, rfl⟩ := hR; exact h.rqs
    act := by obtain ⟨a, r, rfl⟩ := hR; exact h.act }

theorem sus_body (hnd : numDomains = 1) : CwBodyF (fun σ => SusH σ sus_xF) (fun σ => cewu_post sus_xF σ) :=
  { res := fun σ h y hy => (sus_sys h y).1 hy
    jR := fun hR h => sus_J_R hR h
    jts := fun σ h x hx => by
      obtain ⟨ms, c, k, e⟩ := cewu_ts_out hnd σ x hx
      rw [e]
      exact sus_J_kc h rfl rfl rfl rfl rfl
    bR := fun hR h => cewu_post_R hR (by rw [h.cur]; decide) _
    bB := fun σ hE h => cewu_B_post hE (by rw [h.cur]; exact h.tcb) }

theorem sus_H0 : SusH (cwr_sf sus_c sus_m) (cwr_xr sus_c sus_m) :=
  { cur := rfl, tcb := cwr_hkr _ _, ctab := rfl, capReg := cwr_cap_reg _ _, msgReg := cwr_msg_reg _ _,
    buf0 := by simp [ipcBufOf, cwr_xr, cwr_x1, Notif.setReg, rootTcbV, idleTcbV, initArchTcb],
    slot := cwr_thr sus_c sus_m, fault := rfl, yld := rfl, rq := rfl, rqs := fun _ _ => rfl, act := rfl }

/-- **`SusH` at every outcome of the `FaultIP` write.** -/
theorem sus_J_fip : ∀ w ∈ (fl4SyscallFaultIP (cwr_sf sus_c sus_m).curThread (cwr_sf sus_c sus_m)).1, SusH w.2 sus_xF := by
  intro w hw
  have h := sus_H0
  have hk : (cwr_sf sus_c sus_m).kheap (cwr_sf sus_c sus_m).curThread = some (.tcb (cwr_xr sus_c sus_m)) := by
    rw [h.cur]; exact h.tcb
  have ew := cewk_fip_out hk w hw
  have hn1 : cap_register ≠ faultRegister := by decide
  have hn2 : msg_info_register ≠ faultRegister := by decide
  have hT : Function.update (cwr_sf sus_c sus_m).kheap (cwr_sf sus_c sus_m).curThread (some (.tcb sus_xF)) rT.bv =
      some (.tcb sus_xF) := by
    rw [h.cur, Function.update_self]
  rw [ew]
  refine
    { cur := h.cur
      tcb := ?_
      ctab := h.ctab
      capReg := ?_
      msgReg := ?_
      buf0 := h.buf0
      slot := ?_
      fault := h.fault
      yld := h.yld
      rq := h.rq
      rqs := h.rqs
      act := h.act }
  · exact hT
  · simpa [sus_xF, archTcbContextSet, archTcbContextGet, cewk_fipUc, Function.update_apply, hn1] using h.capReg
  · simpa [sus_xF, archTcbContextSet, archTcbContextGet, cewk_fipUc, Function.update_apply, hn2] using h.msgReg
  · show capOpt (Function.update (cwr_sf sus_c sus_m).kheap (cwr_sf sus_c sus_m).curThread (some (.tcb sus_xF)) rC.bv) [false] = _
    rw [h.cur, Function.update_of_ne (by decide)]; exact h.slot

end

end Fl4Proofs.P4

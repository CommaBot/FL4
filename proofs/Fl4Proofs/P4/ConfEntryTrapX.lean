/-
P4 (DESIGN.md §9), x86_64 confidentiality **W14 S4: the trap-syscall entry at the root-thread pair** (`ConfEntryTrapX`, over `ConfEntryUnknownX`; prefix `cet_`).

`handle_trap_syscall v` (`kernel_entry_reachU45nv` clause `hTr`, `v.val < 256`) ends at `fl4CallKernel true ev` after the `FaultIP` write, where `ev` is `KEvSpec (.trap v)`:
either `.unknownSyscall m` (`trapU`) or `.userLevelFault w1 w2` (`trapF`). Both stages are `updateTimeStamp; checkBudgetRestart; handleFault root f` with the handler `Null`, so the outcome
is `cewu_post` whatever `f` (`cewk_hH`), also across the two cases: the two runs may even take different cases (`cet_event_pair`, over `cewv_body2`).
* `trap_run_of`, `w1_two_runs_trap`: the Rust runs at any `JReachU40` world / the two distinct runs.
* **`witPair_trap_closed_x`**: two different Rust stores (`w1 ≠ w1h`), both runs of `handle_trap_syscall 0` return `ok`, each ends at an `EvOut true` outcome, and every pair of outputs is
  `ReadsEquivX ∧ AffectsEquivX` for `aagWX`.
Named premises: [P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf` (as `witPair_unknown_closed_x`). No [J]/[W]/[S]/IRQ oracle. New module.
-/
import Fl4Proofs.P4.ConfEntryUnknownX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000

section
variable {Z : Type} [StateExt Z]

/-- The event stage of a fault-raising event. -/
def cet_stage (f : Fault) : SMonad Z Unit :=
  updateTimeStamp >>= fun _ => checkBudgetRestart >>= fun restart =>
    NonDet.when (restart = true) (NonDet.gets (fun s : State Z => s.curThread) >>= fun thread => handleFault thread f)

/-- The events a trap syscall raises. -/
def cet_ok (ev : Event) : Prop := (∃ m, ev = .unknownSyscall m) ∨ (∃ w1 w2, ev = .userLevelFault w1 w2)

theorem cet_fault {ev : Event} (h : cet_ok ev) :
    ∃ f, fl4HandleEvent (Z := Z) true ev = NonDetE.liftE (cet_stage f) := by
  rcases h with ⟨m, rfl⟩ | ⟨w1, w2, rfl⟩
  · exact ⟨.unknownSyscallException (BitVec.ofNat 64 m), rfl⟩
  · exact ⟨.userException (w1 &&& mask 32) (w2 &&& mask 28), rfl⟩

theorem cet_event_pair (hnd : numDomains = 1) {ev ev' : Event} (h : cet_ok ev) (h' : cet_ok ev') (s t : State Z) (hR : cewx2_R s t)
    (hP : cewu_P s) :
    ∀ x ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true ev) (fun _ => withoutPreemption preemptionPath)) s).1,
    ∀ y ∈ (ExceptT.run (NonDetE.handleE (fl4HandleEvent (Z := Z) true ev') (fun _ => withoutPreemption preemptionPath)) t).1,
      cewx2_R x.2 y.2 ∧ cewf_B x.2 := by
  intro x hx y hy
  obtain ⟨f, hf⟩ := cet_fault (Z := Z) h
  obtain ⟨f', hf'⟩ := cet_fault (Z := Z) h'
  rw [hf] at hx
  rw [hf'] at hy
  obtain ⟨z, hz, rfl⟩ := cewx4_run_mem hx
  obtain ⟨z', hz', rfl⟩ := cewx4_run_mem hy
  exact cewv_body2 hnd (H := fun thread => handleFault thread f) (H' := fun thread => handleFault thread f') (cewk_hH f f') hR hP z hz z' hz'

end

/-! ## The Rust runs -/

set_option maxHeartbeats 8000000 in
/-- **A Rust run of the trap-syscall entry** at any `JReachU40` world of the witness platform. -/
theorem trap_run_of (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    {s : WSt} {σ : State Unit} (hJ : JReachU40 (L := wL) JBoot.warI1 wAR ipiMR s σ.machineState σ)
    (hct : σ.curThread ≠ σ.idleThread) (v : U64) (hv : v.val < 256) :
    ∃ r ev σ', syscall.handle_trap_syscall wst JBoot.warI1 s σ.machineState v = ok r ∧
      KEvSpec (.trap v) true ev ∧ EvOut true ev σ σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, -⟩ := u40_w1I1 O
  obtain ⟨Z, H, Cs, Ac, Lst, D, J, hX, hCB, hW, hI, hN, hR, hFl, hPg, hSys, hIrq, hUs, hVm, hTr, hSU⟩ :=
    kernel_entry_reachU45nv JBoot.warI1 wAR ipiMR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hFpu hFW hCfg
      noVirt_warI1 hJ
  obtain ⟨r, hr, ev, σ', hk, ho, hrj, -⟩ := outOf_spec (hTr v hct hv)
  exact ⟨r, ev, σ', hr, hk, ho, hrj⟩

theorem w1_two_runs_trap (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4) :
    (∃ r ev σ', syscall.handle_trap_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState 0#u64 = ok r ∧
      KEvSpec (.trap 0#u64) true ev ∧ EvOut true ev JBootQ.σ1 σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    (∃ r ev σ', syscall.handle_trap_syscall wst JBoot.warI1 w1h σ1h.machineState 0#u64 = ok r ∧
      KEvSpec (.trap 0#u64) true ev ∧ EvOut true ev σ1h σ' ∧ RJ (L := wL) JBoot.warI1 wAR r.1 r.2 σ') ∧
    w1h ≠ JBootQ.w1 ∧ σ1h ≠ JBootQ.σ1 :=
  ⟨trap_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle 0#u64 (by decide),
   trap_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle 0#u64 (by decide), w1h_ne, σ1h_ne⟩

theorem cet_ok_of {v : U64} {ev : Event} (h : KEvSpec (.trap v) true ev) : cet_ok ev := by
  cases h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩

/-- **FL4's fifth closed three-label, 0-`[J]` Rust-level two-run non-interference theorem for x86_64** (module docstring): two different Rust stores
(`w1 ≠ w1h`) run `handle_trap_syscall 0`; both return `ok`, each ends at a spec outcome of the `FaultIP` write and `fl4CallKernel true ev` (`EvOut true`, `ev` an unknown syscall or a
user-level fault), and any such pair of outputs is `ReadsEquivX` and `AffectsEquivX` for `aagWX`. -/
theorem witPair_trap_closed_x (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∃ (r₁ r₂ : _) (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit),
      syscall.handle_trap_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState 0#u64 = ok r₁ ∧
      syscall.handle_trap_syscall wst JBoot.warI1 w1h σ1h.machineState 0#u64 = ok r₂ ∧
      KEvSpec (.trap 0#u64) true ev₁ ∧ KEvSpec (.trap 0#u64) true ev₂ ∧
      EvOut true ev₁ JBootQ.σ1 σ₁' ∧ EvOut true ev₂ σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂' ∧
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) ∧
      w1h ≠ JBootQ.w1 := by
  obtain ⟨⟨r₁, ev₁, σ₁', hr₁, hk₁, ho₁, hj₁⟩, ⟨r₂, ev₂, σ₂', hr₂, hk₂, ho₂, hj₂⟩, hne, -⟩ := w1_two_runs_trap O hFpu hFW hCfg
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨w, hw, ho₁'⟩ := ho₁
  obtain ⟨w', hw', ho₂'⟩ := ho₂
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewu_R cewu_E_σ1 w hw w' hw'
  obtain ⟨hR, hA⟩ := cewv_pair_conf2 hnd (cet_event_pair hnd (cet_ok_of hk₁) (cet_ok_of hk₂)) hRw ⟨hEw, hSuf w hw⟩ xExt ((), σ₁') ho₁' ((), σ₂') ho₂'
  exact ⟨r₁, r₂, _, _, σ₁', σ₂', hr₁, hr₂, hk₁, hk₂, ⟨w, hw, ho₁'⟩, ⟨w', hw', ho₂'⟩, hj₁, hj₂, hR, hA, hne⟩

end

end Fl4Proofs.P4

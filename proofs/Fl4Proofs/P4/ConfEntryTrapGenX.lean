/-
P4 (DESIGN.md §9), x86_64 confidentiality **W17 S4c: the trap-syscall closed theorem at every `v < 256`, strong form** (`ConfEntryTrapGenX`, over `ConfEntryStrongRecvX` and `ConfEntryTrapX`; prefix `cetg_`).

`witPair_trap_closed_x` fixes the trap number `0#u64`. Nothing in its proof uses the value: `trap_run_of` already holds for every `v` with `v.val < 256`, and `cet_event_pair` for every pair of trap events (`cet_ok`).
**`witPair_trap_strong`** is the closed theorem for *any* `v₁ v₂ < 256` (the two runs may even trap with different numbers), in the strong form of `ConfEntryStrongRecvX`:
* the input facts `cews_In` (`PasRefined aagWX` of `σ1`, `σ1h`, `ReadsEquivX`, `AffectsEquivX` label `lo`, `w1h ≠ w1`);
* the `∃` Rust runs of `handle_trap_syscall`, both `ok`, each at a `KEvSpec (.trap v) true ev` event and an `EvOut true ev` outcome;
* the `∀`-pair: every pair of outcomes at the two worlds is `ReadsEquivX ∧ AffectsEquivX` for `aagWX`.
Named premises: as `witPair_trap_closed_x` ([P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryStrongRecvX
import Fl4Proofs.P4.ConfEntryTrapX

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000

/-- The `∀`-pair of the trap entry at any two trap numbers. -/
theorem cetg_all (O : JBoot.OpaqueWK) (v₁ v₂ : U64)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit), KEvSpec (.trap v₁) true ev₁ → KEvSpec (.trap v₂) true ev₂ →
      EvOut true ev₁ JBootQ.σ1 σ₁' → EvOut true ev₂ σ1h σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) := by
  intro ev₁ ev₂ σ₁' σ₂' hk₁ hk₂ ho₁ ho₂
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨w, hw, ho₁'⟩ := ho₁
  obtain ⟨w', hw', ho₂'⟩ := ho₂
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewu_R cewu_E_σ1 w hw w' hw'
  exact cewv_pair_conf2 hnd (cet_event_pair hnd (cet_ok_of hk₁) (cet_ok_of hk₂)) hRw ⟨hEw, hSuf w hw⟩ xExt
    ((), σ₁') ho₁' ((), σ₂') ho₂'

/-- **The trap-syscall closed theorem at every `v₁, v₂ < 256`, strong form** (module docstring). -/
theorem witPair_trap_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (v₁ v₂ : U64) (h₁ : v₁.val < 256) (h₂ : v₂.val < 256)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit),
      syscall.handle_trap_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState v₁ = ok r₁ ∧
      syscall.handle_trap_syscall wst JBoot.warI1 w1h σ1h.machineState v₂ = ok r₂ ∧
      KEvSpec (.trap v₁) true ev₁ ∧ KEvSpec (.trap v₂) true ev₂ ∧
      EvOut true ev₁ JBootQ.σ1 σ₁' ∧ EvOut true ev₂ σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit), KEvSpec (.trap v₁) true ev₁ → KEvSpec (.trap v₂) true ev₂ →
      EvOut true ev₁ JBootQ.σ1 σ₁' → EvOut true ev₂ σ1h σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt)) := by
  obtain ⟨r₁, ev₁, σ₁', hr₁, hk₁, ho₁, hj₁⟩ := trap_run_of O hFpu hFW hCfg jReachU40_w1I1 σ1_nonIdle v₁ h₁
  obtain ⟨r₂, ev₂, σ₂', hr₂, hk₂, ho₂, hj₂⟩ := trap_run_of O hFpu hFW hCfg σ1h_jReachU40 σ1_nonIdle v₂ h₂
  exact ⟨cews_in, ⟨r₁, r₂, ev₁, ev₂, σ₁', σ₂', hr₁, hr₂, hk₁, hk₂, ho₁, ho₂, hj₁, hj₂⟩, cetg_all O v₁ v₂ hSuf⟩

end

end Fl4Proofs.P4

/-
P4 (DESIGN.md §9), x86_64 confidentiality **W17 S4b: the strong forms of the unknown-syscall, user-exception, VM-fault and IRQ closed theorems** (`ConfEntryStrongX`, over `ConfEntryStrongRecvX`; prefix `cews_`).

`witPair_{unknown,userExc,vmFault}_closed_x` and `witPair_closed_x` (IRQ, `ConfEntryWitIrqX6`) state `ReadsEquivX ∧ AffectsEquivX` of the two outputs of the two Rust runs only (an `∃`) and do not name the input facts.
Each `*_strong` form is the conjunction of
* the **input facts** of the two worlds (`cews_In` for `σ1`/`σ1h`; for the IRQ pair `cewx5_s0`/`cewx5_t0`: `PasRefined aagWX` of both, `ReadsEquivX`, `AffectsEquivX` label `lo`, `w1h ≠ w1`);
* the **`∃` Rust runs** (the old theorem's, with the output equivalence dropped: it is the third conjunct);
* the **`∀`-pair non-interference**: every pair of spec outcomes (`EvOut`) at the two worlds is `ReadsEquivX ∧ AffectsEquivX` (the module bodies with the outputs universally quantified; the unknown-syscall
  pair quantifies over the events `ev₁`, `ev₂` too).
Pure additive wrappers; no statement of an existing module changes.
Named premises: as the old theorems ([P] `OpaqueWK`, `FpuImplDet`, `FpuWriteDet`, `KCfgFL4`, the clock premise `hSuf`; the IRQ pair also the oracle premise `hL`). No [J]/[W]/[S]. New module.
-/
import Fl4Proofs.P4.ConfEntryStrongRecvX
import Fl4Proofs.P4.ConfEntryUserExcX
import Fl4Proofs.P4.ConfEntryVmFaultX
import Fl4Proofs.P4.ConfEntryUnknownX
import Fl4Proofs.P4.ConfEntryWitIrqX6

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open fl4_core Classical Fl4AcBase Fl4Spec Fl4Proofs.P1 Fl4Proofs.P3 Fl4Proofs.P3.JBootQ Fl4Proofs.P2.Wit Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P3.SInvR.G4 Fl4Proofs.P3.SInvR.G5

noncomputable section

set_option maxHeartbeats 8000000

/-! ## Unknown syscall -/

/-- The `∀`-pair of the unknown-syscall entry: any two event-stage outcomes at the two worlds. -/
theorem cews_unk_all (O : JBoot.OpaqueWK)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    ∀ (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit), KEvSpec (.sysU (-100)#i64) true ev₁ → KEvSpec (.sysU (-100)#i64) true ev₂ →
      EvOut true ev₁ JBootQ.σ1 σ₁' → EvOut true ev₂ σ1h σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt) := by
  intro ev₁ ev₂ σ₁' σ₂' hk₁ hk₂ ho₁ ho₂
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  obtain ⟨m₁, rfl⟩ : ∃ m, ev₁ = .unknownSyscall m := by cases hk₁; exact ⟨_, rfl⟩
  obtain ⟨m₂, rfl⟩ : ∃ m, ev₂ = .unknownSyscall m := by cases hk₂; exact ⟨_, rfl⟩
  obtain ⟨w, hw, ho₁'⟩ := ho₁
  obtain ⟨w', hw', ho₂'⟩ := ho₂
  obtain ⟨hRw, hEw⟩ := cewk_fip_pair cewu_R cewu_E_σ1 w hw w' hw'
  exact cewv_pair_conf2 hnd (cewk_event_pair hnd m₁ m₂) hRw ⟨hEw, hSuf w hw⟩ xExt ((), σ₁') ho₁' ((), σ₂') ho₂'

theorem witPair_unknown_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ w ∈ (fl4SyscallFaultIP JBootQ.σ1.curThread JBootQ.σ1).1, ∀ x ∈ (updateTimeStamp w.2).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit),
      syscall.handle_syscall wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState (-100)#i64 = ok r₁ ∧
      syscall.handle_syscall wst JBoot.warI1 w1h σ1h.machineState (-100)#i64 = ok r₂ ∧
      KEvSpec (.sysU (-100)#i64) true ev₁ ∧ KEvSpec (.sysU (-100)#i64) true ev₂ ∧
      EvOut true ev₁ JBootQ.σ1 σ₁' ∧ EvOut true ev₂ σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ (ev₁ ev₂ : Event) (σ₁' σ₂' : State Unit), KEvSpec (.sysU (-100)#i64) true ev₁ → KEvSpec (.sysU (-100)#i64) true ev₂ →
      EvOut true ev₁ JBootQ.σ1 σ₁' → EvOut true ev₂ σ1h σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt)) := by
  obtain ⟨r₁, r₂, ev₁, ev₂, σ₁', σ₂', hr₁, hr₂, hk₁, hk₂, ho₁, ho₂, hj₁, hj₂, -⟩ := witPair_unknown_closed_x O hFpu hFW hCfg hSuf
  exact ⟨cews_in, ⟨r₁, r₂, ev₁, ev₂, σ₁', σ₂', hr₁, hr₂, hk₁, hk₂, ho₁, ho₂, hj₁, hj₂⟩, cews_unk_all O hSuf⟩

/-! ## User exception -/

theorem witPair_userExc_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ x ∈ (updateTimeStamp JBootQ.σ1).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_user_exception wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState 0#u64 0#u64 = ok r₁ ∧
      syscall.handle_user_exception wst JBoot.warI1 w1h σ1h.machineState 0#u64 0#u64 = ok r₂ ∧
      EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) JBootQ.σ1 σ₁' ∧ EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ σ₁' σ₂' : State Unit, EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) JBootQ.σ1 σ₁' →
      EvOut false (.userLevelFault (0#u64).bv (0#u64).bv) σ1h σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt)) := by
  obtain ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂, -⟩ := witPair_userExc_closed_x O hFpu hFW hCfg hSuf
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  exact ⟨cews_in, ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂⟩,
    fun a b ha hb => cewu_closed hnd cewu_R ⟨cewu_E_σ1, hSuf⟩ xExt ((), a) ha ((), b) hb⟩

/-! ## VM fault -/

theorem witPair_vmFault_strong (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet) (hCfg : KCfgFL4)
    (hSuf : ∀ x ∈ (updateTimeStamp JBootQ.σ1).1, cewx4_Suf x.2) :
    cews_In ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_vm_fault wst JBoot.warI1 JBootQ.w1 JBootQ.σ1.machineState
        (UScalar.mk (getFaultAddressVal (gctState JBootQ.σ1.machineState))) 0#u64 = ok r₁ ∧
      syscall.handle_vm_fault wst JBoot.warI1 w1h σ1h.machineState
        (UScalar.mk (getFaultAddressVal (gctState σ1h.machineState))) 0#u64 = ok r₂ ∧
      EvOut false (.vmFaultEvent .x64DataFault) JBootQ.σ1 σ₁' ∧ EvOut false (.vmFaultEvent .x64DataFault) σ1h σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ σ₁' σ₂' : State Unit, EvOut false (.vmFaultEvent .x64DataFault) JBootQ.σ1 σ₁' →
      EvOut false (.vmFaultEvent .x64DataFault) σ1h σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt)) := by
  obtain ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂, -⟩ := witPair_vmFault_closed_x O hFpu hFW hCfg hSuf
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  exact ⟨cews_in, ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂⟩,
    fun a b ha hb => cewv_pair_conf2 hnd (cewv_event_pair hnd .x64DataFault) cewu_R ⟨cewu_E_σ1, hSuf⟩ xExt ((), a) ha ((), b) hb⟩

/-! ## Interrupt (vector 125) -/

/-- The input facts of the IRQ pair `cewx5_s0`/`cewx5_t0`. -/
def cews_InI : Prop :=
  PasRefined aagWX (liftX cewx5_s0 xExt) ∧ PasRefined aagWX (liftX cewx5_t0 xExt) ∧
    ReadsEquivX aagWX (liftX cewx5_s0 xExt) (liftX cewx5_t0 xExt) ∧
    AffectsEquivX aagWX ExL.lo (liftX cewx5_s0 xExt) (liftX cewx5_t0 xExt) ∧ w1h ≠ JBootQ.w1

theorem cews_inI : cews_InI :=
  ⟨cewx5_refined,
    cewx1_pasRefined
      { cap := cewx1_cwH.cap, st := cewx1_cwH.st, bd := cewx1_cwH.bd, tsc := cewx1_cwH.tsc, sc := cewx1_cwH.sc, obj := cewx1_cwH.obj,
        cdt := cewx1_cwH.cdt, asid := cewx1_cwH.asid, irq := cewx1_cwH.irq },
    cewxc_reads cewx5_R xExt rfl, cewxc_affects cewx5_R xExt rfl, w1h_ne⟩

theorem witPair_irq_strong (hL : ∀ n, irqOracle n = 125) (O : JBoot.OpaqueWK) (hFpu : Sched.FpuImplDet) (hFW : FpuWriteDet)
    (hCfg : KCfgFL4) (hSuf : ∀ x ∈ (updateTimeStamp cewx5_s0).1, cewx4_Suf x.2) :
    cews_InI ∧
    (∃ (r₁ r₂ : _) (σ₁' σ₂' : State Unit),
      syscall.handle_interrupt_entry wst JBoot.warI1 JBootQ.w1 (gaiState cewx5_ms) 125#u64 = ok r₁ ∧
      syscall.handle_interrupt_entry wst JBoot.warI1 w1h (gaiState cewx5_ms) 125#u64 = ok r₂ ∧
      EvOut false .interrupt cewx5_s0 σ₁' ∧ EvOut false .interrupt cewx5_t0 σ₂' ∧
      RJ (L := wL) JBoot.warI1 wAR r₁.1 r₁.2 σ₁' ∧ RJ (L := wL) JBoot.warI1 wAR r₂.1 r₂.2 σ₂') ∧
    (∀ σ₁' σ₂' : State Unit, EvOut false .interrupt cewx5_s0 σ₁' → EvOut false .interrupt cewx5_t0 σ₂' →
      ReadsEquivX aagWX (liftX σ₁' xExt) (liftX σ₂' xExt) ∧ AffectsEquivX aagWX ExL.lo (liftX σ₁' xExt) (liftX σ₂' xExt)) := by
  obtain ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂, -⟩ := witPair_closed_x hL O hFpu hFW hCfg hSuf
  have hnd : numDomains = 1 := (u40_w1I1 O).2.2.1
  exact ⟨cews_inI, ⟨r₁, r₂, σ₁', σ₂', hr₁, hr₂, ho₁, ho₂, hj₁, hj₂⟩,
    fun a b ha hb => cewx5_closed' hnd hL hSuf ((), a) ha ((), b) hb⟩

end

end Fl4Proofs.P4

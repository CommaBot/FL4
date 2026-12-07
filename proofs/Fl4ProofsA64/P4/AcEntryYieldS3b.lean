/-
P4 (DESIGN.md §9), S3b, AArch64: **`handleYield`** (`yield_kept`) and the Rust-level integrity of the Yield entry
(`kernelEntryYield_integrityA`).

The body refinement is `syscallYield_midA` (P3). Premises: its premises (`SysChargeA` [J], [P] `hLimit` and the
platform), the policy flags, [P] `hV` (`numListRegs ≤ 64` at the body's outcomes). New module.
-/
import Fl4ProofsA64.P4.AcEntrySendS3b
import Fl4ProofsA64.P4.AcSched2
import Fl4ProofsA64.P4.AcSched
import Fl4ProofsA64.P3.Stage3MidA

set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3 Fl4AcBase Fl4Spec Fl4SpecA64 Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [LS : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {Lb : Type}

/-- **Yield**: the charge of the head refill and the consumed-time write. -/
theorem yield_kept {aag : PASA Lb} {σ : State Unit} (hm : aag.mayEditReadyQueues) (B : BudP aag σ)
    {x : Unit × State Unit} (h : x ∈ ((fl4HandleYield : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4HandleYield at h
  obtain ⟨⟨p, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : (p, s1) = (σ.curSc, σ) := h1
  rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at h2
  obtain ⟨⟨sc, s2⟩, h3, h4⟩ := bind_mem h2
  have ro1 : IsRO (getSchedContext σ.curSc : SMonad Unit SchedContext) := inferInstance
  have e3 : s2 = σ := ro1.ro σ _ h3
  rw [e3] at h4
  obtain ⟨⟨c, s3⟩, h5, h6⟩ := bind_mem h4
  have e5 : (c, s3) = (σ.consumedTime, σ) := h5
  rw [(Prod.mk.inj e5).2] at h6
  obtain ⟨⟨hd, s4⟩, h7, h8⟩ := bind_mem h6
  have ro2 : IsRO (getRefillHead σ.curSc : SMonad Unit Refill) := by unfold getRefillHead; infer_instance
  have e7 : s4 = σ := ro2.ro σ _ h7
  rw [e7] at h8
  obtain ⟨⟨u, s5⟩, h9, h10⟩ := bind_mem h8
  have R := fl4ChargeBudget_iv hm _ false σ B _ h9
  have F : FrameC s5 x.2 :=
    (inferInstance : IsFC (setScObjRef scConsumedUpdate σ.curSc (sc.scConsumed + c) : SMonad Unit Unit)).fc s5 x
      (by rw [show c = σ.consumedTime from (Prod.mk.inj e5).1] at h10 ⊢; exact h10)
  exact ⟨Integrity.trans R.1 (Integrity.of_frameC F hm), PasRefined.of_frameC R.2 F⟩

section
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}

/-- **Yield: integrity at the Rust entry** (module docstring). -/
theorem kernelEntryYield_integrityA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z)
    (hlimit : fl4MaxReleaseTime = MAX_RELEASE_TIME) (hag : fl4MinBudget = MIN_BUDGET)
    (hconv : Fl4TicksToUsLegacyAgree) (v2 : config_ARM_GIC_V3 = false)
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (number : I64) (rep : Bool) (hnum : number = syscallNumberA .sysYield) (run : kRuns st s (.syscall number rep .sysYield))
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hCharge : SysChargeA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.syscall number rep .sysYield) = ok (s', a') →
      ((), τ) ∈ (kOpA (.syscall number rep .sysYield) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    (aag : PASA Lb) (hmq : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hMax : kernelConfig.maxIRQ = 5375) (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject)
    (hV : ∀ s' a' τp, kBodyA st ar s a (.syscall number rep .sysYield) = ok (s', a') →
      ((), τp) ∈ (kOpA (.syscall number rep .sysYield) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Z.Cs s' a' τp m → τp.archState.armGicvcpuNumlistregs ≤ 64) :
    kCodeA st ar s a (.syscall number rep .sysYield) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ Integrity aag σ τ ∧ PasRefined aag τ)
        (kOpA (.syscall number rep .sysYield) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ := by
  have htc : ∃ x, σ.kheap σ.curThread = some (.tcb x) := by
    obtain ⟨x, hk, -⟩ := I.J.ep.tcb _ I.J.sr.curT
    exact ⟨x, by rw [show σ.curThread = specPtr (LS.curW s) from I.J.sr.sch.curThread]; exact hk⟩
  have hbody := syscallYield_midA hPl Env hlimit hag hconv v2 hLimit number rep hnum I hCharge
  refine kernelEntry_integrityA3 Env.hA hPl arch Env.hCs P _ run hbody hGap aag hmq hact hfire hMax
    (fun τp R => ?_) hV
  refine sysRun_integrity hmq hp hown htc R ?_
  intro Q Rl sb ab τ _ J hpτ hct mem _
  have ownτ : aag.objAbs τ.curThread = aag.subject := by rw [hct]; exact hown
  have htcτ : ∃ x, τ.kheap τ.curThread = some (.tcb x) := by
    obtain ⟨x, hk, -⟩ := J.ep.tcb _ J.sr.curT
    exact ⟨x, by rw [show τ.curThread = specPtr (LS.curW sb) from J.sr.sch.curThread]; exact hk⟩
  have B : BudP aag τ := BudP.ofInv hpτ ownτ htcτ (IpcInvA.ofEntry J.toJStage3EntryA) (vfhSpec_of_entry J.toJStage3A)
  unfold NonDetE.catch at mem
  obtain ⟨⟨res, t1⟩, g1, g2⟩ := bind_mem mem
  have cap : fl4MaxConsumedTicks = maxTicksToUs := by rw [Env.hmax]; rfl
  have g1' : (res, t1) ∈ ((NonDetE.liftE handleYield : PMonad Unit Unit) τ).1 := g1
  rw [← fl4HandleYield_eq_l4v hlimit hag cap hconv] at g1'
  obtain ⟨u, s2, g, e2⟩ := liftE_mem g1'
  rw [(Prod.mk.inj e2).1] at g2
  have et : τp = t1 := (Prod.mk.inj (show ((), τp) = ((), t1) from g2)).2
  rw [et, (Prod.mk.inj e2).2]
  exact yield_kept hmq B g

end

end

end Fl4ProofsA64.P4

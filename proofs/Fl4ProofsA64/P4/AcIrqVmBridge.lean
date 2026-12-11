/-
P4 (DESIGN.md §9), A3, AArch64: **integrity of the interrupt entry when the current thread may run a guest**
(`kernelEntryIrqVm_integrityA`): `kernelEntryIrq_integrityA` (`P4/AcIrqBridge`) with P3's `kernelEntryIrq_recVmGA`
(`P3/Stage3KEntryIrqVmA`) in place of `kernelEntryIrq_recGA`: `SActA` is not needed, `ChargeEntryA` is `ChargeEntryVmA` (the
current thread may be in `runningVM`), and `NoVirtNext` is derived from `irqBudgetEndVmA`. Everything after the body
(`interrupt_integrityA`, `finVm_irqBody`, `vmFin_of_rec`, `sigSet_*`) does not depend on the current thread's state.
The budget step needs the subject to own the current thread (`hown`, for `BudP`), the standard l4v integrity assumption (the
subject is the current thread's label): an interrupt taken while another label's thread is current is out of scope.

Premises (named): those of `kernelEntryIrq_recVmGA` (P3: [P] `IrqEnvA`, `ArchPlat`, [S] `numNodes = 1`, [J] `hCharge`, `hct`,
`hsch`, `line`, [P] `orc`/`hres`), the policy flags, `PasRefined`, [P] `hl` (`numListRegs ≤ 64` at entry), the subject owns the current thread (`hown`, for the budget step's `BudP`). No new [J]/[W]. New module.
-/
import Fl4ProofsA64.P4.AcIrqBridge
import Fl4ProofsA64.P3.Stage3KEntryIrqVmA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4AcBase
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64
open Classical

noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState}


set_option maxHeartbeats 4000000 in
/-- **Integrity of the interrupt entry at the Rust level, for a current thread that may be in `TS_RUNNING_VM`**: `kernelEntryIrq_recVmGA` with `PasRefined` and `Integrity` at
the related spec outcome. Premises beyond the refinement top: `PasRefined` and the policy flags; [P] `hl` (`numListRegs ≤ 64`
at entry; `FinVm` after the body follows, `finVm_irqBody`), the subject owns the current thread (`hown`, for the budget step's `BudP`). `NoVirtNext` is derived
(`noVirtNext_of`).
The entry record `X` replaces `J` (it extends it) and discharges the queue-blocked fact. -/
theorem kernelEntryIrqVm_integrityA {Cs : Set U64} {Clock : A → MachineState → Prop}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (IE : IrqEnvA ar AR')
    (h1 : fl4A64Platform.numNodes = 1)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (hZ : Z.Cs = Cs)
    (hmbA : ∀ a', Fl4MinBudgetAgreeA ar a') (hag : fl4MinBudget = MIN_BUDGET)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (v2 : config_ARM_GIC_V3 = false) (irq : U64)
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hEnt : ChargeEntryVmA st Ac s)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState)
    (hsch : ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      schedulable σ1.curThread σ1 = true)
    (hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m → ChargeEntryVmA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes hPl.ipa m
          r.2.1 r.2.2 τ ⦄)
    (line : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      IrqLineBaseA st s' irq)
    (hres : EntryIrqAgreeA irq)
    (orc : ∀ b s' a' τ,
      (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
      OracleIrqA irq τ)
    (arch : ArchSwFA st ar) (PF : FinPlatA ar AR') {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hGap : ∀ s' a' τ, kBodyA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) = ok (s', a') →
      ((), τ) ∈ (kOpA (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) σ).1 →
      ∀ m', A64RelS3at st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m m' → SchedGapFreeA st m' s' a' τ ar tm view)
    {Lb : Type} (aag : PASA Lb) (hm : aag.mayEditReadyQueues) (hact : aag.mayActivate) (hfire : aag.mayFireTimers)
    (hsend : aag.maySendIrqs) (hP : PasRefined aag σ) (hl : σ.archState.armGicvcpuNumlistregs ≤ 64)
    (hown : aag.objAbs σ.curThread = aag.subject) :
    kCodeA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
      StepPostA (fun s' a' τ => KExitA st ar AR' hPl.ipa m s' a' τ ∧ PasRefined aag τ ∧ Integrity aag σ τ)
        (fl4CallKernel kLimitA view false .interrupt) σ out ⦄ := by
  refine WP.spec_mono (kernelEntryIrq_recVmGA hA hPl IE h1 hCs hZ hmbA hag hmax htu v2 irq X.toJStage3A noSwitch hvp P hClock hnd V C CI R Act hNow hAr hEnt hni hct hsch hCharge line hres orc arch PF hGap) fun _ h => ?_
  obtain ⟨τ, hmem, hk⟩ := h
  have htc : ∃ x, σ.kheap σ.curThread = some (.tcb x) := by
    obtain ⟨x, hk, -⟩ := X.toJStage3A.ep.tcb _ X.toJStage3A.sr.curT
    exact ⟨x, by rw [X.toJStage3A.sr.sch.curThread]; exact hk⟩
  have hB : BudP aag σ := BudP.ofInv hP hown htc (IpcInvA.ofEntry X) (vfhSpec_of_entry X.toJStage3A)
  obtain ⟨⟨b, s', a'⟩, hrun, τ0, hspec, hJq, -⟩ := spec_existsA
    (X.toJStage3A.irqBudgetEndVmA noSwitch hvp P hClock hnd V C CI R Act hNow hAr hmbA hEnt hni hct hsch hCharge)
  have hy0 : ∀ x ∈ (fl4UpdateTimestamp (Z := Unit) σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1,
      y = (b, τ0) := fun x hx y hy => by
    have hm : y ∈ (((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ).1 := ⟨x, hx, hy⟩
    rw [hspec] at hm
    exact Set.mem_singleton_iff.1 hm
  have hNV : ∀ x ∈ (fl4UpdateTimestamp (Z := Unit) σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1,
      NoVirtNext y.2 := fun x hx y hy => by
    rw [hy0 x hx y hy]
    exact noVirtNext_of IE.hMax (line b s' a' τ0 hrun hspec).num hres (orc b s' a' τ0 hrun hspec).1
  have hV : ∀ x ∈ (fl4UpdateTimestamp (Z := Unit) σ).1, ∀ y ∈ ((fl4CheckBudget : SMonad Unit Bool) x.2).1,
      VmFin y.2 := fun x hx y hy => by
    obtain ⟨F, c⟩ := tsFrame hx
    have ea := (fl4CheckBudget_sg (hB.fck F c) hy).arch
    rw [hy0 x hx y hy] at ea ⊢
    obtain ⟨_, _, _, _, Jq⟩ := hJq
    exact vmFin_of_rec Jq (by rw [ea, F.arch]; exact hl)
  have hI : SigInv aag (sigSet σ) σ :=
    { pas := hP, qb := sigSet_queueBlocked IE.hMax X.toJStage3A, bs := sigSet_boundShape IE.hMax X.toJStage3A, bnd := sigSet_bound σ }
  have key := interrupt_integrityA hm hact hfire hsend kLimitA view σ ⟨⟨hI, sigSet_nodesIn σ⟩, hB, hNV,
    finVm_irqBody hm hact hfire hsend kLimitA view hI (sigSet_nodesIn σ) hB hV hNV⟩ ((), τ)
    (by rw [← fl4CallKernel_interruptA]; exact hmem)
  exact ⟨τ, hmem, hk, key.2, key.1⟩


end

end Fl4ProofsA64.P4

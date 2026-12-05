/-
P3 (aarch64, A64-P4 irqtop, S3-S4): **the interrupt kernel-entry top.**

* `fl4CallKernel_interruptA`: the spec's `call_kernel` for the interrupt event is `fl4AcceptedIrqBody` of
  `fl4MaybeHandleInterrupt false` followed by `fl4Finish` (`handleE` of a `liftE` is the body; the handler is dead).
* `kernelEntryIrq_recGA`: `kernelEntry_recGA` at `.interrupt`: FL4's `handle_interrupt_entry` refines the spec's
  `call_kernel` interrupt path and the next entry's record holds (`KExitA`). Its `hbody` is `interruptBodyA`.

Named premises: those of `interruptBodyA` (`P3/Stage3KEntryIrqBodyA`) and of `kernelEntry_recGA` ([P] `ArchSwFA`,
`FinPlatA`; [J] `hGap`; [S4] `hNat`). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryIrqBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- **The spec's interrupt `call_kernel`** (module docstring). -/
theorem fl4CallKernel_interruptA (limit : Nat) (view : State Unit → Fl4TimerView) :
    fl4CallKernel (Z := Unit) limit view false .interrupt =
      (fl4AcceptedIrqBody (fl4MaybeHandleInterrupt (Z := Unit) false) >>= fun _ => fl4Finish limit view) := by
  funext σ
  unfold fl4CallKernel fl4HandleEvent withoutPreemption fl4AcceptedIrqBody fl4Finish
  simp only [NonDetE.handleE, NonDetE.liftE, ExceptT.run_mk, ExceptT.run_lift]
  have bb : ∀ {α β : Type} (m : NonDet (State Unit) α) (f : α → NonDet (State Unit) β),
      NonDet.bind m f = (m >>= f) := fun _ _ => rfl
  have mm : ∀ {α β : Type} (f : α → β) (m : NonDet (State Unit) α),
      (f <$> m) = (m >>= fun a => pure (f a)) := fun _ _ => rfl
  simp only [bb, mm]
  rw [nd_bind_assocSc, nd_bind_assocSc]
  have pp : ∀ {α : Type} (a : α), (NonDet.pure a : NonDet (State Unit) α) = pure a := fun _ => rfl
  simp only [pp, nd_pure_bindA]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The interrupt kernel-entry top** (module docstring). -/
theorem kernelEntryIrq_recGA {Cs : Set U64} {Clock : A → MachineState → Prop}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (IE : IrqEnvA ar AR')
    (h1 : fl4A64Platform.numNodes = 1)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (hZ : Z.Cs = Cs)
    (hmbA : ∀ a', Fl4MinBudgetAgreeA ar a') (hag : fl4MinBudget = MIN_BUDGET)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (v2 : config_ARM_GIC_V3 = false) (irq : U64)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hEnt : ChargeEntryA st Ac s)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState)
    (hsch : ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      schedulable σ1.curThread σ1 = true)
    (hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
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
    (hNat : ∀ s' a' τ, kBodyA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) = ok (s', a') →
      ((), τ) ∈ (kOpA (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    kCodeA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4CallKernel kLimitA view false .interrupt) σ out ⦄ := by
  rw [fl4CallKernel_interruptA]
  exact kernelEntry_recGA hA hPl arch hCs PF s a σ (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) trivial
    (interruptBodyA hA hPl IE h1 hCs hZ hmbA hag hmax htu v2 irq J sact noSwitch hvp P hClock hnd V C CI R Act hNow
      hAr hEnt hni hct hsch hCharge line hres orc) hGap hNat

end

end

end Fl4ProofsA64.P3

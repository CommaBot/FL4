/-
P3 (aarch64, A64 P6 guest-A A3): **the interrupt entry's budget prefix at a state whose current thread may be
`TS_RUNNING_VM`**.

`SActA.f2` (the current thread is running, restarting, inactive or idle) and `ChargeEntryA.nvm` (the current thread is not
in `TS_RUNNING_VM`) are the only places the interrupt entry's budget prefix excludes a guest-run caller; neither
`SActA` (87 users) nor `ChargeEntryA` is edited:

* the definitions `SActVmA` (`SActA` with `runningVM` allowed), `ChargeEntryVmA` (`ChargeEntryA` without `nvm`) and
  `JStage3A.timestampVmA` are in `P3/Stage3KEntryBudgetRecA`, where `JStage3A.timestampA` is now their corollary (`SActA`
  and `ChargeEntryA` themselves are not edited);
* `JStage3A.irqBudgetEndVmA`, `interruptBodyVmA`, `kernelEntryIrq_recVmGA`: `irqBudgetEndA`, `interruptBodyA` and
  `kernelEntryIrq_recGA` at such a state (A64 P1's `sched.charge_budget.rpwC` needs no `nvm`: `Runnable` includes
  `TS_RUNNING_VM`; `JStage3A.canBlock` splits it).

Named premises: those of `JStage3A.timestampA` (`P3/Stage3KEntryBudgetRecA`); no new [J] / [P] / [S]. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryIrqTopA
import Fl4ProofsA64.P3.Stage3TsBA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **The interrupt entry's budget prefix ends in the body-end facts, at a guest-run current thread** (`JStage3A.irqBudgetEndA` with `timestampVmA` and `ChargeEntryVmA`). -/
theorem JStage3A.irqBudgetEndVmA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a') (hEnt : ChargeEntryVmA st Ac s)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState)
    (hsch : ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      schedulable σ1.curThread σ1 = true)
    (hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryVmA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    (do let (s1, a1) ← sched.update_timestamp st ar s a; sched.check_budget st ar s1 a1) ⦃ r => ∃ τ,
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ BodyOKA τ m ⦄ := by
  obtain ⟨⟨s1, a1⟩, hu, σ1, e1, J1, FK1, V1, CI1, R1, Act1, Cl1, Ent1, -⟩ :=
    spec_existsA (J.timestampVmA hvp P hClock hnd V C CI R Act hNow hAr)
  have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u => by
    rw [FK1.2.1]; exact noSwitch u
  rw [hu, bind_ok]
  try simp only [uncurry_apply_pair]
  have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans
      e1)))).2.symm
  have csc : σ1.curSc = σ.curSc := by rw [eσ1]; rfl
  have act1 : σ1.schedulerAction = σ.schedulerAction := by rw [eσ1]; rfl
  have ct1 : σ1.curThread = σ.curThread := by rw [eσ1]; rfl
  have kh1 : σ1.kheap = σ.kheap := by rw [eσ1]; rfl
  have hni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [csc]; exact hni
  obtain ⟨b, dec, spec, off⟩ := spec_existsA (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc a1 (hmb a1))
  cases b
  · refine WP.spec_mono (hCharge s1 a1 σ1 hu e1 J1 (Ent1 hEnt) V1 CI1 R1 Act1 Cl1 spec) ?_
    rintro r ⟨τ, h, Q⟩
    exact ⟨τ, by rw [nd_bind_oneSc e1]; exact h, Q,
      bodyOKA_chargedA V1 hni1 (fl4CheckBudget_chargedA (hsch σ1 e1 spec) spec h)⟩
  · obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
    rw [code, WP.spec_ok]
    refine ⟨σ1, by rw [nd_bind_oneSc e1]; exact cb, J1.toQA, ?_⟩
    exact ⟨⟨V1, fun y n _ _ _ => ⟨R1, off rfl R1⟩, fun hr x hx =>
        hct (by rw [← act1]; exact hr) x (by rw [← kh1, ← ct1]; exact hx)⟩,
      fun t e => absurd e (sw1 t), fun h => hni1 h,
      fun y k hk _ _ hc o ho => J1.ownerA y k hk hc o ho⟩

set_option maxHeartbeats 4000000 in
/-- **The interrupt entry's body at the record, at a guest-run current thread** (`interruptBodyA`). -/
theorem interruptBodyVmA {Cs : Set U64} {Clock : A → MachineState → Prop}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (IE : IrqEnvA ar AR')
    (h1 : fl4A64Platform.numNodes = 1)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (hZ : Z.Cs = Cs)
    (hmbA : ∀ a', Fl4MinBudgetAgreeA ar a') (hag : fl4MinBudget = MIN_BUDGET)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (v2 : config_ARM_GIC_V3 = false) (irq : U64)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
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
      OracleIrqA irq τ) :
    kBodyA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ r =>
      StepPostA (fun s' a' τ => A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m)
        (kOpA (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false))) σ r ⦄ := by
  have budget := J.irqBudgetEndVmA noSwitch hvp P hClock hnd V C CI R Act hNow hAr hmbA hEnt hni hct hsch hCharge
  have e : kBodyA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) =
      (do let (_, s', a') ← (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0)
          interrupt.handle_interrupt st ar s' a' irq) := by
    simp only [kBodyA, Std.bind_assoc, uncurry_apply_pair]
    first | (congr 1; done) | (congr 1; funext x; obtain ⟨_, _⟩ := x; rfl)
  rw [e]
  refine WP.spec_bind (reachedResultA budget) ?_
  rintro ⟨b, s', a'⟩ ⟨budgetEq, τ, bspec, JQ, B0⟩
  simp only [uncurry_apply_pair]
  obtain ⟨Q1, Rl1, co1, cs1, J0⟩ := JQ
  have Ln : IrqLineA st s' irq := (line b s' a' τ budgetEq bspec).toLine hres
  obtain ⟨hor, hom⟩ := orc b s' a' τ budgetEq bspec
  have hCs' : ∀ c ∈ ({ Z with Q := Q1, R := Rl1, curOf := co1, curScOf := cs1 } : XSetsA).Cs,
      c.val < fl4A64Platform.numNodes := fun c hc => hCs c (hZ ▸ hc)
  have J1 := J0.of_machA J0.j.1.ar (irqBumpA τ.machineState) rfl
  have J' := J1.arSwapA (AR' := withMRA AR' (fun _ _ => True) (irqBumpA τ.machineState)) ⟨J0.j.1.ar, trivial⟩
  have B1 : BodyOKA { τ with machineState := irqBumpA τ.machineState } m := B0.msA rfl
  refine WP.spec_mono (J'.handleInterruptA hA hPl IE.K hCs' h1 IE.hMax
    (fun a'' => WP.spec_mono (hmbA a'') fun mb h => h.trans hag) hmax htu irq Ln) ?_
  rintro r ⟨σ'', mem2, ⟨Q2, Rl2, co2, cs2, J2⟩, sw, bd, hcs⟩
  have B2 : BodyOKA σ'' m :=
    ⟨bd B1.toBodyExitA, sw B1.sw, fun h => by rw [hcs] at h ⊢; exact B1.scNotIdle h,
      fun y k hk _ _ hc o ho => J2.ownerA y k hk hc o ho⟩
  refine ⟨σ'', ?_, A64RelS3.ofJ (J2.arSwapA (AR' := AR') J2.j.1.ar.1) B2 hZ⟩
  show ((), σ'') ∈ ((fl4AcceptedIrqBody (fl4MaybeHandleInterrupt (Z := Unit) false)) σ).1
  unfold fl4AcceptedIrqBody
  rw [← nd_bind_assocSc, nd_bind_oneSc bspec]
  unfold fl4MaybeHandleInterrupt
  refine mem_bind_ndD (x := (some (BitVec.ofNat 13 irq.val),
      ({ τ with machineState := irqBumpA τ.machineState } : State Unit)))
    (getActiveIRQ_memA τ _ hor hom) ?_
  have e := congrFun (fl4HandleInterrupt_eq_l4v (Z := Unit) v2 (BitVec.ofNat 13 irq.val))
    ({ τ with machineState := irqBumpA τ.machineState } : State Unit)
  show ((), σ'') ∈ (fl4HandleInterrupt (Z := Unit) (BitVec.ofNat 13 irq.val)
    ({ τ with machineState := irqBumpA τ.machineState } : State Unit)).1
  rw [e]
  exact mem2

set_option maxHeartbeats 4000000 in
/-- **The interrupt kernel-entry top at a guest-run current thread** (`kernelEntryIrq_recGA` with `ChargeEntryVmA`; the post is `KExitA`, so `hNat` (the post-schedule current thread is not in `runningVM`) stays: the resume of a guest is A1's). -/
theorem kernelEntryIrq_recVmGA {Cs : Set U64} {Clock : A → MachineState → Prop}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (IE : IrqEnvA ar AR')
    (h1 : fl4A64Platform.numNodes = 1)
    (hCs : ∀ c ∈ Cs, c.val < fl4A64Platform.numNodes) (hZ : Z.Cs = Cs)
    (hmbA : ∀ a', Fl4MinBudgetAgreeA ar a') (hag : fl4MinBudget = MIN_BUDGET)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (v2 : config_ARM_GIC_V3 = false) (irq : U64)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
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
    (hNat : ∀ s' a' τ, kBodyA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) = ok (s', a') →
      ((), τ) ∈ (kOpA (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) σ).1 →
      A64RelS3 st AR' ar hPl.ipa fl4A64Platform.numNodes Cs s' a' τ m → ∀ τ1 τ2,
      ((), τ1) ∈ (fl4Schedule kLimitA view τ).1 → ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    kCodeA st ar s a (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4CallKernel kLimitA view false .interrupt) σ out ⦄ := by
  rw [fl4CallKernel_interruptA]
  exact kernelEntry_recGA hA hPl arch hCs PF s a σ (.interrupt irq (fl4MaybeHandleInterrupt (Z := Unit) false)) trivial
    (interruptBodyVmA hA hPl IE h1 hCs hZ hmbA hag hmax htu v2 irq J noSwitch hvp P hClock hnd V C CI R Act hNow
      hAr hEnt hni hct hsch hCharge line hres orc) hGap hNat

end

end

end Fl4ProofsA64.P3

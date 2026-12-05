/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **`syscall.budget_ok` at the syscall-entry record**.

* `JSyscallA.budgetOkSysA`: as `JStage3A.budgetOkA`, and a `true` result is at a `JSyscallA` again (the timestamp keeps
  the action, the current thread and its SC; `OffOKA` from the sufficient head). The `false` branch is `hCharge` as
  before and its result is `false` (`fl4CheckBudgetRestart_falseA`).
* `JSyscallA.budgetOkTrueA`: the same at a reached `true` outcome.
* (ruling (c)) Both also give `CounterStepA` at the `true` outcome (`fl4UpdateTimestamp_cntA`, from [P] `hC`, the raw
  counter oracle is monotone); the decode tops take it as `hCnt`.

Named premises: those of `budgetOkA` (`hvp`, the clock, `hCharge`); [P] `hC`. New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryArmsA
import Fl4ProofsA64.P3.Stage3KEntryP1A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-! ## The timestamp and the budget decision -/

theorem fl4UpdateTimestamp_fieldsA {σ σ1 : State Unit}
    (e : fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False)) :
    σ1.schedulerAction = σ.schedulerAction ∧ σ1.curSc = σ.curSc ∧ σ1.curThread = σ.curThread ∧
      σ1.kheap = σ.kheap := by
  have eτ := fl4UpdateTimestamp_eqA σ
  rw [e] at eτ
  have h : σ1 = fl4TimestampState (rawNextA σ.machineState)
      { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- (ruling (c), 2026-12-04) After the timestamp the counter step holds, from the oracle's monotonicity ([P] `hC`). -/
theorem fl4UpdateTimestamp_cntA {σ σ1 : State Unit}
    (e : fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False))
    (hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1)) : CounterStepA σ1 := by
  have eτ := fl4UpdateTimestamp_eqA σ
  rw [e] at eτ
  have h : σ1 = fl4TimestampState (rawNextA σ.machineState)
      { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  rw [h]
  exact hC _

theorem mem_bind_pureA {α β : Type} {m : Fl4Spec.NonDet (State Unit) α} {b : β} {σ : State Unit}
    {r : β × State Unit} (h : r ∈ ((m >>= fun _ => (pure b : Fl4Spec.NonDet (State Unit) β)) σ).1) :
    r.1 = b := by
  obtain ⟨x, -, hx⟩ := mem_bindA.1 h
  rw [nd_pure_applySc] at hx
  exact congrArg Prod.fst (Set.mem_singleton_iff.1 hx)

/-- **An insufficient head: `check_budget_restart` answers `false`.** -/
theorem fl4CheckBudgetRestart_falseA {σ1 : State Unit} {r : Bool × State Unit}
    (spec : fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False))
    (h : r ∈ (fl4CheckBudgetRestart (Z := Unit) σ1).1) : r.1 = false := by
  unfold fl4CheckBudgetRestart at h
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 h
  have hx1 : x.1 = false := by
    unfold fl4CheckBudget at hx
    rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc spec] at hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hx
    rw [nd_gets_bindSc] at hx
    exact mem_bind_pureA hx
  rw [nd_gets_bindSc] at hr
  obtain ⟨y, -, hy⟩ := mem_bindA.1 hr
  exact (mem_bind_pureA hy).trans hx1

/-! ## `budget_ok` at the syscall-entry record -/

section budget
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **`syscall.budget_ok` at the syscall-entry record**: as `JStage3A.budgetOkA`, and a `true` result is at the
syscall-entry record again. -/
theorem JSyscallA.budgetOkSysA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (C : CounterStepA σ)
    (hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1))
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget_restart st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudgetRestart (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    syscall.budget_ok st ar s a ⦃ r => ∃ τ, fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧
      (r.1 = true → JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar nA)) r.2.1 r.2.2 τ m ∧ CounterStepA τ) ⦄ := by
  unfold syscall.budget_ok
  obtain ⟨⟨s1, a1⟩, hu, σ1, e1, J1, sa1, -, V1, CI1, R1, Act1, Cl1, Ent1⟩ :=
    spec_existsA (J.toJStage3A.timestampA J.sact J.noSwitch hvp P hClock hnd J.validTime C J.curInv
      J.offReady J.actIdle hNow hAr)
  rw [hu, bind_ok]
  try simp only [uncurry_apply_pair]
  obtain ⟨b, dec, spec, off⟩ := spec_existsA
    (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc a1 (hmb a1))
  have lift' : ∀ (r : Bool) (τ : State Unit), fl4CheckBudgetRestart (Z := Unit) σ1 = ({(r, τ)}, False) →
      fl4BudgetOk (Z := Unit) σ = ({(r, τ)}, False) := fun r τ h => by
    unfold fl4BudgetOk
    rw [nd_bind_oneSc e1]
    exact h
  cases b
  · refine WP.spec_mono (hCharge s1 a1 σ1 hu e1 J1 (Ent1 J.chargeEntryA) V1 CI1 R1 Act1 Cl1 spec) ?_
    rintro r ⟨τ, h, Q⟩
    refine ⟨τ, lift' _ _ h, Q, fun hr => ?_⟩
    have := fl4CheckBudgetRestart_falseA spec (r := (r.1, τ)) (by rw [h]; exact Set.mem_singleton _)
    exact absurd (this.symm.trans hr) (by decide)
  · obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
    unfold sched.check_budget_restart
    rw [code, bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (sched.cur_thread.spec s1) ?_
    intro t _
    simp only [↓reduceIte, WP.spec_ok]
    obtain ⟨x, hk⟩ := J1.sinv.curTcb
    refine ⟨σ1, lift' _ _ ?_, J1.toQA, fun _ => ?_⟩
    · unfold fl4CheckBudgetRestart
      rw [nd_bind_oneSc cb, nd_gets_bindSc, nd_bind_oneSc (show getThreadState (Z := Unit) σ1.curThread σ1 =
        ({(x.tcbState, σ1)}, False) from threadGet_eqSc _ hk)]
      simp only [Fl4Spec.NonDet.when, not_true_eq_false, false_and, ↓reduceIte]
      exact (nd_pure_bindSc () (fun _ => pure true) σ1).trans rfl
    · have fl := fl4UpdateTimestamp_fieldsA e1
      have htZ : L.curW s1 ∈ Z.T := J1.sr.curT
      have ct1 : σ1.curThread = specPtr (L.curW s1) := J1.j.1.sch.curThread
      have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
      have eC : L.curW s1 = L.curW s := specPtr_inj (ct1.symm.trans (fl.2.2.1.trans ct))
      obtain ⟨x0, hkx, -⟩ := J.ep.tcb _ J.sr.curT
      have hr0 : runnable x0.tcbState = true :=
        (runnable_iffA ((J.ep.at_tcb J.sr.curT hkx).st)).1 J.running
      have hk1 : σ1.kheap (specPtr (L.curW s1)) = some (.tcb x0) := by rw [fl.2.2.2, eC]; exact hkx
      have run1 : Runnable (L.mem s1 (stA (L.curW s1))) :=
        (runnable_iffA ((J1.ep.at_tcb htZ hk1).st)).2 hr0
      have En1 := (Ent1 J.chargeEntryA).run run1
      refine ⟨?_, fl4UpdateTimestamp_cntA e1 hC⟩
      exact
        { toJStage3A := J1
          curInv := CI1
          offOK := off rfl R1
          offReady := R1
          actIdle := Act1
          curScNotIdle := (by rw [fl.2.1]; exact J.curScNotIdle)
          validTime := V1
          sact := sa1
          act := (by rw [fl.1]; exact J.act)
          running := run1
          curSc := En1.1
          cur := ⟨En1.2.1, En1.2.2⟩ }

/-- **A reached `true` budget outcome is at the syscall-entry record.** -/
theorem JSyscallA.budgetOkTrueA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (C : CounterStepA σ)
    (hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1))
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hCharge : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget_restart st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudgetRestart (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄)
    {s' : S} {a' : A} {τ : State Unit} (eq : syscall.budget_ok st ar s a = ok (true, s', a'))
    (bspec : fl4BudgetOk (Z := Unit) σ = ({(true, τ)}, False)) :
    JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s' a' τ m ∧ CounterStepA τ := by
  have h := J.budgetOkSysA hvp P hClock hnd C hC hNow hAr hmb hCharge
  rw [eq, WP.spec_ok] at h
  obtain ⟨τ', e, -, hs⟩ := h
  have : τ' = τ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1
    (congrArg Prod.fst (e.symm.trans bspec)))).2
  subst this
  exact hs rfl

/-- **`hXv7` from record edit #8b-C's `bufOffOmega`** (`∀ b, BufW Bf b → b ∉ H.omega`): `VrOK.om` puts every word of
J7's `Pt` (and of `Kt`) inside `H.omega`. Until #8b-C lands, `hXv7` stays a named premise. -/
theorem hXv7_of_omegaA {H : Heap} {OS : Set U64} {V Ub : Set U64} {kb : U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    (hω : ∀ b, BufW Bf b → b ∉ H.omega) :
    ∀ Pt, VrOK H.omega H.frame H.scs H.scBits OS V Ub kb Pt → ∀ b, VsR kb Pt b → ¬ BufW Bf b :=
  fun _ vr b hv hb => hω b hb (vr.om b hv)

end budget

end

end Fl4ProofsA64.P3

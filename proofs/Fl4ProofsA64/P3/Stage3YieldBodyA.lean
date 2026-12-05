/-
P3 (aarch64, A64-P3 Stage 3, line yield): **the Yield syscall body**, in the shape of `DispatchBranchesA.yield`
(`OuterEntryA`).

* `fl4HandleYield_chargedA`: from a state whose current thread is `schedulable`, `fl4HandleYield` leaves no consumed
  time and a pending `chooseNewThread`, with the current SC, the time and the last observation kept (the charge,
  `fl4ChargeBudget_doneA` at `canTimeout = false`, then the SC's consumed-time store, which writes only the heap).
* `bodyOKA_chargedA`: `BodyOKA` after such a charge from the entry's `validTime` and `scNotIdle`.
* `JStage3A.curScNotIdleSA`: the current SC of a `schedulable` current thread is not the idle SC.
* **`yieldBodyA`**: `syscall.handle_yield` ends in `FaultRelA` and `BodyOKA`, by `JStage3A.yieldA`.
* **`yieldBranchA`**: the `DispatchBranchesA.yield` field, for any end relation `Rel` the front derives from them.

Named premises (all inherited from `JStage3A.yieldA` / the budget path; none new): [J] `J`, `noSwitch`, `I`, `Idle`,
`V`, `En`, `hrun` (the syscall-entry record after `budget_ok`, as `JStage3A.timestampA` returns them), [J] `T`
(timeout leaf, read for validity only), [S] `hcore`, `hni`, [P] `hag`, `hMin`, `hLimit`, `hA`, `clk`.
New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryChargeA
import Fl4ProofsA64.P3.Stage3KEntryFaultA
import Fl4ProofsA64.P3.Stage3BudgetFalseA
import Fl4ProofsA64.P3.Stage3KEntryRestartA
import Fl4ProofsA64.P3.Stage3ScCfgSpecA
import Fl4ProofsA64.P3.OuterEntryA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- An `update_sched_context` changes only the heap. -/
theorem updateSchedContext_heapA {σ τ : State Unit} {p : ObjRef} {f : SchedContext → SchedContext}
    (h : ((), τ) ∈ (updateSchedContext (Z := Unit) p f σ).1) : ∃ k, τ = { σ with kheap := k } := by
  obtain ⟨y1, hy1, h⟩ := h
  have hy1' : y1 ∈ (NonDet.assertOpt (σ.kheap p) σ).1 := hy1
  cases hk : σ.kheap p with
  | none => rw [hk] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some ko =>
    rw [hk] at hy1'
    have e1 : y1 = (ko, σ) := hy1'
    subst e1
    cases ko with
    | schedContext sc n =>
      obtain ⟨ko', hko, hr2⟩ := setObject_memA h
      exact ⟨_, hr2⟩
    | _ => exact absurd h (Set.notMem_empty _)

/-- **`fl4HandleYield` from a `schedulable` current thread charges** (module docstring). -/
theorem fl4HandleYield_chargedA {σ τ : State Unit} (h : schedulable σ.curThread σ = true)
    (m : ((), τ) ∈ (fl4HandleYield (Z := Unit) σ).1) : ChargedA σ τ := by
  unfold fl4HandleYield at m
  rw [nd_gets_bindSc] at m
  obtain ⟨⟨sc, σ1⟩, h1, m⟩ := mem_bindA.1 m
  have e1 : σ = σ1 := getSchedContext_eqPres _ σ _ h1
  subst e1
  rw [nd_gets_bindSc] at m
  obtain ⟨⟨hd, σ2⟩, h2, m⟩ := mem_bindA.1 m
  have e2 : σ = σ2 := getRefillHead_eqPresA _ σ _ h2
  subst e2
  obtain ⟨⟨⟨⟩, σ3⟩, h3, m⟩ := mem_bindA.1 m
  have C := fl4ChargeBudget_doneA h h3
  obtain ⟨k, hk⟩ := updateSchedContext_heapA m
  subst hk
  exact ⟨C.used, C.act, C.csc, C.time, C.lmt⟩

/-- **The body-end facts after a charge** (module docstring). -/
theorem bodyOKA_chargedA {σ τ : State Unit} {m : McState} (V : ValidMachineTimeA σ)
    (N : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (C : ChargedA σ τ) : BodyOKA τ m := by
  refine ⟨⟨?_, fun y n _ _ h => ?_, fun h => ?_⟩, fun t e => ?_, fun h => ?_, fun y n _ _ _ h => absurd C.used h⟩
  · unfold ValidMachineTimeA at V ⊢
    rw [C.time, C.lmt]; exact V
  · rcases h with h | h
    · exact absurd C.used h
    · rw [C.act] at h; cases h
  · rw [C.act] at h; cases h
  · rw [C.act] at e; cases e
  · rw [C.csc] at h ⊢; exact N h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The current SC is not the idle SC** at a `schedulable` current thread: its SC is bound to the thread, and the
idle SC to the idle thread. -/
theorem JStage3A.curScNotIdleSA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (I : CurInvA σ) (sch : schedulable σ.curThread σ = true) : σ.curSc ≠ idleScPtr := fun e => by
  obtain ⟨t', hkt, hB, -⟩ := I.tcb
  obtain ⟨z, j, hz, ho⟩ := J.sr.inv.back _ _ _ hkt hB
  obtain ⟨xi, yi, ki, -, -, hyi, hti⟩ := J.sinv.idleSc
  rw [← e, hz] at hyi
  cases hyi
  have eq : σ.curThread = σ.idleThread := Option.some.inj (ho.symm.trans hti)
  obtain ⟨-, nrel, xr, hxr, hrunr⟩ := schedulable_actA sch
  obtain ⟨xi', hxi, hsi⟩ := J.sinv.idleTcb
  rw [eq] at hxr
  have := KernelObject.tcb.inj (Option.some.inj (hxr.symm.trans hxi))
  subst this
  rw [hsi] at hrunr
  cases hrunr

set_option maxHeartbeats 4000000 in
/-- **The Yield body** (module docstring): `handle_yield` at the dispatch point's record ends in the record and
`BodyOKA`. The hypotheses are the facts `JStage3A.timestampA` returns at the state after a `true` `budget_ok`. -/
theorem yieldBodyA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (V : ValidMachineTimeA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    {Clock : A → MachineState → Prop} (clk : Clock a σ.machineState)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s)
    (hrun : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s)))) :
    syscall.handle_yield st ar s a ⦃ r => StepPostA (fun s' a' τ =>
      FaultRelA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m s' a' τ ∧ BodyOKA τ m)
        (fl4HandleYield (Z := Unit)) σ r ⦄ := by
  have sch : schedulable σ.curThread σ = true := J.curSchedulableA En hrun
  refine WP.spec_mono (J.yieldA noSwitch I Idle hcore hni (J.curScNotIdleSA I sch) clk T hag hMin hLimit hA En hrun) ?_
  rintro ⟨s', a'⟩ ⟨τ, he, -, Q, -⟩
  have mem : ((), τ) ∈ (fl4HandleYield (Z := Unit) σ).1 := by rw [he]; exact Set.mem_singleton _
  exact ⟨τ, mem, ⟨stack, Q⟩, bodyOKA_chargedA V hni (fl4HandleYield_chargedA sch mem)⟩

/-- **`DispatchBranchesA.yield`**: for an end relation `Rel` implied by the record and `BodyOKA`. -/
theorem yieldBranchA {Rel : S → A → State Unit → Prop}
    (hRel : ∀ s' a' τ, FaultRelA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m s' a' τ →
      BodyOKA τ m → Rel s' a' τ)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (V : ValidMachineTimeA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    {Clock : A → MachineState → Prop} (clk : Clock a σ.machineState)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s)
    (hrun : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s)))) {call : Syscall} (_ : call = .sysYield) :
    syscall.handle_yield st ar s a ⦃ r => StepPostA Rel (fl4HandleYield (Z := Unit)) σ r ⦄ :=
  WP.spec_mono (yieldBodyA J noSwitch I Idle V hcore hni clk T hag hMin hLimit hA En hrun) fun r ⟨τ, mem, F, B⟩ =>
    ⟨τ, mem, hRel _ _ _ F B⟩

end

end

end Fl4ProofsA64.P3

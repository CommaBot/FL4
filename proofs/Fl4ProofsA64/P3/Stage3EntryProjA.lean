/-
P3 (aarch64, Stage-3 step 4): the MCS entry-prefix inputs of `OuterEntryA` read off the unified record
`JStage3EntryA`.

* `JStage3A.stEqA`, `JStage3EntryA.yieldQueueA`: `YieldQueueRelA` from `sr` / `ep` / `mcp` / `yieldRel`.
* `JStage3EntryA.budgetPlaceA`: `EntryBudgetPlaceA`.
* `budget_ok_stage3A`, `irq_budget_prefix_stage3A`: the two raw-clock prefixes (`ScBudgetTopA`) at the record.

Premises not carried by the record: `hw` [J] (`m.WF`), `hcore` [S] (the current SC's `CORE` word is this core),
`hni` [J] (a non-idle current SC is no idle SC), `hnr` [J] (the current thread is in no ready queue); the platform
clock / constants [P] and the timeout leaf `EntryTimeoutFromA` [J], as in `ScBudgetTopA`.
New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.ScBudgetTopA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem JStage3A.stEqA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    StEqA Z.T (L.mem s) σ :=
  fun _ ht _ hx => (J.ep.at_tcb ht hx).st

theorem JStage3A.yieldQueueA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    YieldQueueRelA (st := st) Z m κ s σ :=
  ⟨J.sr, J.stEqA, J.mcp, J.yieldRel⟩

theorem JStage3A.budgetPlaceA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hw : m.WF fl4A64Platform.numNodes) (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (hnr : ∀ d p, σ.curThread ∉ σ.readyQueues d p) :
    EntryBudgetPlaceA st m κ s σ :=
  ⟨hw, (J.sr.scCore _ J.sr.cscC).symm.trans hcore, hni, hnr⟩

theorem budget_ok_stage3A
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hw : m.WF fl4A64Platform.numNodes) (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (hnr : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {Clock : A → MachineState → Prop} (now : NowAgreeA ar Clock) (clk : Clock a σ.machineState)
    (V : ValidMachineTimeA σ) (C : CounterStepA σ)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hnd : numDomains = 1) :
    syscall.budget_ok st ar s a ⦃ r => ∃ σ1 τ Q' R',
      fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ ∧
      CheckBudgetPostA Clock r.2.2 σ1 r.1 τ ∧ ValidMachineTimeA τ ⦄ :=
  budget_ok_refinesA J.toJStage3A.yieldQueueA J.curInv J.offReady J.actIdle
    (J.toJStage3A.budgetPlaceA hw hcore hni hnr) a now clk V C T hag hMin hLimit hnd

theorem irq_budget_prefix_stage3A
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hw : m.WF fl4A64Platform.numNodes) (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (hnr : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {Clock : A → MachineState → Prop} (now : NowAgreeA ar Clock) (clk : Clock a σ.machineState)
    (V : ValidMachineTimeA σ) (C : CounterStepA σ)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hnd : numDomains = 1) :
    (do let (s1, a1) ← sched.update_timestamp st ar s a; sched.check_budget st ar s1 a1) ⦃ r =>
      ∃ σ1 τ Q' R', (fl4UpdateTimestamp >>= fun _ => fl4CheckBudget (Z := Unit)) σ = ({(r.1, τ)}, False) ∧
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ ∧
      CheckBudgetPostA Clock r.2.2 σ1 r.1 τ ∧ ValidMachineTimeA τ ⦄ :=
  irq_budget_prefix_refinesA J.toJStage3A.yieldQueueA J.curInv J.offReady J.actIdle
    (J.toJStage3A.budgetPlaceA hw hcore hni hnr) a now clk V C T hag hMin hLimit hnd

end

end Fl4ProofsA64.P3

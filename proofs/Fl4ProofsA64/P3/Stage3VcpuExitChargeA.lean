/-
P3 (aarch64, A64-P6 guest-A, part A2): **budget exhaustion on a guest exit** (`handle_vcpu_run_exit` /
`handle_vcpu_run_vppi`: `update_timestamp`, `complete_run`, `check_budget`, then `finish`).

The exit's `check_budget` runs at the state `complete_run` leaves. Before this module the exit tops assumed the head
refill sufficient there (`VcpuExitInA.hScPost`'s last conjunct); here the exhausted head is the charge
(`JStage3A.checkBudgetNoSendA` / `checkBudgetSendRecvA` / `checkBudgetSendBlkA`, at the record), and the sufficient head is
kept.

* `fl4CompleteRun_cases`, `completeRunPostA` (the shape of the spec's `complete_run`): `P3/Stage3VcpuCompleteRunA`.
* `ChargeEntryA.ofVmExitA`: the budget entry facts at the state `complete_run` leaves (derived: the action word is
  `resume`, the caller is not in `TS_RUNNING_VM`, its SC is the current SC, it is in no release queue).
* `JStage3A.exitBudgetA`: `check_budget` at that record, ending in `JStage3QA` and `Sched.BodyOKA` on both answers.

Named premises: [P] `hLim` (FL4's release-time limit is l4v's: the exit's spec is l4v's `checkBudget`), `hmb`, `hLimit`,
`hconv`, `hmax`, `htu`, `hA`; [S] `hCs`, `numNodes = 1`; [J] `hX` (`BufOffXA`, which the exit wiring takes from the record). New module.
-/
import Fl4ProofsA64.P3.Stage3VcpuExitA
import Fl4ProofsA64.P3.Stage3VcpuCompleteRunA
import Fl4ProofsA64.P3.Stage3SchedBindA
import Fl4ProofsA64.P3.Stage3KEntrySendBlkA
import Fl4ProofsA64.P3.Stage3KEntryIrqBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The budget entry facts and `check_budget` at the state `complete_run` leaves -/

section budget
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The budget entry facts at the state a guest exit's `complete_run` leaves** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.ChargeEntryA.ofVmExitA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (act : σ.schedulerAction = .resumeCurThread) {x : Tcb} (hx : σ.kheap σ.curThread = some (.tcb x))
    (hsc : x.tcbSchedContext = some σ.curSc) (hrun : x.tcbState = .running ∨ x.tcbState = .restart)
    (hnr : σ.curThread ∉ σ.releaseQueue) : ChargeEntryA st Ac s := by
  have Y := J.yieldQueueA
  have actW : L.actionW s = 0#u64 := by
    have h := J.sr.sch.act
    rw [act] at h
    unfold actOfA at h
    by_cases h0 : L.actionW s = 0#u64
    · exact h0
    · rw [if_neg h0] at h
      by_cases h1 : L.actionW s = 1#u64
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h; cases h
  have ht := Y.sched.curT
  have hcur := Y.sched.sch.curThread
  obtain ⟨x', kx, ex⟩ := Y.sched.sch.tcb (L.curW s) ht
  have kx' : σ.kheap σ.curThread = some (.tcb x') := by rw [hcur]; exact kx
  rw [hx] at kx'
  obtain rfl := KernelObject.tcb.inj (Option.some.inj kx')
  have hx2 := hsc
  rw [ex] at hx2
  have nz : L.mem s (scA (L.curW s)) ≠ 0#u64 := by
    intro e; rw [optScA, if_pos e] at hx2; cases hx2
  have hs : σ.curSc = scRenA m (L.mem s (scA (L.curW s))) := by
    rw [optScA, if_neg nz] at hx2; exact (Option.some.inj hx2).symm
  have wC : L.mem s (scA (L.curW s)) ∈ Z.C := Y.sched.rest.scMem _ ht nz
  have hcs : σ.curSc = scRenA m (L.cscW s) := by
    have := Y.sched.sch
    rw [← this.csc, this.core]; exact this.curScOfW _ this.cpuCs
  have hcw : L.cscW s = L.mem s (scA (L.curW s)) := Y.sched.scp.inj _ Y.sched.cscC _ wC (hcs.symm.trans hs)
  have nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := by
    have code := (J.ep.at_tcb J.sr.curT kx).st
    intro e
    rw [e] at code
    have h8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
    rw [h8] at code
    rcases hrun with h | h <;> rw [h] at code <;> exact absurd code (by decide)
  refine ⟨actW, nvm, by rw [hcw]; exact J.curSc_act actW nz, fun _ => ⟨fun _ => hcw, ?_, nz⟩⟩
  exact Y.sched.relCur.2 (by rw [← hcur]; exact hnr)

set_option maxHeartbeats 4000000 in
/-- **`check_budget` at the state a guest exit's `complete_run` leaves** (module docstring): the sufficient head leaves
the record, the exhausted head is the charge (no timeout send, or a send to a waiting receiver, or a send with none
waiting); the record ends in `JStage3QA` and `Sched.BodyOKA` in both cases. -/
theorem JStage3A.exitBudgetA {Clock : A → MachineState → Prop}
    (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (En : ChargeEntryA st Ac s)
    (V : ValidMachineTimeA σ) (R : OffReadyA σ)
    (hct : σ.schedulerAction = .resumeCurThread → ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      ActivateStateOKA x.tcbState)
    (hsch : schedulable σ.curThread σ = true) (clk : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hnd : numDomains = 1) (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hX : BufOffXA st Z H OS Pp Tb Lv Bf s) :
    sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ BodyOKA τ m ⦄ := by
  obtain ⟨b, dec, spec, off⟩ := spec_existsA (entryBudgetDecisionA J.sr.toSchedSRN I J.sinv.mc a (hmb a))
  cases b
  · have hcore := J.curScOnCoreA hCs one
    by_cases hns : NoTimeoutA σ.consumedTime σ
    · refine WP.spec_mono (J.checkBudgetNoSendA noSwitch I Idle hcore hni clk J.entryValidA hag (hmb a) (hLimit a)
        spec hns hA En) ?_
      rintro r ⟨τ, h, Q, -⟩
      exact ⟨τ, h, Q, bodyOKA_chargedA V hni (fl4CheckBudget_chargedA hsch spec h)⟩
    · by_cases hR : TimeoutRecvA st Z E s σ
      · refine WP.spec_mono (J.checkBudgetSendRecvA noSwitch I Idle hcore hni hCs one hag (hmb a) (hLimit a) hmax htu
          hconv hA En hX spec hns hR) ?_
        rintro r ⟨τ, h, Q, -⟩
        exact ⟨τ, h, Q, bodyOKA_chargedA V hni (fl4CheckBudget_chargedA hsch spec h)⟩
      · refine WP.spec_mono (J.checkBudgetSendBlkA noSwitch I Idle hcore hni hCs one hag (hmb a) (hLimit a) hmax htu
          hconv hA En hX spec hns (J.timeoutSelA hns hR)) ?_
        rintro r ⟨τ, h, Q, -⟩
        exact ⟨τ, h, Q, bodyOKA_chargedA V hni (fl4CheckBudget_chargedA hsch spec h)⟩
  · obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
    rw [code, WP.spec_ok]
    exact ⟨σ, cb, J.toQA, ⟨⟨V, fun y n _ _ _ => ⟨R, off rfl R⟩, hct⟩, fun t e => absurd e (noSwitch t), hni,
      fun y k hk _ _ hc o ho => J.ownerA y k hk hc o ho⟩⟩

end budget

end

end Fl4ProofsA64.P3

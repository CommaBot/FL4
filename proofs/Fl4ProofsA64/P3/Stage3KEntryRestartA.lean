/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **`check_budget_restart` at the record on an
exhausted head refill without the timeout send** (the budget branch of the syscall and fault entries).

* `JStage3A.curSchedulableA`: the runnable current thread of an entry is schedulable on the spec side.
* `chargeSteps_chooseA`: the charge of a schedulable current thread leaves the action `chooseNewThread`.
* `JStage3A.of_restartQueuedCurA`: the Restart write of the current thread when the action is not `resume`, whatever
  queue the thread is in (after postpone it is in the release queue, so `JStage3A.of_restartCurA`, which needs
  `Q_RELEASE = 0`, does not apply): `schedule_tcb` reads only the action, the spec's `set_thread_state_act` does
  nothing.
* `JStage3A.checkBudgetRestartNoSendA`, `kentryChargeRestartA`: `KEntryChargeA` at `check_budget_restart`.

Named premises: those of `kentryChargeIrqA` (`P3/Stage3KEntryChargeA`). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryChargeA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The charge of a schedulable current thread leaves the action `chooseNewThread`**: `ChargeStepsA`'s other branch
(an unschedulable current thread) contradicts the kept TCB, SC activity and release queue. -/
theorem chargeSteps_chooseA {σ τ : State Unit} (CS : ChargeStepsA σ τ) (K : ScChargeKeepA σ τ)
    (hsch : schedulable σ.curThread σ = true) : τ.schedulerAction = .chooseNewThread := by
  obtain ⟨y, n, -, h⟩ := CS
  rcases h with ⟨-, σ3, -, hres⟩ | ⟨hf, e⟩
  · have hmem : ((), τ) ∈ (reschedReprogA σ3).1 := by
      rw [hres]; exact Set.mem_singleton _
    unfold reschedReprogA at hmem
    obtain ⟨⟨u4, σ4⟩, h4, h5⟩ := mem_bindA.1 hmem
    obtain ⟨-, ha4⟩ := rescheduleRequired_memA h4
    have eτ : τ = { σ4 with reprogramTimer := true } :=
      (Prod.mk.inj (show (((), τ) : Unit × State Unit) = ((), { σ4 with reprogramTimer := true }) from h5)).2
    rw [eτ]
    exact ha4
  · exfalso
    obtain ⟨⟨x, sc, hk, hs, act⟩, nrel, x', hk', hr⟩ := schedulable_actA hsch
    rw [hk] at hk'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hk')
    obtain ⟨z, k, hz, hz2⟩ := chargeActA K act
    have hkτ := K.2 _ x hk
    have hrel : σ.curThread ∉ τ.releaseQueue := by rw [e]; exact nrel
    have ht : schedulable σ.curThread τ = true := by
      refine schedulable_ofA hkτ hr hs hz ?_ hrel
      simpa [scActive, activeSc] using hz2
    rw [← e, ht] at hf
    cases hf

section rec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The runnable current thread of an entry is schedulable** (module docstring). -/
theorem JStage3A.curSchedulableA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (En : ChargeEntryA st Ac s) (hrun : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s)))) :
    schedulable σ.curThread σ = true := by
  have q := J.sq
  set t := L.curW s with ht_def
  have hct : t ∈ H.tcbs := q.curT
  have htZ : t ∈ Z.T := J.sr.curT
  have cT : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨x, hk, -, hscx⟩ := J.j.1.sch.tcb t htZ
  have hr : runnable x.tcbState = true := (runnable_iffA (J.ep.at_tcb htZ hk).st).1 hrun
  obtain ⟨-, hrel, hsc0⟩ := En.run hrun
  rw [← ht_def] at hrel hsc0
  set w := L.mem s (scA t) with hw
  have hwC : w ∈ Z.C := J.j.1.rest.scMem t htZ hsc0
  have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
  have hrm : L.rmax s w ≠ 0#u64 := by
    obtain ⟨-, -, -, -, hS⟩ := J.sys.ent.bxi
    exact (hS.act w hwH).1 (J.curSc_act En.act hsc0)
  have hq : specPtr t ∉ σ.releaseQueue := by
    rw [J.j.1.rest.rel]
    intro hm
    obtain ⟨r, hr, er⟩ := List.mem_map.1 hm
    have e : r = t := specPtr_inj er
    rw [e] at hr
    have haf := q.inR _ q.cur _ hr
    exact ((q.released _ hct).2 (by rw [haf]; exact hr)) hrel
  obtain ⟨y, k, ey, eyr⟩ := J.j.1.rest.refillMax w hwC
  rw [cT]
  refine schedulable_ofA hk hr (sc := scRenA m w) (by rw [hscx]; unfold optScA; simp [← hw, hsc0]) ey ?_ hq
  rw [eyr]
  have e2 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
  rw [e2] at hrm
  exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))

/-- **`JStage3A` across the Restart write of the current thread when the action is not `resume`** (module
docstring). -/
theorem JStage3A.of_restartQueuedCurA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hrun : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s))))
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hna : σ.schedulerAction ≠ .resumeCurThread) :
    ∃ x, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) m ∧
      SymL st H Z.Cs (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      OSKeep st OS s (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      (∀ y, SlotWA Z.th y → capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) y = capAtA (L.mem s) y) := by
  have q := J.sq
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hta : TcbAddr (L.curW s) := J.sr.core.tcbs _ htZ
  have sA : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have hact : L.actionW s ≠ 0#u64 := fun e => by
    have h := J.sr.sch.act
    rw [e] at h
    unfold actOfA at h
    rw [if_pos rfl] at h
    exact hna (by first | exact h | exact h.symm)
  have hN := q.nodes _ q.cur
  have o1 : layout.node.SCHED_ACTION.val < 4288 := by rw [act_val]; omega
  have eA : L.actionW (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.actionW s := by
    unfold LawfulStore.actionW
    rw [L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    refine mem_wr_ne' sA (nodeAt_aligned hN o1 (by rw [act_val])) (fun e => ?_)
    rw [stA_eq] at e
    exact node_ne_field hN o1 q.curT hta (K := 3328#u64) (by simp) e.symm
  have heq : sched.set_thread_state st s (L.curW s) sched.TS_RESTART =
      ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
    unfold sched.set_thread_state
    rw [eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s _ _)]
    simp only [bind_ok]
    unfold sched.schedule_tcb
    rw [eq_of_spec_fd (sched.cur_thread.spec (L := L) _)]
    simp only [bind_ok]
    rw [eq_of_spec_fd (obj.Tcb.eq.spec _ _)]
    simp only [bind_ok]
    split
    · rw [eq_of_spec_fd (sched.action.spec (L := L) _)]
      simp only [bind_ok]
      rw [eA, if_neg (by unfold sched.ACTION_RESUME_CURRENT; exact hact)]
    · rfl
  exact J.of_restartCoreA hrun hnvm J.rsVcA (J.toJEntA.restartCoreA J.irqPlaceA J.symL hrun J.rsVsA J.rsVcA heq
    (fun x hk => setThreadState_eqA σ _ x hk .restart (fun _ h => absurd h hna)))

set_option maxHeartbeats 2000000 in
/-- **`check_budget_restart` at the record on an exhausted head refill without the timeout send** (module
docstring). -/
theorem JStage3A.checkBudgetRestartNoSendA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    {Clock : A → MachineState → Prop} (clk : Clock a σ.machineState)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hns : NoTimeoutA σ.consumedTime σ) (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s)
    (hctQ : ∀ τ, fl4ChargeBudget (Z := Unit) σ.consumedTime false σ = ({((), τ)}, False) →
      ∀ d p, τ.curThread ∉ τ.readyQueues d p) :
    sched.check_budget_restart st ar s a ⦃ r => ∃ τ, fl4CheckBudgetRestart (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄ := by
  unfold sched.check_budget_restart
  refine WP.spec_bind (J.checkBudgetNoSendA noSwitch I Idle hcore hni clk T hag hMin hLimit hex hns hA En hctQ) ?_
  rintro ⟨r, s1, a1⟩ ⟨τ, h, ⟨Q, Rl, co, cs, J1⟩, hr, SH, CS, KS⟩
  dsimp only at h J1 hr
  subst hr
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (sched.cur_thread.spec s1) ?_
  intro t ht
  change t = L.curW s1 at ht
  subst ht
  simp only [Bool.false_eq_true, ↓reduceIte]
  have cT : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have cT1 : τ.curThread = specPtr (L.curW s1) := J1.j.1.sch.curThread
  obtain ⟨x, hk, -, -⟩ := J.j.1.sch.tcb _ J.sr.curT
  have hkσ : σ.kheap σ.curThread = some (.tcb x) := by rw [cT]; exact hk
  have hkτ : τ.kheap τ.curThread = some (.tcb x) := by rw [SH.cur]; exact KS.2 _ x hkσ
  have c0 := (J.ep.at_tcb J.sr.curT hk).st
  have c1 := (J1.ep.at_tcb J1.sr.curT (x := x) (by rw [← cT1]; exact hkτ)).st
  have spec : ∀ {τ' : State Unit}, (NonDet.when (¬(false = true) ∧ runnable x.tcbState = true)
      (setThreadState (Z := Unit) τ.curThread .restart)) τ = ({((), τ')}, False) →
      fl4CheckBudgetRestart (Z := Unit) σ = ({(false, τ')}, False) := by
    intro τ' hw
    unfold fl4CheckBudgetRestart
    rw [nd_bind_oneSc h, nd_gets_bindSc, nd_bind_oneSc (show getThreadState (Z := Unit) τ.curThread τ =
      ({(x.tcbState, τ)}, False) from threadGet_eqSc _ hkτ), nd_bind_oneSc hw]
    rfl
  rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) s1 (L.curW s1))]
  simp only [bind_ok]
  by_cases hrun : Fl4ProofsA64.P1.Runnable (L.mem s1 (stA (L.curW s1)))
  · have hrx : runnable x.tcbState = true := (runnable_iffA c1).1 hrun
    have hrun0 : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s))) := (runnable_iffA c0).2 hrx
    have hch := chargeSteps_chooseA CS KS (J.curSchedulableA En hrun0)
    have hnvm1 : L.mem s1 (stA (L.curW s1)) ≠ sched.TS_RUNNING_VM := fun e =>
      En.nvm (UScalar.eq_of_val_eq (by rw [c0, ← c1, e]))
    obtain ⟨y, -, heq, hset, J2, -⟩ := J1.of_restartQueuedCurA hrun hnvm1 (by rw [hch]; intro h; cases h)
    rw [decide_eq_true (show _ ∨ _ ∨ _ from hrun)]
    simp only [↓reduceIte]
    rw [heq]
    simp only [bind_ok, WP.spec_ok]
    refine ⟨_, spec (τ' := stUpdA τ τ.curThread y .restart) ?_, Q, Rl, co, cs, J2⟩
    unfold NonDet.when
    rw [if_pos ⟨by simp, hrx⟩]
    exact hset
  · have hrx : ¬ runnable x.tcbState = true := fun e => hrun ((runnable_iffA c1).2 e)
    rw [decide_eq_false (show ¬ (_ ∨ _ ∨ _) from hrun)]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨τ, spec ?_, Q, Rl, co, cs, J1⟩
    unfold NonDet.when
    rw [if_neg (fun e => hrx e.2)]
    rfl

set_option maxHeartbeats 1000000 in
/-- **The syscall and fault entries' exhausted-budget branch at the record** (`KEntryChargeA` at
`check_budget_restart`, the `hCharge` of the arms of `P3/Stage3KEntryArmsA`): the no-send branches by
`JStage3A.checkBudgetRestartNoSendA`; the timeout send is the named premise `hSend`.

Named premises as `kentryChargeIrqA`: [J] `hSend`, `T`, `hctQ`, `hni`; [P] `hA`, `hCs`, `one`, `hag`, `hmb`,
`hLimit`. -/
theorem kentryChargeRestartA {AR' : A → HwRootA → Prop} {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (T : ∀ s1 a1 σ1, JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s1 σ1)
    (hA : P0.ArchTotal ar)
    (hctQ : ∀ σ1 τ, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4ChargeBudget (Z := Unit) σ1.consumedTime false σ1 = ({((), τ)}, False) →
      ∀ d p, τ.curThread ∉ τ.readyQueues d p)
    (hSend : ∀ s1 a1 σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m →
      ChargeEntryA st Ac s1 → CurInvA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      ¬ NoTimeoutA σ1.consumedTime σ1 →
      sched.check_budget_restart st ar s1 a1 ⦃ r => ∃ τ, fl4CheckBudgetRestart (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ
      (sched.check_budget_restart st ar) fl4CheckBudgetRestart := by
  intro s1 a1 σ1 e1 J1 En1 V1 CI1 R1 Act1 Cl1 hex
  have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans e1)))).2.symm
  have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
  have ni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [eσ1]; exact hni
  by_cases hns : NoTimeoutA σ1.consumedTime σ1
  · exact J1.checkBudgetRestartNoSendA sw1 CI1 Act1 (J1.curScOnCoreA hCs one) ni1 Cl1 (T s1 a1 σ1 J1) hag (hmb a1)
      (hLimit a1) hex hns hA En1 (hctQ σ1 · e1)
  · exact hSend s1 a1 σ1 e1 J1 En1 CI1 Act1 Cl1 hex hns

end rec

end

end Fl4ProofsA64.P3

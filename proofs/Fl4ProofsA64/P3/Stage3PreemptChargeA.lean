/-
P3 (aarch64, A64-P3 Stage-3 integration, G3): **the preemption path's budget step at a preempted invocation's exit**.
At that state the scheduler action is `resume_cur_thread` or `choose_new_thread`, so the entry facts `ChargeEntryA`
(`actionW = 0`) and `CurInvA` are not available; the facts are those of `PreExitA` and the record.

* `JStage3A.cscAc_of_activeA`: an active current SC is in `Ac` (`SCsOK.act`, `ScRelWA.max`).
* `ChargeFactsA`, `JStage3A.chargeP1PreA`: A64 P1's post of `charge_budget` without `actionW = 0`.
* `JStage3A.checkBudgetNoSendPreA`: `check_budget` on an exhausted head refill without the timeout send.
* `entryChargeHeadOwnA`, `JStage3A.chargeUnschedPreA`: `charge_budget … false` for an unschedulable current thread,
  without `CurInvA` (the current SC may be unbound or bound to another thread).
* `JStage3A.clearConsumedRecA`: the record across the clear of the node's consumed time.

Named premises: [J] `CurScChargeableA` (l4v `cur_sc_chargeable`'s analogue), `T`; [P] `hA`, `hag`, `hMin`, `hLimit`.
-/
import Fl4ProofsA64.P3.Stage3KEntrySendWireA
import Fl4ProofsA64.P3.Stage3DispBaseA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- [J] **The current SC is chargeable** (the analogue of l4v's `cur_sc_chargeable`): the thread bound to the current
SC is the current thread and is queued on no IPC object, or is in none of the `released_ipc_queues` classes. Must be
discharged at the integration merge (carried through the deletion loop). -/
def CurScChargeableA (σ : State Unit) : Prop :=
  ∀ y n o x, σ.kheap σ.curSc = some (.schedContext y n) → y.scTcb = some o → σ.kheap o = some (.tcb x) →
    (o = σ.curThread ∧ ipcQueuedThreadState x.tcbState = false) ∨ ¬ inClassRSc x.tcbState x.tcbFault

/-- A schedulable thread is runnable, outside the release queue, and bound to an active SC. -/
theorem schedulable_tcbExA {σ : State Unit} {t : ObjRef} {x : Tcb} (h : schedulable t σ = true)
    (hx : σ.kheap t = some (.tcb x)) : runnable x.tcbState = true ∧ t ∉ σ.releaseQueue ∧
      ∃ p y n, x.tcbSchedContext = some p ∧ σ.kheap p = some (.schedContext y n) ∧ scActive y = true := by
  refine ⟨(schedulable_partsA h).1 x hx, (schedulable_partsA h).2, ?_⟩
  unfold schedulable at h
  simp only [decide_eq_true_eq] at h
  have h2 := h.2.1
  cases hp : x.tcbSchedContext with
  | none => simp [optPred, optMap, optMapSome, tcbsOfKh, tcbOf, hx, hp] at h2
  | some p =>
    cases hk : σ.kheap p with
    | none => simp [optPred, optMap, optMapSome, tcbsOfKh, scsOfKh, tcbOf, scOf, hx, hp, hk] at h2
    | some ko =>
      cases ko with
      | schedContext y n =>
        refine ⟨p, y, n, rfl, hk, ?_⟩
        simpa [optPred, optMap, optMapSome, tcbsOfKh, scsOfKh, tcbOf, scOf, hx, hp, hk] using h2
      | _ => simp [optPred, optMap, optMapSome, tcbsOfKh, scsOfKh, tcbOf, scOf, hx, hp, hk] at h2

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **An active current SC is in `Ac`.** -/
theorem JStage3A.cscAc_of_activeA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {y : SchedContext} {k : Nat} (hk : σ.kheap σ.curSc = some (.schedContext y k)) (ha : scActive y = true) :
    L.cscW s ∈ Ac := by
  have hc : L.cscW s ∈ Z.C := J.sr.cscC
  obtain ⟨x, j, hx, R⟩ := J.sr.scr.sc _ hc
  change σ.kheap (scNameA m (L.cscW s)) = _ at hx
  rw [J.sr.toSchedSRN.currentScA, hx] at hk
  cases hk
  have hB := J.sys.ent.bxi
  refine (hB.2.2.2.2.act _ (by rw [J.scs]; exact hc)).2 (fun e => ?_)
  unfold scActive activeSc at ha
  rw [← R.max, e] at ha
  simp at ha

/-- With no switch pending, the scheduler-action word is not the current thread. -/
theorem JStage3A.actNeCurA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) : L.actionW s ≠ L.curW s := by
  intro e
  have h := J.sr.sch.act
  have ha : TcbAddr (L.curW s) := J.sr.core.tcbs _ J.sr.curT
  have h0 : L.curW s ≠ 0#u64 := fun e0 => ha.ne0 (by rw [e0]; rfl)
  have h1 : L.curW s ≠ 1#u64 := fun e1 => by
    have := ha.align; rw [e1] at this; exact absurd this (by decide)
  rw [e, actOfA, if_neg h0, if_neg h1] at h
  exact noSwitch _ h

/-- **The charge's entry facts without the scheduler action** (`ChargeEntryA`'s `cA` and `run`). -/
structure ChargeFactsA (st : machine.Store S) [L : LawfulStore st] (Ac : Set U64) (s : S) : Prop where
  cA : L.cscW s ∈ Ac
  run : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s))) →
    (L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s))) ∧
    (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64

/-- The facts from the spec side: the current SC active, the current thread's SC none or the current one, and the
current thread outside the release queue. -/
theorem JStage3A.chargeFactsA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {y : SchedContext} {k : Nat} (hk : σ.kheap σ.curSc = some (.schedContext y k)) (ha : scActive y = true)
    (hsc : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      x.tcbSchedContext = none ∨ x.tcbSchedContext = some σ.curSc)
    (hrel : σ.curThread ∉ σ.releaseQueue) (hon : L.mem s (affA (L.curW s)) = L.cpu s) : ChargeFactsA st Ac s := by
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  refine ⟨J.cscAc_of_activeA hk ha, fun _ => ⟨fun h0 => ?_, (J.sr.toSchedSRN.relOn J.sr.curT hon).2 (ct ▸ hrel)⟩⟩
  obtain ⟨x, hx, hW⟩ := J.sr.sch.tcb _ J.sr.curT
  have h := hsc x (by rw [ct]; exact hx)
  rw [hW, optScA, if_neg h0] at h
  rcases h with h | h
  · cases h
  apply scRenA_inj m (J.sr.sch.scOff _ J.sr.cscC) (J.sr.sch.scOff _ (J.sr.rest.scMem _ J.sr.curT h0))
  rw [J.sr.toSchedSRN.currentScA] at h
  exact (Option.some.inj h).symm

/-- **A64 P1's invariants after `charge_budget`, without `actionW = 0`.** -/
theorem JStage3A.chargeP1PreA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (F : ChargeFactsA st Ac s) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p) (used : U64) (cto : Bool) :
    sched.charge_budget st ar s a used cto ⦃ r => SysL st H Z.Cs OS ia ie r.1 ∧ SymL st H Z.Cs r.1 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, W⟩ := J.j7.unp
  have BKh : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, hB, hX, hSg, hS⟩ := J.sys.ent.bxi
    exact ⟨q, hB, hX, hS, hSg⟩
  have hna := J.actNeCurA noSwitch
  have hRV : RunVcpuInv st H.tcbs s := by rw [J.tcbs]; exact J.runVcpu
  have nq : (L.mem s (inqA (L.curW s)) &&& sched.Q_QUEUED) = 0#u64 := by
    by_contra hq
    have hc : L.curW s ∈ H.tcbs := J.sq.curT
    have mem := (J.sq.queued (L.curW s) hc).1 hq
    rw [J.sr.curOn] at mem
    have hp : (L.mem s (prioA (L.curW s))).val < 256 := J.sq.prio _ hc
    have hr := J.sr.rest.rq _ hp
    have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    refine hnq 0 (BitVec.ofNat 8 (L.mem s (prioA (L.curW s))).val) ?_
    rw [hr, ct]
    exact List.mem_map_of_mem mem
  have cb : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s))) → CanBlock st H.tcbs Ac s (L.curW s) := fun hrun =>
    { mem := J.sq.curT
      nb := fun hb => by
        rcases hrun with h | h | h <;> rcases hb with h' | h' | h' <;> rw [h] at h' <;>
          exact absurd (congrArg UScalar.val h') (by
            first
            | (simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_SEND,
                sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN]; done)
            | decide)
      nrp := fun h' => by
        rcases hrun with h | h | h <;> rw [h] at h' <;>
          exact absurd (congrArg UScalar.val h') (by
            first
            | (simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY]; done)
            | decide)
      nq := nq
      nr := (F.run hrun).2
      na := hna
      ni := J.cur_ne_idle hrun
      ac := fun h0 => (F.run hrun).1 h0 ▸ F.cA }
  refine WP.spec_mono (sched.charge_budget.rpwC (Vc := Z.V) hA a used cto J.sys.sysl J.symL BKh J.irqPlaceA J.ap.sca
    W.col.case.ts J.ko J.vsOk (fun r => (F.run r).1) hna F.cA cb hRV) ?_
  rintro ⟨s', a'⟩ P
  simp only [WP.uncurry'_pair] at P ⊢
  obtain ⟨sysl, symL, ⟨q, hB, hX, hS, hSg⟩, -⟩ := P
  exact ⟨sysl, symL, q, hB, hX, hSg, hS⟩

set_option maxHeartbeats 4000000 in
/-- **`check_budget` on an exhausted head refill without the timeout send**, for a current thread with `CurInvA` and
any scheduler action but a pending switch. -/
theorem JStage3A.checkBudgetNoSendPreA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    {Clock : A → MachineState → Prop} (clk : Clock a σ.machineState)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hns : NoTimeoutA σ.consumedTime σ) (hA : P0.ArchTotal ar) (F : ChargeFactsA st Ac s) :
    sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ⦄ := by
  have H0 := J.yieldQueueA
  let used := L.mem s (L.nodeA s layout.node.CONSUMED)
  have hUsed : σ.consumedTime = used.bv := H0.sched.rest.consumed
  unfold sched.check_budget
  rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok]
  have dec := entryBudgetDecisionA H0.sched.toSchedSRN I J.sinv.mc a hMin
  rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok] at dec
  refine WP.spec_bind dec ?_
  rintro b ⟨e, -⟩
  have hb : b = false := by
    have q := e.symm.trans hex
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst q))).1
  subst hb
  have spec : fl4CheckBudget (Z := Unit) σ =
      (fl4ChargeBudget used.bv true >>= fun _ => (pure false : SMonad Unit Bool)) σ := by
    unfold fl4CheckBudget
    rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nd_gets_bindSc, hUsed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have P : EntryBudgetPlaceA st m κ s σ := ⟨J.sinv.mc, (J.sr.scCore _ J.sr.cscC).symm.trans hcore, hni, hnq⟩
  refine WP.spec_bind (WP.spec_and (charge_budget_noSendFrA (ar := ar) H0 I Idle P a clk T hag hMin hLimit used true
    (fun _ => by rw [← hUsed]; exact hns)) (J.chargeP1PreA hA F noSwitch hnq used true)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨τ, Q', R', he, heF, Y, -, htm, -, hc0, -, -, Fr, KS, CS, ha'⟩, sysl, symL, bxi⟩
  dsimp only at he heF Y Fr KS CS ha' sysl symL bxi ⊢
  subst ha'
  change ok (false, s1, a1) ⦃ _ ⦄
  rw [WP.spec_ok]
  have FR : SchedFrameA σ τ :=
    frame_of_runA (inferInstance : SPresInst (fl4ChargeBudget (Z := Unit) used.bv false)).pres heF
  have hsc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scTcb = some σ.curThread := by
    intro y k hy
    obtain ⟨t, hkt, hB, -⟩ := I.tcb
    obtain ⟨z, j, hz, ho⟩ := J.sr.inv.back _ _ _ hkt hB
    rw [hy] at hz; cases hz; exact ho
  have SH := chargeSteps_shapeA CS hsc J.sinv.curSc hnq noSwitch htm
  refine ⟨τ, ?_, J.of_chargeStepA Y Fr FR KS SH sysl symL bxi hc0⟩
  rw [spec, nd_bind_oneSc he]
  rfl

/-- **The head charge of the current SC for any bound thread** (`entryChargeHeadEqA` without `CurInvA`): the SC is
unbound or bound to `u`, outside the release queue when the SC is charged. -/
theorem entryChargeHeadOwnA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit} {u : ObjRef}
    (H : SchedSRB st Z m κ s σ u) (a : A) (hag : fl4MinBudget = MIN_BUDGET)
    (hlimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hmin : sporadic.min_budget ar a ⦃ v => v.bv = fl4MinBudget ⦄)
    {sc : U64} (hc : sc ∈ Z.C) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hActive : scActive x = true) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (c : U64) (b : Bool)
    (hb : b = decide (σ.curSc ≠ idleScPtr)) (ho : x.scTcb = none ∨ x.scTcb = some u)
    (hur : σ.curSc ≠ idleScPtr → u ∉ σ.releaseQueue) :
    (if b then do
      let rr ← sporadic.is_round_robin st s sc
      let s3 ← if rr then do
          let hi ← obj.Sc.refill_head st sc s
          let ti ← obj.Sc.refill_tail st sc s
          let h ← sporadic.get st s sc hi
          let t ← sporadic.get st s sc ti
          let i ← lift (core.num.U64.wrapping_add h.amount t.amount)
          let s4 ← sporadic.put st s sc hi { h with amount := i }
          sporadic.put st s4 sc ti { t with amount := 0#u64 }
        else sporadic.budget_check st ar s a c
      let i ← obj.Sc.consumed st sc s3
      let total ← lift (core.num.U64.wrapping_add i c)
      obj.Sc.set_consumed st sc s3 total
    else ok s) ⦃ s' => ∃ y,
      let τ := updKSc σ (scNameA m sc) (.schedContext y n)
      fl4ChargeHead σ.curSc c.bv σ = ({((), τ)}, False) ∧ SchedSRB st Z m κ s' τ u ∧
      y.scTcb = x.scTcb ∧ scActive y = scActive x ∧ y.scYieldFrom = x.scYieldFrom ∧
      y.scReplies = x.scReplies ∧ y.scRefillMax = x.scRefillMax ∧ (σ.curSc = idleScPtr → y = x) ∧
      WritesIn st s s' (ScObjA sc n) ⦄ := by
  rw [hb]
  by_cases hi : σ.curSc ≠ idleScPtr
  · rw [decide_eq_true hi]
    simp only [↓reduceIte, cfgResultAssocA]
    have hNotIdle := hcur ▸ hni hi
    rw [← cfgResultAssocA]
    refine WP.spec_bind (entryChargeRingOwnA H a hc hcs hcur hk hActive hNotIdle ho (hur hi) hag hlimit hmin c) ?_
    rintro s' ⟨y, he, hS, hy, w⟩
    have hMax : y.scRefillMax = x.scRefillMax := by
      have e := congrArg SchedContext.scRefillMax hy
      exact e
    have hY : scActive y = scActive x := by
      unfold scActive activeSc
      rw [hMax]
    have htY : y.scTcb = x.scTcb := by
      have e := congrArg SchedContext.scTcb hy
      exact e
    have hyf : y.scYieldFrom = x.scYieldFrom := by
      have e := congrArg SchedContext.scYieldFrom hy
      exact e
    have hrp : y.scReplies = x.scReplies := by
      have e := congrArg SchedContext.scReplies hy
      exact e
    refine WP.spec_mono (entryConsumedOwnA hS hc (updKSc_same _ _ _) (hY.trans hActive) hNotIdle
      (htY.symm ▸ ho) (hur hi) c) ?_
    rintro s'' ⟨hU, hS', w'⟩
    rw [updKSc_updKSc] at hS'
    refine ⟨{ y with scConsumed := y.scConsumed + c.bv }, ?_, hS', htY, hY, hyf, hrp, hMax, fun e => (hi e).elim,
      (w.trans w').mono fun _ h => h.elim id id⟩
    unfold fl4ChargeHead
    rw [NonDet.when, if_pos hi, hcur]
    rw [nd_bind_oneSc (isRoundRobin_eqA hk)] at he ⊢
    split_ifs at he ⊢ <;> rw [nd_bind_oneSc he] <;> dsimp only <;> rw [hU, updKSc_updKSc]
  · rw [decide_eq_false hi]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨x, ?_, ?_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, WritesIn.refl _ _⟩
    · unfold fl4ChargeHead
      rw [NonDet.when, if_neg hi, updKSc_selfA hk]
      rfl
    · rw [updKSc_selfA hk]
      exact H

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- **`charge_budget … false` for an unschedulable current thread** (the preemption path's charge): the current SC may
be unbound or bound to another thread (`CurScChargeableA`). -/
theorem JStage3A.chargeUnschedPreA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hsc : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      x.tcbSchedContext = none ∨ x.tcbSchedContext = some σ.curSc)
    (hrel : σ.curThread ∉ σ.releaseQueue)
    (hown : ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → scActive y = true → σ.curSc ≠ idleScPtr →
      ∀ o, y.scTcb = some o → o ∉ σ.releaseQueue)
    (hun : schedulable σ.curThread σ = false)
    (hact : getScActive σ.curSc σ = ({(true, σ)}, False)) (hch : CurScChargeableA σ)
    (hon : L.mem s (affA (L.curW s)) = L.cpu s)
    (hA : P0.ArchTotal ar) (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄) (used : U64) :
    sched.charge_budget st ar s a used false ⦃ r => ∃ τ,
      fl4ChargeBudget (Z := Unit) used.bv false σ = ({((), τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m r.1 r.2 τ ∧
      τ.consumedTime = 0 ∧ τ.schedulerAction = σ.schedulerAction ∧ τ.curSc = σ.curSc ∧ τ.curTime = σ.curTime ∧
      τ.machineState = σ.machineState ⦄ := by
  have E0 := J.yieldQueueA
  let H0 := E0.sched
  let sc := L.cscW s
  let p := scNameA m sc
  have hscC : sc ∈ Z.C := H0.cscC
  have hcur : σ.curSc = p := H0.currentScA
  obtain ⟨x, n, hk, R⟩ := H0.scr.sc sc hscC
  have hk' : σ.kheap σ.curSc = some (.schedContext x n) := hcur ▸ hk
  have hAx : scActive x = true := by
    have e := (getScActive_eqA hk').symm.trans hact
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst e))).1
  have Fc := J.chargeFactsA hk' hAx hsc hrel hon
  have hid : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)) := by
    rw [H0.sch.core]
    exact H0.sch.idleScOf _ H0.sch.cpuCs
  have hb : decide (sc ≠ L.mem s (L.nodeA s layout.node.IDLE_SC)) = decide (σ.curSc ≠ idleScPtr) := by
    rw [hcur]
    exact idle_testA hid (H0.sch.scOff sc hscC)
  -- the thread the relation excepts: the bound one, else the current thread
  obtain ⟨u, ho, hur, hu⟩ : ∃ u, (x.scTcb = none ∨ x.scTcb = some u) ∧ (σ.curSc ≠ idleScPtr → u ∉ σ.releaseQueue) ∧
      (x.scTcb = some u ∨ x.scTcb = none ∧ u = σ.curThread) := by
    cases e : x.scTcb with
    | none => exact ⟨σ.curThread, Or.inl rfl, fun _ => hrel, Or.inr ⟨rfl, rfl⟩⟩
    | some o => exact ⟨o, Or.inr rfl, fun hi => hown x n hk' hAx hi o e, Or.inl rfl⟩
  have core : sched.charge_budget st ar s a used false ⦃ r => r.2 = a ∧ ∃ τ y,
      fl4ChargeBudget (Z := Unit) used.bv false σ = ({((), τ)}, False) ∧
      τ = { updKSc σ p (.schedContext y n) with consumedTime := 0 } ∧
      SchedSRA st Z m κ r.1 τ ∧ YieldQueueRelA (st := st) Z m κ r.1 τ ∧ MFrA (st := st) Z m s r.1 σ τ ∧
      ScChargeKeepA σ τ ∧ (IdleRdyA σ → IdleRdyA τ) ⦄ := by
    unfold sched.charge_budget
    refine WP.spec_bind (sched.cur_sc.spec s) ?_
    intro c hc
    rw [show c = sc from hc]
    rw [eq_of_spec_fd (sched.idle_sc.specA (st := st) s), bind_ok, sc_ne_eqA, bind_ok]
    refine WP.spec_bind (entryChargeHeadOwnA (H0.toB u) a hag hLimit hMin hscC rfl hcur hk
      hAx hni used _ hb ho hur) ?_
    rintro s1 ⟨y, hHead, H1, hOwn, hAct, hY, hRp, hMx, hIdleY, w1⟩
    let σ1 := updKSc σ p (.schedContext y n)
    change SchedSRB st Z m κ s1 σ1 u at H1
    refine WP.spec_bind (sched.set_consumed.spec s1 0#u64) ?_
    rintro s2 rfl
    let τ := { σ1 with consumedTime := 0 }
    let s2 := L.wr s1 (L.nodeA s1 layout.node.CONSUMED) 0#u64
    obtain ⟨H2, w2⟩ := H1.clearConsumedA
    change SchedSRB st Z m κ s2 τ u at H2
    have frame1 : MFrA (st := st) Z m s s1 σ σ1 := cfgScFrameA (st := st) hscC hk w1
    have frame2 : MFrA (st := st) Z m s1 s2 σ1 τ :=
      MFrA.of_sw rfl (w2.mono fun _ e => Or.inl (e ▸ H1.node_sks H1.sch.cpuCs (by
        unfold layout.node.CONSUMED; decide)))
    have frame : MFrA (st := st) Z m s s2 σ τ := frame1.trans frame2 rfl rfl
    obtain ⟨E2, M2, Y2⟩ := entryScFrameA E0 hscC hk (show τ.kheap = σ1.kheap from rfl) hY frame
    have h2 : τ.kheap p = some (.schedContext y n) := updKSc_same _ _ _
    have keep : ∀ q t, τ.kheap q = some (.tcb t) ↔ σ.kheap q = some (.tcb t) := fun q t => cfgTcbKeepA hk q t
    -- no TCB bound to the current SC and outside the IPC queues is runnable
    have notRun : ∀ z, σ.kheap σ.curThread = some (.tcb z) → z.tcbSchedContext = some σ.curSc →
        runnable z.tcbState ≠ true := fun z hz hb' hr => by
      have := cfgSchedulableA hz hb' hk' hr hAx hrel
      rw [hun] at this; cases this
    have unsch : schedulable τ.curThread τ ≠ true := by
      intro h
      obtain ⟨t, ht⟩ := J.sinv.curTcb
      obtain ⟨hr, -, q, -, -, hq, -, -⟩ := schedulable_tcbExA h (x := t) ((keep _ _).2 ht)
      rcases hsc t ht with e | e
      · rw [e] at hq; cases hq
      · exact notRun t ht e hr
    refine WP.spec_bind (sched.cur_thread.spec s2) ?_
    intro c hc
    let ct := L.curW s2
    have hCt : τ.curThread = specPtr ct := H2.sch.curThread
    have hon2 : L.mem s2 (affA ct) = L.cpu s2 := H2.curOn
    rw [show c = ct from hc, is_schedulable_eqA, schedulable_eqA H2.toSchedSRN H2.curT
      (H2.relOn H2.curT hon2) E2, bind_ok, if_neg (hCt ▸ unsch), WP.spec_ok]
    have H3 : SchedSRA st Z m κ s2 τ := ⟨H2.toSchedSRN, fun v z hz hClass => by
      by_cases e : v = u
      swap
      · exact H2.rdEx v z e hz hClass
      subst e
      have hz0 := (keep _ _).1 hz
      intro z' scp y' k hz' hb' _ _ _
      exfalso
      rw [hz] at hz'; cases hz'
      rcases hu with hu | ⟨hnone, hu⟩
      · rcases hch x n v z hk' hu hz0 with ⟨ev, hipc⟩ | hno
        · have hr : runnable z.tcbState = true := by
            rcases hClass with h | ⟨q, h⟩ | ⟨ep, d, h, _⟩ | ⟨ep, r, d, h⟩
            · exact h
            all_goals rw [h] at hipc; cases hipc
          rcases hsc z (ev ▸ hz0) with e | e
          · rw [e] at hb'; cases hb'
          · exact notRun z (ev ▸ hz0) e hr
        · exact hno hClass
      · rcases hsc z (hu ▸ hz0) with e | e
        · rw [e] at hb'; cases hb'
        · obtain ⟨w, j, hw, hwt⟩ := H0.inv.back _ _ _ hz0 e
          rw [hk'] at hw; cases hw
          rw [hnone] at hwt; cases hwt⟩
    refine ⟨rfl, τ, y, ?_, rfl, H3, ⟨H3, E2, M2, Y2⟩, frame,
      scChargeKeep_updA hk hRp hY hOwn hMx (fun hA' => ?_) rfl, fun g z k hz => ?_⟩
    · unfold fl4ChargeBudget
      rw [nd_gets_bindSc, nd_bind_oneSc hHead]
      rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
        ({((), τ)}, False) from rfl)]
      repeat rw [nd_gets_bindSc]
      rw [NonDet.when, if_neg (hCt ▸ unsch)]
      rfl
    · obtain ⟨z0, n0, hz0, R1⟩ := H1.scr.sc sc hscC
      change (updKSc σ p (.schedContext y n)).kheap (scNameA m sc) = _ at hz0
      rw [updKSc_same] at hz0; cases hz0
      have hx := R1.strong (hAct.trans hA')
      have ne := refills_neL hx.wf
      simpa [hx.refills] using ne
    · by_cases e : σ.curSc = idleScPtr
      · have ey := hIdleY e
        subst ey
        change (updKSc σ p (.schedContext y n)).kheap idleScPtr = _ at hz
        rw [updKSc_selfA hk] at hz
        exact g z k hz
      · change (updKSc σ p (.schedContext y n)).kheap idleScPtr = _ at hz
        rw [updKSc_kheap, Function.update_of_ne (by rw [← hcur]; exact Ne.symm e)] at hz
        exact g z k hz
  refine WP.spec_mono (WP.spec_and core (J.chargeP1PreA hA Fc noSwitch hnq used false)) ?_
  rintro ⟨s', a'⟩ ⟨⟨ha', τ, y, he, eτ, H3, Y, Fr, KS, rdy⟩, sysl, symL, bxi⟩
  dsimp only at ha' H3 Y Fr sysl symL bxi ⊢
  subst ha'
  have FR : SchedFrameA σ τ :=
    frame_of_runA (inferInstance : SPresInst (fl4ChargeBudget (Z := Unit) used.bv false)).pres
      (by rw [he]; try exact Set.mem_singleton _)
  have SH : ChargeShapeA σ τ := by
    subst eτ
    exact ⟨rfl, rfl, rfl, rfl, ⟨y, n, by rw [hcur]⟩, Or.inl ⟨rfl, rfl, rfl⟩, rdy, ⟨rfl, rfl, rfl⟩⟩
  have hc0 : τ.consumedTime = 0 := by rw [eτ]
  refine ⟨τ, he, J.of_chargeStepA (Q' := Z.Q) (R' := Z.R) Y Fr FR KS SH sysl symL bxi hc0, hc0, ?_, ?_, ?_, ?_⟩ <;>
    rw [eτ] <;> rfl

/-- **The record across the clear of the node's consumed time** (`after_invocation`'s inactive-SC branch). -/
theorem JStage3A.clearConsumedRecA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m) :
    JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
      (L.wr s (L.nodeA s layout.node.CONSUMED) 0#u64) a { σ with consumedTime := 0 } := by
  let τ : State Unit := { σ with consumedTime := 0 }
  obtain ⟨cA, ecA⟩ : ∃ b, b = L.nodeAt s (L.cpu s) layout.node.CONSUMED := ⟨_, rfl⟩
  obtain ⟨s', es'⟩ : ∃ s', s' = L.wr s cA 0#u64 := ⟨_, rfl⟩
  have es : L.wr s (L.nodeA s layout.node.CONSUMED) 0#u64 = s' := by rw [es', ecA]; rfl
  rw [es]
  obtain ⟨H1, w1⟩ := (J.sr.toB σ.curThread).clearConsumedA
  have H1' : SchedSRB st Z m κ s' τ σ.curThread := by rw [es', ecA]; exact H1
  have H3 : SchedSRA st Z m κ s' τ := ⟨H1'.toSchedSRN, J.sr.rd.of_eq rfl rfl rfl⟩
  have hcA : SKsA (L.ksb s) cA := by
    rw [ecA]
    exact J.sr.toSchedSRN.node_sks J.sr.sch.cpuCs (by unfold layout.node.CONSUMED; decide)
  have w2 : WritesIn st s s' (· = cA) := by rw [es', ecA]; exact w1
  have frame : MFrA (st := st) Z m s s' σ τ := MFrA.of_sw rfl (w2.mono fun _ e => Or.inl (e ▸ hcA))
  obtain ⟨x, k, hk, -⟩ := J.sr.scr.sc _ J.sr.cscC
  change σ.kheap (scNameA m (L.cscW s)) = _ at hk
  obtain ⟨E2, M2, Y2⟩ := entryScFrameA J.yieldQueueA J.sr.cscC hk
    (show τ.kheap = (updKSc σ (scNameA m (L.cscW s)) (.schedContext x k)).kheap by rw [updKSc_selfA hk]) rfl frame
  have FR : SchedFrameA σ τ := SchedFrameA.of_eq rfl rfl rfl rfl rfl rfl rfl rfl
  have KS : ScChargeKeepA σ τ := ⟨fun q z j hz => ⟨z, hz, rfl, rfl, rfl, rfl, fun _ h => h⟩, fun q y h => h⟩
  have SH : ChargeShapeA σ τ := ⟨rfl, rfl, rfl, rfl,
    ⟨x, k, by rw [J.sr.toSchedSRN.currentScA, updKSc_selfA hk]⟩, Or.inl ⟨rfl, rfl, rfl⟩, fun g => g,
    ⟨rfl, rfl, rfl⟩⟩
  -- A64 P1's invariants across the node word
  have nd := J.sq.nodes _ J.sq.cur
  have d40 : layout.node.CONSUMED.val < 4288 := by simp [layout.node.CONSUMED]
  have v40 : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
  have a40 := nodeAt_aligned nd d40 (by rw [v40])
  rw [← ecA] at a40
  have hw : WritesIn st s s' (fun b => b = cA) := w2
  have Lc := LvC.of_blk (BXI.blk J.sys.ent.bxi)
  have lf40 : LowFree layout.node.CONSUMED.val := by rw [v40]; unfold LowFree; omega
  have bx := nodew_bxc (o := layout.node.CONSUMED) (v := 0#u64) J.sys.ent.bxi lf40 (by rw [v40]; omega)
    (by rw [v40]; omega)
  rw [← ecA, ← es'] at bx
  have dfw : ∀ b : U64, b = cA → ∃ c ∈ Z.Cs, ∃ o : U64, o.val < 4288 ∧ o.val ≠ 88 ∧ o.val ≠ 8 ∧ b = L.nodeAt s c o :=
    fun b e => ⟨_, J.sq.cur, _, d40, by rw [v40]; omega, by rw [v40]; omega, e.trans ecA⟩
  have d : DF st H Z.Cs (L.curW s) ∅ s s' := by
    refine ⟨hw.mono fun b hb => ?_, (LvF.ofCwN Lc hw fun b _ hb => ?_).mono (LvF.none_le _)⟩
    · obtain ⟨c, hc, o, o1, o2, -, e⟩ := dfw b hb
      exact Or.inl (Or.inr (Or.inl ⟨c, hc, o, o1, o2, e⟩))
    · obtain ⟨c, hc, o, o1, o2, o3, e⟩ := dfw b hb
      exact Or.inr ⟨c, hc, o, o1, o2, o3, s, rfl, e⟩
  have lvf : LvF st H.tcbs Z.Cs H.replies H.scs H.ntfns LvX.none s s' := by
    refine LvF.ofCwN Lc hw fun b _ hb => ?_
    obtain ⟨c, hc, o, o1, o2, o3, e⟩ := dfw b hb
    exact Or.inr ⟨c, hc, o, o1, o2, o3, s, rfl, e⟩
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  obtain ⟨sysl, symL⟩ : SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' := by
    have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
    obtain ⟨Q, R, q⟩ := J.sys.ent.bxi.blk.1
    have hSg := J.sys.ent.bxi.blk.2.2.2.2
    refine SysL.dfT (Bw := fun _ => False) J.sys.ent.heap hO J.sys.ent.bxi (Or.inr lvf) hKo (fun _ h => h.elim)
      (fun _ _ _ _ _ h => h) J.sys.sysl J.symL (DFB.ofDF d)
      (J.sys.sysl.ipc.keep (IbK.of_w q.tcbs d.w fun y hy hb => ?_))
    rcases hb with hk | ⟨o, -, hl, h8, e⟩
    · exact ib_not_kw8 q (fun c hc => absurd hc (Set.notMem_empty c)) hSg.sub
        (fun e he => absurd he (Set.notMem_empty e)) hy (Or.inl hk)
    · exact ib_not_ks q hSg hy (by omega) h8 e
  exact J.of_chargeStepA (Q' := Z.Q) (R' := Z.R) ⟨H3, E2, M2, Y2⟩ frame FR KS SH sysl symL bx.1.1 rfl

end

end

end Fl4ProofsA64.P3

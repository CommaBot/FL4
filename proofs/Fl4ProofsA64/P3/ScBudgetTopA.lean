import Fl4ProofsA64.P3.ScEntryBudgetA

/-! The raw-clock budget prefix at syscall and interrupt entry. The
clock, FL4 timer limits and single domain are [P] agreements.
The entry invariants and the timeout CSpace/IPC leaf are [J] facts. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The clock survives the check, and successful checks establish offset
capacity. A failed check clears consumption and either requests a new
thread or keeps a nonrunnable current thread. -/
structure CheckBudgetPostA (Clock : A → MachineState → Prop)
    (a : A) (σ : State Unit) (b : Bool) (τ : State Unit) : Prop where
  clock : Clock a τ.machineState
  machine : τ.machineState = σ.machineState
  time : τ.curTime = σ.curTime
  idle : ActIdleA τ
  success : b = true → τ = σ ∧ CurInvA τ ∧ OffReadyA τ ∧ OffOKA τ
  failure : b = false → τ.consumedTime = 0 ∧ (τ.schedulerAction = .chooseNewThread ∨
    CurInvA τ ∧ ∀ t, τ.kheap τ.curThread = some (.tcb t) → runnable t.tcbState ≠ true)

set_option maxRecDepth 4096 in
theorem check_budget_entry_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (R : OffReadyA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (clk : Clock a σ.machineState) (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hnd : numDomains = 1) :
    sched.check_budget st ar s a ⦃ r => ∃ τ Q' R',
      fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ ∧
      CheckBudgetPostA Clock r.2.2 σ r.1 τ ⦄ := by
  let used := L.mem s (L.nodeA s layout.node.CONSUMED)
  have hUsed : σ.consumedTime = used.bv := H.sched.rest.consumed
  unfold sched.check_budget
  rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok]
  have dec := entryBudgetDecisionA H.sched.toSchedSRN I P.cores a hMin
  rw [eq_of_spec_fd (sched.cur_sc.spec s), bind_ok, eq_of_spec_fd (sched.consumed.specA s), bind_ok] at dec
  refine WP.spec_bind dec ?_
  rintro b ⟨e, good⟩
  have spec :
      fl4CheckBudget (Z := Unit) σ = (if b then
        NonDet.gets (fun s : State Unit => !isCurDomainExpired s)
      else fl4ChargeBudget used.bv true >>= fun _ => (pure false : SMonad Unit Bool)) σ := by
    unfold fl4CheckBudget
    rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc e]
    split_ifs
    · rw [nd_gets_bindSc]
      rfl
    · rw [nd_gets_bindSc, hUsed]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (charge_budget_entry_refinesA H I Idle P a clk T hag hMin hLimit used true) ?_
    rintro ⟨s1, a1⟩ ⟨τ, Q', R', h, H', C, ht, hm, hc, hi, ha⟩
    change ok (false, s1, a1) ⦃ _ ⦄
    rw [WP.spec_ok]
    refine ⟨τ, Q', R', ?_, H', ⟨C, hm, ht, hi, by simp, fun _ => ⟨hc, ha⟩⟩⟩
    rw [spec, if_neg (by decide : ¬ false = true), nd_bind_oneSc h]
    rfl
  · simp only [↓reduceIte, is_cur_domain_expired_eqA, bind_ok, WP.spec_ok]
    refine ⟨σ, Z.Q, Z.R, ?_, H, ⟨clk, rfl, rfl, Idle, fun _ => ⟨rfl, I, R, good rfl R⟩, by simp⟩⟩
    rw [spec, if_pos rfl]
    simp [NonDet.gets, NonDet.pure, isCurDomainExpired, hnd]

private def budgetRestartA (result : Bool) : SMonad Unit Bool := do
  let cur ← NonDet.gets fun s : State Unit => s.curThread
  let st ← getThreadState cur
  NonDet.when (¬result ∧ runnable st) <| setThreadState cur .restart
  return result

set_option maxRecDepth 4096 in
private theorem budgetRestart_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ τ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s τ) (a : A) {Clock : A → MachineState → Prop} (b : Bool)
    (P : CheckBudgetPostA Clock a σ b τ) :
    (do
      let ct ← sched.cur_thread st s
      if b then ok (b, s, a)
      else
        let runnable ← sched.is_runnable st s ct
        if runnable then
          let s' ← sched.set_thread_state st s ct sched.TS_RESTART
          ok (b, s', a)
        else ok (b, s, a)) ⦃ r => ∃ ω,
      budgetRestartA b τ = ({(r.1, ω)}, False) ∧
      YieldQueueRelA (st := st) Z m κ r.2.1 ω ∧ CheckBudgetPostA Clock r.2.2 σ r.1 ω ⦄ := by
  let ct := L.curW s
  have ht := H.sched.curT
  obtain ⟨x, hk, _⟩ := H.sched.sch.tcb ct ht
  have hCt := H.sched.sch.curThread
  have state : getThreadState (Z := Unit) τ.curThread τ = ({(x.tcbState, τ)}, False) := by
    unfold getThreadState
    rw [hCt, threadGet_eqSc _ hk]
  have spec :
      budgetRestartA b τ =
        (NonDet.when (¬b ∧ runnable x.tcbState) (setThreadState τ.curThread .restart) >>=
          fun _ => (pure b : SMonad Unit Bool)) τ := by
    unfold budgetRestartA
    rw [nd_gets_bindSc, nd_bind_oneSc state]
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro t he
  rw [show t = ct from he]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) s ct), bind_ok]
    have c := H.states ct ht x hk
    have er : decide (L.mem s (stA ct) = sched.TS_RUNNING ∨ L.mem s (stA ct) = sched.TS_RESTART ∨
        L.mem s (stA ct) = sched.TS_RUNNING_VM) = runnable x.tcbState := by
      apply Bool.eq_iff_iff.2
      rw [decide_eq_true_eq, runnable_iffA c]
    rw [er]
    by_cases hRun : runnable x.tcbState = true
    · rw [if_pos hRun]
      obtain ⟨zero, phase⟩ := P.failure rfl
      have choose : τ.schedulerAction = .chooseNewThread :=
        phase.resolve_right (fun h => h.2 x (by rwa [hCt]) hRun)
      have code : sched.TS_RESTART.val = tsCodeA .restart := by unfold sched.TS_RESTART tsCodeA; rfl
      refine WP.spec_bind (yieldRunnableA H ht hk hRun (by rfl : runnable ThreadState.restart = true) code) ?_
      rintro s' ⟨ω, hω, E, hK, hct, hRel, _, _⟩
      rw [WP.spec_ok]
      have eq : ω = updKSc τ (specPtr ct) (.tcb { x with tcbState := .restart }) := by
        have eh := yieldSetStateSpecA hk .restart
        have q := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hω.symm.trans eh)))).2
        rw [q]
        unfold stsActA
        rw [if_neg (by
          intro h
          have e := h.2.1
          change τ.schedulerAction = .resumeCurThread at e
          rw [choose] at e; cases e)]
      have idle : ActIdleA ω := by
        rw [eq]
        obtain ⟨i, hi, hb, hs, hr⟩ := P.idle.2
        have ne : τ.idleThread ≠ specPtr ct := by
          intro h
          rw [h, hk] at hi; cases hi
          rw [hs] at hRun; cases hRun
        refine ⟨(fun u hu => by change τ.schedulerAction = _ at hu; rw [choose] at hu; cases hu),
          ⟨i, ?_, hb, hs, hr⟩⟩
        change (updKSc τ (specPtr ct) _).kheap τ.idleThread = _
        rwa [updKSc_kheap, Function.update_of_ne ne]
      refine ⟨ω, ?_, E, ⟨?_, ?_, ?_, idle, by simp, fun _ => ⟨?_, Or.inl ?_⟩⟩⟩
      · rw [spec, NonDet.when, if_pos ⟨by decide, hRun⟩, hCt, nd_bind_oneSc hω]
        rfl
      · rw [eq]; exact P.clock
      · rw [eq]; exact P.machine
      · rw [eq]; exact P.time
      · rw [eq]; exact zero
      · rw [eq]; exact choose
    · rw [if_neg hRun, WP.spec_ok]
      refine ⟨τ, ?_, H, P⟩
      rw [spec, NonDet.when, if_neg (fun h => hRun h.2), nd_bind_oneSc (show
        NonDet.pure () τ = ({((), τ)}, False) from rfl)]
      rfl
  · simp only [↓reduceIte, WP.spec_ok]
    refine ⟨τ, ?_, H, P⟩
    rw [spec, NonDet.when, if_neg (by simp), nd_bind_oneSc (show
      NonDet.pure () τ = ({((), τ)}, False) from rfl)]
    rfl

set_option maxRecDepth 4096 in
theorem check_budget_restart_entry_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (R : OffReadyA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (clk : Clock a σ.machineState) (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hnd : numDomains = 1) :
    sched.check_budget_restart st ar s a ⦃ r => ∃ τ Q' R',
      fl4CheckBudgetRestart (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ ∧
      CheckBudgetPostA Clock r.2.2 σ r.1 τ ⦄ := by
  unfold sched.check_budget_restart
  refine WP.spec_bind (check_budget_entry_refinesA H I R Idle P a clk T hag hMin hLimit hnd) ?_
  rintro ⟨b, s1, a1⟩ ⟨τ, Q', R', he, H1, post⟩
  simp only [uncurry_apply_pair]
  refine WP.spec_mono (budgetRestart_refinesA H1 a1 b post) ?_
  rintro r ⟨ω, hω, H2, p⟩
  refine ⟨ω, Q', R', ?_, H2, p⟩
  change (fl4CheckBudget >>= budgetRestartA) σ = _
  rw [nd_bind_oneSc he]
  exact hω

set_option maxRecDepth 4096 in
private theorem timestamp_budget_prefixA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (R : OffReadyA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (now : NowAgreeA ar Clock) (clk : Clock a σ.machineState)
    (V : ValidMachineTimeA σ) (C : CounterStepA σ)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hnd : numDomains = 1) (restart : Bool) :
    (do
      let (s1, a1) ← sched.update_timestamp st ar s a
      if restart then sched.check_budget_restart st ar s1 a1 else sched.check_budget st ar s1 a1) ⦃ r =>
      ∃ σ1 τ Q' R',
        fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) ∧
        (if restart then fl4CheckBudgetRestart (Z := Unit) else fl4CheckBudget) σ1 = ({(r.1, τ)}, False) ∧
        YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ ∧
        CheckBudgetPostA Clock r.2.2 σ1 r.1 τ ∧ ValidMachineTimeA τ ⦄ := by
  refine WP.spec_bind (update_timestamp_refinesA H a now clk hnd V C I R Idle) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, e1, H1, clk1, v1, i1, r1, idle1, _, _, w1⟩
  simp only [uncurry_apply_pair]
  have eq : σ1 =
      fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (e1.symm.trans (fl4UpdateTimestamp_eqA σ))))).2
  have hct : σ1.curThread = σ.curThread := by rw [eq]; rfl
  have hsc : σ1.curSc = σ.curSc := by rw [eq]; rfl
  have hrq : σ1.readyQueues = σ.readyQueues := by rw [eq]; rfl
  have eSc : L.cscW s1 = L.cscW s := by
    apply scRenA_inj m (H1.sched.sch.scOff _ H1.sched.cscC) (H.sched.sch.scOff _ H.sched.cscC)
    exact H1.sched.currentScA.symm.trans (hsc.trans H.sched.currentScA)
  have P1 : EntryBudgetPlaceA st m κ s1 σ1 := by
    refine ⟨P.cores, ?_, ?_, ?_⟩
    · rw [eSc, H.sched.cpu_eq H1.sched]
      exact P.scCore
    · rw [hsc]
      exact P.notIdle
    · rw [hct, hrq]
      exact P.notReady
  have T1 : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s1 σ1 :=
    fun s' a' v w Hv Sv Mv Yv Cv tv run =>
      T s' a' v (w1.trans w rfl rfl) Hv Sv Mv Yv Cv (tv.trans hct) run
  have collect (r : Bool × S × A) (τ : State Unit) (Q' : U64 → U64 → List U64) (R' : U64 → List U64)
      (he : (if restart then fl4CheckBudgetRestart (Z := Unit) else fl4CheckBudget) σ1 = ({(r.1, τ)}, False))
      (Hv : YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ)
      (post : CheckBudgetPostA Clock r.2.2 σ1 r.1 τ) :
      ∃ σ1 τ Q' R',
        fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) ∧
        (if restart then fl4CheckBudgetRestart (Z := Unit) else fl4CheckBudget) σ1 = ({(r.1, τ)}, False) ∧
        YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ ∧
        CheckBudgetPostA Clock r.2.2 σ1 r.1 τ ∧ ValidMachineTimeA τ := by
    refine ⟨σ1, τ, Q', R', e1, he, Hv, post, ?_⟩
    unfold ValidMachineTimeA at v1 ⊢
    rw [post.time, post.machine]
    exact v1
  cases restart
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_mono (check_budget_entry_refinesA H1 i1 r1 idle1 P1 a1 clk1 T1 hag (hMin _) (hLimit _) hnd) ?_
    rintro r ⟨τ, Q', R', he, Hv, p⟩
    exact collect r τ Q' R' he Hv p
  · simp only [↓reduceIte]
    refine WP.spec_mono (check_budget_restart_entry_refinesA H1 i1 r1 idle1 P1 a1 clk1 T1 hag (hMin _) (hLimit _) hnd) ?_
    rintro r ⟨τ, Q', R', he, Hv, p⟩
    exact collect r τ Q' R' he Hv p

set_option maxRecDepth 4096 in
/-- The actual syscall and user-fault prefix, including Restart. -/
theorem budget_ok_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (R : OffReadyA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (now : NowAgreeA ar Clock) (clk : Clock a σ.machineState)
    (V : ValidMachineTimeA σ) (C : CounterStepA σ)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hnd : numDomains = 1) :
    syscall.budget_ok st ar s a ⦃ r => ∃ σ1 τ Q' R',
      fl4BudgetOk (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ ∧
      CheckBudgetPostA Clock r.2.2 σ1 r.1 τ ∧ ValidMachineTimeA τ ⦄ := by
  unfold syscall.budget_ok
  refine WP.spec_mono (by
    simpa only [↓reduceIte] using timestamp_budget_prefixA H I R Idle P a now clk V C T hag hMin hLimit hnd true) ?_
  rintro r ⟨σ1, τ, Q', R', e1, e2, Hv, post, valid⟩
  refine ⟨σ1, τ, Q', R', ?_, e1, Hv, post, valid⟩
  unfold fl4BudgetOk
  rw [nd_bind_oneSc e1]
  exact e2

set_option maxRecDepth 4096 in
/-- An interrupt uses the same observation and light budget check. -/
theorem irq_budget_prefix_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (R : OffReadyA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (now : NowAgreeA ar Clock) (clk : Clock a σ.machineState)
    (V : ValidMachineTimeA σ) (C : CounterStepA σ)
    (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hnd : numDomains = 1) :
    (do let (s1, a1) ← sched.update_timestamp st ar s a; sched.check_budget st ar s1 a1) ⦃ r =>
      ∃ σ1 τ Q' R', (fl4UpdateTimestamp >>= fun _ => fl4CheckBudget (Z := Unit)) σ = ({(r.1, τ)}, False) ∧
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.2.1 τ ∧
      CheckBudgetPostA Clock r.2.2 σ1 r.1 τ ∧ ValidMachineTimeA τ ⦄ := by
  refine WP.spec_mono (by
    simpa only [Bool.false_eq_true, ↓reduceIte] using timestamp_budget_prefixA H I R Idle P a now clk V C T hag hMin hLimit hnd false) ?_
  rintro r ⟨σ1, τ, Q', R', e1, e2, Hv, post, valid⟩
  exact ⟨σ1, τ, Q', R', by rw [nd_bind_oneSc e1]; exact e2, e1, Hv, post, valid⟩

end

end Fl4ProofsA64.P3.Sched

/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 2): **the record across a budget charge without the
timeout send** (`charge_budget … can`, `can = false` or the spec's send condition failing, `NoTimeoutA`: round robin,
invalid timeout handler, running VM; the unschedulable current thread is the plain case).

* `tcbSchedAction_anyMemA`, `entryRequeue_shapeA`, `chargeSteps_shapeA`: the spec queue shape of the charge
  (`ChargeShapeA`): the ready queues gain at most the current thread with the release queue kept (append), or lose it
  while the release queue gains at most it (postpone); `rescheduleRequired` enqueues nothing without a pending switch.
* `SpecIrqA.updScA`, `SchedValidA.chargeA` (F8), `SInvXA.chargeA`, `SIdleA.chargeA`: the spec invariants over that shape.
* `JStage3A.chargeNoSendA`: `charge_budget_noSendFrA` at the record, then `JStage3A.of_ipcStepA` (`P3/Stage3IpcGlueA`):
  the endpoint / notification / reply relations by `mcsStepFramesA`, `J7A` across the scheduler words (as
  `P3/Stage3RestartA`), F3–F8 and `SInvXA` by the shape.

Named premises:
* `charge_budget_noSendFrA`'s: [J] `T` (timeout leaf, read for validity only), `hcore` [S], `hni`, [P] clock / budget.
New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryArmsA
import Fl4ProofsA64.P3.Stage3KEntryP1A
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.TcbRestartFrameA
import Fl4ProofsA64.P3.Stage3McsFrA
import Fl4ProofsA64.P3.Stage3PartialSpecA
import Fl4ProofsA64.P3.Stage3LiftMachA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec queue shape -/

theorem tcbSchedAction_anyMemA (f : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) {σ : State Unit}
    {r : Unit × State Unit} (hr : r ∈ (tcbSchedAction (Z := Unit) f t σ).1) :
    ∃ d pr, r.2 = { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then f t (σ.readyQueues d pr) else σ.readyQueues d' p } := by
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, hq', hr⟩ := eqPres_mem hq hr
  have eq : q = σ.readyQueues d pr := by
    unfold getTcbQueue at hq'
    obtain ⟨z, hz, hq'⟩ := mem_bindA.1 hq'
    have ez : z = (σ.readyQueues, σ) := hz
    subst ez
    have := congrArg Prod.fst (show (q, σ) = (σ.readyQueues d pr, σ) from hq')
    exact this
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (f t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then f t q else σ.readyQueues d' p }) := hr
  refine ⟨d, pr, ?_⟩
  rw [er, ← eq]

instance (p : ObjRef) : QInst (getScRefillReady (Z := Unit) p) :=
  ⟨fun s x hx => by rw [← getScRefillReady_eqPres p s x hx]; exact QKeepA.refl _⟩
instance (p : ObjRef) (u : Ticks) : QInst (fl4GetScRefillSufficient (Z := Unit) p u) :=
  ⟨fun s x hx => by
    have h : PresR (@Eq (State Unit)) (fl4GetScRefillSufficient (Z := Unit) p u) := by
      unfold fl4GetScRefillSufficient; eqpres
    rw [← h s x hx]; exact QKeepA.refl _⟩
instance (p t : ObjRef) : QInst (entryRequeueA p t) := ⟨by unfold entryRequeueA; qpres⟩

/-- **The queue shape of `entryRequeueA p t`** for the owner `t` of `p` in no ready queue: append (the ready queues gain
at most `t`, the release queue is kept) or postpone (the ready queues keep only others, the release queue gains at most
`t`). The heap and the scheduler globals are kept. -/
theorem entryRequeue_shapeA {σ τ : State Unit} {p t : ObjRef}
    (hp : ∀ y k, σ.kheap p = some (.schedContext y k) → y.scTcb = some t)
    (hnq : ∀ d q, t ∉ σ.readyQueues d q)
    (h : ((), τ) ∈ (entryRequeueA p t σ).1) :
    τ.kheap = σ.kheap ∧ τ.curThread = σ.curThread ∧ τ.idleThread = σ.idleThread ∧ τ.curSc = σ.curSc ∧
    τ.schedulerAction = σ.schedulerAction ∧ τ.interruptIrqNode = σ.interruptIrqNode ∧
    ((τ.releaseQueue = σ.releaseQueue ∧ ∀ d q u, u ∈ τ.readyQueues d q → u ∈ σ.readyQueues d q ∨ u = t) ∨
     ((∀ d q u, u ∈ τ.readyQueues d q → u ∈ σ.readyQueues d q ∧ u ≠ t) ∧
      ∀ u ∈ τ.releaseQueue, u ∈ σ.releaseQueue ∨ u = t)) := by
  unfold entryRequeueA at h
  obtain ⟨b1, -, h⟩ := eqPres_mem (getScRefillReady_eqPres p) h
  have hs : PresR (@Eq (State Unit)) (fl4GetScRefillSufficient (Z := Unit) p 0) := by
    unfold fl4GetScRefillSufficient; eqpres
  obtain ⟨b2, -, h⟩ := eqPres_mem hs h
  split_ifs at h with hc
  · obtain ⟨d, pr, e⟩ := tcbSchedAction_anyMemA _ t h
    simp only at e
    subst e
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun d' q u hu => ?_⟩⟩
    simp only at hu
    split_ifs at hu with hh
    · unfold tcbSchedAppend at hu
      have hu' : u ∈ σ.readyQueues d pr ∨ u = t := by
        split_ifs at hu
        all_goals first
          | exact Or.inl hu
          | (rcases List.mem_append.1 hu with h1 | h1
             · exact Or.inl h1
             · exact Or.inr (List.mem_singleton.1 h1))
      rw [hh.1, hh.2]; exact hu'
    · exact Or.inl hu
  · unfold postpone at h
    obtain ⟨⟨o, σ1⟩, h1, h⟩ := mem_bindA.1 h
    try dsimp only at h
    obtain ⟨e1, y, k, hk, ho⟩ := getScObjRef_mem h1
    simp only at e1 ho
    rw [hp y k hk] at ho
    rw [e1, ho] at h
    obtain ⟨⟨t', σ2⟩, h2, h⟩ := mem_bindA.1 h
    try dsimp only at h
    have e2 : ((t', σ2) : ObjRef × State Unit) = (t, σ) := h2
    rw [(Prod.mk.inj e2).1, (Prod.mk.inj e2).2] at h
    obtain ⟨⟨u3, σ3⟩, h3, h⟩ := mem_bindA.1 h
    try dsimp only at h
    obtain ⟨d, pr, e3⟩ := tcbSchedAction_anyMemA _ t h3
    simp only at e3
    have q3 : ∀ d' q u, u ∈ σ3.readyQueues d' q → u ∈ σ.readyQueues d' q ∧ u ≠ t := by
      intro d' q u hu
      rw [e3] at hu
      simp only at hu
      split_ifs at hu with hh
      · unfold tcbSchedDequeue at hu
        obtain ⟨hm, hne⟩ := List.mem_filter.1 hu
        refine ⟨by rw [hh.1, hh.2]; exact hm, fun e => ?_⟩
        subst e
        simp at hne
      · exact ⟨hu, fun e => hnq d' q (e ▸ hu)⟩
    have k3 : σ3.kheap = σ.kheap := by rw [e3]
    have c3 : σ3.curThread = σ.curThread := by rw [e3]
    have i3 : σ3.idleThread = σ.idleThread := by rw [e3]
    have s3 : σ3.curSc = σ.curSc := by rw [e3]
    have a3 : σ3.schedulerAction = σ.schedulerAction := by rw [e3]
    have n3 : σ3.interruptIrqNode = σ.interruptIrqNode := by rw [e3]
    have r3 : σ3.releaseQueue = σ.releaseQueue := by rw [e3]
    obtain ⟨⟨u4, σ4⟩, h4, h⟩ := mem_bindA.1 h
    try dsimp only at h
    unfold tcbReleaseEnqueue at h4
    obtain ⟨⟨q, σ5⟩, h5, h4⟩ := mem_bindA.1 h4
    try dsimp only at h4
    have e5 : ((q, σ5) : List ObjRef × State Unit) = (σ3.releaseQueue, σ3) := h5
    rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h4
    obtain ⟨⟨q', σ6⟩, h6, h4⟩ := mem_bindA.1 h4
    try dsimp only at h4
    obtain ⟨hs6, hm6⟩ := orderedInsert_spec t _ readTcbReadyTime (· ≤ ·) h6
    simp only at hs6 hm6
    rw [hs6] at h4
    obtain ⟨⟨u7, σ7⟩, h7, h4⟩ := mem_bindA.1 h4
    try dsimp only at h4
    have e7 : ((u7, σ7) : Unit × State Unit) = ((), { σ3 with releaseQueue := q' }) := h7
    rw [(Prod.mk.inj e7).2] at h4
    have e4 : σ4 = { σ3 with releaseQueue := q' } ∨
        σ4 = { { σ3 with releaseQueue := q' } with reprogramTimer := true } := by
      unfold NonDet.when at h4
      split_ifs at h4
      · have e : ((u4, σ4) : Unit × State Unit) =
            ((), { { σ3 with releaseQueue := q' } with reprogramTimer := true }) := h4
        exact Or.inr (Prod.mk.inj e).2
      · have e : ((u4, σ4) : Unit × State Unit) = ((), { σ3 with releaseQueue := q' }) := h4
        exact Or.inl (Prod.mk.inj e).2
    have eτ : τ = { σ4 with reprogramTimer := true } :=
      (Prod.mk.inj (show (((), τ) : Unit × State Unit) = ((), { σ4 with reprogramTimer := true }) from h)).2
    have rls : ∀ u ∈ q', u ∈ σ.releaseQueue ∨ u = t := fun u hu =>
      (hm6 u hu).symm.imp_left fun e => r3 ▸ e
    rcases e4 with e | e <;> rw [e] at eτ <;> subst eτ <;>
      exact ⟨k3, c3, i3, s3, a3, n3, Or.inr ⟨q3, rls⟩⟩

/-- The spec scheduler state after a budget charge without the timeout send (`ChargeStepsA`). -/
structure ChargeShapeA (σ τ : State Unit) : Prop where
  cur : τ.curThread = σ.curThread
  idle : τ.idleThread = σ.idleThread
  csc : τ.curSc = σ.curSc
  irq : τ.interruptIrqNode = σ.interruptIrqNode
  kh : ∃ y n, τ.kheap = (updKSc σ σ.curSc (.schedContext y n)).kheap
  q : (τ.readyQueues = σ.readyQueues ∧ τ.releaseQueue = σ.releaseQueue ∧
      τ.schedulerAction = σ.schedulerAction) ∨
    (τ.schedulerAction = .chooseNewThread ∧ ActTcbA τ σ.curThread ∧ σ.curThread ∉ σ.releaseQueue ∧
      (∃ x, τ.kheap σ.curThread = some (.tcb x) ∧ runnable x.tcbState = true) ∧
      ((τ.releaseQueue = σ.releaseQueue ∧
          ∀ d p u, u ∈ τ.readyQueues d p → u ∈ σ.readyQueues d p ∨ u = σ.curThread) ∨
       ((∀ d p u, u ∈ τ.readyQueues d p → u ∈ σ.readyQueues d p ∧ u ≠ σ.curThread) ∧
        ∀ u ∈ τ.releaseQueue, u ∈ σ.releaseQueue ∨ u = σ.curThread)))
  /-- (record edit #8b) A ready `idle_sc_ptr` head stays ready. -/
  rdy : IdleRdyA σ → IdleRdyA τ
  /-- (record edit #8b-B1) The domain schedule is kept. -/
  dom : DomKeepA σ τ

/-- **The shape of the charge's spec steps** (module docstring). -/
theorem chargeSteps_shapeA {σ τ : State Unit} (hS : ChargeStepsA σ τ)
    (hsc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scTcb = some σ.curThread)
    (hcs : ∃ y k, σ.kheap σ.curSc = some (.schedContext y k))
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p) (hsw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (ht : τ.curTime = σ.curTime) : ChargeShapeA σ τ := by
  obtain ⟨y, n, hy, hS, hR⟩ := hS
  rcases hS with ⟨hsch, σ3, hreq, hres⟩ | ⟨-, rfl⟩
  swap
  · exact ⟨rfl, rfl, rfl, rfl, ⟨y, n, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩, fun g => hR g, ⟨rfl, rfl, rfl, rfl⟩⟩
  have hp : ∀ z k, (updKSc σ σ.curSc (.schedContext y n)).kheap σ.curSc = some (.schedContext z k) →
      z.scTcb = some σ.curThread := by
    intro z k hz
    rw [updKSc_same] at hz
    cases hz
    obtain ⟨z0, k0, hz0⟩ := hcs
    rw [hy z0 k0 hz0]
    exact hsc z0 k0 hz0
  obtain ⟨hk3, hc3, hi3, hcs3, ha3, hn3, hq3⟩ := entryRequeue_shapeA (σ := { updKSc σ σ.curSc
    (.schedContext y n) with consumedTime := 0 }) hp hnq (by rw [hreq]; exact Set.mem_singleton _)
  have hmem : ((), τ) ∈ (reschedReprogA σ3).1 := by
    rw [hres]; exact Set.mem_singleton _
  have hmem0 := hmem
  unfold reschedReprogA at hmem
  obtain ⟨⟨u4, σ4⟩, h4, h5⟩ := mem_bindA.1 hmem
  obtain ⟨hQ, ha4⟩ := rescheduleRequired_memA h4
  have eτ : τ = { σ4 with reprogramTimer := true } :=
    (Prod.mk.inj (show (((), τ) : Unit × State Unit) = ((), { σ4 with reprogramTimer := true }) from h5)).2
  subst eτ
  have Q3 : QKeepA { updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 } σ3 :=
    (inferInstance : QInst (entryRequeueA σ.curSc σ.curThread)).pres _ _ (by rw [hreq]; exact Set.mem_singleton _)
  have Q4 : QKeepA σ3 { σ4 with reprogramTimer := true } :=
    (show PresR QKeepA reschedReprogA by unfold reschedReprogA; qpres) σ3 _ hmem0
  have hD : DomKeepA σ { σ4 with reprogramTimer := true } :=
    (⟨rfl, rfl, rfl, rfl⟩ : DomKeepA σ { updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 }).trans
      (Q3.dom.trans Q4.dom)
  have hQ1 : σ4 = { σ3 with readyQueues := σ4.readyQueues, schedulerAction := σ4.schedulerAction } := hQ.1
  have k4 : σ4.kheap = σ3.kheap := by rw [hQ1]
  have c4 : σ4.curThread = σ3.curThread := by rw [hQ1]
  have i4 : σ4.idleThread = σ3.idleThread := by rw [hQ1]
  have s4 : σ4.curSc = σ3.curSc := by rw [hQ1]
  have n4 : σ4.interruptIrqNode = σ3.interruptIrqNode := by rw [hQ1]
  have r4 : σ4.releaseQueue = σ3.releaseQueue := by rw [hQ1]
  have q4 : ∀ d p u, u ∈ σ4.readyQueues d p → u ∈ σ3.readyQueues d p := fun d p u hu => by
    rcases hQ.2 d p u hu with h | ⟨e, -⟩
    · exact h
    · exact absurd (ha3.symm.trans e) (hsw u)
  obtain ⟨act, nrel, run⟩ := schedulable_actA hsch
  have rdy : IdleRdyA σ → IdleRdyA { σ4 with reprogramTimer := true } := fun g z k h => by
    show (refillHd z).rTime ≤ σ4.curTime
    have ht' : σ4.curTime = σ.curTime := ht
    rw [ht']
    exact hR g z k (by
      have h' : σ4.kheap idleScPtr = some (.schedContext z k) := h
      rwa [k4, hk3] at h')
  refine ⟨c4.trans hc3, i4.trans hi3, s4.trans hcs3, n4.trans hn3, ⟨y, n, k4.trans hk3⟩, Or.inr ⟨ha4,
    act.ofKh (k4.trans hk3), nrel, ?_, ?_⟩, rdy, hD⟩
  · obtain ⟨x, hx, hr⟩ := run
    exact ⟨x, by show σ4.kheap σ.curThread = _; rw [k4, hk3]; exact hx, hr⟩
  · rcases hq3 with ⟨hr, hq⟩ | ⟨hq, hr⟩
    · exact Or.inl ⟨r4.trans hr, fun d p u hu => hq d p u (q4 d p u hu)⟩
    · exact Or.inr ⟨fun d p u hu => hq d p u (q4 d p u hu), fun u hu => hr u (by rw [← r4]; exact hu)⟩

/-! ## The spec invariants over the shape -/

/-- **`ctQ` in record edit #8's form across the charge**: the charge either keeps the queues, the current thread and
the action, or leaves the action `chooseNewThread`. This is the post-state `SInvXA.ctQ` (record edit #8a); after an
append the current thread is in its ready queue and the action is `chooseNewThread`. -/
theorem ChargeShapeA.ctQ8A {σ τ : State Unit} (S : ChargeShapeA σ τ)
    (h : σ.schedulerAction = .resumeCurThread → ∀ d p, σ.curThread ∉ σ.readyQueues d p) :
    τ.schedulerAction = .resumeCurThread → ∀ d p, τ.curThread ∉ τ.readyQueues d p := by
  intro ha d p
  rcases S.q with ⟨hq, -, ea⟩ | ⟨hc, -⟩
  · rw [S.cur, hq]
    exact h (ea.symm.trans ha) d p
  · rw [hc] at ha
    cases ha

/-- `SpecIrqA` across an SC replaced by an SC. -/
theorem SpecIrqA.updScA {σ : State Unit} {p : ObjRef} {x y : SchedContext} {k n : Nat} (h : SpecIrqA σ)
    (hk : σ.kheap p = some (.schedContext x k)) : SpecIrqA (updKSc σ p (.schedContext y n)) := by
  have hct : ∀ c q, capTableAt c q (updKSc σ p (.schedContext y n)) ↔ capTableAt c q σ := fun c q => by
    unfold capTableAt
    by_cases e : q = p
    · subst e; simp [updKSc, hk]
    · simp [updKSc, Function.update_of_ne e]
  obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := h
  refine ⟨⟨⟨hinj, fun irq hi => (hct _ _).2 (hcn irq hi)⟩, fun irq hi c hc => hdom irq hi c ((hct _ _).1 hc)⟩,
    fun irq hi o b c e hc' => ?_, fun q o b c e hc' => ?_⟩
  · by_cases ep : σ.interruptIrqNode irq = p
    · obtain ⟨cs, hcs, -⟩ := hcn irq hi
      rw [ep, hk] at hcs; cases hcs
    · exact hsl irq hi o b c (by simpa [updKSc, Function.update_of_ne ep] using e) hc'
  · by_cases ep : q = p
    · subst ep
      simp [updKSc] at e; subst e
      simp [capOf] at hc'
    · exact href q o b c (by simpa [updKSc, Function.update_of_ne ep] using e) hc'

theorem scActive_of_maxA {y z : SchedContext} (h : y.scRefillMax = z.scRefillMax) : scActive y = scActive z := by
  unfold scActive activeSc; rw [h]

/-- The TCBs and active SCs across a charge (`ScChargeKeepA` forward, `SchedFrameA` backward). -/
theorem chargeTcbBackA {σ τ : State Unit} (K : ScChargeKeepA σ τ) (F : SchedFrameA σ τ) {p : ObjRef} {x : Tcb}
    (h : τ.kheap p = some (.tcb x)) : σ.kheap p = some (.tcb x) := by
  obtain ⟨y, hy⟩ := F.1.tcbBack h
  have e := (K.2 p y hy).symm.trans h
  cases e
  exact hy

theorem chargeActA {σ τ : State Unit} (K : ScChargeKeepA σ τ) {p : ObjRef} (h : ScActiveAtA σ p) :
    ScActiveAtA τ p := by
  obtain ⟨y, k, hy, ha⟩ := h
  obtain ⟨z, hz, -, -, -, hm, -⟩ := K.1 p y k hy
  exact ⟨z, k, hz, (scActive_of_maxA hm).trans ha⟩

theorem chargeActTcbA {σ τ : State Unit} (K : ScChargeKeepA σ τ) {t : ObjRef} (h : ActTcbA σ t) : ActTcbA τ t := by
  obtain ⟨x, sc, e1, e2, a⟩ := h
  exact ⟨x, sc, K.2 t x e1, e2, chargeActA K a⟩

/-- **F8 across the charge** (module docstring). -/
theorem SchedValidA.chargeA {σ τ : State Unit} (h : SchedValidA σ) (S : ChargeShapeA σ τ) (K : ScChargeKeepA σ τ)
    (F : SchedFrameA σ τ) : SchedValidA τ := by
  refine ⟨fun d p t hm => ?_, fun e1 e2 => ?_, fun t x sc e1 e2 e3 => ?_, fun t ht => ?_⟩
  · rcases S.q with ⟨hq, hr, -⟩ | ⟨-, act, nrel, -, hq⟩
    · rw [hq] at hm
      obtain ⟨a, n⟩ := h.rq d p t hm
      exact ⟨chargeActTcbA K a, by rw [hr]; exact n⟩
    · rcases hq with ⟨hr, hq⟩ | ⟨hq, hr⟩
      · rcases hq d p t hm with m | e
        · obtain ⟨a, n⟩ := h.rq d p t m
          exact ⟨chargeActTcbA K a, by rw [hr]; exact n⟩
        · subst e; exact ⟨act, by rw [hr]; exact nrel⟩
      · obtain ⟨m, ne⟩ := hq d p t hm
        obtain ⟨a, n⟩ := h.rq d p t m
        refine ⟨chargeActTcbA K a, fun hr' => ?_⟩
        rcases hr t hr' with e | e
        · exact n e
        · exact ne e
  · rcases S.q with ⟨hq, hr, ha⟩ | ⟨ha, -⟩
    · rw [ha] at e1
      rw [S.cur, S.idle] at e2
      obtain ⟨a, n⟩ := h.act e1 e2
      rw [S.cur, hr]
      exact ⟨chargeActTcbA K a, n⟩
    · rw [ha] at e1; cases e1
  · exact chargeActA K (h.blk t x sc (chargeTcbBackA K F e1) e2 e3)
  · rcases S.q with ⟨-, hr, -⟩ | ⟨-, act, -, -, hq⟩
    · rw [hr] at ht
      exact chargeActTcbA K (h.rls t ht)
    · rcases hq with ⟨hr, -⟩ | ⟨-, hr⟩
      · rw [hr] at ht
        exact chargeActTcbA K (h.rls t ht)
      · rcases hr t ht with e | e
        · exact chargeActTcbA K (h.rls t e)
        · subst e; exact act

/-- **The spec invariant across the charge** (module docstring), given the post-state `ctQ` and the queues' runnable
part (`SchedSRN.run`). -/
theorem SInvXA.chargeA {σ τ : State Unit} {m : McState} {n : Nat} (h : SInvXA σ m n) (hI : SIdleA σ m n)
    (S : ChargeShapeA σ τ) (K : ScChargeKeepA σ τ) (F : SchedFrameA σ τ) (run : RunQA τ)
    (hc0 : τ.consumedTime = 0) :
    SInvXA τ m n where
  mc := h.mc
  view := by unfold McView; rw [S.idle]; exact h.view
  curTcb := by obtain ⟨x, e⟩ := h.curTcb; exact ⟨x, by rw [S.cur]; exact K.2 _ x e⟩
  idleTcb := by obtain ⟨x, e, e2⟩ := h.idleTcb; exact ⟨x, by rw [S.idle]; exact K.2 _ x e, e2⟩
  onlyIdle t x e e2 := h.onlyIdle t x (chargeTcbBackA K F e) e2
  idleSc := by
    obtain ⟨x, y, k, e1, e2, e3, e4⟩ := h.idleSc
    obtain ⟨z, hz, -, -, ht, -⟩ := K.1 _ y k e3
    exact ⟨x, z, k, by rw [S.idle]; exact K.2 _ x e1, e2, hz, by rw [ht, S.idle]; exact e4⟩
  curSc := by
    obtain ⟨y, k, e⟩ := h.curSc
    obtain ⟨z, hz, -⟩ := K.1 _ y k e
    exact ⟨z, k, by rw [S.csc]; exact hz⟩
  ctQ := S.ctQ8A h.ctQ
  idleQ d p c hc hm := by
    rcases S.q with ⟨hq, -, -⟩ | ⟨-, -, -, ⟨x, hx, hr⟩, hq⟩
    · rw [hq] at hm; exact h.idleQ d p c hc hm
    · rcases hq with ⟨-, hq⟩ | ⟨hq, -⟩
      · rcases hq d p _ hm with m' | e
        · exact h.idleQ d p c hc m'
        · obtain ⟨y, hy, hs⟩ := hI.f3 c hc
          rw [e] at hy
          have e' := (K.2 _ y hy).symm.trans hx
          cases e'
          rw [hs] at hr
          exact absurd hr (by decide)
      · exact h.idleQ d p c hc (hq d p _ hm).1
  rq d p t ht := run.1 d p t ht
  rls t ht := by obtain ⟨x, e, -⟩ := run.2 t ht; exact ⟨x, e⟩
  rpos p y k e a := by
    obtain ⟨z, hz⟩ := F.2.1 p y k e
    obtain ⟨y', hy', -, -, -, hm, hne⟩ := K.1 p z k hz
    have e' := hy'.symm.trans e
    cases e'
    have az : scActive z = true := (scActive_of_maxA hm).symm.trans a
    exact hne az (h.rpos p z k hz az)
  irqN := by
    obtain ⟨y, k, e⟩ := h.curSc
    obtain ⟨y', n', hkh⟩ := S.kh
    exact (h.irqN.updScA (y := y') (n := n') e).of_eq hkh S.irq
  zc _ _ _ _ _ := hc0
  rlsRun t ht := by obtain ⟨x, e, r⟩ := run.2 t ht; exact ⟨x, e, r⟩
  curScReady hne := absurd hc0 hne
  faultSt p y hy hf := h.faultSt p y (chargeTcbBackA K F hy) hf

/-- **F3–F6 across the charge.** -/
theorem SIdleA.chargeA {σ τ : State Unit} {m : McState} {n : Nat} (h : SIdleA σ m n) (S : ChargeShapeA σ τ)
    (K : ScChargeKeepA σ τ) (F : SchedFrameA σ τ) : SIdleA τ m n where
  f3 c hc := by obtain ⟨x, e, e2⟩ := h.f3 c hc; exact ⟨x, K.2 _ x e, e2⟩
  f4 y k e := by
    obtain ⟨z, hz⟩ := F.2.1 _ y k e
    obtain ⟨y', hy', hr, -⟩ := K.1 _ z k hz
    have e' := hy'.symm.trans e
    cases e'
    rw [hr]; exact h.f4 z k hz
  f5 p y k e he := by
    obtain ⟨z, hz⟩ := F.2.1 p y k e
    obtain ⟨y', hy', -, -, ht, -⟩ := K.1 p z k hz
    have e' := hy'.symm.trans e
    cases e'
    exact h.f5 p z k hz (by rw [← ht, he, S.idle])
  f6 := h.f6.of_eq fun sl => F.1.specCapAt sl
  f7 y k e := by
    obtain ⟨z, hz⟩ := F.2.1 _ y k e
    obtain ⟨y', hy', -, -, -, hm, -⟩ := K.1 _ z k hz
    have e' := hy'.symm.trans e
    cases e'
    exact ⟨(scActive_of_maxA hm).trans (h.f7 z k hz).1, S.rdy (fun y k h' => (h.f7 y k h').2) y k e⟩
  idleSlot c hc := by
    obtain ⟨x, e, -⟩ := h.f3 c hc
    exact (idleVtKeepA e (K.2 _ x e) rfl rfl (h.idleSlot c hc) (h.idleBound c hc)).1
  idleBound c hc := by
    obtain ⟨x, e, -⟩ := h.f3 c hc
    exact (idleVtKeepA e (K.2 _ x e) rfl rfl (h.idleSlot c hc) (h.idleBound c hc)).2


/-! ## The record -/

section rec
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A TCB word other than the scheduler link words (`SC`, `NEXT`, `PREV`, `IN_QUEUES`) is off `MWrA`. -/
theorem tcbNotMWrA {κ : U64 → U64} (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (hb : K.val < 4096)
    (hK : K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) :
    ¬ MWrA (st := st) Z m σ s (wa t K) := by
  obtain ⟨hks, hsc⟩ := yieldTcbOffA H ht hb
  refine not_mwrA hsc (fun u hu => ?_) hks
  have field {k : U64} (hk : k.val < 4096) (hne : K.val ≠ k.val) :
      wa t K ≠ wa u k := field_ne (H.core.tcbs t ht) (H.core.tcbs u hu) hb hk (fun _ => hne)
  refine ⟨field (by decide) ?_, field (by decide) ?_, field (by decide) ?_, field (by decide) ?_⟩
  · exact fun e => hK.1 (by first | simpa using e | exact e.trans (by decide) | exact e.trans rfl)
  · exact fun e => hK.2.1 (by first | simpa using e | exact e.trans (by decide) | exact e.trans rfl)
  · exact fun e => hK.2.2.1 (by first | simpa using e | exact e.trans (by decide) | exact e.trans rfl)
  · exact fun e => hK.2.2.2 (by first | simpa using e | exact e.trans (by decide) | exact e.trans rfl)

/-- **`J7A` across scheduler-step writes** (`P3/Stage3RestartA`'s argument at any `SchedStepWA` write). -/
theorem JStage3A.j7_schedWrA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {s' : S} (w : WritesIn st s s' (SchedStepWA (st := st) Z m σ s)) (osk : OSKeep st OS s s') (σ' : State Unit) :
    J7A st (J7R2A st ar nA) Z H OS s' σ' m := by
  have kb : L.ksb s' = L.ksb s := w.1
  obtain ⟨Pt, Ub, vr, pn, arm, cc, vcc, dfa, hi, link, vcw, fu, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, Kut,
    KLv, ktK, hik⟩ := J.j7
  have vsr : VsKeep st (L.ksb s) Pt s s' := fun b hb => by
    refine w.mem_eq (vr.al _ hb) ?_
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepA (by omega) (by omega)
    · exact J.vsr_offStepA vr hb h
  have tab : TabKeep st s s' := ⟨kb, fun i => by rw [kb]; exact vsr _ (Or.inr (asW_at _ i))⟩
  refine ⟨Pt, Ub, by rw [kb]; exact vr, PoolNamed.ofTab kb (fun j => tab.2 j) osk pn, S1aArmCol.ofTab tab arm,
    S1aCapCol.ofOSK osk cc, CapInv.keepO vcc osk, CapInv.keepO dfa osk,
    HiCap511.keep hi (fun y hy => osk.capA hy) (fun y hy p m a e => ?_), fun p hp => link p ?_,
    by rw [kb]; exact vcw, FrUb.keepO fu osk, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits,
    R2.ofImage kb vsr (S1aSlotImage.ofSame R2.capRefs.refs fun _ hy => Or.inl (osk.capA hy)), Kut.keep osk, KLv, ktK,
    S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep R2 vsr, fun y hy R m a c => ⟨y, hy, m, a, by rwa [osk.capA hy] at c⟩⟩⟩
  · have live : p ∈ Hr := by rw [R2.highRoots]; exact ⟨y, hy, m, a, e⟩
    exact vsr _ (Or.inl ⟨p, R2.place.tables (R2.place.high.sub live), 4088#u64, by decide, by decide, rfl⟩)
  · unfold SchedPageA at hp ⊢
    rcases hp with hp | hp | hp | hp | hp | hp | hp | ⟨u, hu, hp⟩
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
    · rw [osk.capA hu] at hp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, hp⟩))))))

set_option maxHeartbeats 4000000 in
/-- The scheduler-action word `0` is `resume_cur_thread`. -/
theorem JStage3A.resumeA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) (h : L.actionW s = 0#u64) :
    σ.schedulerAction = .resumeCurThread := by
  rw [J.sr.sch.act]
  unfold actOfA
  rw [if_pos h]

/-- A charge-shaped step keeps the queues: only the current SC changes, keeping its replies and refill maximum. -/
theorem qk_chargeA {σ τ : State Unit} (KS : ScChargeKeepA σ τ) (SH : ChargeShapeA σ τ) (FR : SchedFrameA σ τ) :
    QKeepA σ τ := by
  obtain ⟨y, n, hk⟩ := SH.kh
  have other : ∀ q o, τ.kheap q = some o → (∀ z k, o ≠ .schedContext z k) → σ.kheap q = some o := by
    intro q o h ne
    rw [hk, updKSc_kheap] at h
    by_cases e : q = σ.curSc
    · subst e
      rw [Function.update_self] at h
      exact absurd (Option.some.inj h).symm (ne _ _)
    · rwa [Function.update_of_ne e] at h
  refine ⟨fun q z h => ⟨z, other q _ h (fun _ _ e => by cases e), rfl⟩,
    fun q z h => ⟨z, other q _ h (fun _ _ e => by cases e), List.Sublist.refl _⟩,
    fun q z h => ⟨z, other q _ h (fun _ _ e => by cases e), List.Sublist.refl _⟩,
    fun q z k h => ?_, fun q z h => ⟨z, other q _ h (fun _ _ e => by cases e), id⟩,
    SH.dom⟩
  obtain ⟨z0, h0⟩ := FR.2.1 q z k h
  obtain ⟨z', hz', hrep, -, -, hrm, -⟩ := KS.1 q z0 k h0
  rw [h] at hz'
  cases hz'
  exact ⟨z0, k, h0, fun r => ⟨by rwa [hrep] at r, fun a => (scActive_of_maxA hrm).trans a⟩⟩

/-- **The record across a charge-shaped scheduler step** (`MFrA`, the spec frame, the SC keep and the queue shape;
the back half of `JStage3A.chargeNoSendA`, shared with the yield). -/
theorem JStage3A.of_chargeStepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    {s' : S} {τ : State Unit} {Q' : U64 → U64 → List U64} {R' : U64 → List U64}
    (Y : YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ s' τ) (F : MFrA (st := st) Z m s s' σ τ)
    (FR : SchedFrameA σ τ) (KS : ScChargeKeepA σ τ) (SH : ChargeShapeA σ τ)
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (hc0 : τ.consumedTime = 0) :
    JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m s' a τ := by
  have w : WritesIn st s s' (SchedStepWA (st := st) Z m σ s) := F.wr.mono fun _ h => Or.inl h
  have wN : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := F.wr.mono fun _ h => Or.inl (Or.inl h)
  have osk : OSKeep st OS s s' := J.osKeep_stepA w
  have kb : L.ksb s' = L.ksb s := w.1
  have j7 := J.j7_schedWrA w osk τ
  have userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' := J.sys.ent.user.ksb kb
  obtain ⟨RN, HE, HS, -, -, -⟩ := mcsStepFramesA J.iplaced J.ipcPlace J.sr.toSchedSRN F FR.2.2
    (fun q y k hy => by obtain ⟨y', hy', hr, hyf, -⟩ := KS.1 q y k hy; exact ⟨y', hy', hr, hyf⟩)
    J.ntfn J.ep J.reply J.mcp J.yieldRel
  have K : IpcKeepA σ τ := by
    refine ⟨fun p x hx => ⟨x, KS.2 p x hx, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun p y k hy => ?_, fun p y' k' hy' => ?_⟩
    · obtain ⟨z, hz, -, hyf, -⟩ := KS.1 p y k hy
      exact ⟨z, k, hz, hyf⟩
    · obtain ⟨z, hz⟩ := FR.2.1 p y' k' hy'
      obtain ⟨z', hz', -, hyf, -⟩ := KS.1 p z k' hz
      have e := hz'.symm.trans hy'
      cases e
      exact ⟨z, k', hz, hyf⟩
  have tcbKeep : ∀ t ∈ Z.T, ∀ O : U64, O.val < 4096 → O.val % 8 = 0 →
      (O.val ≠ 3464 ∧ O.val ≠ 3480 ∧ O.val ≠ 3488 ∧ O.val ≠ 3592) → L.mem s' (wa t O) = L.mem s (wa t O) :=
    fun t ht O h1 h8 hK => F.wr.mem_eq (field_aligned (J.sr.core.tcbs t ht) h1 h8)
      (tcbNotMWrA J.sr.toSchedSRN ht h1 hK)
  have tw : ∀ t ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s' (wa t O) = L.mem s (wa t O) := fun t ht O hO h8 =>
    tcbKeep t ht O (by omega) h8 (by omega)
  have rv : RunVcpuInv st Z.T s' := fun t ht h0 => by
    have er : L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := by
      unfold runVcpuA
      exact tcbKeep t ht _ (by decide) (by decide) (by decide)
    have es : L.mem s' (Fl4ProofsA64.P1.stA t) = L.mem s (Fl4ProofsA64.P1.stA t) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact tcbKeep t ht _ (by decide) (by decide) (by decide)
    rw [es]
    exact J.runVcpu t ht (er ▸ h0)
  have bq : BlkQueuedA Z.T E N (L.mem s') τ :=
    J.blkQ.keepA (fun t ht => by rw [Notif.tBlockA_eq]; exact tcbKeep t ht _ (by decide) (by decide) (by decide))
      (fun t _ x' h => Or.inr ⟨x', chargeTcbBackA KS FR h, rfl⟩)
      (fun p y h => F.keep.obj p _ h (by intro _ _ e; cases e) (by intro _ e; cases e))
      (fun p y h => F.keep.obj p _ h (by intro _ _ e; cases e) (by intro _ e; cases e))
  have sv := J.schedValid.chargeA SH KS FR
  have si := J.sinv.chargeA J.sidle SH KS FR Y.sched.run hc0
  have sid := J.sidle.chargeA SH KS FR
  exact ⟨Q', R', Z.curOf, Z.curScOf, J.of_ipcStepA (Q := Q') (Rl := R') (curOf := Z.curOf)
    (curScOf := Z.curScOf) wN FR.1 FR.2.1 (qk_chargeA KS SH FR) FR.2.2 (fun _ _ => rfl) bxi sysl symL userOK j7 Y.sched HE RN HS K tw
    si sid rv bq sv⟩

set_option maxHeartbeats 4000000 in
/-- **The record across `charge_budget` without the timeout send** (module docstring). -/
theorem JStage3A.chargeNoSendA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    {Clock : A → MachineState → Prop} (clk : Clock a σ.machineState)
    (T : EntryValidFromA (st := st) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (used : U64) (can : Bool) (hns : can = true → NoTimeoutA used.bv σ)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s) :
    sched.charge_budget st ar s a used can ⦃ r => ∃ τ,
      fl4ChargeBudget (Z := Unit) used.bv can σ = ({((), τ)}, False) ∧ r.2 = a ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m r.1 r.2 τ ∧
      Clock r.2 τ.machineState ∧ ActIdleA τ ∧ τ.consumedTime = 0 ∧ ChargeShapeA σ τ ∧ ChargeStepsA σ τ ∧
      ScChargeKeepA σ τ ⦄ := by
  have E0 := J.yieldQueueA
  have P := J.budgetPlaceA hcore hni En.act
  refine WP.spec_mono (WP.spec_and (charge_budget_noSendFrA (ar := ar) E0 I Idle P a clk T hag hMin hLimit used can hns)
    (J.chargeP1A hA En used can)) ?_
  rintro ⟨s', a'⟩ ⟨⟨τ, Q', R', he, heF, Y, hcl, htm, -, hc0, hId, -, F, KS, CS, ha'⟩, sysl, symL, bxi⟩
  dsimp only at he heF Y hcl hc0 hId F KS CS ha' sysl symL bxi ⊢
  subst ha'
  have FR : SchedFrameA σ τ :=
    frame_of_runA (inferInstance : SPresInst (fl4ChargeBudget (Z := Unit) used.bv false)).pres heF
  have hsc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scTcb = some σ.curThread := by
    intro y k hy
    obtain ⟨t, hkt, hB, -⟩ := I.tcb
    obtain ⟨z, j, hz, ho⟩ := J.sr.inv.back _ _ _ hkt hB
    rw [hy] at hz; cases hz; exact ho
  have SH := chargeSteps_shapeA CS hsc J.sinv.curSc (J.sinv.ctQ (J.resumeA En.act)) noSwitch htm
  exact ⟨τ, he, rfl, J.of_chargeStepA Y F FR KS SH sysl symL bxi hc0, hcl, hId, hc0, SH, CS, KS⟩

set_option maxHeartbeats 2000000 in
/-- **`check_budget` at the record on an exhausted head refill without the timeout send** (the interrupt entry's
budget branch). -/
theorem JStage3A.checkBudgetNoSendA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    {Clock : A → MachineState → Prop} (clk : Clock a σ.machineState)
    (T : EntryValidFromA (st := st) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hex : fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(false, σ)}, False))
    (hns : NoTimeoutA σ.consumedTime σ) (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s) :
    sched.check_budget st ar s a ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ r.1 = false ∧ ChargeShapeA σ τ ∧ ChargeStepsA σ τ ∧ ScChargeKeepA σ τ ⦄ := by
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
  refine WP.spec_bind (J.chargeNoSendA noSwitch I Idle hcore hni clk T hag hMin hLimit used true
    (fun _ => by rw [← hUsed]; exact hns) hA En) ?_
  rintro ⟨s1, a1⟩ ⟨τ, h, -, JQ, -, -, -, SH, CS, KS⟩
  change ok (false, s1, a1) ⦃ _ ⦄
  rw [WP.spec_ok]
  refine ⟨τ, ?_, JQ, rfl, SH, CS, KS⟩
  rw [spec, nd_bind_oneSc h]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The interrupt entry's exhausted-budget branch at the record** (`KEntryChargeA` at `check_budget`, the
`hCharge` of `interrupt_recA` / `JStage3A.irqBudgetA`): the no-send branches by `JStage3A.checkBudgetNoSendA`; the
timeout send is the named premise `hSend`.

Named premises: [J] `hSend` (the timeout fault IPC at the record, Lift 2b's fault-sender send), [J] `T`,
`hni`; [P] `hA`, `hCs`, `one`, `hag`, `hmb`, `hLimit`. -/
theorem kentryChargeIrqA {AR' : A → HwRootA → Prop} {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (T : ∀ s1 a1 σ1, JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → EntryValidFromA (st := st) Z m κ Clock s1 σ1)
    (hA : P0.ArchTotal ar)
    (hSend : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m →
      ChargeEntryA st Ac s1 → CurInvA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      ¬ NoTimeoutA σ1.consumedTime σ1 →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ⦄) :
    KEntryChargeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ
      (sched.check_budget st ar) fl4CheckBudget := by
  intro s1 a1 σ1 hu e1 J1 En1 V1 CI1 R1 Act1 Cl1 hex
  have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans e1)))).2.symm
  have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
  have ni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [eσ1]; exact hni
  by_cases hns : NoTimeoutA σ1.consumedTime σ1
  · refine WP.spec_mono (J1.checkBudgetNoSendA sw1 CI1 Act1 (J1.curScOnCoreA hCs one) ni1 Cl1 (T s1 a1 σ1 J1) hag
      (hmb a1) (hLimit a1) hex hns hA En1) ?_
    rintro r ⟨τ, h, Q, -⟩
    exact ⟨τ, h, Q⟩
  · exact hSend s1 a1 σ1 hu e1 J1 En1 CI1 Act1 Cl1 hex hns

end rec


/-! ## Yield -/

theorem ScChargeKeepA.refl (σ : State Unit) : ScChargeKeepA σ σ :=
  ⟨fun _ z _ h => ⟨z, h, rfl, rfl, rfl, rfl, fun _ h' => h'⟩, fun _ _ h => h⟩

theorem ScChargeKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : ScChargeKeepA σ1 σ2) (h2 : ScChargeKeepA σ2 σ3) :
    ScChargeKeepA σ1 σ3 := by
  refine ⟨fun q z k hz => ?_, fun q x hx => h2.2 q x (h1.2 q x hx)⟩
  obtain ⟨z1, hz1, a1, b1, c1, d1, e1⟩ := h1.1 q z k hz
  obtain ⟨z2, hz2, a2, b2, c2, d2, e2⟩ := h2.1 q z1 k hz1
  exact ⟨z2, hz2, a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1,
    fun ha hn => e2 ((scActive_of_maxA d1).trans ha) (e1 ha hn)⟩

/-- An SC's consumed time rewritten keeps the charge's SC fields. -/
theorem ScChargeKeepA.consumedA {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (c : Ticks) :
    ScChargeKeepA σ (updKSc σ p (.schedContext { y with scConsumed := c } n)) := by
  refine ⟨fun q z k hz => ?_, fun q x hx => ?_⟩
  · by_cases e : q = p
    · subst e; rw [hk] at hz; cases hz
      exact ⟨_, updKSc_same _ _ _, rfl, rfl, rfl, rfl, fun _ h => h⟩
    · exact ⟨z, by rw [updKSc_kheap, Function.update_of_ne e]; exact hz, rfl, rfl, rfl, rfl, fun _ h => h⟩
  · have e : q ≠ p := fun e => by subst e; rw [hk] at hx; cases hx
    rw [updKSc_kheap, Function.update_of_ne e]; exact hx

/-- The charge shape across a later rewrite of the current SC object. -/
theorem ChargeShapeA.consumedA {σ τ1 τ : State Unit} (S : ChargeShapeA σ τ1) (K : ScChargeKeepA τ1 τ)
    {y' : SchedContext} {n' : Nat} (hτ : τ = updKSc τ1 σ.curSc (.schedContext y' n'))
    {x : SchedContext} {k : Nat} (hx : τ1.kheap σ.curSc = some (.schedContext x k))
    (href : y'.scRefills = x.scRefills) : ChargeShapeA σ τ := by
  subst hτ
  have rdy : IdleRdyA τ1 → IdleRdyA (updKSc τ1 σ.curSc (.schedContext y' n')) := fun g z j h => by
    show (refillHd z).rTime ≤ τ1.curTime
    rw [updKSc_kheap] at h
    by_cases e : idleScPtr = σ.curSc
    · rw [e, Function.update_self] at h
      cases h
      have := g x k (by rw [e]; exact hx)
      unfold refillHd at this ⊢
      rw [href]; exact this
    · rw [Function.update_of_ne e] at h
      exact g z j h
  obtain ⟨y, n, hkh⟩ := S.kh
  refine ⟨S.cur, S.idle, S.csc, S.irq, ⟨y', n', ?_⟩, ?_, fun g => rdy (S.rdy g),
    ⟨S.dom.index, S.dom.start, S.dom.table, S.dom.gvs⟩⟩
  · simp only [updKSc_kheap] at hkh ⊢
    rw [hkh, Function.update_idem]
  · rcases S.q with h | ⟨h1, act, nrel, ⟨x, hx, hr⟩, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, chargeActTcbA K act, nrel, ⟨x, K.2 _ x hx, hr⟩, h5⟩

section yld
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The yield's consumed-time restore with its frame** (`OuterEntryA`'s private `restoreYieldConsumedA` with
`YieldQueueRelA` and `MFrA`). -/
theorem restoreConsumedFrA (H0 : YieldQueueRelA (st := st) Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) (v : U64) :
    obj.Sc.set_consumed st sc s v ⦃ s' => ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      setScObjRef (Z := Unit) scConsumedUpdate (scNameA m sc) v.bv σ =
        ({((), updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n))}, False) ∧
      YieldQueueRelA (st := st) Z m κ s' (updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)) ∧
      MFrA (st := st) Z m s s' σ (updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)) ⦄ := by
  obtain ⟨x, n, hk, R⟩ := H0.sched.scr.sc sc hc
  refine WP.spec_mono (obj.Sc.set_consumed.specSc s sc v) ?_
  rintro s' rfl
  obtain ⟨rel, writes⟩ := R.set_consumed v
  have core : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
  have keep : L.mem (L.wr s (scWA sc 8#u64) v) (scCoreA sc) = L.mem s (scCoreA sc) := by
    rw [core]
    apply L.mem_wr_ne (R.hdr (by simp : (8#u64).val < 96) (by simp)).1
      (R.hdr (by simp : (16#u64).val < 96) (by simp)).1
    have fit := R.bounds.2.2
    rw [scWA_val (sc := sc) (K := 8#u64) (by simp; omega),
      scWA_val (sc := sc) (K := 16#u64) (by simp; omega)]
    simp
  have SR := H0.sched.scObjA hc hk writes rel rfl rfl rfl rfl keep
  have F : MFrA (st := st) Z m s (L.wr s (scWA sc 8#u64) v) σ
      (updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)) := cfgScFrameA hc hk writes
  obtain ⟨E2, M2, Y2⟩ := entryScFrameA (y := { x with scConsumed := v.bv }) H0 hc hk rfl rfl F
  exact ⟨x, n, hk, Sched.updateSchedContext_eqA hk _, ⟨SR, E2, M2, Y2⟩, F⟩

set_option maxHeartbeats 4000000 in
/-- **`handle_yield` at the record**: the reads, `charge_budget … false` (`charge_budget_noSendFrA`; no timeout send),
the SC's consumed time restored, then `JStage3A.of_chargeStepA`; A64 P1's invariants by `JStage3A.yieldP1A`. -/
theorem JStage3A.yieldA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (I : CurInvA σ) (Idle : ActIdleA σ)
    (hcore : L.mem s (scCoreA (L.cscW s)) = L.cpu s) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (nonidle : σ.curSc ≠ idleScPtr)
    {Clock : A → MachineState → Prop} (clk : Clock a σ.machineState)
    (T : EntryValidFromA (st := st) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (hA : P0.ArchTotal ar) (En : ChargeEntryA st Ac s)
    (hrun : Fl4ProofsA64.P1.Runnable (L.mem s (stA (L.curW s)))) :
    syscall.handle_yield st ar s a ⦃ r => ∃ τ, fl4HandleYield (Z := Unit) σ = ({((), τ)}, False) ∧ r.2 = a ∧
      JStage3QA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m r.1 r.2 τ ∧
      Clock r.2 τ.machineState ⦄ := by
  have E0 := J.yieldQueueA
  have place := J.budgetPlaceA hcore hni En.act
  suffices inner : (syscall.handle_yield st ar s a ⦃ r => ∃ τ Q' R',
      fl4HandleYield (Z := Unit) σ = ({((), τ)}, False) ∧ r.2 = a ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧ MFrA (st := st) Z m s r.1 σ τ ∧
      SchedFrameA σ τ ∧ ScChargeKeepA σ τ ∧ ChargeShapeA σ τ ∧ Clock r.2 τ.machineState ∧ τ.consumedTime = 0 ⦄) by
    refine WP.spec_mono (WP.spec_and inner (J.yieldP1A hA En hrun)) ?_
    rintro ⟨s', a'⟩ ⟨⟨τ, Q', R', he, ha', Y, F, FR, KS, SH, hcl, hc0⟩, sysl, symL, bxi⟩
    dsimp only at ha' Y F hcl hc0 sysl symL bxi ⊢
    subst ha'
    exact ⟨τ, he, rfl, J.of_chargeStepA Y F FR KS SH sysl symL bxi hc0, hcl⟩
  have hsc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scTcb = some σ.curThread := by
    intro y k hy
    obtain ⟨t, hkt, hB, -⟩ := I.tcb
    obtain ⟨z, j, hz, ho⟩ := J.sr.inv.back _ _ _ hkt hB
    rw [hy] at hz; cases hz; exact ho
  let sc := L.cscW s
  have hc : sc ∈ Z.C := E0.sched.cscC
  have hcur : σ.curSc = scNameA m sc := E0.sched.currentScA
  obtain ⟨x, n, hk, R⟩ := E0.sched.scr.sc sc hc
  have hx := R.strong (I.active nonidle _ _ (by rwa [hcur]))
  have ne := refills_neL hx.wf
  have hxne : x.scRefills ≠ [] := by simpa [hx.refills] using ne
  unfold syscall.handle_yield
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro csc hcsc
  change csc = sc at hcsc
  subst csc
  refine WP.spec_bind (obj.Sc.consumed.specSc s sc) ?_
  intro old hOld
  refine WP.spec_bind (sched.consumed.specA s) ?_
  intro elapsed hElapsed
  simp only [lift, bind_ok]
  let total := core.num.U64.wrapping_add old elapsed
  have elapsedEq : (L.mem s (L.nodeA s layout.node.CONSUMED)).bv = σ.consumedTime :=
    E0.sched.rest.consumed.symm
  have hTotal : total.bv = x.scConsumed + σ.consumedTime := by
    unfold total
    rw [core.num.U64.wrapping_add_bv_eq, hOld, ← R.consumed, hElapsed, elapsedEq]
  refine WP.spec_bind (sporadic.head.spec s sc) ?_
  intro head hHead
  have hAmount : (refillHd x).rAmount = head.amount.bv := by
    rw [refillHd_mapA hx.refills ne, ← head_eqA hx.wf, ← hHead]
    rfl
  refine WP.spec_bind (charge_budget_noSendFrA (ar := ar) E0 I Idle place a clk T hag hMin hLimit head.amount false
    (fun h => by cases h)) ?_
  rintro ⟨s1, a1⟩ ⟨τ1, Q, Rq, -, hCharge, H1, hClock, htm, -, hc1, -, -, F1, KS1, CS, ha1⟩
  dsimp only at hClock ha1 H1 F1
  have FR1 : SchedFrameA σ τ1 :=
    frame_of_runA (inferInstance : SPresInst (fl4ChargeBudget (Z := Unit) head.amount.bv false)).pres hCharge
  have SH1 := chargeSteps_shapeA CS hsc J.sinv.curSc (J.sinv.ctQ (J.resumeA En.act)) noSwitch htm
  refine WP.spec_bind (restoreConsumedFrA H1 hc total) ?_
  rintro s2 ⟨x1, n1, hk1, hRestore, H2, F2⟩
  rw [WP.spec_ok]
  have KS2 := ScChargeKeepA.consumedA hk1 total.bv
  have FR2 : SchedFrameA τ1 (updKSc τ1 (scNameA m sc) (.schedContext { x1 with scConsumed := total.bv } n1)) :=
    frame_of_runA (by unfold setScObjRef; spres) hRestore
  refine ⟨_, Q, Rq, ?_, ha1, H2, F1.trans F2 rfl rfl, PreO.trans FR1 FR2, ScChargeKeepA.trans KS1 KS2,
    SH1.consumedA KS2 (y' := { x1 with scConsumed := total.bv }) (n' := n1) (by rw [hcur]) (x := x1) (k := n1) (by rw [hcur]; exact hk1) rfl, hClock, hc1⟩
  unfold fl4HandleYield
  rw [nd_gets_bindSc, hcur, nd_bind_oneSc (Sched.getSchedContext_eqA hk), nd_gets_bindSc,
    nd_bind_oneSc (getRefillHead_eqA hk hxne), hAmount, nd_bind_oneSc hCharge, ← hTotal]
  exact hRestore

end yld

end

end Fl4ProofsA64.P3

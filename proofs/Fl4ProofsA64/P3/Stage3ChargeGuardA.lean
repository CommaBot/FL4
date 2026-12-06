/-
P3 (aarch64, A64 P6 guest-B, G3/G4 support): **an exhausted budget charge defeats the bound-VCPU interrupt entries'
guard** (`schedulable ∧ in no ready queue`, FL4 `vcpu::handle_vgic_maintenance` / `handle_vppi_event`).

After `check_budget` answers `false` (the head refill is insufficient: `fl4ChargeBudget`) the current thread is either
requeued (`tcbSchedAppend`, so it is in its ready queue), postponed (`postpone`, so it is in the release queue and not
schedulable), not schedulable to begin with, or (the timeout send) blocked. The handler then does nothing on both sides.

* `GuardFailA τ`: at `τ` the guard of `Fl4SpecA64.fl4BoundSchedGuard` (the queue and schedulable tests) fails.
* `tcbSchedAction_tcbMemA`, `orderedInsert_selfMem`, `entryRequeue_lowerA`: the lower-bound halves of
  `tcbSchedAction_anyMemA` / `entryRequeue_shapeA`: the requeue puts the thread into its ready queue or the release queue.
* `chargeSteps_guardFailA`: a charge without the timeout send (`ChargeStepsA`, as exported by
  `JStage3A.checkBudgetNoSendA`) ends in `GuardFailA`.

The timeout-send branch of the charge is the entry tops' named premise `hSend` (Lift 2b's fault-sender send); the entries
state its guard half as part of it (`P3/Stage3KEntryVgicA`'s `hSendG`). New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryChargeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- **The bound-VCPU interrupt entries' guard fails at `τ`** (the spec's `schedulable ∧ ∉ ready queue` test of the
current thread). -/
def GuardFailA (τ : State Unit) : Prop :=
  ∀ x, τ.kheap τ.curThread = some (.tcb x) →
    ¬ (schedulable τ.curThread τ = true ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority)

theorem GuardFailA.of_releaseA {τ : State Unit} (h : τ.curThread ∈ τ.releaseQueue) : GuardFailA τ := by
  intro x _ ⟨hs, _⟩
  unfold schedulable at hs
  simp only [decide_eq_true_eq] at hs
  exact hs.2.2 h

theorem GuardFailA.of_queuedA {τ : State Unit} {x : Tcb} (hx : τ.kheap τ.curThread = some (.tcb x))
    (h : τ.curThread ∈ τ.readyQueues x.tcbDomain x.tcbPriority) : GuardFailA τ := by
  intro y hy ⟨_, hq⟩
  rw [hx] at hy
  cases hy
  exact hq h

theorem GuardFailA.of_notSchedA {τ : State Unit} (h : schedulable τ.curThread τ = false) : GuardFailA τ :=
  fun _ _ ⟨hs, _⟩ => by rw [h] at hs; cases hs

/-! ## The requeue's lower bounds -/

/-- `tcbSchedAction` at a TCB `x` writes the queue of `x`'s domain and priority. -/
theorem tcbSchedAction_tcbMemA (f : ObjRef → List ObjRef → List ObjRef) {t : ObjRef} {σ : State Unit} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) {r : Unit × State Unit} (hr : r ∈ (tcbSchedAction (Z := Unit) f t σ).1) :
    r.2 = { σ with readyQueues := fun d' p =>
      if d' = x.tcbDomain ∧ p = x.tcbPriority then f t (σ.readyQueues x.tcbDomain x.tcbPriority)
      else σ.readyQueues d' p } := by
  unfold tcbSchedAction at hr
  obtain ⟨d, hd, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, hpr, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have ed : d = x.tcbDomain := by
    rw [threadGet_eqSc _ hk] at hd
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 hd)).1
  have ep : pr = x.tcbPriority := by
    rw [threadGet_eqSc _ hk] at hpr
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 hpr)).1
  subst ed ep
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) x.tcbDomain x.tcbPriority) := by
    unfold getTcbQueue; eqpres
  obtain ⟨q, hq', hr⟩ := eqPres_mem hq hr
  have eq : q = σ.readyQueues x.tcbDomain x.tcbPriority := by
    unfold getTcbQueue at hq'
    obtain ⟨z, hz, hq'⟩ := mem_bindA.1 hq'
    have ez : z = (σ.readyQueues, σ) := hz
    subst ez
    exact congrArg Prod.fst (show (q, σ) = (σ.readyQueues x.tcbDomain x.tcbPriority, σ) from hq')
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (f t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = x.tcbDomain ∧ p = x.tcbPriority then f t q else σ.readyQueues d' p }) := hr
  rw [er, ← eq]

/-- The ordered insert's result contains the inserted element. -/
theorem orderedInsert_selfMem {α β : Type} [Nonempty β] (t : α) (ts : List α) (f : α → RMonad Unit β)
    (R : β → β → Prop) {σ : State Unit} {r : List α × State Unit}
    (h : r ∈ (orderedInsert (Z := Unit) t ts f R σ).1) : t ∈ r.1 := by
  unfold orderedInsert at h
  obtain ⟨⟨val, σ1⟩, h1, h2⟩ := mem_bindA.1 h
  obtain ⟨⟨vals, σ2⟩, h3, h4⟩ := mem_bindA.1 h2
  obtain ⟨⟨z, σ3⟩, h5, h6⟩ := mem_bindA.1 h4
  obtain ⟨⟨z', σ4⟩, h7, h8⟩ := mem_bindA.1 h6
  have e7 : ((z', σ4) : _ × State Unit) = (z.takeWhile (fun p => decide (R p.2 val)) ++ [(t, val)] ++
      z.dropWhile (fun p => decide (R p.2 val)), σ3) := h7
  have e4 : r = (z'.map Prod.fst, σ4) := h8
  obtain ⟨hz', -⟩ := Prod.mk.inj e7
  rw [e4]
  simp only [List.mem_map]
  exact ⟨(t, val), by rw [hz']; simp, rfl⟩

theorem tcbSchedEnqueue_mono {t u : ObjRef} {q : List ObjRef} (h : u ∈ q) : u ∈ tcbSchedEnqueue t q := by
  unfold tcbSchedEnqueue
  by_cases hm : t ∈ q <;> simp [hm, h]

/-- `reschedule_required` keeps every ready-queue member. -/
theorem rescheduleRequired_lowerA {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (rescheduleRequired (Z := Unit) σ).1) :
    (∀ d p u, u ∈ σ.readyQueues d p → u ∈ r.2.readyQueues d p) ∧ r.2.kheap = σ.kheap ∧
      r.2.releaseQueue = σ.releaseQueue ∧ r.2.curThread = σ.curThread := by
  unfold rescheduleRequired at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have ex : x = (σ.schedulerAction, σ) := hx
  subst ex
  have noswitch : r ∈ (setSchedulerAction (Z := Unit) .chooseNewThread σ).1 →
      (∀ d p u, u ∈ σ.readyQueues d p → u ∈ r.2.readyQueues d p) ∧ r.2.kheap = σ.kheap ∧
        r.2.releaseQueue = σ.releaseQueue ∧ r.2.curThread = σ.curThread := fun h => by
    have e : r = ((), { σ with schedulerAction := .chooseNewThread }) := h
    rw [e]
    exact ⟨fun _ _ _ h => h, rfl, rfl, rfl⟩
  cases e : σ.schedulerAction with
  | resumeCurThread => simp only [e] at hr; exact noswitch hr
  | chooseNewThread => simp only [e] at hr; exact noswitch hr
  | switchThread t =>
    simp only [e] at hr
    obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
    have ez : z = (schedulable t σ, σ) := hz
    subst ez
    obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
    have eu : r = ((), { u.2 with schedulerAction := .chooseNewThread }) := hr
    have h1 : (∀ d p y, y ∈ σ.readyQueues d p → y ∈ u.2.readyQueues d p) ∧ u.2.kheap = σ.kheap ∧
        u.2.releaseQueue = σ.releaseQueue ∧ u.2.curThread = σ.curThread := by
      unfold NonDet.when at hu
      by_cases hs : schedulable t σ = true
      · rw [if_pos hs] at hu
        obtain ⟨o, -, hu⟩ := eqPres_mem (threadGet_eqPres _ t) hu
        obtain ⟨scp, -, hu⟩ := eqPres_mem (PresR.assertOpt o) hu
        obtain ⟨b1, -, hu⟩ := eqPres_mem (getScRefillSufficient_eqPres scp 0) hu
        obtain ⟨b2, -, hu⟩ := eqPres_mem (getScRefillReady_eqPres scp) hu
        obtain ⟨_, -, hu⟩ := eqPres_mem (PresR.assert _) hu
        obtain ⟨d, pr, e3⟩ := tcbSchedAction_anyMemA _ t hu
        rw [e3]
        refine ⟨fun d' p y hy => ?_, rfl, rfl, rfl⟩
        show y ∈ (if d' = d ∧ p = pr then tcbSchedEnqueue t (σ.readyQueues d pr) else σ.readyQueues d' p)
        split_ifs with hh
        · rw [hh.1, hh.2] at hy; exact tcbSchedEnqueue_mono hy
        · exact hy
      · rw [if_neg hs] at hu
        have : u = ((), σ) := hu
        rw [this]; exact ⟨fun _ _ _ h => h, rfl, rfl, rfl⟩
    rw [eu]
    exact h1

/-- **The requeue's lower bounds**: after `entryRequeueA p t` the owner `t` of `p` is in its ready queue or in the
release queue; the heap, the current thread and the scheduler action are kept. -/
theorem entryRequeue_lowerA {σ τ : State Unit} {p t : ObjRef} {x : Tcb}
    (hp : ∀ y k, σ.kheap p = some (.schedContext y k) → y.scTcb = some t)
    (hx : σ.kheap t = some (.tcb x))
    (h : ((), τ) ∈ (entryRequeueA p t σ).1) :
    τ.kheap = σ.kheap ∧ τ.curThread = σ.curThread ∧ τ.schedulerAction = σ.schedulerAction ∧
      (t ∈ τ.readyQueues x.tcbDomain x.tcbPriority ∨ t ∈ τ.releaseQueue) := by
  unfold entryRequeueA at h
  obtain ⟨b1, -, h⟩ := eqPres_mem (getScRefillReady_eqPres p) h
  have hs : PresR (@Eq (State Unit)) (fl4GetScRefillSufficient (Z := Unit) p 0) := by
    unfold fl4GetScRefillSufficient; eqpres
  obtain ⟨b2, -, h⟩ := eqPres_mem hs h
  split_ifs at h with hc
  · have e : τ = { σ with readyQueues := fun d' p' =>
        if d' = x.tcbDomain ∧ p' = x.tcbPriority then tcbSchedAppend t (σ.readyQueues x.tcbDomain x.tcbPriority)
        else σ.readyQueues d' p' } := tcbSchedAction_tcbMemA _ hx h
    subst e
    refine ⟨rfl, rfl, rfl, Or.inl ?_⟩
    show t ∈ (if x.tcbDomain = x.tcbDomain ∧ x.tcbPriority = x.tcbPriority then
      tcbSchedAppend t (σ.readyQueues x.tcbDomain x.tcbPriority) else _)
    rw [if_pos ⟨rfl, rfl⟩]
    unfold tcbSchedAppend
    by_cases hm : t ∈ σ.readyQueues x.tcbDomain x.tcbPriority
    · rw [if_neg (not_not.2 hm)]; exact hm
    · rw [if_pos hm]; simp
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
    have k3 : σ3.kheap = σ.kheap := by rw [e3]
    have c3 : σ3.curThread = σ.curThread := by rw [e3]
    have a3 : σ3.schedulerAction = σ.schedulerAction := by rw [e3]
    obtain ⟨⟨u4, σ4⟩, h4, h⟩ := mem_bindA.1 h
    try dsimp only at h
    unfold tcbReleaseEnqueue at h4
    obtain ⟨⟨q, σ5⟩, h5, h4⟩ := mem_bindA.1 h4
    try dsimp only at h4
    have e5 : ((q, σ5) : List ObjRef × State Unit) = (σ3.releaseQueue, σ3) := h5
    rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at h4
    obtain ⟨⟨q', σ6⟩, h6, h4⟩ := mem_bindA.1 h4
    try dsimp only at h4
    have hq' : t ∈ q' := orderedInsert_selfMem t _ readTcbReadyTime (· ≤ ·) h6
    obtain ⟨hs6, -⟩ := orderedInsert_spec t _ readTcbReadyTime (· ≤ ·) h6
    simp only at hs6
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
    rcases e4 with e | e <;> rw [e] at eτ <;> subst eτ <;>
      exact ⟨k3, c3, a3, Or.inr hq'⟩

/-- **A charge without the timeout send fails the guard** (`ChargeStepsA`, as exported by
`JStage3A.checkBudgetNoSendA`): the requeue or the postponement leaves the current thread in its ready queue or off
`schedulable`; the thread is not schedulable to begin with in the other branch. -/
theorem chargeSteps_guardFailA {σ τ : State Unit} (hS : ChargeStepsA σ τ)
    (hsc : ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → y.scTcb = some σ.curThread)
    (hcs : ∃ y k, σ.kheap σ.curSc = some (.schedContext y k))
    {x : Tcb} (hx : σ.kheap σ.curThread = some (.tcb x)) : GuardFailA τ := by
  obtain ⟨y, n, hy, hS, hR⟩ := hS
  obtain ⟨z0, k0, hz0⟩ := hcs
  have hne : σ.curSc ≠ σ.curThread := fun e => by rw [e] at hz0; rw [hz0] at hx; cases hx
  rcases hS with ⟨hsch, σ3, hreq, hres⟩ | ⟨hns, rfl⟩
  swap
  · exact GuardFailA.of_notSchedA hns
  have hp : ∀ z k, (({ updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 } : State Unit)).kheap σ.curSc =
      some (.schedContext z k) → z.scTcb = some σ.curThread := by
    intro z k hz
    have hz' : (updKSc σ σ.curSc (.schedContext y n)).kheap σ.curSc = some (.schedContext z k) := hz
    rw [updKSc_same] at hz'
    cases hz'
    rw [hy z0 k0 hz0]
    exact hsc z0 k0 hz0
  have hx' : (({ updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 } : State Unit)).kheap σ.curThread =
      some (.tcb x) := by
    show (updKSc σ σ.curSc (.schedContext y n)).kheap σ.curThread = _
    rw [updKSc_kheap, Function.update_of_ne hne.symm]
    exact hx
  obtain ⟨hk3, hc3, ha3, hmem⟩ := entryRequeue_lowerA hp hx' (by rw [hreq]; exact Set.mem_singleton _)
  have hm : ((), τ) ∈ (reschedReprogA σ3).1 := by rw [hres]; exact Set.mem_singleton _
  unfold reschedReprogA at hm
  obtain ⟨⟨u4, σ4⟩, h4, h5⟩ := mem_bindA.1 hm
  obtain ⟨hlow, hk4, hr4, hc4⟩ := rescheduleRequired_lowerA (r := (u4, σ4)) h4
  have eτ : τ = { σ4 with reprogramTimer := true } :=
    (Prod.mk.inj (show (((), τ) : Unit × State Unit) = ((), { σ4 with reprogramTimer := true }) from h5)).2
  subst eτ
  have cτ : (({ σ4 with reprogramTimer := true } : State Unit)).curThread = σ.curThread := by
    show σ4.curThread = _
    rw [hc4, hc3]; rfl
  rcases hmem with hq | hr
  · refine GuardFailA.of_queuedA (x := x) (by rw [cτ]; show σ4.kheap _ = _; rw [hk4, hk3]; exact hx') ?_
    rw [cτ]
    exact hlow _ _ _ hq
  · refine GuardFailA.of_releaseA ?_
    rw [cτ]
    show _ ∈ σ4.releaseQueue
    rw [hr4]
    exact hr

/-! ## The exhausted-charge premise of the entries -/

section charge
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The exhausted-charge premise of the VGIC / vPPI entries** (the `hSend` family): the budget charge's record and
the failed guard. Discharged by `chargeSteps_guardFailA` (`Stage3ChargeGuardA`) on the charges without the timeout
send; the timeout send is the entry tops' `hSend`. -/
def ChargeGuardPremA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (AR' : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) : Prop :=
  ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
    fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
    JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
    ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
    fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
    sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
      fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ GuardFailA τ ⦄


set_option maxHeartbeats 2000000 in
/-- **`ChargeGuardPremA` from the charge's cases** (`kentryChargeIrqA` with the guard): the charges without the timeout
send by `JStage3A.checkBudgetNoSendA` and `chargeSteps_guardFailA`; the timeout send (`hSendG`) is the entry tops' `hSend`
with the guard half. -/
theorem kentryChargeGuardA {Clock : A → MachineState → Prop}
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) (hni : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hLimit : ∀ a', sporadic.max_release_time ar a' ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (T : ∀ s1 a1 σ1, JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → EntryValidFromA (st := st) Z m κ Clock s1 σ1)
    (hA : P0.ArchTotal ar)
    (hSendG : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) → fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m →
      ChargeEntryA st Ac s1 → CurInvA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      ¬ NoTimeoutA σ1.consumedTime σ1 →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ, fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ∧ GuardFailA τ ⦄) :
    ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m Clock s a σ := by
  intro s1 a1 σ1 hu e1 J1 En1 V1 CI1 R1 Act1 Cl1 hex
  have eσ1 : σ1 = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ((fl4UpdateTimestamp_eqA σ).symm.trans e1)))).2.symm
  have sw1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := by rw [eσ1]; exact noSwitch
  have ni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by rw [eσ1]; exact hni
  by_cases hns : NoTimeoutA σ1.consumedTime σ1
  · refine WP.spec_mono (J1.checkBudgetNoSendA sw1 CI1 Act1 (J1.curScOnCoreA hCs one) ni1 Cl1 (T s1 a1 σ1 J1) hag
      (hmb a1) (hLimit a1) hex hns hA En1) ?_
    rintro r ⟨τ, h, Q, -, -, CS, -⟩
    refine ⟨τ, h, Q, ?_⟩
    obtain ⟨t, hkt, hB, -⟩ := CI1.tcb
    obtain ⟨z, j, hz, ho⟩ := J1.sr.inv.back _ _ _ hkt hB
    have hsc : ∀ y k, σ1.kheap σ1.curSc = some (.schedContext y k) → y.scTcb = some σ1.curThread := by
      intro y k hy; rw [hy] at hz; cases hz; exact ho
    exact chargeSteps_guardFailA CS hsc CI1.sc hkt
  · exact hSendG s1 a1 σ1 hu e1 J1 En1 CI1 Act1 Cl1 hex hns

end charge

end

end Fl4ProofsA64.P3

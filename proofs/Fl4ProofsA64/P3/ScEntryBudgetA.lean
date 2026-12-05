import Fl4ProofsA64.P3.ScEntryEndA
import Fl4ProofsA64.P3.ScTimeA
import Fl4ProofsA64.P3.ScYieldRunA

/-! AArch64 entry budget checks after the raw timestamp. The clock,
platform minimum and release limit are [P] agreements. Current
placement, queue exclusion and the timeout IPC boundary are [J] facts.
The action can be choose-new after exhaustion even while the outgoing
thread is still current. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem entryActiveA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (I : CurInvA σ) (hw : m.WF fl4A64Platform.numNodes)
    {x : SchedContext} {n : Nat}
    (hc : σ.kheap (scNameA m (L.cscW s)) = some (.schedContext x n)) : scActive x = true := by
  have hcur := H.currentScA
  by_cases hni : σ.curSc ≠ idleScPtr
  · exact I.active hni _ _ (by rwa [hcur])
  · have hid : specPtr (L.cscW s) = m.idleScOf m.curCore := by
      by_contra e
      have he := not_not.1 hni
      rw [hcur, scNameA, if_neg e] at he
      exact H.sch.scOff (L.cscW s) H.cscC e he
    obtain ⟨y, j, hy, R⟩ := H.scr.sc _ H.cscC
    change σ.kheap (scNameA m (L.cscW s)) = _ at hy
    rw [hc] at hy; cases hy
    have e := R.idle (IdleScA.of_view hw hid)
    unfold scActive activeSc
    rw [R.max] at e
    simp [e, Nat.pos_of_ne_zero e]

/-- The concrete budget decision reads the current node's usage and
compares the saturating head capacity with the FL4 minimum. -/
theorem entryBudgetDecisionA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) (I : CurInvA σ) (hw : m.WF fl4A64Platform.numNodes)
    (a : A) (min : Fl4MinBudgetAgreeA ar a) :
    (do
      let sc ← sched.cur_sc st s
      let c ← sched.consumed st s
      sporadic.sufficient st ar s a sc c) ⦃ b =>
      fl4GetScRefillSufficient (Z := Unit) σ.curSc σ.consumedTime σ = ({(b, σ)}, False) ∧
      (b = true → OffReadyA σ → OffOKA σ) ⦄ := by
  obtain ⟨x, n, hk, R⟩ := H.scr.sc (L.cscW s) H.cscC
  have ha := entryActiveA H I hw hk
  have hne := H.inv.ne hk ha
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  rintro sc rfl
  refine WP.spec_bind (sched.consumed.specA s) ?_
  rintro used rfl
  refine WP.spec_mono (fl4_sufficient_refinesA a H.scr H.cscC hk ha _ min) ?_
  intro b h
  change fl4RefillSufficient (L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED)).bv (refillHd x) = b at h
  refine ⟨?_, ?_⟩
  · rw [H.currentScA, H.rest.consumed, fl4GetScRefillSufficient_eqA hk hne, h]
  · intro hb hR
    refine hR.ok (fun y k hy => ?_)
    rw [H.currentScA, hk] at hy; cases hy
    have e : fl4RefillSufficient σ.consumedTime (refillHd x) = true := by
      rw [H.rest.consumed, h, hb]
    exact of_decide_eq_true e

private theorem entryRescheduleA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) :
    (do
        let s' ← sched.reschedule_required st s
        sched.set_reprogram st s') ⦃ s' => ∃ τ Q',
      (do
        rescheduleRequired (Z := Unit)
        NonDet.modify fun v : State Unit => { v with reprogramTimer := true }) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q' } m κ s' τ ∧
      τ.kheap = σ.kheap ∧ τ.releaseQueue = σ.releaseQueue ∧ τ.idleThread = σ.idleThread ∧
      τ.machineState = σ.machineState ∧ τ.curTime = σ.curTime ∧ τ.consumedTime = σ.consumedTime ∧
      τ.schedulerAction = .chooseNewThread ⦄ := by
  obtain ⟨v, he, fix, hkv, hrv, ha, hm⟩ := rescheduleResultA H.sched
  refine WP.spec_bind (yieldRescheduleA H) ?_
  rintro s' ⟨τ, Q', hτ, _, _, H', _⟩
  have e : τ = v := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1
    (congrArg Prod.fst (hτ.symm.trans he)))).2
  subst τ
  refine WP.spec_mono (sched.set_reprogram.spec s') ?_
  rintro s'' rfl
  let τ := { v with reprogramTimer := true }
  have out : SchedSRA st { Z with Q := Q' } m κ (L.wr s' (L.nodeA s' layout.node.REPROGRAM) 1#u64) τ :=
    ⟨H'.sched.toSchedSRN.set_repr, H'.sched.rd.of_eq rfl rfl rfl⟩
  have w : WritesIn st s' (L.wr s' (L.nodeA s' layout.node.REPROGRAM) 1#u64)
      (MWrA (st := st) { Z with Q := Q' } m v s') :=
    (writesIn_wr (v := 1#u64) H'.sched.toSchedSRN.reprA.1).mono
    (fun _ h => Or.inr (h ▸ H'.sched.toSchedSRN.repr_swr))
  obtain ⟨E, M, Y⟩ := yieldQueueFrameA H'.sched H'.states H'.mcp H'.links (show τ.kheap = v.kheap from rfl) w
  refine ⟨τ, Q', ?_, ⟨out, E, M, Y⟩, hkv, hrv, fix.idleThread, hm, fix.curTime, fix.consumedTime, ha⟩
  rw [nd_bind_oneSc he]
  rfl

/-- `entryRescheduleA` with the frame of `reschedule_required` and the REPROGRAM word. -/
theorem entryRescheduleFrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ) :
    (do
        let s' ← sched.reschedule_required st s
        sched.set_reprogram st s') ⦃ s' => ∃ τ Q',
      (do
        rescheduleRequired (Z := Unit)
        NonDet.modify fun v : State Unit => { v with reprogramTimer := true }) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q' } m κ s' τ ∧
      τ.kheap = σ.kheap ∧ τ.releaseQueue = σ.releaseQueue ∧ τ.idleThread = σ.idleThread ∧
      τ.machineState = σ.machineState ∧ τ.curTime = σ.curTime ∧ τ.consumedTime = σ.consumedTime ∧
      τ.schedulerAction = .chooseNewThread ∧ MFrA (st := st) Z m s s' σ τ ⦄ := by
  obtain ⟨v, he, fix, hkv, hrv, ha, hm⟩ := rescheduleResultA H.sched
  refine WP.spec_bind (yieldRescheduleA H) ?_
  rintro s' ⟨τ, Q', hτ, _, _, H', f⟩
  have e : τ = v := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1
    (congrArg Prod.fst (hτ.symm.trans he)))).2
  subst τ
  refine WP.spec_mono (sched.set_reprogram.spec s') ?_
  rintro s'' rfl
  let τ := { v with reprogramTimer := true }
  have out : SchedSRA st { Z with Q := Q' } m κ (L.wr s' (L.nodeA s' layout.node.REPROGRAM) 1#u64) τ :=
    ⟨H'.sched.toSchedSRN.set_repr, H'.sched.rd.of_eq rfl rfl rfl⟩
  have w : WritesIn st s' (L.wr s' (L.nodeA s' layout.node.REPROGRAM) 1#u64)
      (MWrA (st := st) { Z with Q := Q' } m v s') :=
    (writesIn_wr (v := 1#u64) H'.sched.toSchedSRN.reprA.1).mono
    (fun _ h => Or.inr (h ▸ H'.sched.toSchedSRN.repr_swr))
  obtain ⟨E, M, Y⟩ := yieldQueueFrameA H'.sched H'.states H'.mcp H'.links (show τ.kheap = v.kheap from rfl) w
  refine ⟨τ, Q', ?_, ⟨out, E, M, Y⟩, hkv, hrv, fix.idleThread, hm, fix.curTime, fix.consumedTime, ha,
    f.trans (Z' := { Z with Q := Q' }) (MFrA.ofParts w (SKeepA.of_kheap rfl) (SSzA.of_kheap rfl)) rfl rfl⟩
  rw [nd_bind_oneSc he]
  rfl

theorem entryScFrameA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s' : S} {σ τ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ)
    {sc : U64} (hc : sc ∈ Z.C) {x y : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hK : τ.kheap = (updKSc σ (scNameA m sc) (.schedContext y n)).kheap)
    (hY : y.scYieldFrom = x.scYieldFrom) (w : MFrA (st := st) Z m s s' σ τ) :
    StEqA Z.T (L.mem s') τ ∧ McpRelA Z.T m (L.mem s') τ ∧ YieldRelA Z.T Z.C m (L.mem s') τ := by
  have keep (u : ObjRef) (t : Tcb) : τ.kheap u = some (.tcb t) ↔ σ.kheap u = some (.tcb t) := by
    rw [hK]
    exact cfgTcbKeepA hk u t
  refine ⟨cfgKeepStatesA H.sched.toSchedSRN H.states w (fun u t => (keep u t).1), ?_⟩
  have word {t K : U64} (h : t ∈ Z.T) (hK' : K = 3440#u64 ∨ K = 3472#u64) :=
    yieldWordKeepA H.sched.toSchedSRN H.sched.curT (w.wr.mono fun _ e => Or.inl e) h (Or.inr hK')
  exact yieldFrameA H.mcp H.links
    (fun t ht => ⟨word ht (Or.inl rfl),
      yieldFlagsKeepA H.sched.toSchedSRN H.sched.curT (w.wr.mono fun _ e => Or.inl e) ht⟩)
    (fun t ht => word ht (Or.inr rfl))
    (fun t _ z hz => ⟨z, (keep _ _).2 hz, rfl, rfl, rfl⟩) (by
      intro c hC
      obtain ⟨z, j, hz, _⟩ := H.sched.scr.sc c hC
      by_cases e : scNameA m c = scNameA m sc
      · rw [e, hk] at hz; cases hz
        exact ⟨x, n, y, e.symm ▸ hk, by rw [hK, e, updKSc_same], hY⟩
      · exact ⟨z, j, z, hz, by rwa [hK, updKSc_kheap, Function.update_of_ne e], rfl⟩)

theorem entryCurInvA {σ : State Unit} (I : CurInvA σ) {p : ObjRef} {x y : SchedContext} {n : Nat}
    (hcur : σ.curSc = p) (hk : σ.kheap p = some (.schedContext x n)) (ha : scActive y = true) :
    CurInvA { updKSc σ p (.schedContext y n) with consumedTime := 0 } := by
  obtain ⟨t, ht, hb, hi⟩ := I.tcb
  have h := updKSc_same σ p (.schedContext y n)
  refine ⟨⟨t, (cfgTcbKeepA hk _ _).2 ht, hb, hi⟩, ⟨y, n, hcur.symm ▸ h⟩, ?_, I.notRel⟩
  intro _ z j hz
  change (updKSc σ p (.schedContext y n)).kheap σ.curSc = _ at hz
  rw [hcur, h] at hz; cases hz
  exact ha

private theorem entryActiveIdleA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (I : ActIdleA σ) {p : ObjRef} {x y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (ha : scActive y = scActive x) :
    ActIdleA { updKSc σ p (.schedContext y n) with consumedTime := 0 } := by
  let τ := { updKSc σ p (.schedContext y n) with consumedTime := 0 }
  have keep (u : ObjRef) (t : Tcb) : τ.kheap u = some (.tcb t) ↔ σ.kheap u = some (.tcb t) := cfgTcbKeepA hk u t
  obtain ⟨idle, hIdle, hB, hState, hR⟩ := I.2
  refine ⟨?_, ⟨idle, (keep _ _).2 hIdle, hB, hState, hR⟩⟩
  intro u hAct
  have hs := I.1 u hAct
  obtain ⟨t, q, ht, hb, _, _⟩ := H.actReady u hAct hs
  obtain ⟨z, j, hz, _⟩ := H.inv.back u t q ht hb
  have run := schedulable_partsA hs
  have act : scActive z = true := by
    unfold schedulable at hs
    simp only [decide_eq_true_eq] at hs
    simpa [tcbsOfKh, scsOfKh, optPred, optMap, tcbOf, scOf, ht, hb, hz] using hs.2.1
  by_cases e : q = p
  · rw [e, hk] at hz; cases hz
    have hnew : τ.kheap q = some (.schedContext y n) := by
      rw [e]
      exact updKSc_same _ _ _
    exact cfgSchedulableA ((keep _ _).2 ht) hb hnew
      (run.1 _ ht) (ha.trans act) run.2
  · have old : τ.kheap q = some (.schedContext z j) := by
      change (updKSc σ p (.schedContext y n)).kheap q = _
      rwa [updKSc_kheap, Function.update_of_ne e]
    exact cfgSchedulableA ((keep _ _).2 ht) hb old (run.1 _ ht) act run.2

/-- [J] The current SC belongs to this core. The current TCB is outside
the ready queues at a budget entry boundary. -/
structure EntryBudgetPlaceA (st : machine.Store S) [L : LawfulStore st] (m : McState) (κ : U64 → U64) (s : S) (σ : State Unit) : Prop where
  cores : m.WF fl4A64Platform.numNodes
  scCore : κ (L.cscW s) = L.cpu s
  notIdle : σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc
  notReady : ∀ d p, σ.curThread ∉ σ.readyQueues d p

/-- [J] Obtain the timeout leaf after the SC and scheduler-word writes
of the prefix. The CSpace slots and the typed TCB/SC placements have the
frame needed by the timeout proof. -/
def EntryTimeoutFromA (Z : XSetsA) (m : McState) (κ : U64 → U64)
    (Clock : A → MachineState → Prop) (s : S) (σ : State Unit) : Prop :=
  ∀ s' a' τ, MFrA (st := st) Z m s s' σ τ →
    SchedSRB st Z m κ s' τ τ.curThread → StEqA Z.T (L.mem s') τ →
    McpRelA Z.T m (L.mem s') τ → YieldRelA Z.T Z.C m (L.mem s') τ →
    Clock a' τ.machineState → τ.curThread = σ.curThread →
    schedulable τ.curThread τ = true →
    EntryTimeoutA (st := st) (ar := ar) Z m κ Clock s' a' τ (L.curW s')

/-- [J] **The validity read of the timeout leaf, from the prefix** (`EntryTimeoutFromA` without the `send` field): what
the `can = false` / `NoTimeoutA` consumers read; discharged from the record (`P3/Stage3EntryValidA`). -/
def EntryValidFromA (Z : XSetsA) (m : McState) (κ : U64 → U64)
    (Clock : A → MachineState → Prop) (s : S) (σ : State Unit) : Prop :=
  ∀ s' a' τ, MFrA (st := st) Z m s s' σ τ →
    SchedSRB st Z m κ s' τ τ.curThread → StEqA Z.T (L.mem s') τ →
    McpRelA Z.T m (L.mem s') τ → YieldRelA Z.T Z.C m (L.mem s') τ →
    Clock a' τ.machineState → τ.curThread = σ.curThread →
    schedulable τ.curThread τ = true →
    EntryValidA (st := st) s' τ (L.curW s')

theorem EntryTimeoutFromA.toValid {Z : XSetsA} {m : McState} {κ : U64 → U64} {Clock : A → MachineState → Prop}
    {s : S} {σ : State Unit} (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ) :
    EntryValidFromA (st := st) Z m κ Clock s σ :=
  fun s' a' τ F H E M Y c h sch => (T s' a' τ F H E M Y c h sch).valid

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
/-- Budget exhaustion settles the current SC and resets the local
accumulator. It then ends the timeslice only for a schedulable current
thread, requests a new selection, and marks the timer for reprogramming. -/
theorem charge_budget_entry_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (clk : Clock a σ.machineState) (T : EntryTimeoutFromA (st := st) (ar := ar) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (used : U64) (can : Bool) :
    sched.charge_budget st ar s a used can ⦃ r => ∃ τ Q' R',
      fl4ChargeBudget (Z := Unit) used.bv can σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧
      Clock r.2 τ.machineState ∧ τ.curTime = σ.curTime ∧ τ.machineState = σ.machineState ∧
      τ.consumedTime = 0 ∧ ActIdleA τ ∧ (τ.schedulerAction = .chooseNewThread ∨
        CurInvA τ ∧ ∀ t, τ.kheap τ.curThread = some (.tcb t) → runnable t.tcbState ≠ true) ⦄ := by
  let H := E.sched
  let sc := L.cscW s
  let p := scNameA m sc
  have hsc : sc ∈ Z.C := H.cscC
  have hcur : σ.curSc = p := H.currentScA
  obtain ⟨x, n, hk, R⟩ := H.scr.sc sc hsc
  have ha := entryActiveA H.toSchedSRN I P.cores hk
  have hid : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)) := by
    rw [H.sch.core]
    exact H.sch.idleScOf _ H.sch.cpuCs
  have hb : decide (sc ≠ L.mem s (L.nodeA s layout.node.IDLE_SC)) = decide (σ.curSc ≠ idleScPtr) := by
    rw [hcur]
    exact idle_testA hid (H.sch.scOff sc hsc)
  unfold sched.charge_budget
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro c hc
  rw [show c = sc from hc]
  rw [eq_of_spec_fd (sched.idle_sc.specA (st := st) s), bind_ok, sc_ne_eqA, bind_ok]
  refine WP.spec_bind (entryChargeHead_refinesA H I a hag hLimit hMin hsc rfl hcur hk P.notIdle used _ hb) ?_
  rintro s1 ⟨y, hHead, H1, hOwn, hAct, hY, w1⟩
  let σ1 := updKSc σ p (.schedContext y n)
  change SchedSRB st Z m κ s1 σ1 σ.curThread at H1
  refine WP.spec_bind (sched.set_consumed.spec s1 0#u64) ?_
  rintro s2 rfl
  let τ := { σ1 with consumedTime := 0 }
  let s2 := L.wr s1 (L.nodeA s1 layout.node.CONSUMED) 0#u64
  obtain ⟨H2, w2⟩ := H1.clearConsumedA
  change SchedSRB st Z m κ s2 τ τ.curThread at H2
  have frame1 : MFrA (st := st) Z m s s1 σ σ1 := cfgScFrameA (st := st) hsc hk w1
  have frame2 : MFrA (st := st) Z m s1 s2 σ1 τ :=
    MFrA.of_sw rfl (w2.mono fun _ e => Or.inl (e ▸ H1.node_sks H1.sch.cpuCs (by
      unfold layout.node.CONSUMED; decide)))
  have frame : MFrA (st := st) Z m s s2 σ τ := frame1.trans frame2 rfl rfl
  obtain ⟨E2, M2, Y2⟩ := entryScFrameA E hsc hk (show τ.kheap = σ1.kheap from rfl) hY frame
  have h2 : τ.kheap p = some (.schedContext y n) := updKSc_same _ _ _
  have A2 := entryActiveIdleA H Idle hk hAct
  have I2 := entryCurInvA I hcur hk (hAct.trans ha)
  obtain ⟨t, hkt, hB, hIPC⟩ := I2.tcb
  let ct := L.curW s2
  have hCt : τ.curThread = specPtr ct := H2.sch.curThread
  have hkt' : τ.kheap (specPtr ct) = some (.tcb t) := by rwa [← hCt]
  have hR := (H2.relOn H2.curT H2.curOn).2 (hCt ▸ I2.notRel)
  refine WP.spec_bind (sched.cur_thread.spec s2) ?_
  intro c hc
  rw [show c = ct from hc, is_schedulable_eqA, schedulable_eqA H2.toSchedSRN H2.curT
    (H2.relOn H2.curT H2.curOn) E2, bind_ok]
  by_cases hRun : schedulable (specPtr ct) τ = true
  · rw [if_pos hRun]
    have hcs : L.cscW s2 = sc := by
      apply scRenA_inj m (H2.sch.scOff _ H2.cscC) (H.sch.scOff _ hsc)
      exact H2.currentScA.symm.trans hcur
    have hon : L.mem s2 (scCoreA sc) = L.cpu s2 := by
      rw [H2.scCore sc (hcs ▸ H2.cscC), P.scCore]
      exact UScalar.eq_of_val_eq (H.sch.core.symm.trans H2.sch.core)
    have hq : (L.mem s2 (inqA ct) &&& sched.Q_QUEUED) = 0#u64 := by
      by_contra hn
      have q := (H2.core.queued ct H2.curT).1 hn
      rw [H2.curOn] at q
      obtain ⟨z, hz, _, _, hp⟩ := H2.rest.prio ct H2.curT
      have ee := ofNat_prio_eqA hp
      have e := H2.rest.rq _ (H2.core.prio _ H2.curT)
      rw [ee] at e
      exact P.notReady 0 z.tcbPriority (by
        change τ.curThread ∈ τ.readyQueues 0 z.tcbPriority
        rw [hCt, e, mem_map_specPtrSc]
        exact q)
    have hBack : t.tcbSchedContext = some p := hcur ▸ hB
    have own : L.mem s2 (scTcbA sc) = ct := by
      obtain ⟨z, j, hz, rel⟩ := H2.scr.sc sc hsc
      change τ.kheap p = _ at hz
      rw [h2] at hz; cases hz
      obtain ⟨z, j, hz, ho⟩ := H2.inv.back _ _ _ hkt' hBack
      rw [h2] at hz; cases hz
      rw [rel.tcb, ← scTcbA_eqSc] at ho
      have he : L.mem s2 (scTcbA sc) ≠ 0#u64 := by
        intro e; rw [e, optRefS_zero] at ho; cases ho
      rw [optRefS_ne he] at ho
      exact specPtr_inj (Option.some.inj ho)
    obtain ⟨t', eT, hWord⟩ := H2.sch.tcb ct H2.curT
    rw [hkt'] at eT; cases eT
    have hz : L.mem s2 (scA ct) ≠ 0#u64 := by
      intro e
      rw [hBack, e, optScA, if_pos rfl] at hWord
      cases hWord
    have hWordS : L.mem s2 (scA ct) = sc := by
      apply scRenA_inj m (H2.sch.scOff _ (H2.rest.scMem ct H2.curT hz)) (H.sch.scOff _ hsc)
      rw [hBack, optScA, if_neg hz] at hWord
      exact (Option.some.inj hWord).symm
    have sc0 : sc ≠ 0#u64 := hWordS ▸ hz
    have T2 := T s2 a τ frame H2 E2 M2 Y2 clk rfl (hCt.symm ▸ hRun)
    refine WP.spec_bind (end_timeslice_refinesA (σ := τ) (hCt ▸ H2) a clk A2 E2 M2 Y2 H2.curT hsc sc0 rfl hcs
      hcur H2.curOn hon own hWordS hq (fun d p => hCt ▸ P.notReady d p)
      hkt' hBack hRun h2 (hAct.trans ha) hag hMin T2 can) ?_
    rintro ⟨s3, a3⟩ ⟨σ3, Q3, R3, he, H3, span⟩
    simp only [uncurry_apply_pair]
    rw [← cfgResultAssocA]
    refine WP.spec_bind (entryRescheduleA H3) ?_
    rintro s4 ⟨σ4, Q4, he', H4, hk4, hr4, hi4, hm4, ht4, hc4, ha4⟩
    rw [WP.spec_ok]
    have hIdle : ActIdleA σ4 := by
      refine ⟨(fun u hu => by rw [ha4] at hu; cases hu), ?_⟩
      simpa only [hk4, hr4, hi4] using span.idle
    refine ⟨σ4, Q4, R3, ?_, H4, hm4.symm ▸ span.witness, ht4.trans span.time,
      hm4.trans span.machine, hc4.trans span.consumed, hIdle, Or.inl ha4⟩
    unfold fl4ChargeBudget
    rw [nd_gets_bindSc, nd_bind_oneSc hHead]
    rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
      ({((), τ)}, False) from rfl)]
    repeat rw [nd_gets_bindSc]
    rw [NonDet.when, if_pos (hCt.symm ▸ hRun)]
    rw [nd_bind_oneSc he]
    exact he'
  · rw [if_neg hRun, WP.spec_ok]
    have nonRun : runnable t.tcbState ≠ true := by
      intro r
      exact hRun (cfgSchedulableA hkt' (hcur ▸ hB) h2 r (hAct.trans ha) (hCt ▸ I2.notRel))
    have H3 : SchedSRA st Z m κ s2 τ := ⟨H2.toSchedSRN, fun u z hz hClass => by
      by_cases e : u = τ.curThread
      · rw [e, hkt] at hz; cases hz
        rcases hClass with h | ⟨q, h⟩ | ⟨ep, d, h, _⟩ | ⟨ep, r, d, h⟩
        · exact (nonRun h).elim
        all_goals rw [h] at hIPC; cases hIPC
      · exact H2.rdEx u z e hz hClass⟩
    refine ⟨τ, Z.Q, Z.R, ?_, ⟨H3, E2, M2, Y2⟩, clk, rfl, rfl, rfl, A2, Or.inr ⟨I2, ?_⟩⟩
    swap
    · intro z hz
      rw [hkt] at hz; cases hz
      exact nonRun
    unfold fl4ChargeBudget
    rw [nd_gets_bindSc, nd_bind_oneSc hHead]
    rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
      ({((), τ)}, False) from rfl)]
    repeat rw [nd_gets_bindSc]
    rw [NonDet.when, if_neg (fun h => hRun (hCt ▸ h))]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
/-- **`charge_budget_entry_refinesA` at `can = false` with the frame** (the partial-invocation successor of
`mcs_preemption_point`): the same post plus `MFrA Z m s r.1 σ τ`. The timeout leaf `T` is read for validity only. -/
theorem charge_budget_falseFrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (clk : Clock a σ.machineState) (T : EntryValidFromA (st := st) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (used : U64) :
    sched.charge_budget st ar s a used false ⦃ r => ∃ τ Q' R',
      fl4ChargeBudget (Z := Unit) used.bv false σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧
      Clock r.2 τ.machineState ∧ τ.curTime = σ.curTime ∧ τ.machineState = σ.machineState ∧
      τ.consumedTime = 0 ∧ ActIdleA τ ∧ (τ.schedulerAction = .chooseNewThread ∨
        CurInvA τ ∧ ∀ t, τ.kheap τ.curThread = some (.tcb t) → runnable t.tcbState ≠ true) ∧
      MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  let H := E.sched
  let sc := L.cscW s
  let p := scNameA m sc
  have hsc : sc ∈ Z.C := H.cscC
  have hcur : σ.curSc = p := H.currentScA
  obtain ⟨x, n, hk, R⟩ := H.scr.sc sc hsc
  have ha := entryActiveA H.toSchedSRN I P.cores hk
  have hid : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)) := by
    rw [H.sch.core]
    exact H.sch.idleScOf _ H.sch.cpuCs
  have hb : decide (sc ≠ L.mem s (L.nodeA s layout.node.IDLE_SC)) = decide (σ.curSc ≠ idleScPtr) := by
    rw [hcur]
    exact idle_testA hid (H.sch.scOff sc hsc)
  unfold sched.charge_budget
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro c hc
  rw [show c = sc from hc]
  rw [eq_of_spec_fd (sched.idle_sc.specA (st := st) s), bind_ok, sc_ne_eqA, bind_ok]
  refine WP.spec_bind (entryChargeHead_refinesA H I a hag hLimit hMin hsc rfl hcur hk P.notIdle used _ hb) ?_
  rintro s1 ⟨y, hHead, H1, hOwn, hAct, hY, w1⟩
  let σ1 := updKSc σ p (.schedContext y n)
  change SchedSRB st Z m κ s1 σ1 σ.curThread at H1
  refine WP.spec_bind (sched.set_consumed.spec s1 0#u64) ?_
  rintro s2 rfl
  let τ := { σ1 with consumedTime := 0 }
  let s2 := L.wr s1 (L.nodeA s1 layout.node.CONSUMED) 0#u64
  obtain ⟨H2, w2⟩ := H1.clearConsumedA
  change SchedSRB st Z m κ s2 τ τ.curThread at H2
  have frame1 : MFrA (st := st) Z m s s1 σ σ1 := cfgScFrameA (st := st) hsc hk w1
  have frame2 : MFrA (st := st) Z m s1 s2 σ1 τ :=
    MFrA.of_sw rfl (w2.mono fun _ e => Or.inl (e ▸ H1.node_sks H1.sch.cpuCs (by
      unfold layout.node.CONSUMED; decide)))
  have frame : MFrA (st := st) Z m s s2 σ τ := frame1.trans frame2 rfl rfl
  obtain ⟨E2, M2, Y2⟩ := entryScFrameA E hsc hk (show τ.kheap = σ1.kheap from rfl) hY frame
  have h2 : τ.kheap p = some (.schedContext y n) := updKSc_same _ _ _
  have A2 := entryActiveIdleA H Idle hk hAct
  have I2 := entryCurInvA I hcur hk (hAct.trans ha)
  obtain ⟨t, hkt, hB, hIPC⟩ := I2.tcb
  let ct := L.curW s2
  have hCt : τ.curThread = specPtr ct := H2.sch.curThread
  have hkt' : τ.kheap (specPtr ct) = some (.tcb t) := by rwa [← hCt]
  have hR := (H2.relOn H2.curT H2.curOn).2 (hCt ▸ I2.notRel)
  refine WP.spec_bind (sched.cur_thread.spec s2) ?_
  intro c hc
  rw [show c = ct from hc, is_schedulable_eqA, schedulable_eqA H2.toSchedSRN H2.curT
    (H2.relOn H2.curT H2.curOn) E2, bind_ok]
  by_cases hRun : schedulable (specPtr ct) τ = true
  · rw [if_pos hRun]
    have hcs : L.cscW s2 = sc := by
      apply scRenA_inj m (H2.sch.scOff _ H2.cscC) (H.sch.scOff _ hsc)
      exact H2.currentScA.symm.trans hcur
    have hon : L.mem s2 (scCoreA sc) = L.cpu s2 := by
      rw [H2.scCore sc (hcs ▸ H2.cscC), P.scCore]
      exact UScalar.eq_of_val_eq (H.sch.core.symm.trans H2.sch.core)
    have hq : (L.mem s2 (inqA ct) &&& sched.Q_QUEUED) = 0#u64 := by
      by_contra hn
      have q := (H2.core.queued ct H2.curT).1 hn
      rw [H2.curOn] at q
      obtain ⟨z, hz, _, _, hp⟩ := H2.rest.prio ct H2.curT
      have ee := ofNat_prio_eqA hp
      have e := H2.rest.rq _ (H2.core.prio _ H2.curT)
      rw [ee] at e
      exact P.notReady 0 z.tcbPriority (by
        change τ.curThread ∈ τ.readyQueues 0 z.tcbPriority
        rw [hCt, e, mem_map_specPtrSc]
        exact q)
    have hBack : t.tcbSchedContext = some p := hcur ▸ hB
    have own : L.mem s2 (scTcbA sc) = ct := by
      obtain ⟨z, j, hz, rel⟩ := H2.scr.sc sc hsc
      change τ.kheap p = _ at hz
      rw [h2] at hz; cases hz
      obtain ⟨z, j, hz, ho⟩ := H2.inv.back _ _ _ hkt' hBack
      rw [h2] at hz; cases hz
      rw [rel.tcb, ← scTcbA_eqSc] at ho
      have he : L.mem s2 (scTcbA sc) ≠ 0#u64 := by
        intro e; rw [e, optRefS_zero] at ho; cases ho
      rw [optRefS_ne he] at ho
      exact specPtr_inj (Option.some.inj ho)
    obtain ⟨t', eT, hWord⟩ := H2.sch.tcb ct H2.curT
    rw [hkt'] at eT; cases eT
    have hz : L.mem s2 (scA ct) ≠ 0#u64 := by
      intro e
      rw [hBack, e, optScA, if_pos rfl] at hWord
      cases hWord
    have hWordS : L.mem s2 (scA ct) = sc := by
      apply scRenA_inj m (H2.sch.scOff _ (H2.rest.scMem ct H2.curT hz)) (H.sch.scOff _ hsc)
      rw [hBack, optScA, if_neg hz] at hWord
      exact (Option.some.inj hWord).symm
    have sc0 : sc ≠ 0#u64 := hWordS ▸ hz
    have T2 := T s2 a τ frame H2 E2 M2 Y2 clk rfl (hCt.symm ▸ hRun)
    refine WP.spec_bind (end_timeslice_noSendA (σ := τ) (hCt ▸ H2) a clk A2 E2 M2 Y2 H2.curT hsc sc0 rfl hcs
      hcur H2.curOn hon own hWordS hq (fun d p => hCt ▸ P.notReady d p)
      hkt' hBack hRun h2 (hAct.trans ha) hag hMin T2) ?_
    rintro ⟨s3, a3⟩ ⟨σ3, Q3, R3, he, H3, span, fr⟩
    simp only [uncurry_apply_pair]
    rw [← cfgResultAssocA]
    refine WP.spec_bind (entryRescheduleFrA H3) ?_
    rintro s4 ⟨σ4, Q4, he', H4, hk4, hr4, hi4, hm4, ht4, hc4, ha4, f4⟩
    rw [WP.spec_ok]
    have hIdle : ActIdleA σ4 := by
      refine ⟨(fun u hu => by rw [ha4] at hu; cases hu), ?_⟩
      simpa only [hk4, hr4, hi4] using span.idle
    refine ⟨σ4, Q4, R3, ?_, H4, hm4.symm ▸ span.witness, ht4.trans span.time,
      hm4.trans span.machine, hc4.trans span.consumed, hIdle, Or.inl ha4,
      (frame.trans fr rfl rfl).trans f4 rfl rfl⟩
    unfold fl4ChargeBudget
    rw [nd_gets_bindSc, nd_bind_oneSc hHead]
    rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
      ({((), τ)}, False) from rfl)]
    repeat rw [nd_gets_bindSc]
    rw [NonDet.when, if_pos (hCt.symm ▸ hRun)]
    rw [nd_bind_oneSc he]
    exact he'
  · rw [if_neg hRun, WP.spec_ok]
    have nonRun : runnable t.tcbState ≠ true := by
      intro r
      exact hRun (cfgSchedulableA hkt' (hcur ▸ hB) h2 r (hAct.trans ha) (hCt ▸ I2.notRel))
    have H3 : SchedSRA st Z m κ s2 τ := ⟨H2.toSchedSRN, fun u z hz hClass => by
      by_cases e : u = τ.curThread
      · rw [e, hkt] at hz; cases hz
        rcases hClass with h | ⟨q, h⟩ | ⟨ep, d, h, _⟩ | ⟨ep, r, d, h⟩
        · exact (nonRun h).elim
        all_goals rw [h] at hIPC; cases hIPC
      · exact H2.rdEx u z e hz hClass⟩
    refine ⟨τ, Z.Q, Z.R, ?_, ⟨H3, E2, M2, Y2⟩, clk, rfl, rfl, rfl, A2, Or.inr ⟨I2, ?_⟩, frame⟩
    swap
    · intro z hz
      rw [hkt] at hz; cases hz
      exact nonRun
    unfold fl4ChargeBudget
    rw [nd_gets_bindSc, nd_bind_oneSc hHead]
    rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
      ({((), τ)}, False) from rfl)]
    repeat rw [nd_gets_bindSc]
    rw [NonDet.when, if_neg (fun h => hRun (hCt ▸ h))]
    rfl


/-- `rescheduleRequired` then the timer flag (the tail of `fl4ChargeBudget`'s schedulable branch). -/
def reschedReprogA : SMonad Unit Unit := do
  rescheduleRequired
  NonDet.modify fun v : State Unit => { v with reprogramTimer := true }

/-- The spec steps of a budget charge without the timeout send: the head charge and the consumed reset, then for a
schedulable current thread the requeue (`entryRequeueA`) and `rescheduleRequired` with the timer flag. -/
def ChargeStepsA (σ τ : State Unit) : Prop :=
  ∃ y n, (∀ z k, σ.kheap σ.curSc = some (.schedContext z k) → y.scTcb = z.scTcb) ∧ ((schedulable σ.curThread { updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 } = true ∧
      ∃ σ3, entryRequeueA σ.curSc σ.curThread { updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 } =
          ({((), σ3)}, False) ∧
        reschedReprogA σ3 = ({((), τ)}, False)) ∨
    (schedulable σ.curThread { updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 } = false ∧
      τ = { updKSc σ σ.curSc (.schedContext y n) with consumedTime := 0 })) ∧
    ((∀ z k, σ.kheap idleScPtr = some (.schedContext z k) → (refillHd z).rTime ≤ σ.curTime) →
      ∀ z k, (updKSc σ σ.curSc (.schedContext y n)).kheap idleScPtr = some (.schedContext z k) →
        (refillHd z).rTime ≤ σ.curTime)

/-- The SC fields and TCBs a budget charge keeps (only the charged SC's refills and consumed time change). -/
def ScChargeKeepA (σ τ : State Unit) : Prop :=
  (∀ q z k, σ.kheap q = some (.schedContext z k) → ∃ z', τ.kheap q = some (.schedContext z' k) ∧
    z'.scReplies = z.scReplies ∧ z'.scYieldFrom = z.scYieldFrom ∧ z'.scTcb = z.scTcb ∧
    z'.scRefillMax = z.scRefillMax ∧ (scActive z = true → z.scRefills ≠ [] → z'.scRefills ≠ [])) ∧
  (∀ q x, σ.kheap q = some (.tcb x) → τ.kheap q = some (.tcb x))

theorem scChargeKeep_updA {σ : State Unit} {p : ObjRef} {x y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (h1 : y.scReplies = x.scReplies)
    (h2 : y.scYieldFrom = x.scYieldFrom) (h3 : y.scTcb = x.scTcb) (h4 : y.scRefillMax = x.scRefillMax)
    (h5 : scActive x = true → y.scRefills ≠ []) {τ : State Unit} (hτ : τ.kheap = (updKSc σ p (.schedContext y n)).kheap) : ScChargeKeepA σ τ := by
  refine ⟨fun q z k hz => ?_, fun q z hz => ?_⟩
  · by_cases e : q = p
    · subst e
      rw [hk] at hz; cases hz
      exact ⟨y, by rw [hτ]; exact updKSc_same _ _ _, h1, h2, h3, h4, fun hA _ => h5 hA⟩
    · exact ⟨z, by rw [hτ, updKSc_kheap, Function.update_of_ne e]; exact hz, rfl, rfl, rfl, rfl, fun _ h => h⟩
  · have e : q ≠ p := fun e => by subst e; rw [hk] at hz; cases hz
    rw [hτ, updKSc_kheap, Function.update_of_ne e]; exact hz

/-- The spec's timeout send is not taken by `fl4ChargeBudget used true` at `σ`: after the head charge, the current
thread is not schedulable, or the current SC is round robin, the current thread runs a VM, or its timeout handler is
not valid (`NoSendAtA`). -/
def NoTimeoutA (used : Ticks) (σ : State Unit) : Prop :=
  ∀ σ1, fl4ChargeHead (Z := Unit) σ.curSc used σ = ({((), σ1)}, False) →
    schedulable σ.curThread { σ1 with consumedTime := 0 } = true →
    ∀ x y n, σ1.kheap σ.curThread = some (.tcb x) → σ1.kheap σ.curSc = some (.schedContext y n) →
      NoSendAtA { σ1 with consumedTime := 0 } σ.curThread y x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- **`charge_budget` without the timeout send, with the frame** (`charge_budget_falseFrA` at any `can`, `can = true`
when the spec's send condition fails, `NoTimeoutA`): both spec outcomes (`can`, `false`) agree, and the SC fields the
record reads are kept (`ScChargeKeepA`). -/
theorem charge_budget_noSendFrA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (I : CurInvA σ) (Idle : ActIdleA σ)
    (P : EntryBudgetPlaceA st m κ s σ) (a : A) {Clock : A → MachineState → Prop}
    (clk : Clock a σ.machineState) (T : EntryValidFromA (st := st) Z m κ Clock s σ)
    (hag : fl4MinBudget = MIN_BUDGET) (hMin : Fl4MinBudgetAgreeA ar a)
    (hLimit : sporadic.max_release_time ar a ⦃ v => v.bv = fl4MaxReleaseTime ⦄)
    (used : U64) (can : Bool) (hns : can = true → NoTimeoutA used.bv σ) :
    sched.charge_budget st ar s a used can ⦃ r => ∃ τ Q' R',
      fl4ChargeBudget (Z := Unit) used.bv can σ = ({((), τ)}, False) ∧
      fl4ChargeBudget (Z := Unit) used.bv false σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧
      Clock r.2 τ.machineState ∧ τ.curTime = σ.curTime ∧ τ.machineState = σ.machineState ∧
      τ.consumedTime = 0 ∧ ActIdleA τ ∧ (τ.schedulerAction = .chooseNewThread ∨
        CurInvA τ ∧ ∀ t, τ.kheap τ.curThread = some (.tcb t) → runnable t.tcbState ≠ true) ∧
      MFrA (st := st) Z m s r.1 σ τ ∧ ScChargeKeepA σ τ ∧ ChargeStepsA σ τ ∧ r.2 = a ⦄ := by
  let H := E.sched
  let sc := L.cscW s
  let p := scNameA m sc
  have hsc : sc ∈ Z.C := H.cscC
  have hcur : σ.curSc = p := H.currentScA
  obtain ⟨x, n, hk, R⟩ := H.scr.sc sc hsc
  have ha := entryActiveA H.toSchedSRN I P.cores hk
  have hid : m.idleScOf m.curCore = specPtr (L.mem s (L.nodeA s layout.node.IDLE_SC)) := by
    rw [H.sch.core]
    exact H.sch.idleScOf _ H.sch.cpuCs
  have hb : decide (sc ≠ L.mem s (L.nodeA s layout.node.IDLE_SC)) = decide (σ.curSc ≠ idleScPtr) := by
    rw [hcur]
    exact idle_testA hid (H.sch.scOff sc hsc)
  unfold sched.charge_budget
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro c hc
  rw [show c = sc from hc]
  rw [eq_of_spec_fd (sched.idle_sc.specA (st := st) s), bind_ok, sc_ne_eqA, bind_ok]
  refine WP.spec_bind (entryChargeHeadEqA H I a hag hLimit hMin hsc rfl hcur hk P.notIdle used _ hb) ?_
  rintro s1 ⟨y, hHead, H1, hOwn, hAct, hY, hRp, hMx, w1⟩
  have hNe : scActive x = true → y.scRefills ≠ [] := fun hA => by
    obtain ⟨z0, n0, hz0, R1⟩ := H1.scr.sc sc hsc
    change (updKSc σ p (.schedContext y n)).kheap (scNameA m sc) = _ at hz0
    rw [updKSc_same] at hz0; cases hz0
    have hx := R1.strong (hAct.trans hA)
    have ne := refills_neL hx.wf
    simpa [hx.refills] using ne
  have hTcbY : ∀ z k, σ.kheap σ.curSc = some (.schedContext z k) → y.scTcb = z.scTcb := fun z k hz => by
    rw [hcur] at hz
    have e := hz.symm.trans hk
    cases e; exact hOwn
  have KS : ScChargeKeepA σ (updKSc σ p (.schedContext y n)) :=
    scChargeKeep_updA hk hRp hY hOwn hMx hNe rfl
  have hRdy : (∀ z k, σ.kheap idleScPtr = some (.schedContext z k) → (refillHd z).rTime ≤ σ.curTime) →
      ∀ z k, (updKSc σ σ.curSc (.schedContext y n)).kheap idleScPtr = some (.schedContext z k) →
        (refillHd z).rTime ≤ σ.curTime := fun g z k hz => by
    by_cases e : σ.curSc = idleScPtr
    · have q := hHead
      rw [e] at q
      unfold fl4ChargeHead NonDet.when at q
      rw [if_neg (not_not.2 rfl)] at q
      have eq : σ = updKSc σ p (.schedContext y n) :=
        (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst q))).2
      rw [e, show idleScPtr = p from e.symm.trans hcur, ← eq] at hz
      rw [← show idleScPtr = p from e.symm.trans hcur] at hz
      exact g z k hz
    · rw [updKSc_kheap, Function.update_of_ne (Ne.symm e)] at hz
      exact g z k hz
  let σ1 := updKSc σ p (.schedContext y n)
  change SchedSRB st Z m κ s1 σ1 σ.curThread at H1
  refine WP.spec_bind (sched.set_consumed.spec s1 0#u64) ?_
  rintro s2 rfl
  let τ := { σ1 with consumedTime := 0 }
  let s2 := L.wr s1 (L.nodeA s1 layout.node.CONSUMED) 0#u64
  obtain ⟨H2, w2⟩ := H1.clearConsumedA
  change SchedSRB st Z m κ s2 τ τ.curThread at H2
  have frame1 : MFrA (st := st) Z m s s1 σ σ1 := cfgScFrameA (st := st) hsc hk w1
  have frame2 : MFrA (st := st) Z m s1 s2 σ1 τ :=
    MFrA.of_sw rfl (w2.mono fun _ e => Or.inl (e ▸ H1.node_sks H1.sch.cpuCs (by
      unfold layout.node.CONSUMED; decide)))
  have frame : MFrA (st := st) Z m s s2 σ τ := frame1.trans frame2 rfl rfl
  obtain ⟨E2, M2, Y2⟩ := entryScFrameA E hsc hk (show τ.kheap = σ1.kheap from rfl) hY frame
  have h2 : τ.kheap p = some (.schedContext y n) := updKSc_same _ _ _
  have A2 := entryActiveIdleA H Idle hk hAct
  have I2 := entryCurInvA I hcur hk (hAct.trans ha)
  obtain ⟨t, hkt, hB, hIPC⟩ := I2.tcb
  let ct := L.curW s2
  have hCt : τ.curThread = specPtr ct := H2.sch.curThread
  have hkt' : τ.kheap (specPtr ct) = some (.tcb t) := by rwa [← hCt]
  have hR := (H2.relOn H2.curT H2.curOn).2 (hCt ▸ I2.notRel)
  refine WP.spec_bind (sched.cur_thread.spec s2) ?_
  intro c hc
  rw [show c = ct from hc, is_schedulable_eqA, schedulable_eqA H2.toSchedSRN H2.curT
    (H2.relOn H2.curT H2.curOn) E2, bind_ok]
  by_cases hRun : schedulable (specPtr ct) τ = true
  · rw [if_pos hRun]
    have hcs : L.cscW s2 = sc := by
      apply scRenA_inj m (H2.sch.scOff _ H2.cscC) (H.sch.scOff _ hsc)
      exact H2.currentScA.symm.trans hcur
    have hon : L.mem s2 (scCoreA sc) = L.cpu s2 := by
      rw [H2.scCore sc (hcs ▸ H2.cscC), P.scCore]
      exact UScalar.eq_of_val_eq (H.sch.core.symm.trans H2.sch.core)
    have hq : (L.mem s2 (inqA ct) &&& sched.Q_QUEUED) = 0#u64 := by
      by_contra hn
      have q := (H2.core.queued ct H2.curT).1 hn
      rw [H2.curOn] at q
      obtain ⟨z, hz, _, _, hp⟩ := H2.rest.prio ct H2.curT
      have ee := ofNat_prio_eqA hp
      have e := H2.rest.rq _ (H2.core.prio _ H2.curT)
      rw [ee] at e
      exact P.notReady 0 z.tcbPriority (by
        change τ.curThread ∈ τ.readyQueues 0 z.tcbPriority
        rw [hCt, e, mem_map_specPtrSc]
        exact q)
    have hBack : t.tcbSchedContext = some p := hcur ▸ hB
    have own : L.mem s2 (scTcbA sc) = ct := by
      obtain ⟨z, j, hz, rel⟩ := H2.scr.sc sc hsc
      change τ.kheap p = _ at hz
      rw [h2] at hz; cases hz
      obtain ⟨z, j, hz, ho⟩ := H2.inv.back _ _ _ hkt' hBack
      rw [h2] at hz; cases hz
      rw [rel.tcb, ← scTcbA_eqSc] at ho
      have he : L.mem s2 (scTcbA sc) ≠ 0#u64 := by
        intro e; rw [e, optRefS_zero] at ho; cases ho
      rw [optRefS_ne he] at ho
      exact specPtr_inj (Option.some.inj ho)
    obtain ⟨t', eT, hWord⟩ := H2.sch.tcb ct H2.curT
    rw [hkt'] at eT; cases eT
    have hz : L.mem s2 (scA ct) ≠ 0#u64 := by
      intro e
      rw [hBack, e, optScA, if_pos rfl] at hWord
      cases hWord
    have hWordS : L.mem s2 (scA ct) = sc := by
      apply scRenA_inj m (H2.sch.scOff _ (H2.rest.scMem ct H2.curT hz)) (H.sch.scOff _ hsc)
      rw [hBack, optScA, if_neg hz] at hWord
      exact (Option.some.inj hWord).symm
    have sc0 : sc ≠ 0#u64 := hWordS ▸ hz
    have T2 := T s2 a τ frame H2 E2 M2 Y2 clk rfl (hCt.symm ▸ hRun)
    have NS : can = true → NoSendAtA τ (specPtr ct) y t := fun hc => by
      have q := hns hc _ hHead (by rw [show σ.curThread = specPtr ct from hCt]; exact hRun) t y n hkt
        (by rw [hcur]; exact h2)
      rw [← hCt]; exact q
    refine WP.spec_bind (end_timeslice_noSendTA (σ := τ) (hCt ▸ H2) a clk A2 E2 M2 Y2 H2.curT hsc sc0 rfl hcs
      hcur H2.curOn hon own hWordS hq (fun d p => hCt ▸ P.notReady d p)
      hkt' hBack hRun h2 (hAct.trans ha) hag hMin T2 can NS) ?_
    rintro ⟨s3, a3⟩ ⟨σ3, Q3, R3, he, heF, H3, span, fr, hk3, hReq, ha3⟩
    simp only [uncurry_apply_pair]
    rw [← cfgResultAssocA]
    refine WP.spec_bind (entryRescheduleFrA H3) ?_
    rintro s4 ⟨σ4, Q4, he', H4, hk4, hr4, hi4, hm4, ht4, hc4, ha4, f4⟩
    rw [WP.spec_ok]
    have hIdle : ActIdleA σ4 := by
      refine ⟨(fun u hu => by rw [ha4] at hu; cases hu), ?_⟩
      simpa only [hk4, hr4, hi4] using span.idle
    refine ⟨σ4, Q4, R3, ?_, ?_, H4, hm4.symm ▸ span.witness, ht4.trans span.time,
      hm4.trans span.machine, hc4.trans span.consumed, hIdle, Or.inl ha4,
      (frame.trans fr rfl rfl).trans f4 rfl rfl, ⟨fun q z k hz => ?_, fun q z hz => ?_⟩, ⟨y, n, hTcbY, Or.inl ⟨?_, σ3, ?_, he'⟩, hRdy⟩, ha3⟩
    · unfold fl4ChargeBudget
      rw [nd_gets_bindSc, nd_bind_oneSc hHead]
      rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
        ({((), τ)}, False) from rfl)]
      repeat rw [nd_gets_bindSc]
      rw [NonDet.when, if_pos (hCt.symm ▸ hRun)]
      rw [nd_bind_oneSc he]
      exact he'
    · unfold fl4ChargeBudget
      rw [nd_gets_bindSc, nd_bind_oneSc hHead]
      rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
        ({((), τ)}, False) from rfl)]
      repeat rw [nd_gets_bindSc]
      rw [NonDet.when, if_pos (hCt.symm ▸ hRun)]
      rw [nd_bind_oneSc heF]
      exact he'
    · rw [hk4, hk3]; exact KS.1 q z k hz
    · rw [hk4, hk3]; exact KS.2 q z hz
    · have hRun' : schedulable σ.curThread τ = true := by
        rw [show σ.curThread = specPtr ct from hCt]; exact hRun
      rw [hcur]; exact hRun'
    · rw [hcur, show σ.curThread = specPtr ct from hCt]; exact hReq
  · rw [if_neg hRun, WP.spec_ok]
    have nonRun : runnable t.tcbState ≠ true := by
      intro r
      exact hRun (cfgSchedulableA hkt' (hcur ▸ hB) h2 r (hAct.trans ha) (hCt ▸ I2.notRel))
    have H3 : SchedSRA st Z m κ s2 τ := ⟨H2.toSchedSRN, fun u z hz hClass => by
      by_cases e : u = τ.curThread
      · rw [e, hkt] at hz; cases hz
        rcases hClass with h | ⟨q, h⟩ | ⟨ep, d, h, _⟩ | ⟨ep, r, d, h⟩
        · exact (nonRun h).elim
        all_goals rw [h] at hIPC; cases hIPC
      · exact H2.rdEx u z e hz hClass⟩
    have spec (c : Bool) : fl4ChargeBudget (Z := Unit) used.bv c σ = ({((), τ)}, False) := by
      unfold fl4ChargeBudget
      rw [nd_gets_bindSc, nd_bind_oneSc hHead]
      rw [nd_bind_oneSc (show NonDet.modify (fun s : State Unit => { s with consumedTime := 0 }) σ1 =
        ({((), τ)}, False) from rfl)]
      repeat rw [nd_gets_bindSc]
      rw [NonDet.when, if_neg (fun h => hRun (hCt ▸ h))]
      rfl
    refine ⟨τ, Z.Q, Z.R, spec can, spec false, ⟨H3, E2, M2, Y2⟩, clk, rfl, rfl, rfl, A2, Or.inr ⟨I2, ?_⟩, frame,
      KS, ⟨y, n, hTcbY, Or.inr ⟨?_, by rw [hcur]⟩, hRdy⟩, rfl⟩
    · intro z hz
      rw [hkt] at hz; cases hz
      exact nonRun
    · have hRun' : ¬ schedulable σ.curThread τ = true := by
        rw [show σ.curThread = specPtr ct from hCt]; exact hRun
      rw [hcur]; exact Bool.eq_false_iff.2 hRun'

end

end Fl4ProofsA64.P3.Sched

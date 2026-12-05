import Fl4ProofsA64.P3.ScEntryChargeA
import Fl4ProofsA64.P3.ScAppendA
import Fl4ProofsA64.P3.ScCfgFinishA
import Fl4ProofsA64.P3.ScYieldQueueA

/-! End the local timeslice after a failed budget check. The ready- and
release-queue cases restore the temporary exception for the current TCB. -/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

def entryRequeueA (p t : ObjRef) : SMonad Unit Unit := do
  let ready ← getScRefillReady p
  let sufficient ← fl4GetScRefillSufficient p 0
  if ready ∧ sufficient then tcbSchedAction tcbSchedAppend t else postpone p

theorem fl4GetScRefillSufficient_eqA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (hne : x.scRefills ≠ []) (u : Ticks) :
    fl4GetScRefillSufficient (Z := Unit) p u σ = ({(fl4RefillSufficient u (refillHd x), σ)}, False) := by
  have h : Option.bind (readRefillHead p σ) (fun head => Lookup.oreturn (fl4RefillSufficient u head) σ) =
      some (fl4RefillSufficient u (refillHd x)) := by
    rw [readRefillHead_eqA hk hne]
    rfl
  change NonDet.assertOpt (Option.bind (readRefillHead p σ)
    (fun head => Lookup.oreturn (fl4RefillSufficient u head) σ)) σ = _
  rw [h]
  rfl

private theorem entryReadyCurrentA {σ : State Unit} {t p : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hb : x.tcbSchedContext = some p)
    (hky : σ.kheap p = some (.schedContext y n)) (ready : releasedSc σ y) :
    RelIfBoundSc σ t := by
  intro z q w k hz hq hw _ _
  rw [hk] at hz; cases hz
  rw [hb] at hq; cases hq
  rw [hky] at hw; cases hw
  exact ready

/-- With no timeout send, the ready head appends the current TCB and
the late head postpones it. The physical SC and TCB are local. -/
theorem entryRequeue_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {t sc : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (a : A)
    (E : StEqA Z.T (L.mem s) σ) (M : McpRelA Z.T m (L.mem s) σ)
    (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (ht : t ∈ Z.T) (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hon : L.mem s (affA t) = L.cpu s) (hcore : L.mem s (scCoreA sc) = L.cpu s)
    (how : L.mem s (scTcbA sc) = t) (hsc : L.mem s (scA t) = sc)
    (hq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    {x : Tcb} (hkx : σ.kheap (specPtr t) = some (.tcb x))
    (hb : x.tcbSchedContext = some (scNameA m sc)) (hs : schedulable (specPtr t) σ = true)
    {y : SchedContext} {n : Nat} (hky : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (ha : scActive y = true) (hag : fl4MinBudget = MIN_BUDGET) (hmin : Fl4MinBudgetAgreeA ar a) :
    (do
      let b ← sporadic.ready st s sc
      if b then do
        let b1 ← sporadic.sufficient st ar s a sc 0#u64
        if b1 then let s1 ← sched.append st s t; ok (s1, a)
        else let s1 ← sched.postpone st s sc; ok (s1, a)
      else let s1 ← sched.postpone st s sc; ok (s1, a)) ⦃ r => ∃ τ Q' R',
      entryRequeueA (scNameA m sc) (specPtr t) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧
      r.2 = a ∧ τ.machineState = σ.machineState ∧ τ.curTime = σ.curTime ∧
      τ.consumedTime = σ.consumedTime ∧ τ.kheap = σ.kheap ∧ τ.idleThread = σ.idleThread ∧
      MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  obtain ⟨hrun, hnr⟩ := schedulable_partsA hs
  have hr0 := (H.relOn ht hon).2 hnr
  obtain ⟨y0, n0, hy0, hRel⟩ := H.scr.sc sc hc
  rw [hky] at hy0; cases hy0
  have hta := (hRel.strong ha).rmax_ne0
  have hne := H.inv.ne hky ha
  have eS := fl4GetScRefillSufficient_eqA hky hne 0
  have eR := getScRefillReady_eqA hky hne
  have post (e : ¬ (refillReady σ.curTime (refillHd y) = true ∧ fl4RefillSufficient 0 (refillHd y) = true)) :
      (do let s1 ← sched.postpone st s sc; ok (s1, a)) ⦃ r => ∃ τ Q' R',
        entryRequeueA (scNameA m sc) (specPtr t) σ = ({((), τ)}, False) ∧
        YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧
        r.2 = a ∧ τ.machineState = σ.machineState ∧ τ.curTime = σ.curTime ∧
        τ.consumedTime = σ.consumedTime ∧ τ.kheap = σ.kheap ∧ τ.idleThread = σ.idleThread ∧ MFrA (st := st) Z m s r.1 σ τ ⦄ := by
    refine WP.spec_bind (postponeTime_refinesA H hc ht hon how hsc hsc0 hcore hq hr0 hta hnq hrun) ?_
    rintro s' ⟨τ, R', he, hK, -, hT, -, -, -, -, w, hS, hM, hC, hI⟩
    rw [WP.spec_ok]
    have hw : WritesIn st s s' (SWrA (st := st) Z s) := by
      apply w.mono
      intro z hz
      rcases hz with hz | rfl
      · exact H.qfoot_swr (fun v hv => (List.mem_cons.1 hv).elim (· ▸ ht) (fun e => (H.relAct v e).1))
          H.sch.cpuCs ht hz
      · exact H.repr_swr
    have frame := MFrA.of_sw (m := m) hK hw
    obtain ⟨E', M', Y'⟩ := yieldQueueFrameNA H.toSchedSRN E M Y hK frame.wr
    refine ⟨τ, Z.Q, R', ?_, ⟨hS, E', M', Y'⟩, rfl, hM, hT, hC, hK, hI, frame⟩
    unfold entryRequeueA
    rw [nd_bind_oneSc eR, nd_bind_oneSc eS, if_neg e]
    exact he
  refine WP.spec_bind (ready_refinesA H.scr H.sch.time hc hky ha) ?_
  intro b eb
  rw [eR] at eb
  have bEq := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eb))).1
  rw [← bEq]
  by_cases hR : refillReady σ.curTime (refillHd y) = true
  · rw [if_pos hR]
    refine WP.spec_bind (fl4_sufficient_refinesA a H.scr hc hky ha 0#u64 hmin) ?_
    intro b' eb'
    have bEq' : fl4RefillSufficient 0 (refillHd y) = b' := eb'
    rw [← bEq']
    by_cases hB : fl4RefillSufficient 0 (refillHd y) = true
    · rw [if_pos hB]
      have rel : releasedSc σ y := ⟨hR, by rwa [← fl4RefillSufficient_eq_l4v hag]⟩
      have Hfull := H.toA (entryReadyCurrentA hkx hb hky rel)
      refine WP.spec_bind (append_refines_localA Hfull ht hon (fun _ => hr0) hrun) ?_
      rintro s' ⟨τ, he, hk, -, -, fix, hS, w⟩
      rw [WP.spec_ok]
      have frame := MFrA.of_sw (m := m) hk w
      obtain ⟨E', M', Y'⟩ := yieldQueueFrameA Hfull E M Y hk frame.wr
      refine ⟨τ, _, Z.R, ?_, ⟨hS, E', M', Y'⟩, rfl, ?_, fix.curTime, fix.consumedTime, hk, fix.idleThread, frame⟩
      · unfold entryRequeueA
        rw [nd_bind_oneSc eR, nd_bind_oneSc eS, if_pos ⟨hR, hB⟩]
        exact he
      · rw [tcbSchedAction_eqA hkx (by
          obtain ⟨z, hz, hd, -, -⟩ := H.rest.prio t ht
          rw [hkx] at hz; cases hz; exact hd) tcbSchedAppend] at he
        have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst he))).2
        rw [← e]
        rfl
    · rw [if_neg hB]
      exact post (fun h => hB h.2)
  · rw [if_neg hR]
    exact post (fun h => hR h.1)

/-- The logical clock and idle object carried by budget exhaustion. -/
structure EndTimeA (Clock : A → MachineState → Prop) (σ : State Unit) (a : A) (τ : State Unit) : Prop where
  witness : Clock a τ.machineState
  time : τ.curTime = σ.curTime
  machine : τ.machineState = σ.machineState
  consumed : τ.consumedTime = σ.consumedTime
  idle : ∃ t, τ.kheap τ.idleThread = some (.tcb t) ∧ t.tcbSchedContext = some idleScPtr ∧
    t.tcbState = .idleThreadState ∧ τ.idleThread ∉ τ.releaseQueue

private theorem endTimeIdleA {σ τ : State Unit} (I : ActIdleA σ) (run : RunQA τ)
    (hk : τ.kheap = σ.kheap) (hi : τ.idleThread = σ.idleThread) :
    ∃ t, τ.kheap τ.idleThread = some (.tcb t) ∧ t.tcbSchedContext = some idleScPtr ∧
      t.tcbState = .idleThreadState ∧ τ.idleThread ∉ τ.releaseQueue := by
  obtain ⟨t, ht, hb, hs, _⟩ := I.2
  have e := (show τ.kheap τ.idleThread = σ.kheap σ.idleThread by rw [hk, hi]).trans ht
  refine ⟨t, e, hb, hs, ?_⟩
  intro hm
  obtain ⟨z, hz, hr⟩ := run.2 _ hm
  rw [e] at hz; cases hz
  rw [hs] at hr
  cases hr

/-- [J] The CSpace read and IPC send at a timeout boundary. The send
starts in the same state as the validity test and carries the scheduler
and clock relations after the timeout IPC. Only this leaf uses the IPC line. -/
structure EntryTimeoutA (Z : XSetsA) (m : McState) (κ : U64 → U64)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (t : U64) : Prop where
  valid : faults.valid_timeout_handler st s t ⦃ b =>
    isValidTimeoutHandler (Z := Unit) (specPtr t) σ = ({(b, σ)}, False) ⦄
  send : ∀ badge : U64,
    isValidTimeoutHandler (Z := Unit) (specPtr t) σ = ({(true, σ)}, False) →
    faults.handle_timeout st ar s a t (.Timeout badge) ⦃ r => ∃ τ Q' R',
      fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧ EndTimeA Clock σ r.2 τ ⦄

/-- [J] **The validity read of the timeout leaf** (`EntryTimeoutA.valid`): the part of `EntryTimeoutA` every
`can = false` / `NoTimeoutA` consumer uses; its `send` field is dead there. -/
abbrev EntryValidA (s : S) (σ : State Unit) (t : U64) : Prop :=
  faults.valid_timeout_handler st s t ⦃ b => isValidTimeoutHandler (Z := Unit) (specPtr t) σ = ({(b, σ)}, False) ⦄

theorem EntryTimeoutA.toValid {Z : XSetsA} {m : McState} {κ : U64 → U64} {Clock : A → MachineState → Prop} {s : S}
    {a : A} {σ : State Unit} {t : U64} (T : EntryTimeoutA (st := st) (ar := ar) Z m κ Clock s a σ t) :
    EntryValidA (st := st) s σ t := T.valid

set_option maxRecDepth 2048 in
theorem end_timeslice_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {t sc : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (a : A)
    {Clock : A → MachineState → Prop} (clock : Clock a σ.machineState) (I : ActIdleA σ)
    (E : StEqA Z.T (L.mem s) σ) (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (ht : t ∈ Z.T) (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hct : L.curW s = t) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    (hon : L.mem s (affA t) = L.cpu s) (hcore : L.mem s (scCoreA sc) = L.cpu s)
    (how : L.mem s (scTcbA sc) = t) (hsc : L.mem s (scA t) = sc)
    (hq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    {x : Tcb} (hkx : σ.kheap (specPtr t) = some (.tcb x))
    (hb : x.tcbSchedContext = some (scNameA m sc)) (hs : schedulable (specPtr t) σ = true)
    {y : SchedContext} {n : Nat} (hky : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (ha : scActive y = true) (hag : fl4MinBudget = MIN_BUDGET) (hmin : Fl4MinBudgetAgreeA ar a)
    (T : EntryTimeoutA (st := st) (ar := ar) Z m κ Clock s a σ t) (can : Bool) :
    sched.end_timeslice st ar s a can ⦃ r => ∃ τ Q' R',
      fl4EndTimeslice (Z := Unit) can σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧ EndTimeA Clock σ r.2 τ ⦄ := by
  have hTC := H.sch.curThread.trans (congrArg specPtr hct)
  obtain ⟨y0, n0, hy0, R⟩ := H.scr.sc sc hc
  rw [hky] at hy0; cases hy0
  have code : L.mem s (stA t) = sched.TS_RUNNING_VM ↔ x.tcbState = .ext .runningVM := by
    have e : sched.TS_RUNNING_VM = 8#u64 := by unfold sched.TS_RUNNING_VM; rfl
    have eqVal (u v : U64) : u = v ↔ u.val = v.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    rw [e, eqVal, E t ht x hkx]
    cases h : x.tcbState with
    | ext q => cases q; simp [tsCodeA]
    | _ => simp [tsCodeA]
  let check := if x.tcbState = .ext .runningVM then NonDet.pure false
    else isValidTimeoutHandler (Z := Unit) (specPtr t)
  have guard : (do
      let word ← obj.Tcb.state st t s
      if word != sched.TS_RUNNING_VM then faults.valid_timeout_handler st s t else ok false) ⦃ b =>
        check σ = ({(b, σ)}, False) ⦄ := by
    refine WP.spec_bind (obj.Tcb.state.spec s t) ?_
    intro w hw
    rw [hw]
    by_cases hv : x.tcbState = .ext .runningVM
    · have eq := code.2 hv
      simp [eq, check, hv, NonDet.pure]
    · have ne := fun e => hv (code.1 e)
      simpa only [bne_iff_ne, if_pos ne, check, if_neg hv] using T.valid
  have spec (v : Bool) (hv : check σ = ({(v, σ)}, False)) :
      fl4EndTimeslice (Z := Unit) can σ =
        (if can = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ v = true then
          fl4HandleTimeout (specPtr t) (.timeout y.scBadge) σ
        else entryRequeueA (scNameA m sc) (specPtr t) σ) := by
    unfold fl4EndTimeslice
    rw [nd_gets_bindSc, hcur, nd_bind_oneSc (isRoundRobin_eqA hky), nd_gets_bindSc, hTC]
    unfold getThreadState
    rw [nd_bind_oneSc (threadGet_eqSc _ hkx)]
    let next (b : Bool) : SMonad Unit Unit :=
      if can = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ b = true then do
        let sc ← getSchedContext (scNameA m sc)
        fl4HandleTimeout (specPtr t) (.timeout sc.scBadge)
      else entryRequeueA (scNameA m sc) (specPtr t)
    have ec : (match x.tcbState with
        | .ext .runningVM => (pure false : SMonad Unit Bool) >>= next
        | _ => isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) = (check >>= next) := by
      cases ht : x.tcbState <;> simp [check, ht]
      rename_i t
      cases t
      rfl
    change (match x.tcbState with
      | .ext .runningVM => (pure false : SMonad Unit Bool) >>= next
      | _ => isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) σ = _
    rw [ec, nd_bind_oneSc hv]
    unfold next
    split_ifs
    · rw [nd_bind_oneSc (getSchedContext_eqA hky)]
    · rfl
  have queues := entryRequeue_refinesA H a E M Y ht hc hsc0 hon hcore how hsc hq hnq hkx hb hs hky ha hag hmin
  unfold sched.end_timeslice
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro c ec
  rw [ec.trans hcs]
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro v ev
  rw [ev.trans hct]
  refine WP.spec_bind (is_round_robin_refinesA H.scr hc hky) ?_
  intro rr hrr
  rw [← cfgResultAssocA]
  refine WP.spec_bind guard ?_
  intro b hb'
  rw [isRoundRobin_eqA hky] at hrr
  have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hrr))).1
  rw [← e]
  have noTimeout (hn : ¬ (can = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ b = true)) :=
    WP.spec_mono queues (fun (r : S × A) ⟨τ, Q', R', he, hS, ha', hm, ht', hC, hk, hI, _⟩ =>
      (show ∃ τ Q' R', fl4EndTimeslice (Z := Unit) can σ = ({((), τ)}, False) ∧
          YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧ EndTimeA Clock σ r.2 τ from
        ⟨τ, Q', R', (spec b hb').trans (by rw [if_neg hn]; exact he), hS,
          ⟨by rw [ha', hm]; exact clock, ht', hm, hC, endTimeIdleA I hS.sched.run hk hI⟩⟩))
  by_cases hCan : can = true
  · rw [if_pos hCan]
    by_cases hR : decide (y.scPeriod = 0) = true
    · rw [if_pos hR]
      exact noTimeout (fun h => h.2.1 hR)
    · rw [if_neg hR]
      by_cases hB : b = true
      · rw [if_pos hB]
        refine WP.spec_bind (show obj.Sc.badge st sc s ⦃ d => d = L.mem s (scWA sc 48#u64) ⦄ from by
          unfold obj.Sc.badge scWA layout.sc.BADGE
          simp only [lift, bind_ok, L.read_eq, WP.spec_ok]) ?_
        intro d hd
        have hD : d.bv = y.scBadge := by rw [hd, R.badge]
        have hv : isValidTimeoutHandler (Z := Unit) (specPtr t) σ = ({(true, σ)}, False) := by
          have hx : x.tcbState ≠ .ext .runningVM := by
            intro hVM
            simp [check, hVM, hB, NonDet.pure, Prod.mk.injEq] at hb'
          simpa only [check, if_neg hx, hB] using hb'
        refine WP.spec_mono (T.send d hv) ?_
        rintro r ⟨τ, Q', R', he, hS, cT⟩
        refine ⟨τ, Q', R', ?_, hS, cT⟩
        rw [spec b hb', if_pos ⟨hCan, hR, hB⟩, ← hD]
        exact he
      · rw [if_neg hB]
        exact noTimeout (fun h => hB h.2.2)
  · rw [if_neg hCan]
    exact noTimeout (fun h => hCan h.1)

set_option maxRecDepth 2048 in
/-- **`end_timeslice_refinesA` at `can = false`, with the frame** (queue footprint of `entryRequeue_refinesA`): the
timeout leaf is read (validity) but never sent. -/
theorem end_timeslice_noSendA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {t sc : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (a : A)
    {Clock : A → MachineState → Prop} (clock : Clock a σ.machineState) (I : ActIdleA σ)
    (E : StEqA Z.T (L.mem s) σ) (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (ht : t ∈ Z.T) (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hct : L.curW s = t) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    (hon : L.mem s (affA t) = L.cpu s) (hcore : L.mem s (scCoreA sc) = L.cpu s)
    (how : L.mem s (scTcbA sc) = t) (hsc : L.mem s (scA t) = sc)
    (hq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    {x : Tcb} (hkx : σ.kheap (specPtr t) = some (.tcb x))
    (hb : x.tcbSchedContext = some (scNameA m sc)) (hs : schedulable (specPtr t) σ = true)
    {y : SchedContext} {n : Nat} (hky : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (ha : scActive y = true) (hag : fl4MinBudget = MIN_BUDGET) (hmin : Fl4MinBudgetAgreeA ar a)
    (T : EntryValidA (st := st) s σ t) :
    sched.end_timeslice st ar s a false ⦃ r => ∃ τ Q' R',
      fl4EndTimeslice (Z := Unit) false σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧ EndTimeA Clock σ r.2 τ ∧
      MFrA (st := st) Z m s r.1 σ τ ⦄ := by
  have hTC := H.sch.curThread.trans (congrArg specPtr hct)
  obtain ⟨y0, n0, hy0, R⟩ := H.scr.sc sc hc
  rw [hky] at hy0; cases hy0
  have code : L.mem s (stA t) = sched.TS_RUNNING_VM ↔ x.tcbState = .ext .runningVM := by
    have e : sched.TS_RUNNING_VM = 8#u64 := by unfold sched.TS_RUNNING_VM; rfl
    have eqVal (u v : U64) : u = v ↔ u.val = v.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    rw [e, eqVal, E t ht x hkx]
    cases h : x.tcbState with
    | ext q => cases q; simp [tsCodeA]
    | _ => simp [tsCodeA]
  let check := if x.tcbState = .ext .runningVM then NonDet.pure false
    else isValidTimeoutHandler (Z := Unit) (specPtr t)
  have guard : (do
      let word ← obj.Tcb.state st t s
      if word != sched.TS_RUNNING_VM then faults.valid_timeout_handler st s t else ok false) ⦃ b =>
        check σ = ({(b, σ)}, False) ⦄ := by
    refine WP.spec_bind (obj.Tcb.state.spec s t) ?_
    intro w hw
    rw [hw]
    by_cases hv : x.tcbState = .ext .runningVM
    · have eq := code.2 hv
      simp [eq, check, hv, NonDet.pure]
    · have ne := fun e => hv (code.1 e)
      simpa only [bne_iff_ne, if_pos ne, check, if_neg hv] using T
  have spec (v : Bool) (hv : check σ = ({(v, σ)}, False)) :
      fl4EndTimeslice (Z := Unit) false σ =
        (if false = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ v = true then
          fl4HandleTimeout (specPtr t) (.timeout y.scBadge) σ
        else entryRequeueA (scNameA m sc) (specPtr t) σ) := by
    unfold fl4EndTimeslice
    rw [nd_gets_bindSc, hcur, nd_bind_oneSc (isRoundRobin_eqA hky), nd_gets_bindSc, hTC]
    unfold getThreadState
    rw [nd_bind_oneSc (threadGet_eqSc _ hkx)]
    let next (b : Bool) : SMonad Unit Unit :=
      if false = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ b = true then do
        let sc ← getSchedContext (scNameA m sc)
        fl4HandleTimeout (specPtr t) (.timeout sc.scBadge)
      else entryRequeueA (scNameA m sc) (specPtr t)
    have ec : (match x.tcbState with
        | .ext .runningVM => (pure false : SMonad Unit Bool) >>= next
        | _ => isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) = (check >>= next) := by
      cases ht : x.tcbState <;> simp [check, ht]
      rename_i t
      cases t
      rfl
    change (match x.tcbState with
      | .ext .runningVM => (pure false : SMonad Unit Bool) >>= next
      | _ => isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) σ = _
    rw [ec, nd_bind_oneSc hv]
    unfold next
    split_ifs <;> first | rfl | (exfalso; simp_all)
  have queues := entryRequeue_refinesA H a E M Y ht hc hsc0 hon hcore how hsc hq hnq hkx hb hs hky ha hag hmin
  unfold sched.end_timeslice
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro c ec
  rw [ec.trans hcs]
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro v ev
  rw [ev.trans hct]
  refine WP.spec_bind (is_round_robin_refinesA H.scr hc hky) ?_
  intro rr hrr
  rw [← cfgResultAssocA]
  refine WP.spec_bind guard ?_
  intro b hb'
  rw [isRoundRobin_eqA hky] at hrr
  have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hrr))).1
  rw [← e]
  have noTimeout (hn : ¬ (false = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ b = true)) :=
    WP.spec_mono queues (fun (r : S × A) ⟨τ, Q', R', he, hS, ha', hm, ht', hC, hk, hI, fr⟩ =>
      (show ∃ τ Q' R', fl4EndTimeslice (Z := Unit) false σ = ({((), τ)}, False) ∧
          YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧ EndTimeA Clock σ r.2 τ ∧
            MFrA (st := st) Z m s r.1 σ τ from
        ⟨τ, Q', R', (spec b hb').trans (by rw [if_neg hn]; exact he), hS,
          ⟨by rw [ha', hm]; exact clock, ht', hm, hC, endTimeIdleA I hS.sched.run hk hI⟩, fr⟩))
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  exact noTimeout (by simp)

/-- The spec's timeout send of `fl4EndTimeslice` is not taken at `σ` for the current TCB `t` and SC `y`: the SC is
round robin, the thread runs a VM, or its timeout handler is not valid. -/
def NoSendAtA (σ : State Unit) (t : ObjRef) (y : SchedContext) (x : Tcb) : Prop :=
  y.scPeriod = 0 ∨ x.tcbState = .ext .runningVM ∨ isValidTimeoutHandler (Z := Unit) t σ = ({(false, σ)}, False)

private theorem nd_true_ne_falseA {σ : State Unit} :
    (({(true, σ)}, False) : Set (Bool × State Unit) × Prop) ≠ ({(false, σ)}, False) := fun h => by
  have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))).1
  cases e

set_option maxRecDepth 2048 in
/-- **`end_timeslice` at any `can` without the timeout send, with the frame**: `end_timeslice_noSendA` where `can = true`
is allowed when the spec's send condition fails (`NoSendAtA`). Both spec outcomes (`can` and `false`) are the requeue. -/
theorem end_timeslice_noSendTA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    {t sc : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (a : A)
    {Clock : A → MachineState → Prop} (clock : Clock a σ.machineState) (I : ActIdleA σ)
    (E : StEqA Z.T (L.mem s) σ) (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (ht : t ∈ Z.T) (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64)
    (hct : L.curW s = t) (hcs : L.cscW s = sc) (hcur : σ.curSc = scNameA m sc)
    (hon : L.mem s (affA t) = L.cpu s) (hcore : L.mem s (scCoreA sc) = L.cpu s)
    (how : L.mem s (scTcbA sc) = t) (hsc : L.mem s (scA t) = sc)
    (hq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hnq : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    {x : Tcb} (hkx : σ.kheap (specPtr t) = some (.tcb x))
    (hb : x.tcbSchedContext = some (scNameA m sc)) (hs : schedulable (specPtr t) σ = true)
    {y : SchedContext} {n : Nat} (hky : σ.kheap (scNameA m sc) = some (.schedContext y n))
    (ha : scActive y = true) (hag : fl4MinBudget = MIN_BUDGET) (hmin : Fl4MinBudgetAgreeA ar a)
    (T : EntryValidA (st := st) s σ t) (can : Bool)
    (hns : can = true → NoSendAtA σ (specPtr t) y x) :
    sched.end_timeslice st ar s a can ⦃ r => ∃ τ Q' R',
      fl4EndTimeslice (Z := Unit) can σ = ({((), τ)}, False) ∧
      fl4EndTimeslice (Z := Unit) false σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧ EndTimeA Clock σ r.2 τ ∧
      MFrA (st := st) Z m s r.1 σ τ ∧ τ.kheap = σ.kheap ∧
      entryRequeueA (scNameA m sc) (specPtr t) σ = ({((), τ)}, False) ∧ r.2 = a ⦄ := by
  have hTC := H.sch.curThread.trans (congrArg specPtr hct)
  obtain ⟨y0, n0, hy0, R⟩ := H.scr.sc sc hc
  rw [hky] at hy0; cases hy0
  have code : L.mem s (stA t) = sched.TS_RUNNING_VM ↔ x.tcbState = .ext .runningVM := by
    have e : sched.TS_RUNNING_VM = 8#u64 := by unfold sched.TS_RUNNING_VM; rfl
    have eqVal (u v : U64) : u = v ↔ u.val = v.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    rw [e, eqVal, E t ht x hkx]
    cases h : x.tcbState with
    | ext q => cases q; simp [tsCodeA]
    | _ => simp [tsCodeA]
  let check := if x.tcbState = .ext .runningVM then NonDet.pure false
    else isValidTimeoutHandler (Z := Unit) (specPtr t)
  have guard : (do
      let word ← obj.Tcb.state st t s
      if word != sched.TS_RUNNING_VM then faults.valid_timeout_handler st s t else ok false) ⦃ b =>
        check σ = ({(b, σ)}, False) ⦄ := by
    refine WP.spec_bind (obj.Tcb.state.spec s t) ?_
    intro w hw
    rw [hw]
    by_cases hv : x.tcbState = .ext .runningVM
    · have eq := code.2 hv
      simp [eq, check, hv, NonDet.pure]
    · have ne := fun e => hv (code.1 e)
      simpa only [bne_iff_ne, if_pos ne, check, if_neg hv] using T
  have spec (c : Bool) (v : Bool) (hv : check σ = ({(v, σ)}, False)) :
      fl4EndTimeslice (Z := Unit) c σ =
        (if c = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ v = true then
          fl4HandleTimeout (specPtr t) (.timeout y.scBadge) σ
        else entryRequeueA (scNameA m sc) (specPtr t) σ) := by
    unfold fl4EndTimeslice
    rw [nd_gets_bindSc, hcur, nd_bind_oneSc (isRoundRobin_eqA hky), nd_gets_bindSc, hTC]
    unfold getThreadState
    rw [nd_bind_oneSc (threadGet_eqSc _ hkx)]
    let next (b : Bool) : SMonad Unit Unit :=
      if c = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ b = true then do
        let sc ← getSchedContext (scNameA m sc)
        fl4HandleTimeout (specPtr t) (.timeout sc.scBadge)
      else entryRequeueA (scNameA m sc) (specPtr t)
    have ec : (match x.tcbState with
        | .ext .runningVM => (pure false : SMonad Unit Bool) >>= next
        | _ => isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) = (check >>= next) := by
      cases ht : x.tcbState <;> simp [check, ht]
      rename_i t
      cases t
      rfl
    change (match x.tcbState with
      | .ext .runningVM => (pure false : SMonad Unit Bool) >>= next
      | _ => isValidTimeoutHandler (Z := Unit) (specPtr t) >>= next) σ = _
    rw [ec, nd_bind_oneSc hv]
    unfold next
    split_ifs
    · rw [nd_bind_oneSc (getSchedContext_eqA hky)]
    · rfl
  have queues := entryRequeue_refinesA H a E M Y ht hc hsc0 hon hcore how hsc hq hnq hkx hb hs hky ha hag hmin
  unfold sched.end_timeslice
  refine WP.spec_bind (sched.cur_sc.spec s) ?_
  intro c ec
  rw [ec.trans hcs]
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro v ev
  rw [ev.trans hct]
  refine WP.spec_bind (is_round_robin_refinesA H.scr hc hky) ?_
  intro rr hrr
  rw [← cfgResultAssocA]
  refine WP.spec_bind guard ?_
  intro b hb'
  rw [isRoundRobin_eqA hky] at hrr
  have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hrr))).1
  rw [← e]
  have noTimeout (hn : ¬ (can = true ∧ ¬ decide (y.scPeriod = 0) = true ∧ b = true)) :=
    WP.spec_mono queues (fun (r : S × A) ⟨τ, Q', R', he, hS, ha', hm, ht', hC, hk, hI, fr⟩ =>
      (show ∃ τ Q' R', fl4EndTimeslice (Z := Unit) can σ = ({((), τ)}, False) ∧
          fl4EndTimeslice (Z := Unit) false σ = ({((), τ)}, False) ∧
          YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ ∧ EndTimeA Clock σ r.2 τ ∧
            MFrA (st := st) Z m s r.1 σ τ ∧ τ.kheap = σ.kheap ∧
            entryRequeueA (scNameA m sc) (specPtr t) σ = ({((), τ)}, False) ∧ r.2 = a from
        ⟨τ, Q', R', (spec can b hb').trans (by rw [if_neg hn]; exact he),
          (spec false b hb').trans (by rw [if_neg (fun h => Bool.false_ne_true h.1)]; exact he), hS,
          ⟨by rw [ha', hm]; exact clock, ht', hm, hC, endTimeIdleA I hS.sched.run hk hI⟩, fr, hk, he, ha'⟩))
  by_cases hCan : can = true
  · rw [if_pos hCan]
    by_cases hR : decide (y.scPeriod = 0) = true
    · rw [if_pos hR]
      exact noTimeout (fun h => h.2.1 hR)
    · rw [if_neg hR]
      by_cases hB : b = true
      · exfalso
        have hx : x.tcbState ≠ .ext .runningVM := by
          intro hVM
          simp [check, hVM, hB, NonDet.pure, Prod.mk.injEq] at hb'
        have hv : isValidTimeoutHandler (Z := Unit) (specPtr t) σ = ({(true, σ)}, False) := by
          simpa only [check, if_neg hx, hB] using hb'
        rcases hns hCan with h | h | h
        · exact hR (decide_eq_true h)
        · exact hx h
        · exact nd_true_ne_falseA (hv.symm.trans h)
      · rw [if_neg hB]
        exact noTimeout (fun h => hB h.2.2)
  · rw [if_neg hCan]
    exact noTimeout (fun h => hCan h.1)

end

end Fl4ProofsA64.P3.Sched

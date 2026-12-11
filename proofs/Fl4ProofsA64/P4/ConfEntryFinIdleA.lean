/-
P4 (DESIGN.md §9), AArch64 confidentiality **W12-S3 Phase 3b-1: the finish from a state whose current thread is blocked** (`ConfEntryFinIdleA`; prefix `cefi_`).

The fault entries of the witness world (`.userException`, `.vmFault`, `.unknownSyscall`) end with the root thread `inactive` and the scheduler action
`chooseNewThread`; `fl4Finish` then dispatches to the idle thread. `FinPreD sl m s` lists the facts about the state after the entry body that decide
every step of `fl4Finish` (`sl` the root context's budget, `m` the idle context's budget):
* `fl4Awaken`, `awaken`, `checkDomainTime` are the identity (`outs_fl4Awaken`'s argument: the flag is set, nothing is bound; empty release queue; one domain);
* `fl4SelectThread` empties no queue (the ready queues are empty): the current thread becomes the idle thread, the action `resumeCurThread` (`cefi_select`);
* `fl4SwitchSchedContext` moves to the idle context: the unblock check is the identity (the idle context is round robin, `cefi_unblock`), the commit of the
  root context's time is the identity (`consumedTime = 0`, `cefi_commit`), `curSc := idleScPtr` (`cefi_switch`);
* `fl4SetNextInterrupt` has the outcomes `CnOut`: nothing, or the machine's `setDeadline` for the idle context's head refill (`cefi_setNext`);
* `fl4FinishAfterSchedule` is the identity at the idle thread (`cefi_finishAfter`).
`cefi_outs_finish`: the outcomes of `fl4Finish` are exactly `CfOut` (any extension `Z`), so `DetEmb` and the `DetExt` two-run relation follow as for
`ConfEntryIrqA`. The idle context's budget `m` enters only through the deadline, a machine-state-rest write.
Named premises: none ([S] facts of `FinPreD`, closed at the pair in `ConfEntryFaultClosedA`). New module.
-/
import Fl4ProofsA64.P4.ConfEntryIrqA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST.BootWit
open Classical

noncomputable section

section
variable {Z : Type} [StateExt Z] {sl m : U64}

/-- **The facts about the state the finish starts from** when the current thread is blocked (module docstring). -/
structure FinPreD (sl m : U64) (s : State Z) : Prop where
  ct : s.curThread = specPtr (bwv RTb)
  cs : s.curSc = specPtr (bwv SCb)
  rq : s.releaseQueue = []
  act : s.schedulerAction = .chooseNewThread
  rt : s.reprogramTimer = true
  cons : s.consumedTime = 0
  dt : s.domainTime ≠ 0
  q : ∀ prio, s.readyQueues s.curDomain prio = []
  idle : s.idleThread = specPtr (idleTA IB 0)
  ne : idleScPtr ≠ specPtr (bwv SCb)
  sched : schedulable (specPtr (bwv RTb)) s = false
  sc : s.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)
  itcb : s.kheap (specPtr (idleTA IB 0)) = some (.tcb (idleTcbA idleScPtr))
  isc : s.kheap idleScPtr = some (.schedContext (idleScObjA wNow m (specPtr (idleTA IB 0))) 0)
  nb : ∀ t tc, s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none

/-- The state after the selection: the idle thread is current, the action is `resumeCurThread`. -/
def cefiSel (s : State Z) : State Z := {s with curThread := s.idleThread, schedulerAction := .resumeCurThread}

/-- The state after the context switch. -/
def cefiSw (s : State Z) : State Z := {cefiSel s with curSc := idleScPtr}

theorem cefi_awaken {s : State Z} (h : FinPreD sl m s) : Outs fl4Awaken s {((), s)} := by
  intro x
  show fl4TimerFires s x.2 ↔ x = ((), s)
  constructor
  · intro hf
    have key : ∀ t, fl4TimerFires s t → t = s := by
      intro t ht
      induction ht with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        obtain ⟨σ1, h1, rfl⟩ := hstep
        rcases h1 with rfl | ⟨t, tc, n, b, hk, hb, -⟩
        · exact eq_rt' _ h.rt
        · rw [h.nb t tc hk] at hb; cases hb
    obtain ⟨a, y⟩ := x
    exact Prod.ext rfl (key y hf)
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem cefi_awakenQ {s : State Z} (h : FinPreD sl m s) : Outs (awaken : SMonad Z Unit) s {((), s)} := by
  intro x
  have e : readReleaseQNonEmptyAndReady s = some false := by
    unfold readReleaseQNonEmptyAndReady
    simp [Bind.bind, ReaderT.bind, Lookup.asks, Lookup.oreturn, h.rq]
  have hc : ¬ (the (readReleaseQNonEmptyAndReady s) = true) := by
    rw [e]; simp [the]
  show NonDet.WhileResults _ _ () s x ↔ x = ((), s)
  constructor
  · intro hw
    cases hw with
    | done _ => rfl
    | step hc' _ _ => exact absurd hc' hc
  · rintro rfl; exact NonDet.WhileResults.done hc

theorem cefi_select {s : State Z} (h : FinPreD sl m s) (limit : Nat) :
    Outs (fl4SelectThread limit : SMonad Z Unit) s {((), cefiSel s)} := by
  unfold fl4SelectThread
  have hw : Outs (NonDet.when (schedulable s.curThread s = true) (tcbSchedAction tcbSchedEnqueue s.curThread) : SMonad Z Unit) s {((), s)} :=
    Outs.when_false (by rw [h.ct, h.sched]; simp) s
  have eA : ({s with curThread := s.idleThread} : State Z) = {s with curThread := s.idleThread, schedulerAction := .chooseNewThread} := by
    rw [← h.act]
  have hc : Outs (fl4ChooseNewThread limit : SMonad Z Unit) s
      {((), {s with curThread := s.idleThread, schedulerAction := .chooseNewThread})} := by
    unfold fl4ChooseNewThread
    refine Outs.bind1 (Outs.gets' (fun s : State Z => s.domainTime) s) ?_
    refine Outs.bind1 (Outs.when_false h.dt s) ?_
    unfold fl4ChooseThread
    refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
    show Outs (if ∀ prio, s.readyQueues s.curDomain prio = [] then _ else _) s _
    rw [if_pos h.q]
    refine Outs.congr' (Outs.modify' _ s) ?_
    show ({((), ({s with curThread := s.idleThread} : State Z))} : Set (Unit × State Z)) = _
    rw [eA]
  have e1 : Outs (fl4SelectAction limit : SMonad Z Unit) s
      {((), {s with curThread := s.idleThread, schedulerAction := .chooseNewThread})} := by
    unfold fl4SelectAction
    refine Outs.bind1 (m := NonDet.get) (a := s) (s' := s) (fun _ => Iff.rfl) ?_
    unfold NonDet.when
    rw [if_pos (by simp [h.act])]
    refine Outs.bind1 hw ?_
    simp only [h.act]
    exact hc
  exact Outs.bind1 e1 (Outs.modify' _ _)

theorem cefi_tcbSc {t : State Z} (hct : t.curThread = specPtr (idleTA IB 0))
    (htcb : t.kheap (specPtr (idleTA IB 0)) = some (.tcb (idleTcbA idleScPtr))) :
    Outs (getTcbObjRef Tcb.tcbSchedContext t.curThread : SMonad Z (Option ObjRef)) t {((idleTcbA idleScPtr).tcbSchedContext, t)} := by
  unfold getTcbObjRef threadGet
  have hg : getTcb (Z := Z) t.curThread t = some (idleTcbA idleScPtr) := by simp [getTcb, readObject, hct, htcb]
  exact Outs.bind1 (m := NonDet.getsThe (getTcb t.curThread)) (a := idleTcbA idleScPtr) (s' := t) (Outs.getsThe' _ hg) (Outs.pure' _ _)

/-- The unblock check of the idle context (round robin) is the identity. -/
theorem cefi_unblock {t : State Z} {IS : SchedContext} (hk : t.kheap idleScPtr = some (.schedContext IS 0)) (hp : IS.scPeriod = 0)
    (hsp : IS.scSporadic = false) (hne : IS.scRefills ≠ []) :
    Outs (ifConstantBandwidthRefillUnblockCheck (some idleScPtr) : SMonad Z Unit) t {((), t)} := by
  have hs : Outs (getSchedContext idleScPtr : SMonad Z SchedContext) t {(IS, t)} := by
    unfold getSchedContext
    exact Outs.bind1 (m := getObject idleScPtr) (a := .schedContext IS 0) (s' := t) (Outs.getsThe' t hk) (Outs.pure' _ _)
  unfold ifConstantBandwidthRefillUnblockCheck ifCondRefillUnblockCheck NonDet.maybeM
  refine Outs.bind1 hs ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curSc) t) ?_
  refine Outs.bind1 (Outs.pure' _ _) ?_
  unfold NonDet.when
  rw [if_pos (by simp [hsp]), if_pos (by simp)]
  unfold refillUnblockCheck
  have hr : Outs (isRoundRobin idleScPtr : SMonad Z Bool) t {(true, t)} := by
    unfold isRoundRobin
    refine Outs.bind1 hs ?_
    show Outs (pure (decide (IS.scPeriod = 0))) t _
    rw [hp]
    exact Outs.pure' _ _
  refine Outs.bind1 hr ?_
  have hex : ∃ b, readScRefillReady (Z := Z) idleScPtr t = some b := by
    refine ⟨refillReady t.curTime (refillHd IS), ?_⟩
    simp [readScRefillReady, readRefillHead, readSchedContext, readObject, hk, Lookup.oassert, Lookup.oreturn, Lookup.asks, Bind.bind,
      ReaderT.bind, hne]
  obtain ⟨b, hb⟩ := hex
  refine Outs.bind1 (m := getScRefillReady idleScPtr) (a := b) (s' := t) (Outs.getsThe' t hb) ?_
  exact Outs.when_false (by simp) t

/-- The commit of the root context's time is the identity when no time was consumed. -/
theorem cefi_commit {t : State Z} (hcs : t.curSc = specPtr (bwv SCb))
    (hsc : t.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0)) (hcons : t.consumedTime = 0) :
    Outs (fl4CommitTime : SMonad Z Unit) t {((), t)} := by
  unfold fl4CommitTime
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curSc) t) ?_
  have hsc' : readScActive t.curSc t = some (scActive (rootScA wNow sl)) := by
    rw [hcs]; simp [readScActive, readSchedContext, readObject, hsc, Bind.bind, ReaderT.bind, Lookup.oreturn]
  refine Outs.bind1 (m := getScActive t.curSc) (a := scActive (rootScA wNow sl)) (s' := t) (Outs.getsThe_eq t hsc') ?_
  have hw : Outs (NonDet.when (scActive (rootScA wNow sl) = true ∧ t.curSc ≠ idleScPtr) (do
      let consumed ← NonDet.gets fun s : State Z => s.consumedTime
      NonDet.when (0 < consumed) (do
        let robin ← isRoundRobin t.curSc
        if robin then refillBudgetCheckRoundRobin consumed else fl4RefillBudgetCheck consumed)
      updateSchedContext t.curSc fun sc => { sc with scConsumed := sc.scConsumed + consumed })) t {((), t)} := by
    by_cases hc : scActive (rootScA wNow sl) = true ∧ t.curSc ≠ idleScPtr
    · unfold NonDet.when; rw [if_pos hc]
      refine Outs.bind1 (Outs.gets' (fun s : State Z => s.consumedTime) t) ?_
      refine Outs.bind1 (Outs.when_false (by simp [hcons]) t) ?_
      exact outs_updateSchedContext_id (hcs ▸ hsc) _ (by simp [hcons])
    · exact Outs.when_false hc t
  refine Outs.bind1 hw ?_
  exact Outs.modify_id _ (by rw [← hcons])

theorem cefi_switch {s : State Z} (h : FinPreD sl m s) :
    Outs (fl4SwitchSchedContext : SMonad Z Unit) (cefiSel s) {((), cefiSw s)} := by
  unfold fl4SwitchSchedContext
  refine Outs.bind1 (m := NonDet.get) (a := cefiSel s) (s' := cefiSel s) (fun _ => Iff.rfl) ?_
  refine Outs.bind1 (m := (getTcbObjRef Tcb.tcbSchedContext (cefiSel s).curThread >>= NonDet.assertOpt : SMonad Z ObjRef))
    (a := idleScPtr) (s' := cefiSel s) (Outs.bind1 (cefi_tcbSc (t := cefiSel s) h.idle h.itcb) (Outs.pure' _ _)) ?_
  have hne : idleScPtr ≠ (cefiSel s).curSc := by
    show idleScPtr ≠ s.curSc
    rw [h.cs]; exact h.ne
  have hu : Outs (NonDet.when (idleScPtr ≠ (cefiSel s).curSc) (NonDet.modify (fun r : State Z => {r with reprogramTimer := true}) >>=
      fun _ => ifConstantBandwidthRefillUnblockCheck (some idleScPtr)) : SMonad Z Unit) (cefiSel s) {((), cefiSel s)} := by
    unfold NonDet.when; rw [if_pos hne]
    refine Outs.bind1 (Outs.modify_id _ (eq_rt' _ h.rt)) ?_
    exact cefi_unblock (t := cefiSel s) h.isc rfl rfl (by simp [idleScObjA])
  refine Outs.bind1 hu ?_
  refine Outs.bind1 (Outs.gets' (fun r : State Z => r.reprogramTimer) (cefiSel s)) ?_
  have hrt : Outs (NonDet.when ((cefiSel s).reprogramTimer = true) (fl4CommitTime : SMonad Z Unit)) (cefiSel s) {((), cefiSel s)} := by
    unfold NonDet.when; rw [if_pos (show (cefiSel s).reprogramTimer = true from h.rt)]
    exact cefi_commit h.cs h.sc h.cons
  refine Outs.bind1 hrt ?_
  exact Outs.modify' _ _

/-- The deadline FL4 programs after the switch to the idle context. -/
def cefiDl (timer : State Z → Fl4TimerView) (m : U64) (s : State Z) : Time :=
  fl4Deadline s.curTime (refillHd (idleScObjA wNow m (specPtr (idleTA IB 0)))).rAmount none none (fl4UsToTicks 1) (timer s).earliest

def cefiKeep (timer : State Z → Fl4TimerView) (m : U64) (s : State Z) : Prop :=
  fl4KeepsDeadline s.curTime (timer s).armed (cefiDl timer m s) (decide (s.curThread = s.idleThread))

/-- The outcomes of `fl4SetNextInterrupt` at the idle context: nothing, or the machine's `setDeadline`. -/
def CnOut (timer : State Z → Fl4TimerView) (m : U64) (s : State Z) : Set (Unit × State Z) :=
  {y | (cefiKeep timer m s ∧ y = ((), s)) ∨
    (¬ cefiKeep timer m s ∧ ∃ ms', ((), ms') ∈ (setDeadline (cefiDl timer m s) s.machineState).1 ∧ y = ((), {s with machineState := ms'}))}

theorem cefi_setNext {s : State Z} (h : FinPreD sl m s) (hnd : numDomains = 1) (timer : State Z → Fl4TimerView) :
    Outs (fl4SetNextInterrupt timer : SMonad Z Unit) (cefiSw s) (CnOut timer m (cefiSw s)) := by
  unfold fl4SetNextInterrupt
  refine Outs.bind1 (m := NonDet.get) (a := cefiSw s) (s' := cefiSw s) (fun _ => Iff.rfl) ?_
  have htc : Outs (getTcbObjRef Tcb.tcbSchedContext (cefiSw s).curThread : SMonad Z (Option ObjRef)) (cefiSw s) {(some idleScPtr, cefiSw s)} :=
    cefi_tcbSc (t := cefiSw s) h.idle h.itcb
  refine Outs.bind1 (m := (getTcbObjRef Tcb.tcbSchedContext (cefiSw s).curThread >>= NonDet.assertOpt : SMonad Z ObjRef))
    (a := idleScPtr) (s' := cefiSw s) (Outs.bind1 htc (Outs.pure' _ _)) ?_
  have hh : readRefillHead (Z := Z) idleScPtr (cefiSw s) = some (refillHd (idleScObjA wNow m (specPtr (idleTA IB 0)))) := by
    simp [readRefillHead, readSchedContext, readObject, cefiSw, cefiSel, h.isc, Lookup.oassert, Lookup.oreturn, Bind.bind, ReaderT.bind,
      idleScObjA]
  refine Outs.bind1 (m := getRefillHead idleScPtr) (a := refillHd (idleScObjA wNow m (specPtr (idleTA IB 0)))) (s' := cefiSw s)
    (Outs.getsThe_eq _ hh) ?_
  have hr : Outs (fl4ReleaseDeadline (cefiSw s).releaseQueue : SMonad Z (Option Time)) (cefiSw s) {(none, cefiSw s)} := by
    show Outs (fl4ReleaseDeadline s.releaseQueue : SMonad Z (Option Time)) (cefiSw s) _
    rw [h.rq]; exact Outs.pure' _ _
  refine Outs.bind1 hr ?_
  have hd : (if numDomains > 1 then some (cefiSw s).domainTime else none : Option Time) = none := by simp [hnd]
  simp only [hd]
  by_cases hK : cefiKeep timer m (cefiSw s)
  · refine Outs.congr' (S := {((), cefiSw s)}) ?_ ?_
    · have hK' := hK
      unfold cefiKeep cefiDl at hK'
      rw [if_pos hK']; exact Outs.pure' _ _
    · ext y; simp [CnOut, hK]
  · refine Outs.congr' (S := {y | ∃ ms', ((), ms') ∈ (setDeadline (cefiDl timer m (cefiSw s)) (cefiSw s).machineState).1 ∧
        y = ((), {cefiSw s with machineState := ms'})}) ?_ ?_
    · have hK' := hK
      unfold cefiKeep cefiDl at hK'
      rw [if_neg hK']
      show Outs (doMachineOp (setDeadline (cefiDl timer m (cefiSw s)))) (cefiSw s) _
      intro y
      rw [(Outs.doMachineOp' _ (cefiSw s)) y]
      constructor
      · rintro ⟨ms', hm, hy⟩; exact ⟨ms', hm, Prod.ext rfl hy⟩
      · rintro ⟨ms', hm, hy⟩; exact ⟨ms', hm, congrArg Prod.snd hy⟩
    · ext y; simp [CnOut, hK]

/-- The outcomes of the finish: `CnOut`'s states with the reprogram flag cleared. -/
def CfOut (timer : State Z → Fl4TimerView) (m : U64) (s : State Z) : Set (Unit × State Z) :=
  {y | ∃ x ∈ CnOut timer m (cefiSw s), y = ((), {x.2 with reprogramTimer := false})}

theorem cefi_scAndTimer {s : State Z} (h : FinPreD sl m s) (hnd : numDomains = 1) (timer : State Z → Fl4TimerView) :
    Outs (fl4ScAndTimer timer : SMonad Z Unit) (cefiSel s) (CfOut timer m s) := by
  unfold fl4ScAndTimer
  refine Outs.bind1 (cefi_switch h) ?_
  refine Outs.bind1 (Outs.gets' (fun r : State Z => r.reprogramTimer) (cefiSw s)) ?_
  unfold NonDet.when
  rw [if_pos (show (cefiSw s).reprogramTimer = true from h.rt)]
  have := Outs.bind' (cefi_setNext h hnd timer) (f := fun _ => NonDet.modify fun r : State Z => {r with reprogramTimer := false})
    (T := fun _ s' => {((), {s' with reprogramTimer := false})}) (fun a s' _ => Outs.modify' _ s')
  refine Outs.congr' this ?_
  ext y; constructor
  · rintro ⟨a, s', hS, hy⟩
    exact ⟨(a, s'), hS, Set.mem_singleton_iff.1 hy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, x.2, hx, rfl⟩

theorem cefi_finishAfter {t : State Z} (hct : t.curThread = specPtr (idleTA IB 0))
    (htcb : t.kheap (specPtr (idleTA IB 0)) = some (.tcb (idleTcbA idleScPtr))) :
    Outs (fl4FinishAfterSchedule : SMonad Z Unit) t {((), t)} := by
  have hg : ∀ {α : Type} (f : Tcb → α), Outs (threadGet f t.curThread : SMonad Z α) t {(f (idleTcbA idleScPtr), t)} := by
    intro α f
    unfold threadGet
    have hg : getTcb (Z := Z) t.curThread t = some (idleTcbA idleScPtr) := by simp [getTcb, readObject, hct, htcb]
    exact Outs.bind1 (m := NonDet.getsThe (getTcb t.curThread)) (a := idleTcbA idleScPtr) (s' := t) (Outs.getsThe' t hg)
      (Outs.pure' _ _)
  have hact : Outs (fl4ActivateThread : SMonad Z Unit) t {((), t)} := by
    unfold fl4ActivateThread
    refine Outs.bind1 (Outs.gets' (fun r : State Z => r.curThread) t) ?_
    refine Outs.bind1 (m := getTcbObjRef Tcb.tcbYieldTo t.curThread) (a := (idleTcbA idleScPtr).tcbYieldTo) (s' := t) (hg _) ?_
    refine Outs.bind1 (Outs.when_false (by simp [idleTcbA, defaultTcb]) t) ?_
    unfold fl4ActivateState
    refine Outs.bind1 (m := getThreadState t.curThread) (a := (idleTcbA idleScPtr).tcbState) (s' := t) (hg _) ?_
    exact Outs.pure' _ _
  unfold fl4FinishAfterSchedule
  refine Outs.bind1 hact ?_
  refine Outs.bind1 (Outs.gets' (fun r : State Z => r.curThread) t) ?_
  unfold fl4VcpuCheck
  refine Outs.bind1 (m := getThreadState t.curThread) (a := (idleTcbA idleScPtr).tcbState) (s' := t) (hg _) ?_
  exact Outs.when_false (by simp [idleTcbA]) t

/-- **The finish from a blocked current thread**: its outcomes are exactly `CfOut` (any extension). -/
theorem cefi_outs_finish {s : State Z} (h : FinPreD sl m s) (hnd : numDomains = 1) (limit : Nat) (timer : State Z → Fl4TimerView) :
    Outs (fl4Finish limit timer : SMonad Z Unit) s (CfOut timer m s) := by
  unfold fl4Finish fl4Schedule
  have hs : Outs (fl4Awaken >>= fun _ => awaken >>= fun _ => checkDomainTime >>= fun _ => fl4SelectThread limit >>= fun _ =>
      fl4ScAndTimer timer : SMonad Z Unit) s (CfOut timer m s) :=
    Outs.bind1 (cefi_awaken h) (Outs.bind1 (cefi_awakenQ h) (Outs.bind1 (outs_checkDomainTime hnd)
      (Outs.bind1 (cefi_select h limit) (cefi_scAndTimer h hnd timer))))
  have := Outs.bind' hs (f := fun _ => fl4FinishAfterSchedule) (T := fun _ s' => {((), s')}) (fun a s' hS => by
    obtain ⟨x, hx, hy⟩ := hS
    have hy' : s' = {x.2 with reprogramTimer := false} := (Prod.mk.inj hy).2
    subst hy'
    have hc : x.2.curThread = specPtr (idleTA IB 0) ∧ x.2.kheap (specPtr (idleTA IB 0)) = some (.tcb (idleTcbA idleScPtr)) := by
      rcases hx with ⟨-, rfl⟩ | ⟨-, ms', -, rfl⟩ <;> exact ⟨h.idle, h.itcb⟩
    exact cefi_finishAfter hc.1 hc.2)
  refine Outs.congr' this ?_
  ext y; constructor
  · rintro ⟨a, s', ⟨x, hx, hxs⟩, hy⟩
    have e1 : s' = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxs).2
    have e2 : y = ((), s') := Set.mem_singleton_iff.1 hy
    exact ⟨x, hx, by rw [e2, e1]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(), {x.2 with reprogramTimer := false}, ⟨x, hx, rfl⟩, rfl⟩

end

end

end Fl4ProofsA64.P4

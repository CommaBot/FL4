/-
P4 (DESIGN.md §9), confidentiality **W13-S5, AArch64: the closed Yield entry at the pair** (`ConfEntryYieldA`; prefix `cey_`; over `ConfEntryFaultClosedA`,
`ConfEntryRunExitA`, `ConfEntryWitSA`).

At `witSA` the root context is round robin (`period = 0`), so `handle_yield` (`charge_budget` of the whole head refill) is `refill_reset_rr` and the context is
unchanged but for `consumed`, which `handle_yield` then restores: the root thread is only appended to the ready queue and `reschedule_required` is raised.
* `cey_yield`: the exact outcome of `handleYield` from the timestamped state `t`: `ceyB t` (queue `[root]`, action `chooseNewThread`, reprogram flag).
* `cey_select`: `fl4Awaken`, `awaken`, `checkDomainTime`, `fl4SelectThread` from `ceyB t` give `{t with rt}`: the queue is back to empty (select dequeues the root).
* `cey_finish`: the outcomes of the finish from `ceyB t` are exactly `FinOut` at `t` (`outs_fl4ScAndTimer`, `outs_finishAfter`); `cey_body`, `cey_outs`: the
  whole `SysYield` entry (fault-IP write, budget gate, `handleYield`, finish) at any extension `Z`.
* `cey_detEmb`, `cey_hEV`: `DetEmb` and the `DetExt` two-run relation; `witPair_yield_closed`: P3's `wit_top_yield` at both Rust stores and `conf2_spec`, at
  `aagW` / `Lb3.mid`.
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. New module.
-/
import Fl4ProofsA64.P4.ConfEntryFaultClosedA
import Fl4ProofsA64.P3.A64WitYieldA
import Fl4ProofsA64.P4.ConfSchedMain

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

theorem cey_getSc {s : State Z} {p : ObjRef} {sc : SchedContext} {n : Nat} (h : s.kheap p = some (.schedContext sc n)) :
    Outs (getSchedContext p : SMonad Z SchedContext) s {(sc, s)} := by
  unfold getSchedContext
  refine Outs.bind1 (m := getObject p) (a := .schedContext sc n) (s' := s) (Outs.getsThe' s h) ?_
  exact Outs.pure' _ _

theorem cey_updSc {s : State Z} {p : ObjRef} {sc : SchedContext} {n : Nat} (h : s.kheap p = some (.schedContext sc n))
    (f : SchedContext → SchedContext) :
    Outs (updateSchedContext p f : SMonad Z Unit) s
      {((), {s with kheap := Function.update s.kheap p (some (.schedContext (f sc) n))})} := by
  unfold updateSchedContext
  refine Outs.bind1 (m := getObject p) (a := .schedContext sc n) (s' := s) (Outs.getsThe' s h) ?_
  exact cefc_setObject (o' := .schedContext sc n) h rfl

theorem cey_head {s : State Z} {p : ObjRef} {sc : SchedContext} {n : Nat} (h : s.kheap p = some (.schedContext sc n))
    (hne : sc.scRefills ≠ []) : Outs (getRefillHead p : SMonad Z Refill) s {(refillHd sc, s)} := by
  refine Outs.getsThe' s ?_
  simp [readRefillHead, readSchedContext, readObject, h, Lookup.oassert, Lookup.oreturn, Bind.bind, ReaderT.bind, hne]

theorem cey_rr {s : State Z} {p : ObjRef} {sc : SchedContext} {n : Nat} (h : s.kheap p = some (.schedContext sc n))
    (hp : sc.scPeriod = 0) : Outs (isRoundRobin p : SMonad Z Bool) s {(true, s)} := by
  unfold isRoundRobin
  refine Outs.bind1 (cey_getSc h) ?_
  rw [show decide (sc.scPeriod = 0) = true from decide_eq_true hp]
  exact Outs.pure' _ _

/-- The root thread's scheduling domain and priority. -/
abbrev ceyD : Domain := (witTcbA WitMsg.copy).tcbDomain
abbrev ceyP : Priority := (witTcbA WitMsg.copy).tcbPriority

/-- The ready queues after the root thread is appended to its own. -/
def ceyQ (t : State Z) : Domain → Priority → ReadyQueue :=
  fun d' p => if d' = ceyD ∧ p = ceyP then [specPtr (bwv RTb)] else t.readyQueues d' p

/-- **The state after `handle_yield`**. -/
def ceyB (t : State Z) : State Z :=
  {t with readyQueues := ceyQ t, schedulerAction := .chooseNewThread, reprogramTimer := true}

/-- The facts about the timestamped state `t` the yield's steps read. -/
structure CeyPre (sl : U64) (t : State Z) : Prop extends FinPreI sl t where
  hq : ∀ d p, t.readyQueues d p = []
  hd : t.curDomain = ceyD
  hT : t.curTime = wNow.bv
  hdt : t.domainTime ≠ 0

theorem cey_sc_ne_idle : specPtr (bwv SCb) ≠ Fl4SpecA64.idleScPtr := fun e => cefc_idleSc_ne_sc e.symm


theorem cey_eq_cons (u : State Z) (h : u.consumedTime = 0) : {u with consumedTime := 0} = u := by rw [← h]

theorem cey_tail {s : State Z} {p : ObjRef} {sc : SchedContext} {n : Nat} (h : s.kheap p = some (.schedContext sc n))
    (hne : sc.scRefills ≠ []) : Outs (getRefillTail p : SMonad Z Refill) s {(refillTl sc, s)} := by
  refine Outs.getsThe' s ?_
  simp [readRefillTail, readSchedContext, readObject, h, Lookup.oassert, Lookup.oreturn, Bind.bind, ReaderT.bind, hne]

theorem cey_hc4 : tcbCnodeMap (witTcbA WitMsg.copy) (tcbCnodeIndex 4) = some Cap.nullCap := by
  simp (config := {decide := true}) [tcbCnodeMap, witTcbA, rootTcbA, defaultTcb, ExtTcb.default, Function.update_apply, tcbCnodeIndex,
    tcbStage2Slot, tcbHighVSpaceSlot]

/-- `schedulable` of the root thread (any active context bound to it). -/
theorem cey_sched {s : State Z} {sc : SchedContext} {n : Nat} (hk : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy)))
    (hs : s.kheap (specPtr (bwv SCb)) = some (.schedContext sc n)) (ha : scActive sc = true)
    (hrq : s.releaseQueue = []) : schedulable (specPtr (bwv RTb)) s = true := by
  unfold schedulable
  simp [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.scOf, Fl4SpecA64.tcbOf, hk, hs, hrq, witTcbA, rootTcbA,
    defaultTcb, runnable, ha]

theorem cey_timeout {s : State Z} (hk : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy))) :
    Outs (isValidTimeoutHandler (specPtr (bwv RTb)) : SMonad Z Bool) s {(false, s)} := by
  unfold isValidTimeoutHandler
  refine Outs.bind1 (Outs.pure' _ _) ?_
  have hcap : Outs (getCap (getTcbTimeoutHandlerPtr (specPtr (bwv RTb))) : SMonad Z Cap) s {(Cap.nullCap, s)} := by
    have e : getCap (Z := Z) (getTcbTimeoutHandlerPtr (specPtr (bwv RTb))) s = ({(Cap.nullCap, s)}, False) := getCap_tcb_eqAD hk cey_hc4
    intro x
    rw [e]
  refine Outs.bind1 hcap ?_
  exact Outs.pure' _ _

theorem cey_curSc (u : State Z) (h : u.curSc = specPtr (bwv SCb)) :
    Outs (NonDet.gets fun s : State Z => s.curSc) u {(specPtr (bwv SCb), u)} := by
  have := Outs.gets' (fun s : State Z => s.curSc) u
  rwa [h] at this

theorem cey_curThread (u : State Z) (h : u.curThread = specPtr (bwv RTb)) :
    Outs (NonDet.gets fun s : State Z => s.curThread) u {(specPtr (bwv RTb), u)} := by
  have := Outs.gets' (fun s : State Z => s.curThread) u
  rwa [h] at this

/-- The root context after `charge_budget` of the whole head refill (`scConsumed` raised by the head). -/
def ceyA (sl : U64) (t : State Z) : State Z :=
  {t with kheap := Function.update t.kheap (specPtr (bwv SCb)) (some (.schedContext
    {rootScA wNow sl with scConsumed := (rootScA wNow sl).scConsumed + (refillHd (rootScA wNow sl)).rAmount} 0))}

def ceyC (sl : U64) (t : State Z) : State Z :=
  {ceyA sl t with readyQueues := ceyQ t, schedulerAction := .chooseNewThread, reprogramTimer := true}

theorem ceyA_sc (sl : U64) (t : State Z) :
    (ceyA sl t).kheap (specPtr (bwv SCb)) = some (.schedContext
      {rootScA wNow sl with scConsumed := (rootScA wNow sl).scConsumed + (refillHd (rootScA wNow sl)).rAmount} 0) :=
  Function.update_self ..

theorem ceyA_tcb {t : State Z} (P : CeyPre sl t) : (ceyA sl t).kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy)) := by
  show Function.update _ _ _ _ = _
  rw [Function.update_of_ne (Ne.symm sc_ne_rt)]
  exact P.tcb

theorem cey_endTS (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {t : State Z} (P : CeyPre sl t) :
    Outs (endTimeslice false : SMonad Z Unit) (ceyA sl t) {((), {ceyA sl t with readyQueues := ceyQ t})} := by
  have hk := ceyA_tcb P
  have hs := ceyA_sc sl t
  unfold endTimeslice
  refine Outs.bind1 (cey_curSc _ P.cs) ?_
  refine Outs.bind1 (cey_rr hs (by simp [rootScA, defaultSchedContext])) ?_
  refine Outs.bind1 (cey_curThread _ P.ct) ?_
  refine Outs.bind1 (m := getThreadState (specPtr (bwv RTb))) (a := .running) (s' := ceyA sl t) (cefc_threadGet hk _) ?_
  show Outs (do let valid ← isValidTimeoutHandler (specPtr (bwv RTb)); _) _ _
  refine Outs.bind1 (cey_timeout hk) ?_
  beta_reduce
  rw [if_neg (by simp)]
  have hrd : Outs (getScRefillReady (specPtr (bwv SCb)) : SMonad Z Bool) (ceyA sl t) {(true, ceyA sl t)} := by
    refine Outs.getsThe' _ ?_
    simp [readScRefillReady, readRefillHead, readSchedContext, readObject, hs, Lookup.oassert, Lookup.oreturn, Lookup.asks, Bind.bind,
      ReaderT.bind, rootScA, refillReady, refillReady', refillHd, ceyA, P.hT, Fl4SpecA64.the]
  have hsf : Outs (getScRefillSufficient (specPtr (bwv SCb)) 0 : SMonad Z Bool) (ceyA sl t) {(true, ceyA sl t)} := by
    refine Outs.getsThe' _ ?_
    simp [readScRefillSufficient, readRefillHead, readSchedContext, readObject, hs, Lookup.oassert, Lookup.oreturn, Bind.bind,
      ReaderT.bind, rootScA, refillSufficient, refillCapacity, refillHd, hsl, Fl4SpecA64.the]
  refine Outs.bind1 hrd ?_
  refine Outs.bind1 hsf ?_
  rw [if_pos ⟨rfl, rfl⟩]
  unfold tcbSchedAction
  refine Outs.bind1 (cefc_threadGet hk _) ?_
  refine Outs.bind1 (cefc_threadGet hk _) ?_
  unfold getTcbQueue setTcbQueue
  refine Outs.bind1 (m := (NonDet.gets fun s : State Z => s.readyQueues) >>= fun queues => pure (queues ceyD ceyP)) (a := [])
    (s' := ceyA sl t) ?_ ?_
  · refine Outs.bind1 (Outs.gets' _ _) ?_
    have : (ceyA sl t).readyQueues ceyD ceyP = [] := P.hq _ _
    rw [this]
    exact Outs.pure' _ _
  · refine Outs.bind1 (Outs.pure' _ _) ?_
    refine Outs.congr' (Outs.modify' _ _) ?_
    simp [ceyA, tcbSchedAppend]
    rfl

theorem cey_resched (u : State Z) (h : u.schedulerAction = .resumeCurThread) :
    Outs (rescheduleRequired : SMonad Z Unit) u {((), {u with schedulerAction := .chooseNewThread})} := by
  unfold rescheduleRequired
  refine Outs.bind1 (m := NonDet.gets fun s : State Z => s.schedulerAction) (a := .resumeCurThread) (s' := u) ?_ ?_
  · have := Outs.gets' (fun s : State Z => s.schedulerAction) u
    rwa [h] at this
  · dsimp only
    exact Outs.modify' _ _

theorem cey_charge (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {t : State Z} (P : CeyPre sl t) :
    Outs (chargeBudget (refillHd (rootScA wNow sl)).rAmount false : SMonad Z Unit) t {((), ceyC sl t)} := by
  have hsc := P.sc
  have hne : (rootScA wNow sl).scRefills ≠ [] := by simp [rootScA]
  have hrr := cey_rr hsc (sc := rootScA wNow sl) (by simp [rootScA, defaultSchedContext])
  have hid : Outs (refillResetRr (specPtr (bwv SCb)) : SMonad Z Unit) t {((), t)} := by
    unfold refillResetRr
    refine Outs.bind1 (cey_head hsc hne) ?_
    refine Outs.bind1 (cey_tail hsc hne) ?_
    refine Outs.bind1 (m := updateRefillHd _ _) (a := ()) (s' := t) ?_ ?_
    · unfold updateRefillHd
      exact outs_updateSchedContext_id hsc _ (by simp [scRefillsUpdate, rootScA, refillHd, refillTl, Fl4SpecA64.the])
    · unfold updateRefillTl
      exact outs_updateSchedContext_id hsc _ (by simp [scRefillsUpdate, rootScA, refillHd, refillTl, Fl4SpecA64.the])
  unfold chargeBudget
  refine Outs.bind1 (cey_curSc t P.cs) ?_
  unfold NonDet.when
  rw [if_pos cey_sc_ne_idle]
  refine Outs.bind1 (a := ()) (s' := ceyA sl t) ?_ ?_
  · refine Outs.bind1 hrr ?_
    dsimp only
    rw [if_pos rfl]
    refine Outs.bind1 hid ?_
    exact cey_updSc hsc _
  · refine Outs.bind1 (Outs.modify_id _ (cey_eq_cons _ P.cons)) ?_
    refine Outs.bind1 (cey_curThread _ P.ct) ?_
    have hsch : schedulable (specPtr (bwv RTb)) (ceyA sl t) = true :=
      cey_sched (ceyA_tcb P) (ceyA_sc sl t) (by simp [scActive, activeSc, rootScA]) P.rq
    refine Outs.bind1 (m := NonDet.gets (schedulable (specPtr (bwv RTb)))) (a := true) (s' := ceyA sl t) ?_ ?_
    · have := Outs.gets' (schedulable (specPtr (bwv RTb))) (ceyA sl t)
      rwa [hsch] at this
    · rw [if_pos rfl]
      refine Outs.bind1 (cey_endTS hsl P) ?_
      refine Outs.bind1 (cey_resched _ P.act) ?_
      exact Outs.modify' _ _

/-- **`handle_yield` at the timestamped state `t`**: the root thread is appended to its ready queue, `reschedule_required` is raised, the context
is unchanged. -/
theorem cey_yield (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {t : State Z} (P : CeyPre sl t) :
    Outs (handleYield : SMonad Z Unit) t {((), ceyB t)} := by
  have hsc := P.sc
  have hne : (rootScA wNow sl).scRefills ≠ [] := by simp [rootScA]
  unfold handleYield
  refine Outs.bind1 (cey_curSc t P.cs) ?_
  refine Outs.bind1 (cey_getSc hsc) ?_
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.consumedTime) t) ?_
  refine Outs.bind1 (cey_head hsc hne) ?_
  refine Outs.bind1 (cey_charge hsl P) ?_
  refine Outs.congr' (cey_updSc (s := ceyC sl t) (ceyA_sc sl t) _) ?_
  simp [ceyB, ceyC, ceyA, scConsumedUpdate, P.cons, Function.update_idem, hsc]

/-! ### The finish from the state after the yield -/

theorem cey_awaken1 {s : State Z} (hrt : s.reprogramTimer = true)
    (hnb : ∀ t tc, s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none) : Outs fl4Awaken s {((), s)} := by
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
        · exact eq_rt' _ hrt
        · rw [hnb t tc hk] at hb; cases hb
    obtain ⟨a, y⟩ := x
    exact Prod.ext rfl (key y hf)
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem cey_awaken2 {s : State Z} (hrq : s.releaseQueue = []) : Outs (awaken : SMonad Z Unit) s {((), s)} := by
  intro x
  have e : readReleaseQNonEmptyAndReady s = some false := by
    unfold readReleaseQNonEmptyAndReady
    simp [Bind.bind, ReaderT.bind, Lookup.asks, Lookup.oreturn, hrq]
  have hc : ¬ (the (readReleaseQNonEmptyAndReady s) = true) := by
    rw [e]; simp [the]
  show NonDet.WhileResults _ _ () s x ↔ x = ((), s)
  constructor
  · intro hw
    cases hw with
    | done _ => rfl
    | step hc' _ _ => exact absurd hc' hc
  · rintro rfl; exact NonDet.WhileResults.done hc

theorem cey_tsa {s : State Z} {thr : ObjRef} {T : Tcb} (hk : s.kheap thr = some (.tcb T))
    (act : ObjRef → List ObjRef → List ObjRef) :
    Outs (tcbSchedAction act thr : SMonad Z Unit) s
      {((), {s with readyQueues := fun d' p =>
        if d' = T.tcbDomain ∧ p = T.tcbPriority then act thr (s.readyQueues T.tcbDomain T.tcbPriority) else s.readyQueues d' p})} := by
  unfold tcbSchedAction
  refine Outs.bind1 (cefc_threadGet hk _) ?_
  refine Outs.bind1 (cefc_threadGet hk _) ?_
  unfold getTcbQueue setTcbQueue
  refine Outs.bind1 (m := ((NonDet.gets fun s : State Z => s.readyQueues) >>= fun queues => pure (queues T.tcbDomain T.tcbPriority)))
    (a := s.readyQueues T.tcbDomain T.tcbPriority) (s' := s) ?_ ?_
  · exact Outs.bind1 (Outs.gets' _ _) (Outs.pure' _ _)
  · exact Outs.bind1 (Outs.pure' _ _) (Outs.modify' _ _)

/-- The queue after the select dequeues the root thread again. -/
def ceyR (t : State Z) : Domain → Priority → ReadyQueue :=
  fun d' p => if d' = ceyD ∧ p = ceyP then tcbSchedDequeue (specPtr (bwv RTb)) ((ceyB t).readyQueues ceyD ceyP) else (ceyB t).readyQueues d' p

theorem cey_selAct {t : State Z} (P : CeyPre sl t) (limit : Nat) :
    Outs (fl4SelectAction limit : SMonad Z Unit) (ceyB t)
      {((), {{ceyB t with readyQueues := ceyR t} with curThread := specPtr (bwv RTb)})} := by
  have hk : (ceyB t).kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy)) := P.tcb
  have hsch : schedulable (specPtr (bwv RTb)) (ceyB t) = true :=
    cey_sched hk P.sc (by simp [scActive, activeSc, rootScA]) P.rq
  have hq1 : (ceyB t).readyQueues ceyD ceyP = [specPtr (bwv RTb)] := by simp [ceyB, ceyQ]
  have hct : (ceyB t).curThread = specPtr (bwv RTb) := P.ct
  have hact : (ceyB t).schedulerAction = .chooseNewThread := rfl
  unfold fl4SelectAction
  refine Outs.bind1 (m := NonDet.get) (a := ceyB t) (s' := ceyB t) (fun _ => Iff.rfl) ?_
  unfold NonDet.when
  rw [if_pos (by simp [ceyB])]
  dsimp only
  rw [hct, hact]
  rw [if_pos hsch]
  have hE : Outs (tcbSchedAction tcbSchedEnqueue (specPtr (bwv RTb)) : SMonad Z Unit) (ceyB t) {((), ceyB t)} := by
    refine Outs.congr' (cey_tsa hk _) ?_
    have hF : (fun d' p => if d' = (witTcbA WitMsg.copy).tcbDomain ∧ p = (witTcbA WitMsg.copy).tcbPriority then
        tcbSchedEnqueue (specPtr (bwv RTb)) ((ceyB t).readyQueues (witTcbA WitMsg.copy).tcbDomain (witTcbA WitMsg.copy).tcbPriority)
        else (ceyB t).readyQueues d' p) = (ceyB t).readyQueues := by
      funext d' p
      by_cases h : d' = ceyD ∧ p = ceyP
      · simp only [if_pos h]
        obtain ⟨rfl, rfl⟩ := h
        simp [hq1, tcbSchedEnqueue]
      · simp only [if_neg h]
    rw [hF]
  refine Outs.bind1 hE ?_
  dsimp only
  unfold fl4ChooseNewThread
  refine Outs.bind1 (m := NonDet.gets fun s : State Z => s.domainTime) (a := t.domainTime) (s' := ceyB t) (Outs.gets' _ _) ?_
  unfold NonDet.when
  rw [if_neg P.hdt]
  refine Outs.bind1 (Outs.pure' _ _) ?_
  unfold fl4ChooseThread
  refine Outs.bind1 (m := NonDet.get) (a := ceyB t) (s' := ceyB t) (fun _ => Iff.rfl) ?_
  dsimp only
  have hS : {prio | (ceyB t).readyQueues (ceyB t).curDomain prio ≠ []} = {ceyP} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hp
      apply h
      simp [ceyB, ceyQ, P.hd, hp, P.hq]
    · rintro rfl
      simp [ceyB, ceyQ, P.hd]
  have hnot : ¬ ∀ prio, (ceyB t).readyQueues (ceyB t).curDomain prio = [] := by
    intro h
    have := h ceyP
    simp [ceyB, ceyQ, P.hd] at this
  rw [if_neg hnot]
  have hmx : the (maxNonEmptyQueue ((ceyB t).readyQueues (ceyB t).curDomain)).head? = specPtr (bwv RTb) := by
    unfold maxNonEmptyQueue
    have hm : setMax {prio | (ceyB t).readyQueues (ceyB t).curDomain prio ≠ []} = ceyP := by
      have := setMax_mem {prio | (ceyB t).readyQueues (ceyB t).curDomain prio ≠ []} (by rw [hS]; exact ⟨ceyP, rfl⟩)
      rw [hS] at this
      rw [hS]
      exact Set.mem_singleton_iff.1 this
    rw [hm]
    simp [ceyB, ceyQ, P.hd, Fl4SpecA64.the]
  rw [hmx]
  unfold fl4SwitchToThread
  refine Outs.bind1 (cey_tsa hk _) ?_
  exact Outs.modify' _ _

theorem cey_state_eq (t : State Z) (hR : ceyR t = t.readyQueues) (hct : t.curThread = specPtr (bwv RTb))
    (hact : t.schedulerAction = .resumeCurThread) (hrt : t.reprogramTimer = true) :
    {{{ceyB t with readyQueues := ceyR t} with curThread := specPtr (bwv RTb)} with schedulerAction := .resumeCurThread} = t := by
  rw [hR]
  unfold ceyB
  rcases t with ⟨a, e⟩
  rcases a with ⟨⟩
  simp_all

theorem cey_select {t : State Z} (P : CeyPre sl t) (limit : Nat) :
    Outs (fl4SelectThread limit : SMonad Z Unit) (ceyB t) {((), t)} := by
  unfold fl4SelectThread
  refine Outs.bind1 (cey_selAct P limit) ?_
  refine Outs.congr' (Outs.modify' _ _) ?_
  have hR : ceyR t = t.readyQueues := by
    funext d' p
    by_cases h : d' = ceyD ∧ p = ceyP
    · simp only [ceyR, if_pos h]
      obtain ⟨rfl, rfl⟩ := h
      simp [ceyB, ceyQ, tcbSchedDequeue, P.hq]
    · simp only [ceyR, if_neg h]
      simp [ceyB, ceyQ, h]
  show {((), _)} = _
  rw [cey_state_eq t hR P.ct P.act P.rt]

theorem cey_finish {t : State Z} (P : CeyPre sl t) (hnd : numDomains = 1) (limit : Nat) (timer : State Z → Fl4TimerView) :
    Outs (fl4Finish limit timer : SMonad Z Unit) (ceyB t) (FinOut timer sl t) := by
  unfold fl4Finish fl4Schedule
  have hs : Outs (fl4Awaken >>= fun _ => awaken >>= fun _ => checkDomainTime >>= fun _ => fl4SelectThread limit >>= fun _ =>
      fl4ScAndTimer timer : SMonad Z Unit) (ceyB t) (FinOut timer sl t) :=
    Outs.bind1 (cey_awaken1 (s := ceyB t) rfl P.nb) (Outs.bind1 (cey_awaken2 (s := ceyB t) P.rq) (Outs.bind1 (outs_checkDomainTime hnd)
      (Outs.bind1 (cey_select P limit) (outs_fl4ScAndTimer P.toFinPreI hnd timer))))
  have := Outs.bind' hs (f := fun _ => fl4FinishAfterSchedule) (T := fun _ s' => {((), s')}) (fun a s' hS => by
    obtain ⟨x, hx, hy⟩ := hS
    have hy' : s' = {x.2 with reprogramTimer := false} := (Prod.mk.inj hy).2
    subst hy'
    have hc : x.2.curThread = specPtr (bwv RTb) ∧ x.2.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy)) := by
      rcases hx with ⟨-, rfl⟩ | ⟨-, ms', -, rfl⟩ <;> exact ⟨P.ct, P.tcb⟩
    exact outs_finishAfter hc.1 hc.2)
  refine Outs.congr' this ?_
  ext y; constructor
  · rintro ⟨a, s', ⟨x, hx, hxs⟩, hy⟩
    have e1 : s' = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxs).2
    have e2 : y = ((), s') := Set.mem_singleton_iff.1 hy
    exact ⟨x, hx, by rw [e2, e1]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(), {x.2 with reprogramTimer := false}, ⟨x, hx, rfl⟩, rfl⟩

/-! ### The entry body -/

/-- **The spec's `SysYield` entry body at any extension** (at `Z = Unit` it is `kOpA (.syscall _ rep .sysYield)`). -/
def ceyOp (rep : Bool) : SMonad Z Unit := do
  let ct ← NonDet.gets fun k : State Z => k.curThread
  fl4SyscallFaultIP ct
  let _ ← ExceptT.run <| NonDetE.handleE (fl4HandleEvent rep (.syscallEvent .sysYield))
    (fun _ => withoutPreemption fl4PreemptionPathIrq)
  pure ()

theorem cey_pre (O : OpaqueWA) {m : U64} {s : State Z} (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) :
    CeyPre sl (tsS s) := by
  have e : ∀ {α : Type} (f : AbstractState → α), f s.toAbstractState = f (witSA wNow m sl uw).toAbstractState :=
    fun f => congrArg f hW
  have hP := cere_finPre (sl := sl) (uw := uw) hW
  refine { toFinPreI := hP, hq := ?_, hd := ?_, hT := ?_, hdt := ?_ }
  · intro d p
    have h1 := e AbstractState.readyQueues
    show s.readyQueues d p = []
    rw [h1]; rfl
  · show s.curDomain = ceyD
    rw [e AbstractState.curDomain]; rfl
  · simp only [tsS, fl4TimestampState]
    rw [congrArg AbstractState.machineState hW]; rfl
  · have hdt : (tsS s).domainTime = s.domainTime := by simp [tsS, fl4TimestampState, O.nd]
    rw [hdt, e AbstractState.domainTime]
    show (72057594037927935#64 : Word64) ≠ 0
    decide

theorem cey_run_liftBind {ε α β : Type} (b : SMonad Z α) (f : α → NonDetE (State Z) ε β) {s s' : State Z} {a : α}
    (hb : Outs b s {(a, s')}) {S : Set (Except ε β × State Z)} (hf : Outs (ExceptT.run (f a)) s' S) :
    Outs (ExceptT.run (NonDetE.liftE b >>= f)) s S := by
  have h1 : Outs (ExceptT.run (NonDetE.liftE b : NonDetE (State Z) ε α)) s {(.ok a, s')} := by
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact Outs.bind1 hb (Outs.pure' _ _)
  rw [ExceptT.run_bind]
  exact Outs.bind1 h1 hf

/-- **The `SysYield` entry body at the pair's states**: one outcome, `ceyB (tsS s)`. -/
theorem cey_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (rep : Bool) :
    Outs (ceyOp rep : SMonad Z Unit) s {((), ceyB (tsS s))} := by
  have hct : s.curThread = specPtr (bwv RTb) := (congrArg AbstractState.curThread hW).trans rfl
  have hk : s.kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA WitMsg.copy)) := by
    have := congrArg AbstractState.kheap hW
    rw [show s.kheap = (witSA wNow m sl uw).kheap from this]
    show Function.update _ _ _ _ = _
    exact Function.update_self ..
  have P := cey_pre (uw := uw) O hW
  unfold ceyOp
  refine Outs.bind1 (Outs.gets' _ s) ?_
  refine Outs.bind1 (cefc_ip_id (t := s.curThread) (by rw [hct]; exact hk)) ?_
  refine Outs.bind1 (a := Except.ok ()) (s' := ceyB (tsS s)) ?_ (Outs.pure' _ _)
  have hrun : Outs (ExceptT.run (fl4HandleEvent rep (.syscallEvent .sysYield) : PMonad Z Unit)) s {(.ok (), ceyB (tsS s))} := by
    unfold fl4HandleEvent
    dsimp only
    refine cey_run_liftBind _ _ (cefc_ok O hsl hW) ?_
    unfold NonDetE.whenE
    rw [if_pos rfl]
    show Outs (ExceptT.run (NonDetE.liftE handleYield : NonDetE (State Z) _ Unit)) _ _
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    exact Outs.bind1 (cey_yield hsl P) (Outs.pure' _ _)
  unfold NonDetE.handleE
  rw [ExceptT.run_mk]
  refine Outs.bind1 hrun ?_
  exact Outs.pure' _ _

/-- **The outcomes of the whole `SysYield` entry** (body, then the finish) are exactly `FinOut` at the timestamped state. -/
theorem cey_outs (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (rep : Bool) (limit : Nat) (timer : State Z → Fl4TimerView) :
    Outs (ceyOp rep >>= fun _ => fl4Finish limit timer : SMonad Z Unit) s (FinOut timer sl (tsS s)) :=
  Outs.bind1 (cey_body O hsl hW rep) (cey_finish (cey_pre (uw := uw) O hW) O.nd limit timer)

end

/-! ### The two-run relation of the entry -/

section
variable {L : Type} {r mt mt' sl : U64} {uw : U64 → U64} {a a' : WA} {number : I64} {rep : Bool}

/-- The timer view of the yield run from `witS … m`. -/
abbrev ceyView (r m sl : U64) (uw : U64 → U64) (a : WA) (number : I64) (rep : Bool) : State Unit → Fl4TimerView :=
  gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow m sl uw) a (.syscall number rep .sysYield))

/-- The yield's spec entry at `Unit`, as P3's top states it, and its `DetExt` counterpart. -/
abbrev ceyOpU (r m sl : U64) (uw : U64 → U64) (a : WA) (number : I64) (rep : Bool) : NonDet (State Unit) Unit :=
  ceyOp (Z := Unit) rep >>= fun _ => fl4Finish kLimitA (ceyView r m sl uw a number rep)

abbrev ceyOpD (r m sl : U64) (uw : U64 → U64) (a : WA) (number : I64) (rep : Bool) : NonDet (State DetExt) Unit :=
  ceyOp (Z := DetExt) rep >>= fun _ => fl4Finish kLimitA (fun s => ceyView r m sl uw a number rep (trunc s))

theorem cey_detEmb (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) :
    DetEmb (ceyOpU r mt sl uw a number rep) (ceyOpD r mt sl uw a number rep) (witSA wNow mt sl uw) (fun _ => True) := by
  intro τ hτ _
  have eU := cey_outs (Z := Unit) (s := witSA wNow mt sl uw) (m := mt) (uw := uw) O hsl rfl rep kLimitA
    (ceyView r mt sl uw a number rep)
  have eD := cey_outs (Z := DetExt) (s := emb (witSA wNow mt sl uw)) (m := mt) (uw := uw) O hsl rfl rep kLimitA
    (fun s => ceyView r mt sl uw a number rep (trunc s))
  obtain ⟨x, hx, hxe⟩ := (eU ((), τ)).1 hτ
  have hτe : τ = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxe).2
  rcases hx with ⟨hk, hx⟩ | ⟨hk, ms', hms, hx⟩
  · refine ⟨{tsS (emb (witSA wNow mt sl uw)) with reprogramTimer := false},
      (eD _).2 ⟨((), tsS (emb (witSA wNow mt sl uw))), Or.inl ⟨hk, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl
  · refine ⟨{(({tsS (emb (witSA wNow mt sl uw)) with machineState := ms'}) : State DetExt) with reprogramTimer := false},
      (eD _).2 ⟨((), {tsS (emb (witSA wNow mt sl uw)) with machineState := ms'}), Or.inr ⟨hk, ms', hms, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl

theorem cey_hEV (aag : PASA L) (l : L) (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hRE : ReadsEquiv aag (witSA wNow mt sl uw) (witSA wNow mt' sl uw))
    (hAE : AffectsEquiv aag l (witSA wNow mt sl uw) (witSA wNow mt' sl uw)) :
    ∀ x ∈ (ceyOpD r mt sl uw a number rep (emb (witSA wNow mt sl uw))).1,
      ∀ y ∈ (ceyOpD r mt' sl uw a' number rep (emb (witSA wNow mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  have eD₁ := cey_outs (Z := DetExt) (s := emb (witSA wNow mt sl uw)) (m := mt) (uw := uw) O hsl rfl rep kLimitA
    (fun s => ceyView r mt sl uw a number rep (trunc s))
  have eD₂ := cey_outs (Z := DetExt) (s := emb (witSA wNow mt' sl uw)) (m := mt') (uw := uw) O hsl rfl rep kLimitA
    (fun s => ceyView r mt' sl uw a' number rep (trunc s))
  obtain ⟨r₁, h₁⟩ := finOut_mr ((eD₁ x).1 hx)
  obtain ⟨r₂, h₂⟩ := finOut_mr ((eD₂ y).1 hy)
  have hb : ReadsEquiv aag (tsS (emb (witSA wNow mt sl uw))) (tsS (emb (witSA wNow mt' sl uw))) := cere_reads_ts hRE.emb
  have ha : AffectsEquiv aag l (tsS (emb (witSA wNow mt sl uw))) (tsS (emb (witSA wNow mt' sl uw))) := cere_affects_ts hAE.emb
  rw [h₁, h₂]
  exact ⟨(ReadsEquiv.of_mr aag _ r₁ false).symm.trans (hb.trans (ReadsEquiv.of_mr aag _ r₂ false)),
    (AffectsEquiv.of_mr aag l _ r₁ false).symm.trans (ha.trans (AffectsEquiv.of_mr aag l _ r₂ false))⟩

/-- **The fifth closed AArch64 Rust-level two-run non-interference theorem, and the first that needs no oracle premise and no `[J]`/`[W]` on a real
syscall** (`SysYield`): P3's `wit_top_yield` at both Rust stores `witS … mt` / `witS … mt'`, with `conf2_spec` at the three-label policy `aagW` and label
`mid`, `DetEmb` (`cey_detEmb`) and `hEV` (`cey_hEV`) discharged. Named premises: [P] `OpaqueWA`, the witness clock / shape facts `hsl`, `hr`, `ha`, `ha'`.
No [J], no [W], no oracle premise. -/
theorem witPair_yield_closed (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (h : mt ≠ mt') (a a' : WA)
    (ha : WClock a (witSA wNow mt sl uw).machineState) (ha' : WClock a' (witSA wNow mt' sl uw).machineState)
    (number : I64) (rep : Bool) (hnum : number = syscallNumberA .sysYield) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.syscall number rep .sysYield)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.syscall number rep .sysYield)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ (ceyOpU r mt sl uw a number rep (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ (ceyOpU r mt' sl uw a' number rep (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := wit_top_yield O hsl hr a ha number rep hnum
  have H₂ := wit_top_yield O hsl hr a' ha' number rep hnum
  exact conf2_spec aagW Lb3.mid H₁ H₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cey_detEmb O hsl) (cey_detEmb O hsl) (cey_hEV aagW Lb3.mid O hsl hRE hAE)

end

end

end Fl4ProofsA64.P4

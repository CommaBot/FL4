/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: the budget-charging witness, part 1** (worlds and the run of `checkBudget`).
The current context is round robin with two empty refills, so `checkBudget` charges: `chargeBudget`, `endTimeslice`, `postpone` and
`rescheduleRequired` all run, and the current thread ends in the release queue. The two worlds differ only at the hidden thread `xwp_t2`.
No premises.
-/
import Fl4Proofs.P4.ConfTopBudgetX3
import Fl4Proofs.P4.ConfWitTopWorldX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

/-- The low context: round robin, active, two refills with nothing left; the head is not ready. -/
def xwb_sc : SchedContext :=
  { xww_sc xwp_t1 with scRefills := [{ rTime := -1, rAmount := 0 }, { rTime := 0, rAmount := 0 }], scRefillMax := 2, scPeriod := 0 }

def xwb_objs (b : Bool) : List (ObjRef × KernelObject) := (xwp_s1, .schedContext xwb_sc 0) :: xaw_objs 0 b

def xwb_st (b : Bool) : State DetExt :=
  { xtw_st b with kheap := fun p => (xwb_objs b).lookup p }

theorem xwb_k1 (b : Bool) : (xwb_st b).kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by
  have e : (xwp_t1 == xwp_s1) = false := by decide
  simp [xwb_st, xwb_objs, xaw_objs, List.lookup_cons, e]

theorem xwb_ks (b : Bool) : (xwb_st b).kheap xwp_s1 = some (.schedContext xwb_sc 0) := by simp [xwb_st, xwb_objs]

theorem xwb_k2 (b : Bool) : (xwb_st b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := by
  have e : (xwp_t2 == xwp_s1) = false := by decide
  have f : (xaw_objs 0 b).lookup xwp_t2 = some (.tcb (xaw_t2 0 b)) := by
    simpa [xaw_st, xww_state] using xaw_k2 0 b xwp_loD none
  show (xwb_objs b).lookup xwp_t2 = _
  simp only [xwb_objs, List.lookup_cons, e, f]

theorem xwb_minb : ¬ MIN_BUDGET ≤ (0 : Word64) := fun h => by
  have p : (0 : Word64) < MIN_BUDGET := MIN_BUDGET_pos'
  have k : ∀ m : BitVec 64, 0 < m → m ≤ 0 → False := fun m a c => by bv_omega
  exact k _ p h

/-! ### The run of `chargeBudget` on any state with this context and thread -/

structure XwbPre (σ : State DetExt) : Prop where
  csc : σ.curSc = xwp_s1
  ct : σ.curThread = xwp_t1
  isc : σ.idleSc ≠ xwp_s1
  ks : σ.kheap xwp_s1 = some (.schedContext xwb_sc 0)
  kt : σ.kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0))
  cons : σ.consumedTime = 0
  rq : σ.releaseQueue = []
  act : σ.schedulerAction = .resumeCurThread

theorem xwb_assert {α : Type} {σ : State DetExt} {f : State DetExt → Option α} {v : α} (h : f σ = some v) :
    (NonDet.getsThe f : SMonad DetExt α) σ = ({(v, σ)}, False) := by
  show (NonDet.assertOpt (f σ) : SMonad DetExt α) σ = _
  rw [h]; rfl

theorem xwb_when {σ : State DetExt} {P : Prop} [Decidable P] {m : SMonad DetExt Unit} (h : P) :
    (NonDet.when P m : SMonad DetExt Unit) σ = m σ := by unfold NonDet.when; rw [if_pos h]

theorem xwb_rr {σ : State DetExt} (h : σ.kheap xwp_s1 = some (.schedContext xwb_sc 0)) :
    (isRoundRobin xwp_s1 : SMonad DetExt Bool) σ = ({(true, σ)}, False) := by
  unfold isRoundRobin
  rw [nd_bind_one (xsc_getSc h)]; rfl

theorem xwb_head {σ : State DetExt} (h : σ.kheap xwp_s1 = some (.schedContext xwb_sc 0)) :
    (getRefillHead xwp_s1 : SMonad DetExt Refill) σ = ({({ rTime := -1, rAmount := 0 }, σ)}, False) :=
  xwb_assert (by rw [readRefillHead_eq h]; rfl)

theorem xwb_tail {σ : State DetExt} (h : σ.kheap xwp_s1 = some (.schedContext xwb_sc 0)) :
    (getRefillTail xwp_s1 : SMonad DetExt Refill) σ = ({({ rTime := 0, rAmount := 0 }, σ)}, False) :=
  xwb_assert (by rw [readRefillTail_eq h]; rfl)

/-- The refills add up to what they were: the context is unchanged by the round-robin reset and by charging nothing. -/
theorem xwb_upd {σ : State DetExt} (h : σ.kheap xwp_s1 = some (.schedContext xwb_sc 0)) {f : SchedContext → SchedContext}
    (e : f xwb_sc = xwb_sc) : (updateSchedContext xwp_s1 f : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
  rw [xsc_updSc f h, e, updK_same h]

theorem xwb_reset {σ : State DetExt} (h : σ.kheap xwp_s1 = some (.schedContext xwb_sc 0)) :
    (refillResetRr xwp_s1 : SMonad DetExt Unit) σ = ({((), σ)}, False) := by
  unfold refillResetRr updateRefillHd updateRefillTl
  rw [nd_bind_one (xwb_head h), nd_bind_one (xwb_tail h), nd_bind_one (xwb_upd h (by rfl))]
  exact xwb_upd h (by rfl)

/-- The state `chargeBudget` leaves: the thread postponed, a new choice pending, the timer to be set. -/
def xwb_out (σ : State DetExt) : State DetExt :=
  { rqMap { σ with consumedTime := 0 } xwp_loD 0 (tcbSchedDequeue xwp_t1) with
    releaseQueue := [xwp_t1], schedulerAction := .chooseNewThread, reprogramTimer := true }

theorem xwb_enq {σ : State DetExt} (h : σ.kheap xwp_s1 = some (.schedContext xwb_sc 0))
    (k : σ.kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0))) (q : σ.releaseQueue = []) :
    (tcbReleaseEnqueue xwp_t1 : SMonad DetExt Unit) σ = ({((), { σ with releaseQueue := [xwp_t1], reprogramTimer := true })}, False) := by
  have rt : readTcbReadyTime xwp_t1 σ = some (-1) := by
    have y : (xww_tcb xwp_loD xwp_n1 xwp_s1 0).tcbSchedContext = some xwp_s1 := rfl
    generalize xww_tcb xwp_loD xwp_n1 xwp_s1 0 = x at k y
    unfold readTcbReadyTime threadRead readReadyTime Lookup.oliftM
    simp [bind, ReaderT.bind, getTcb, readObject, k, y, readRefillHead_eq h, Lookup.oassert, Lookup.oreturn, the, refillHd, xwb_sc]
  have a : (readyTimesAppend xwp_t1 [] : SMonad DetExt (List ObjRef)) σ = ({([xwp_t1], σ)}, False) := by
    unfold readyTimesAppend orderedInsert
    rw [nd_bind_one (xwb_assert (f := readTcbReadyTime xwp_t1) rt),
      nd_bind_one (show (NonDet.mapM (fun t => NonDet.getsThe (readTcbReadyTime (Z := DetExt) t)) [] : SMonad DetExt (List Time)) σ
        = ({([], σ)}, False) from rfl), nd_pure_bind', nd_pure_bind']
    rfl
  unfold tcbReleaseEnqueue
  rw [nd_gets_bind, q, nd_bind_one a,
    nd_bind_one (show (setReleaseQueue [xwp_t1] : SMonad DetExt Unit) σ = ({((), { σ with releaseQueue := [xwp_t1] })}, False) from rfl),
    xwb_when (Or.inl rfl)]
  rfl

theorem xwb_endTimeslice {σ : State DetExt} (P : XwbPre σ) :
    (endTimeslice true : SMonad DetExt Unit) { σ with consumedTime := 0 } =
      ({((), { rqMap { σ with consumedTime := 0 } xwp_loD 0 (tcbSchedDequeue xwp_t1) with releaseQueue := [xwp_t1], reprogramTimer := true })}, False) := by
  generalize hρ : ({ σ with consumedTime := 0 } : State DetExt) = ρ
  have ks : ρ.kheap xwp_s1 = some (.schedContext xwb_sc 0) := by rw [← hρ]; exact P.ks
  have kt : ρ.kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by rw [← hρ]; exact P.kt
  have csc : ρ.curSc = xwp_s1 := by rw [← hρ]; exact P.csc
  have ct : ρ.curThread = xwp_t1 := by rw [← hρ]; exact P.ct
  have rq : ρ.releaseQueue = [] := by rw [← hρ]; exact P.rq
  have valid : (isValidTimeoutHandler xwp_t1 : SMonad DetExt Bool) ρ = ({(false, ρ)}, False) := by
    have c : (getCap (getTcbTimeoutHandlerPtr xwp_t1) : SMonad DetExt Cap) ρ = ({(.nullCap, ρ)}, False) := by
      unfold getTcbTimeoutHandlerPtr getCap
      dsimp only
      rw [nd_bind_one (getObject_eq kt)]
      dsimp only
      rw [nd_pure_bind']
      have m : tcbCnodeMap (xww_tcb xwp_loD xwp_n1 xwp_s1 0) (tcbCnodeIndex 4) = some .nullCap := by
        have n : tcbCnodeIndex 4 ≠ tcbCnodeIndex 5 := by decide
        unfold tcbCnodeMap
        rw [Function.update_of_ne n, Function.update_self]
        rfl
      rw [m]; rfl
    unfold isValidTimeoutHandler
    rw [nd_pure_bind', nd_bind_one c]; rfl
  have ready : (getScRefillReady xwp_s1 : SMonad DetExt Bool) ρ = ({(refillReady ρ.curTime { rTime := -1, rAmount := 0 }, ρ)}, False) :=
    xwb_assert (by
      unfold readScRefillReady
      simp [bind, ReaderT.bind, readRefillHead_eq ks, Lookup.asks, Lookup.oreturn, refillHd, xwb_sc, the])
  have suff : (getScRefillSufficient xwp_s1 0 : SMonad DetExt Bool) ρ = ({(false, ρ)}, False) :=
    xwb_assert (by
      have n : refillSufficient 0 { rTime := -1, rAmount := 0 } = false := by
        unfold refillSufficient
        exact decide_eq_false xwb_minb
      unfold readScRefillSufficient
      simp [bind, ReaderT.bind, readRefillHead_eq ks, Lookup.oreturn, refillHd, xwb_sc, the, n] <;> exact n)
  have pp : (postpone xwp_s1 : SMonad DetExt Unit) ρ =
      ({((), { rqMap ρ xwp_loD 0 (tcbSchedDequeue xwp_t1) with releaseQueue := [xwp_t1], reprogramTimer := true })}, False) := by
    have g : (getScObjRef SchedContext.scTcb xwp_s1 : SMonad DetExt (Option ObjRef)) ρ = ({(some xwp_t1, ρ)}, False) := by
      unfold getScObjRef
      rw [nd_bind_one (xsc_getSc ks)]; rfl
    have d : (tcbSchedAction tcbSchedDequeue xwp_t1 : SMonad DetExt Unit) ρ =
        ({((), rqMap ρ xwp_loD 0 (tcbSchedDequeue xwp_t1))}, False) := tcbSchedAction_eqZ tcbSchedDequeue kt
    unfold postpone
    rw [nd_bind_one g, nd_bind_one (show (NonDet.assertOpt (some xwp_t1) : SMonad DetExt ObjRef) ρ = ({(xwp_t1, ρ)}, False) from rfl),
      nd_bind_one d, nd_bind_one (xwb_enq (σ := rqMap ρ xwp_loD 0 (tcbSchedDequeue xwp_t1)) ks kt rq)]
    rfl
  have st : (getThreadState xwp_t1 : SMonad DetExt ThreadState) ρ = ({(.running, ρ)}, False) := threadGet_eq _ kt
  unfold endTimeslice
  rw [nd_gets_bind, csc, nd_bind_one (xwb_rr ks), nd_gets_bind, ct, nd_bind_one st]
  rw [if_neg (by decide : ¬ (ThreadState.running = ThreadState.runningVM)), nd_bind_one valid,
    ]
  dsimp only
  rw [if_neg (by simp), nd_bind_one ready, nd_bind_one suff, if_neg (by simp)]
  exact pp

theorem xwb_charge {σ : State DetExt} (P : XwbPre σ) :
    (chargeBudget 0 true : SMonad DetExt Unit) σ = ({((), xwb_out σ)}, False) := by
  have ne : xwp_s1 ≠ σ.idleSc := fun h => P.isc h.symm
  have body : (do
      let robin ← isRoundRobin xwp_s1
      if robin then refillResetRr xwp_s1 else refillBudgetCheck 0
      updateSchedContext xwp_s1 (fun sc => { sc with scConsumed := sc.scConsumed + 0 }) : SMonad DetExt Unit) σ
      = ({((), σ)}, False) := by
    rw [nd_bind_one (xwb_rr P.ks)]
    dsimp only
    rw [if_pos rfl, nd_bind_one (xwb_reset P.ks)]
    exact xwb_upd P.ks (by rfl)
  have sch : schedulable xwp_t1 { σ with consumedTime := 0 } = true := by
    generalize hτ : ({ σ with consumedTime := 0 } : State DetExt) = τ
    have kt : τ.kheap xwp_t1 = some (.tcb (xww_tcb xwp_loD xwp_n1 xwp_s1 0)) := by rw [← hτ]; exact P.kt
    have ks : τ.kheap xwp_s1 = some (.schedContext xwb_sc 0) := by rw [← hτ]; exact P.ks
    have rq : τ.releaseQueue = [] := by rw [← hτ]; exact P.rq
    have a : tcbsOf τ xwp_t1 = some (xww_tcb xwp_loD xwp_n1 xwp_s1 0) := by
      show optMap τ.kheap Fl4Spec.tcbOf xwp_t1 = _
      unfold optMap; rw [kt]; rfl
    have st : optMapSome (tcbsOf τ) Tcb.tcbState xwp_t1 = some .running := by
      unfold optMapSome optMap; rw [a]; rfl
    have c : optMap (optMap (tcbsOf τ) Tcb.tcbSchedContext) (scsOf τ) xwp_t1 = some xwb_sc := by
      have d : optMap (tcbsOf τ) Tcb.tcbSchedContext xwp_t1 = some xwp_s1 := by unfold optMap; rw [a]; rfl
      have e : scsOf τ xwp_s1 = some xwb_sc := by
        show optMap τ.kheap Fl4Spec.scOf xwp_s1 = _
        unfold optMap; rw [ks]; rfl
      have om : ∀ (f : ObjRef → Option ObjRef) (g : ObjRef → Option SchedContext) (x y : ObjRef), f x = some y →
          optMap f g x = g y := fun f g x y h => by unfold optMap; rw [h]
      exact (om _ _ _ _ d).trans e
    unfold schedulable
    refine decide_eq_true ⟨?_, ?_, ?_⟩
    · unfold optPred; rw [st]; rfl
    · unfold optPred; rw [c]; rfl
    · rw [rq]; exact List.not_mem_nil
  have rr : ∀ τ : State DetExt, τ.schedulerAction = .resumeCurThread →
      (rescheduleRequired : SMonad DetExt Unit) τ = ({((), { τ with schedulerAction := .chooseNewThread })}, False) := fun τ h => by
    unfold rescheduleRequired
    rw [nd_gets_bind, h]
    rfl
  unfold chargeBudget
  rw [nd_gets_bind, P.csc, nd_gets_bind]
  rw [nd_bind_one (show (NonDet.when (xwp_s1 ≠ σ.idleSc) _ : SMonad DetExt Unit) σ = ({((), σ)}, False) from
    (xwb_when ne).trans body)]
  rw [nd_bind_one (show (NonDet.modify fun s : State DetExt => { s with consumedTime := 0 } : SMonad DetExt Unit) σ
    = ({((), { σ with consumedTime := 0 })}, False) from rfl), nd_gets_bind, nd_gets_bind,
    show schedulable ({ σ with consumedTime := 0 } : State DetExt).curThread { σ with consumedTime := 0 } = true by
      show schedulable σ.curThread _ = true
      rw [P.ct]; exact sch,
    xwb_when rfl, nd_bind_one (xwb_endTimeslice P), nd_bind_one (rr _ (by exact P.act))]
  rfl

theorem xwb_checkBudget {σ : State DetExt} (P : XwbPre σ) :
    (checkBudget : SMonad DetExt Bool) σ = ({(false, xwb_out σ)}, False) := by
  have suff : (getScRefillSufficient xwp_s1 0 : SMonad DetExt Bool) σ = ({(false, σ)}, False) :=
    xwb_assert (by
      have n : refillSufficient 0 { rTime := -1, rAmount := 0 } = false := by
        unfold refillSufficient
        exact decide_eq_false xwb_minb
      unfold readScRefillSufficient
      simp [bind, ReaderT.bind, readRefillHead_eq P.ks, Lookup.oreturn, refillHd, xwb_sc, the, n] <;> exact n)
  unfold checkBudget
  rw [nd_gets_bind, P.csc, nd_gets_bind, P.cons, nd_bind_one suff, if_neg (by simp), nd_gets_bind, P.cons,
    nd_bind_one (xwb_charge P)]
  rfl

end

end Fl4Proofs.P4

/-
P4 (DESIGN.md §9), confidentiality **C9-SC W4, `ConfWitScPostpone`**: a concrete witness of `invokeSchedControl_rr` on the `postpone` path.

`wpS o` is `yS false o` (`ConfWitInvSc`) with the head refill of the context `9` (bound to the runnable thread `2`, not current) moved to time `20`, past the clock `10`. Thread `1` configures `9` with
`budget = MIN_BUDGET < period = maxTime`: `refillUpdate` keeps the future head, so `schedContextResume` postpones `2` (dequeue, release-queue insert, reprogram the timer), and `possibleSwitchTo 2` does nothing.
The runs differ only in the hidden notification `3`. `PolicyWfNI`, `PasRefined`, `CfgPre`, `TailPre`. Not covered: insertion into a non-empty release queue. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitScCtl2
import Fl4ProofsA64.P4.AcScInv

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

def wpF : List Refill := [{ rTime := 20, rAmount := MIN_BUDGET }]
def wpC : SchedContext := scRefillsUpdate (fun _ => wpF) (y9 false)
def wpS (o : Notification) : State DetExt := updK (yS false o) 9 (.schedContext wpC 0)
/-- The context `9` after `refillUpdate`. -/
def wpC' : SchedContext := { wpC with scRefillMax := 2, scPeriod := maxTime, scBudget := MIN_BUDGET }
def wpQ (o : Notification) : State DetExt := rqMap (relDeq (wpS o) 2 (wpS o).reprogramTimer) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)
def wpM (o : Notification) : State DetExt := updK (wpQ o) 9 (.schedContext wpC' 0)
/-- After `postpone`. -/
def wpP (o : Notification) : State DetExt :=
  { rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2) with releaseQueue := [2], reprogramTimer := true }

theorem wpS_k (o : Notification) {p : ObjRef} (h : p ≠ 9) : (wpS o).kheap p = (yS false o).kheap p := by
  rw [wpS, updK_kheap, Function.update_of_ne h]
theorem wpS_k9 (o : Notification) : (wpS o).kheap 9 = some (.schedContext wpC 0) := by simp [wpS, updK_kheap]
theorem wp_k (o : Notification) {p : ObjRef} (h : p ≠ 9) : (wpM o).kheap p = (yS false o).kheap p := by
  rw [wpM, updK_kheap, Function.update_of_ne h]; exact wpS_k o h
theorem wp_k9 (o : Notification) : (wpM o).kheap 9 = some (.schedContext wpC' 0) := by simp [wpM, updK_kheap]
theorem wp_k2 (o : Notification) : (wpM o).kheap 2 = some (.tcb y2) := (wp_k o (by decide)).trans (yS_k2 false o)
theorem wp_nsw (o : Notification) : NoSwitch (wpM o) := fun q h => by
  have e : (wpM o).schedulerAction = .resumeCurThread := rfl
  rw [e] at h; cases h

theorem wp_pre (o : Notification) : (do cfgPre 9 wpC; cfgRefill 9 wpC MIN_BUDGET maxTime 2 : SMonad DetExt Unit) (wpS o) = ({((), wpM o)}, False) := by
  have k2 : (wpS o).kheap 2 = some (.tcb y2) := (wpS_k o (by decide)).trans (yS_k2 false o)
  have h1 : cfgPre 9 wpC (wpS o) = ({((), wpQ o)}, False) := by
    unfold cfgPre NonDet.when
    rw [if_pos (show wpC.scTcb ≠ none by simp [wpC, scRefillsUpdate, y9]), nd_bind_one (show NonDet.assertOpt wpC.scTcb (wpS o) = ({(2, wpS o)}, False) from rfl),
      nd_bind_one (tcbReleaseRemove_eq _ 2), if_neg (show ¬ ((wpS o).releaseQueue ≠ [] ∧ the (wpS o).releaseQueue.head? = 2) from fun h => h.1 rfl),
      nd_bind_one (tcbSchedAction_eq _ (show (relDeq (wpS o) 2 (wpS o).reprogramTimer).kheap 2 = some (.tcb y2) from k2)), nd_gets_bind]
    exact (congrFun (if_neg (show ¬ (wpQ o).curSc = 9 by show (7 : ObjRef) ≠ 9; decide)) _).trans rfl
  rw [nd_bind_one h1]
  have q9 : (wpQ o).kheap 9 = some (.schedContext wpC 0) := wpS_k9 o
  have q2 : (wpQ o).kheap 2 = some (.tcb y2) := k2
  rw [cfgRefill_eq (run := true) q9 (fun tp e => by obtain rfl : (2 : ObjRef) = tp := Option.some.inj e; exact ⟨_, q2, rfl⟩)]
  have u : cfgSc wpC (wpQ o).curTime wpC true MIN_BUDGET maxTime 2 = wpC' := by
    have hd : hdF wpC (wpQ o).curTime = { rTime := 20, rAmount := MIN_BUDGET } := by
      have t : (wpQ o).curTime = 10 := rfl
      unfold hdF
      rw [t, if_neg (show ¬ refillReady 10 (refillHd wpC) = true by
        show ¬ decide ((20 : Time) + 0 ≤ 10) = true; decide)]
      rfl
    unfold cfgSc updRF
    rw [if_neg cc_ne, if_pos (show scActive wpC = true ∧ wpC.scTcb ≠ none from ⟨by unfold scActive wpC; decide, by simp [wpC, scRefillsUpdate, y9]⟩), if_pos rfl,
      hd, if_pos (show MIN_BUDGET ≤ MIN_BUDGET from BitVec.le_refl _)]
    unfold tailF
    rw [if_neg (show (maxTime : Ticks) ≠ 0 by simp [maxTime])]
    rfl
  rw [u]; rfl

theorem wp_resume (o : Notification) : schedContextResume (Z := DetExt) 9 (wpM o) = ({((), wpP o)}, False) := by
  have hne : wpC'.scRefills ≠ [] := by simp [wpC', wpC, scRefillsUpdate, wpF]
  have hS : schedulable 2 (wpM o) = true := by
    unfold schedulable; refine decide_eq_true ?_
    simp only [optPred, optMapSome, optMap, tcbsOf, tcbsOfKh, scsOf, scsOfKh, Fl4SpecA64.tcbOf, Fl4SpecA64.scOf]
    rw [wp_k2]; dsimp only; rw [show y2.tcbSchedContext = some 9 from rfl]; dsimp only; rw [wp_k9]; dsimp only
    exact ⟨rfl, by unfold scActive wpC'; decide, show (2 : ObjRef) ∉ ([] : List ObjRef) from List.not_mem_nil⟩
  have rt : readTcbReadyTime (Z := DetExt) 2 (rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)) = some 20 := by
    have k2 : (rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)).kheap 2 = some (.tcb y2) := wp_k2 o
    have k9 : (rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)).kheap 9 = some (.schedContext wpC' 0) := wp_k9 o
    have tr : threadRead (Z := DetExt) Tcb.tcbSchedContext 2 (rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)) = some (some 9) := by
      unfold threadRead Lookup.oliftM
      simp [Bind.bind, ReaderT.bind, Option.bind, getTcb_eq.mpr k2, Lookup.oreturn] <;> rfl
    have rr : readReadyTime (Z := DetExt) 9 (rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)) = some 20 := by
      unfold readReadyTime
      simp [Bind.bind, ReaderT.bind, Option.bind, readRefillHead_eq k9, hne, Lookup.oreturn] <;> rfl
    unfold readTcbReadyTime
    simp only [Bind.bind, ReaderT.bind]
    rw [tr]
    simp [Option.bind, Lookup.oassert, Lookup.oreturn, the] <;> exact rr
  have enq : tcbReleaseEnqueue (Z := DetExt) 2 (rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)) =
      ({((), wpP o)}, False) := by
    have app : readyTimesAppend (Z := DetExt) 2 [] (rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)) =
        ({([2], rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2))}, False) := by
      unfold readyTimesAppend orderedInsert
      rw [nd_bind_one (show NonDet.getsThe (readTcbReadyTime (Z := DetExt) 2) _ = ({(20, _)}, False) by unfold NonDet.getsThe; rw [rt]; rfl)]
      refine (nd_bind_one (show NonDet.mapM _ ([] : List ObjRef) _ = ({([], _)}, False) from rfl) _).trans ?_
      rw [nd_pure_bind', nd_pure_bind']; rfl
    unfold tcbReleaseEnqueue
    rw [nd_gets_bind]
    refine (nd_bind_one app _).trans ?_
    refine (nd_bind_one (show setReleaseQueue (Z := DetExt) [2] _ = ({((), { rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2) with releaseQueue := [2] })}, False) from rfl) _).trans ?_
    unfold NonDet.when
    rw [if_pos (Or.inl (show (rqMap (wpM o) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)).releaseQueue = [] from rfl))]
    rfl
  unfold schedContextResume
  rw [nd_bind_one (getSchedContext_eq' (wp_k9 o)), nd_bind_one (show NonDet.assertOpt wpC'.scTcb (wpM o) = ({(2, wpM o)}, False) from rfl), nd_gets_bind]
  unfold NonDet.when
  rw [if_pos hS, nd_bind_one (threadGet_eq _ (wp_k2 o)), nd_bind_one (getScRefillReady_eqD (wp_k9 o) hne), nd_bind_one (getScRefillSufficient_eqD (wp_k9 o) hne 0),
    if_pos (show runnable y2.tcbState = true ∧ scActive wpC' = true ∧ ¬ (refillReady (wpM o).curTime (refillHd wpC') = true ∧ refillSufficient 0 (refillHd wpC') = true) from
      ⟨rfl, by unfold scActive wpC'; decide, fun h => absurd h.1 (show ¬ decide ((20 : Time) + 0 ≤ 10) = true by decide)⟩),
    nd_bind_one (threadGet_eq _ (wp_k2 o)), nd_bind_one (threadGet_eq _ (wp_k2 o)),
    nd_bind_one (show getTcbQueue (Z := DetExt) y2.tcbDomain y2.tcbPriority (wpM o) = ({((wpM o).readyQueues y2.tcbDomain y2.tcbPriority, wpM o)}, False) by
      unfold getTcbQueue; rw [nd_gets_bind]; rfl),
    nd_bind_one (show NonDet.assert (¬ (2 : ObjRef) ∈ (wpM o).readyQueues y2.tcbDomain y2.tcbPriority) (wpM o) = ({((), wpM o)}, False) by
      have e : (wpM o).readyQueues y2.tcbDomain y2.tcbPriority = [] := by simp [wpM, wpQ, rqMap, rqUpd_eq, updK, relDeq, wpS, yS, yB, s0, tcbSchedDequeue]
      rw [e]; simp [NonDet.assert])]
  unfold postpone getScObjRef
  rw [nd_bind_one (show (getSchedContext (Z := DetExt) 9 >>= fun sc => pure sc.scTcb) (wpM o) = ({(some 2, wpM o)}, False) by
      rw [nd_bind_one (getSchedContext_eq' (wp_k9 o))]; rfl),
    nd_bind_one (show NonDet.assertOpt (some (2 : ObjRef)) (wpM o) = ({(2, wpM o)}, False) from rfl), nd_bind_one (tcbSchedAction_eq _ (wp_k2 o)),
    nd_bind_one enq]
  rfl

theorem wp_tailPre (o : Notification) : TailPre wAagS ExL.lo 9 wpC (wpM o) := by
  have lo2 : (2 : ObjRef) = 1 ∨ (2 : ObjRef) = 2 ∨ (2 : ObjRef) = 7 ∨ (2 : ObjRef) = 9 := Or.inr (Or.inl rfl)
  have lo9 : (9 : ObjRef) = 1 ∨ (9 : ObjRef) = 2 ∨ (9 : ObjRef) = 7 ∨ (9 : ObjRef) = 9 := Or.inr (Or.inr (Or.inr rfl))
  refine ⟨fun tp e => ?_, ?_, fun y sc h => ?_, fun q h => absurd h (wp_nsw o q), fun q _ _ h => absurd h (wp_nsw o q)⟩
  · obtain rfl : (2 : ObjRef) = tp := Option.some.inj e
    refine ⟨fun c n h => ?_, y_read lo2, y2, wp_k2 o, fun q e => (Option.some.inj e : (9 : ObjRef) = q) ▸ y_read lo9⟩
    rw [wp_k9] at h; cases h; rfl
  · have e : (wpM o).releaseQueue = [] := rfl
    unfold RelSorted; rw [e]; exact List.Pairwise.nil
  · unfold threadRead Lookup.oliftM at h
    have h' : (getTcb y (wpM o)).bind (fun a => some a.tcbSchedContext) = some (some sc) := h
    obtain ⟨x, hx, ex⟩ := Option.bind_eq_some_iff.1 h'
    have hk := getTcb_kheapZ hx
    have ne : y ≠ 9 := fun e => by rw [e, wp_k9] at hk; cases hk
    rw [wp_k o ne] at hk
    have pair : (y = 1 ∨ y = 2 ∨ y = 7 ∨ y = 9) ∧ (sc = 1 ∨ sc = 2 ∨ sc = 7 ∨ sc = 9) := by
      rcases y_tcb hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : (7 : ObjRef) = sc := Option.some.inj (Option.some.inj ex)
        exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · obtain rfl : (9 : ObjRef) = sc := Option.some.inj (Option.some.inj ex)
        exact ⟨lo2, lo9⟩
    refine ⟨fun _ => y_read pair.2, fun ha => ?_⟩
    unfold PAS.canAffect at ha ⊢
    rwa [show wAagS.objAbs sc = wAagS.objAbs y by rw [y_lo pair.2, y_lo pair.1]]

/-- The call has an outcome with `2` in the release queue that keeps the hidden notification. -/
theorem wp_run (o : Notification) : ∃ x : Unit × State DetExt,
    x ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 9 MIN_BUDGET maxTime 2 5 0) : SMonad DetExt Unit) (wpS o)).1 ∧
    x.2.releaseQueue = [2] ∧ x.2.reprogramTimer = true ∧ x.2.kheap 3 = some (.notification o) := by
  have p2 : (wpP o).kheap 2 = some (.tcb y2) := wp_k2 o
  have p9 : (wpP o).kheap 9 = some (.schedContext wpC' 0) := wp_k9 o
  have sw : possibleSwitchTo (Z := DetExt) 2 (wpP o) = ({((), wpP o)}, False) := by
    unfold possibleSwitchTo
    rw [nd_bind_one (getTcbObjRef_eq p2), nd_gets_bind]
    unfold NonDet.when
    rw [if_neg (fun h => h.2 (show inReleaseQueue 2 (wpP o) = true from decide_eq_true (show (2 : ObjRef) ∈ [(2 : ObjRef)] from List.mem_singleton_self _)))]
    rfl
  have blk : (do schedContextResume 9
                 let tcbPtr ← NonDet.assertOpt wpC.scTcb
                 let st ← getThreadState tcbPtr
                 let ct ← NonDet.gets fun s : State DetExt => s.curThread
                 if tcbPtr = ct then rescheduleRequired else NonDet.when (runnable st) <| possibleSwitchTo tcbPtr : SMonad DetExt Unit) (wpM o) =
      ({((), wpP o)}, False) := by
    unfold getThreadState
    rw [nd_bind_one (wp_resume o), nd_bind_one (show NonDet.assertOpt wpC.scTcb (wpP o) = ({(2, wpP o)}, False) from rfl), nd_bind_one (threadGet_eq _ p2), nd_gets_bind,
      if_neg (show ¬ (2 : ObjRef) = (wpP o).curThread by show (2 : ObjRef) ≠ 1; decide)]
    unfold NonDet.when
    rw [if_pos (show runnable y2.tcbState = true from rfl)]
    exact sw
  have whole : cfgTail 9 wpC 5 0 (wpM o) = ({((), updK (wpP o) 9 (.schedContext (scSporadicUpdate (fun _ => testBit (0 : Data) scSporadicFlag)
      (scBadgeUpdate (fun _ => 5) wpC')) 0))}, False) := by
    unfold cfgTail NonDet.when
    rw [if_pos (show wpC.scTcb ≠ none by simp [wpC, scRefillsUpdate, y9])]
    refine (nd_bind_one blk _).trans ?_
    refine (nd_bind_one (updateSchedContext_eq _ p9) _).trans ?_
    exact upd_sc (wpP o) 9 (scBadgeUpdate (fun _ => 5) wpC') 0 (scSporadicUpdate fun _ => testBit (0 : Data) scSporadicFlag)
  refine ⟨((), updK (wpP o) 9 (.schedContext (scSporadicUpdate (fun _ => testBit (0 : Data) scSporadicFlag) (scBadgeUpdate (fun _ => 5) wpC')) 0)), ?_, rfl, rfl, ?_⟩
  · rw [cfg_split, nd_bind_one (getSchedContext_eq' (wpS_k9 o)), nd_bind_one (wp_pre o), whole]; exact Set.mem_singleton _
  · rw [updK_kheap, Function.update_of_ne (by decide), show (wpP o).kheap = (wpM o).kheap from rfl, wp_k o (by decide)]; simp [yS, updK_kheap]

theorem wp_refined (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (wpS o) := by
  have mem : ((), wpS o) ∈ ((setScObjRef scRefillsUpdate 9 wpF : SMonad DetExt Unit) (yS false o)).1 := by
    rw [show setScObjRef (Z := DetExt) scRefillsUpdate 9 wpF (yS false o) = ({((), wpS o)}, False) from updateSchedContext_eq _ (yS_k9 false o)]
    exact Set.mem_singleton _
  exact (setSc_link_step (y_refined false o ho) (y_lo (Or.inr (Or.inr (Or.inr rfl)))) (fun _ _ h => Or.inl h) mem).2

/-- **`invokeSchedControl_rr` on the `postpone` path, witnessed.** -/
theorem invokeSchedControl_witness3 (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (wpS o) ∧ PasRefined wAagS (wpS o') ∧ wpS o ≠ wpS o' ∧ CfgPre wAagS 9 (wpS o) ∧ CfgPre wAagS 9 (wpS o') ∧
    ∃ x y : Unit × State DetExt,
      x ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 9 MIN_BUDGET maxTime 2 5 0) : SMonad DetExt Unit) (wpS o)).1 ∧
      y ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 9 MIN_BUDGET maxTime 2 5 0) : SMonad DetExt Unit) (wpS o')).1 ∧
      x.2.releaseQueue = [2] ∧ x.2.reprogramTimer = true ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have h9 : wAagS.canRead 9 := y_read (Or.inr (Or.inr (Or.inr rfl)))
  have P := write2_equiv (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 9 (NonArch.schedContext wpC 0) (NonArch.schedContext wpC 0) fun _ => rfl
  have cp : ∀ o, CfgPre wAagS 9 (wpS o) := fun o => ⟨wpC, 0, wpS_k9 o, fun tp e => by
    obtain rfl : (2 : ObjRef) = tp := Option.some.inj e
    exact ⟨y_read (Or.inr (Or.inl rfl)), y2, (wpS_k o (by decide)).trans (yS_k2 false o)⟩⟩
  have tp : ∀ o sc n, (wpS o).kheap 9 = some (.schedContext sc n) →
      ∀ z ∈ ((do cfgPre 9 sc; cfgRefill 9 sc MIN_BUDGET maxTime 2 : SMonad DetExt Unit) (wpS o)).1, TailPre wAagS ExL.lo 9 sc z.2 := fun o sc n h z hz => by
    rw [wpS_k9] at h; cases h
    rw [wp_pre] at hz; obtain rfl := Set.mem_singleton_iff.mp hz
    exact wp_tailPre o
  have k3 : ∀ o, (wpS o).kheap 3 = some (.notification o) := fun o => by rw [wpS_k o (by decide)]; simp [yS, updK_kheap]
  obtain ⟨x, hx, qx, tx, kx⟩ := wp_run o
  obtain ⟨y, hy, -, -, ky⟩ := wp_run o'
  have r := invokeSchedControl_rr wAagS ExL.lo P.1 P.2 h9 (cp o) MIN_BUDGET maxTime 2 5 0 (tp o) (tp o') hx hy
  refine ⟨wAagS_wfNI, wp_refined o ho, wp_refined o' ho', fun h => hne ?_, cp o, cp o', x, y, hx, hy, qx, tx, r.1, r.2, fun h => hne ?_⟩
  · have e := k3 o; rw [h, k3] at e; cases e; rfl
  · rw [h, ky] at kx; cases kx; rfl


end
end Fl4ProofsA64.P4

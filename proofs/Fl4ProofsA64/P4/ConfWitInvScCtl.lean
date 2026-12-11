/-
P4 (DESIGN.md §9), confidentiality **C7-A1, `ConfWitInvScCtl`**: a concrete witness of `invokeSchedControl_rr`.

On the pair `yS false o` / `yS false o'` (`ConfWitInvSc`; the runs differ only in the hidden notification `3`), thread `1` configures the context `9` of the other thread `2` with
`budget = period = MIN_BUDGET`. The prefix removes and dequeues `2` (both queues empty; `9` is not current, so no `commitTime`), `refillNew` runs, `schedContextResume` finds the head ready,
`possibleSwitchTo 2` runs, then the badge and sporadic writes. Not covered: `commitTime`, `refillUpdate`, `postpone`, `rescheduleRequired`. `CfgPre` and `TailPre` hold. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitInvSc
import Fl4ProofsA64.P4.ConfInvScCtl2

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section
/-- The context `9` after `refillNew`. -/
def c9 : SchedContext := newF (y9 false) 10 MIN_REFILLS MIN_BUDGET 0
/-- The state after the prefix: release removal and dequeue of `2`. -/
def wQ (o : Notification) : State DetExt :=
  rqMap (relDeq (yS false o) 2 (yS false o).reprogramTimer) y2.tcbDomain y2.tcbPriority (tcbSchedDequeue 2)
/-- The state after the refill stage. -/
def wM (o : Notification) : State DetExt := updK (wQ o) 9 (.schedContext c9 0)
theorem w_pre (o : Notification) : (do cfgPre 9 (y9 false); cfgRefill 9 (y9 false) MIN_BUDGET MIN_BUDGET 2 : SMonad DetExt Unit) (yS false o) = ({((), wM o)}, False) := by
  have h1 : cfgPre 9 (y9 false) (yS false o) = ({((), wQ o)}, False) := by
    unfold cfgPre NonDet.when
    rw [if_pos (show (y9 false).scTcb ≠ none by simp [y9]), nd_bind_one (show NonDet.assertOpt (y9 false).scTcb (yS false o) = ({(2, yS false o)}, False) from rfl),
      nd_bind_one (tcbReleaseRemove_eq _ 2), if_neg (show ¬ ((yS false o).releaseQueue ≠ [] ∧ the (yS false o).releaseQueue.head? = 2) from fun h => h.1 rfl),
      nd_bind_one (tcbSchedAction_eq _ (show (relDeq (yS false o) 2 (yS false o).reprogramTimer).kheap 2 = some (.tcb y2) from yS_k2 _ o)), nd_gets_bind]
    exact (congrFun (if_neg (show ¬ (wQ o).curSc = 9 by show (7 : ObjRef) ≠ 9; decide)) _).trans rfl
  rw [nd_bind_one h1]
  unfold cfgRefill
  rw [if_pos rfl]
  exact new_eq (show (wQ o).kheap 9 = some (.schedContext (y9 false) 0) from yS_k9 _ o) _ _ _
theorem w_k (o : Notification) {p : ObjRef} (h : p ≠ 9) : (wM o).kheap p = (yS false o).kheap p := by
  show Function.update (wQ o).kheap 9 _ p = _
  rw [Function.update_of_ne h]; rfl
theorem w_k9 (o : Notification) : (wM o).kheap 9 = some (.schedContext c9 0) := by simp [wM, updK_kheap]
theorem w_k2 (o : Notification) : (wM o).kheap 2 = some (.tcb y2) := (w_k o (by decide)).trans (yS_k2 _ o)

theorem w_tailPre (o : Notification) : TailPre wAagS ExL.lo 9 (y9 false) (wM o) := by
  have lo2 : (2 : ObjRef) = 1 ∨ (2 : ObjRef) = 2 ∨ (2 : ObjRef) = 7 ∨ (2 : ObjRef) = 9 := Or.inr (Or.inl rfl)
  have lo9' : (9 : ObjRef) = 1 ∨ (9 : ObjRef) = 2 ∨ (9 : ObjRef) = 7 ∨ (9 : ObjRef) = 9 := Or.inr (Or.inr (Or.inr rfl))
  have nsw : ∀ q, (wM o).schedulerAction ≠ .switchThread q := fun q h => by
    have e : (wM o).schedulerAction = .resumeCurThread := rfl
    rw [e] at h; cases h
  refine ⟨fun tp e => ?_, ?_, fun y sc h => ?_, fun q h => absurd h (nsw q), fun q _ _ h => absurd h (nsw q)⟩
  · obtain rfl : (2 : ObjRef) = tp := Option.some.inj e
    refine ⟨fun c n h => ?_, y_read lo2, y2, w_k2 o, fun q e => (Option.some.inj e : (9 : ObjRef) = q) ▸ y_read lo9'⟩
    rw [w_k9] at h; cases h; simp [c9, newF, tailF, y9]
  · have e : (wM o).releaseQueue = [] := rfl
    unfold RelSorted; rw [e]; exact List.Pairwise.nil
  · unfold threadRead Lookup.oliftM at h
    have h' : (getTcb y (wM o)).bind (fun a => some a.tcbSchedContext) = some (some sc) := h
    obtain ⟨x, hx, ex⟩ := Option.bind_eq_some_iff.1 h'
    have hk := getTcb_kheapZ hx
    have ne : y ≠ 9 := fun e => by rw [e, w_k9] at hk; cases hk
    rw [w_k o ne] at hk
    have pair : (y = 1 ∨ y = 2 ∨ y = 7 ∨ y = 9) ∧ (sc = 1 ∨ sc = 2 ∨ sc = 7 ∨ sc = 9) := by
      rcases y_tcb hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : (7 : ObjRef) = sc := Option.some.inj (Option.some.inj ex)
        exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · obtain rfl : (9 : ObjRef) = sc := Option.some.inj (Option.some.inj ex)
        exact ⟨lo2, lo9'⟩
    refine ⟨fun _ => y_read pair.2, fun ha => ?_⟩
    unfold PAS.canAffect at ha ⊢
    rwa [show wAagS.objAbs sc = wAagS.objAbs y by rw [y_lo pair.2, y_lo pair.1]]

/-- The call has an outcome that keeps the hidden notification. -/
theorem w_run (o : Notification) : ∃ x : Unit × State DetExt,
    x ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 9 MIN_BUDGET MIN_BUDGET 2 5 0) : SMonad DetExt Unit) (yS false o)).1 ∧
    x.2.kheap 3 = some (.notification o) := by
  have res := ytResume_nop (w_k9 o) (show c9.scTcb = some 2 by simp [c9, newF, tailF, y9]) (w_k2 o) (by simp [c9, newF, tailF])
    (show refillReady (wM o).curTime (refillHd c9) = true by show refillReady 10 (refillHd c9) = true; simp [c9, newF, tailF, refillHd, the, refillReady'])
    (show refillSufficient 0 (refillHd c9) = true by exact y_suff (c := scT) rfl)
  have nsw : NoSwitch (wM o) := fun q h => by
    have e : (wM o).schedulerAction = .resumeCurThread := rfl
    rw [e] at h; cases h
  have k9 : (swStep (wM o) 2 y2).kheap = (wM o).kheap := by unfold swStep; split_ifs <;> rfl
  have tail : ∃ x : Unit × State DetExt, x ∈ (cfgTail 9 (y9 false) 5 0 (wM o)).1 ∧ x.2.kheap 3 = (wM o).kheap 3 := by
    have blk : (do schedContextResume 9
                   let tcbPtr ← NonDet.assertOpt (y9 false).scTcb
                   let st ← getThreadState tcbPtr
                   let ct ← NonDet.gets fun s : State DetExt => s.curThread
                   if tcbPtr = ct then rescheduleRequired else NonDet.when (runnable st) <| possibleSwitchTo tcbPtr : SMonad DetExt Unit) (wM o) =
        ({((), swStep (wM o) 2 y2)}, False) := by
      unfold getThreadState
      rw [nd_bind_one res, nd_bind_one (show NonDet.assertOpt (y9 false).scTcb (wM o) = ({(2, wM o)}, False) from rfl), nd_bind_one (threadGet_eq _ (w_k2 o)), nd_gets_bind,
        if_neg (show (2 : ObjRef) ≠ (wM o).curThread by show (2 : ObjRef) ≠ 1; decide)]
      unfold NonDet.when
      rw [if_pos (show runnable y2.tcbState = true from rfl)]
      exact possibleSwitchTo_eq (w_k2 o) nsw
    have s9 : (swStep (wM o) 2 y2).kheap 9 = some (.schedContext c9 0) := by rw [k9]; exact w_k9 o
    refine ⟨((), updK (swStep (wM o) 2 y2) 9
      (.schedContext (scSporadicUpdate (fun _ => testBit (0 : Data) scSporadicFlag) (scBadgeUpdate (fun _ => 5) c9)) 0)), ?_, ?_⟩
    · unfold cfgTail NonDet.when
      rw [if_pos (show (y9 false).scTcb ≠ none by simp [y9])]
      erw [nd_bind_one blk, nd_bind_one (updateSchedContext_eq _ s9)]
      unfold setScObjRef; erw [upd_sc]
      exact Set.mem_singleton _
    · rw [updK_kheap, Function.update_of_ne (by decide), k9]
  obtain ⟨x, hx, k3⟩ := tail
  refine ⟨x, ?_, by rw [k3, w_k o (by decide)]; simp [yS, updK_kheap]⟩
  rw [cfg_split, nd_bind_one (getSchedContext_eq' (yS_k9 false o)), nd_bind_one (w_pre o)]
  exact hx

/-- **`invokeSchedControl_rr`, witnessed**: its premises hold in both runs, both have an outcome, the outcomes are related and differ. -/
theorem invokeSchedControl_witness (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (yS false o) ∧ PasRefined wAagS (yS false o') ∧ CfgPre wAagS 9 (yS false o) ∧ CfgPre wAagS 9 (yS false o') ∧
    ∃ x y : Unit × State DetExt,
      x ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 9 MIN_BUDGET MIN_BUDGET 2 5 0) : SMonad DetExt Unit) (yS false o)).1 ∧
      y ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 9 MIN_BUDGET MIN_BUDGET 2 5 0) : SMonad DetExt Unit) (yS false o')).1 ∧
      ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have cp : ∀ o, CfgPre wAagS 9 (yS false o) := fun o => ⟨y9 false, 0, yS_k9 _ o, fun tp e => by
    obtain rfl : (2 : ObjRef) = tp := Option.some.inj e
    exact ⟨y_read (Or.inr (Or.inl rfl)), y2, yS_k2 _ o⟩⟩
  have tp : ∀ o sc n, (yS false o).kheap 9 = some (.schedContext sc n) →
      ∀ z ∈ ((do cfgPre 9 sc; cfgRefill 9 sc MIN_BUDGET MIN_BUDGET 2 : SMonad DetExt Unit) (yS false o)).1, TailPre wAagS ExL.lo 9 sc z.2 := fun o sc n h z hz => by
    rw [yS_k9] at h; cases h
    rw [w_pre] at hz; obtain rfl := Set.mem_singleton_iff.mp hz
    exact w_tailPre o
  obtain ⟨x, hx, kx⟩ := w_run o
  obtain ⟨y, hy, ky⟩ := w_run o'
  have r := invokeSchedControl_rr wAagS ExL.lo (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 (y_read (Or.inr (Or.inr (Or.inr rfl)))) (cp o)
    MIN_BUDGET MIN_BUDGET 2 5 0 (tp o) (tp o') hx hy
  exact ⟨wAagS_wfNI, y_refined false o ho, y_refined false o' ho', cp o, cp o', x, y, hx, hy, r.1, r.2, fun h => hne (by rw [h, ky] at kx; cases kx; rfl)⟩

end
end Fl4ProofsA64.P4

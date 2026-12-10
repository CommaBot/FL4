/-
P4 (DESIGN.md §9), confidentiality **C9-SC W3, `ConfWitScCtl2`**: a concrete witness of `invokeSchedControl_rr` on the `budget < period` path.

On the pair `yS false o` / `yS false o'` (`ConfWitInvSc`; the runs differ only in the hidden notification `3`), thread `1` configures its own current context `7` with `budget = MIN_BUDGET < period = maxTime`.
The prefix removes and dequeues `1` and runs `commitTime` (`consumedTime = 0`: the context's `scConsumed` write only, no budget charge), the refill stage runs `refillUpdate` (the head refill is ready and
sufficient for the new budget), `schedContextResume` keeps `1`, and since `1` is current the tail runs `rescheduleRequired`. Not covered: a non-zero charge, the two-refill branch of `refillUpdate`, `postpone`.
`CfgPre` and `TailPre` hold. No [J]/[P]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitInvSc
import Fl4ProofsA64.P4.ConfInvScCtl2
import Fl4ProofsA64.P4.ConfWitTopCall

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section

/-- After the release removal and dequeue of `1`. -/
def ccQ (o : Notification) : State DetExt :=
  rqMap (relDeq (yS false o) 1 (yS false o).reprogramTimer) (y1 false).tcbDomain (y1 false).tcbPriority (tcbSchedDequeue 1)

/-- The context `7` after `commitTime`, then after `refillUpdate`. -/
def ccA : SchedContext := { scT with scConsumed := scT.scConsumed + 0 }
def ccB : SchedContext := updRF ccA 10 2 MIN_BUDGET maxTime

def ccC (o : Notification) : State DetExt := { updK (ccQ o) 7 (.schedContext ccA 0) with consumedTime := 0 }
def ccM (o : Notification) : State DetExt := updK (ccC o) 7 (.schedContext ccB 0)

theorem cc_ne : (maxTime : Ticks) ≠ MIN_BUDGET := fun h => by
  have := minBudget_lt; rw [h] at this; exact BitVec.lt_irrefl _ this

theorem ccB_eq : ccB = { ccA with scRefillMax := 2, scPeriod := maxTime, scBudget := MIN_BUDGET, scRefills := [{ rTime := 10, rAmount := MIN_BUDGET }] } := by
  have hd : hdF ccA 10 = { rTime := 10, rAmount := MIN_BUDGET } := by
    unfold hdF
    rw [if_pos (show refillReady 10 (refillHd ccA) = true by simp [ccA, scT, refillHd, the, refillReady'])]
    rfl
  unfold ccB updRF
  rw [hd, if_pos (show MIN_BUDGET ≤ MIN_BUDGET from BitVec.le_refl _)]
  unfold tailF
  rw [if_neg (show (maxTime : Ticks) ≠ 0 by simp [maxTime])]

theorem cc_commit (o : Notification) : (commitTime : SMonad DetExt Unit) (ccQ o) = ({((), ccC o)}, False) := by
  have k7 : (ccQ o).kheap 7 = some (.schedContext scT 0) := yS_k7 false o
  have act : getScActive (Z := DetExt) 7 (ccQ o) = ({(true, ccQ o)}, False) := by
    unfold getScActive NonDet.getsThe readScActive readSchedContext readObject
    simp [Bind.bind, ReaderT.bind, Option.bind, k7, Lookup.oreturn, NonDet.assertOpt]; rfl
  unfold commitTime
  rw [nd_gets_bind]
  refine (nd_bind_one (show getScActive (Z := DetExt) (ccQ o).curSc (ccQ o) = ({(true, ccQ o)}, False) from act) _).trans ?_
  unfold NonDet.when
  rw [if_pos (show true = true ∧ (ccQ o).curSc ≠ idleScPtr from ⟨rfl, show (7 : ObjRef) ≠ idleScPtr by decide⟩)]
  refine (nd_bind_one (show _ = ({((), updK (ccQ o) 7 (.schedContext ccA 0))}, False) from ?_) _).trans rfl
  rw [nd_gets_bind, if_neg (show ¬ 0 < (ccQ o).consumedTime from show ¬ (0 : Time) < 0 by decide)]
  exact (nd_bind_one (show (NonDet.pure () : SMonad DetExt Unit) (ccQ o) = ({((), ccQ o)}, False) from rfl) _).trans (updateSchedContext_eq _ k7)

theorem cc_pre (o : Notification) :
    (do cfgPre 7 scT; cfgRefill 7 scT MIN_BUDGET maxTime 2 : SMonad DetExt Unit) (yS false o) = ({((), ccM o)}, False) := by
  have h1 : cfgPre 7 scT (yS false o) = ({((), ccC o)}, False) := by
    unfold cfgPre NonDet.when
    rw [if_pos (show scT.scTcb ≠ none by simp [scT]), nd_bind_one (show NonDet.assertOpt scT.scTcb (yS false o) = ({(1, yS false o)}, False) from rfl),
      nd_bind_one (tcbReleaseRemove_eq _ 1), if_neg (show ¬ ((yS false o).releaseQueue ≠ [] ∧ the (yS false o).releaseQueue.head? = 1) from fun h => h.1 rfl),
      nd_bind_one (tcbSchedAction_eq _ (show (relDeq (yS false o) 1 (yS false o).reprogramTimer).kheap 1 = some (.tcb (y1 false)) from yS_k1 false o)), nd_gets_bind]
    exact (congrFun (if_pos (show (ccQ o).curSc = 7 from rfl)) _).trans (cc_commit o)
  rw [nd_bind_one h1]
  have k7 : (ccC o).kheap 7 = some (.schedContext ccA 0) := by simp [ccC, updK_kheap]
  have k1 : (ccC o).kheap 1 = some (.tcb (y1 false)) := by
    rw [show (ccC o).kheap = Function.update (ccQ o).kheap 7 (some (.schedContext ccA 0)) from rfl, Function.update_of_ne (by decide)]; exact yS_k1 false o
  rw [cfgRefill_eq (run := true) k7 (fun tp e => by obtain rfl : (1 : ObjRef) = tp := Option.some.inj e; exact ⟨_, k1, rfl⟩)]
  unfold cfgSc
  rw [if_neg cc_ne, if_pos (show scActive ccA = true ∧ scT.scTcb ≠ none from ⟨by unfold scActive ccA; decide, by simp [scT]⟩), if_pos rfl]
  rfl

theorem cc_k (o : Notification) {p : ObjRef} (h : p ≠ 7) : (ccM o).kheap p = (yS false o).kheap p := by
  rw [show (ccM o).kheap = Function.update (Function.update (ccQ o).kheap 7 (some (.schedContext ccA 0))) 7 (some (.schedContext ccB 0)) from rfl,
    Function.update_of_ne h, Function.update_of_ne h]; rfl

theorem cc_k7 (o : Notification) : (ccM o).kheap 7 = some (.schedContext ccB 0) := by simp [ccM, updK_kheap]
theorem cc_k1 (o : Notification) : (ccM o).kheap 1 = some (.tcb (y1 false)) := (cc_k o (by decide)).trans (yS_k1 false o)

theorem cc_nsw (o : Notification) : NoSwitch (ccM o) := fun q h => by
  have e : (ccM o).schedulerAction = .resumeCurThread := rfl
  rw [e] at h; cases h

theorem cc_tailPre (o : Notification) : TailPre wAagS ExL.lo 7 scT (ccM o) := by
  have lo1 : (1 : ObjRef) = 1 ∨ (1 : ObjRef) = 2 ∨ (1 : ObjRef) = 7 ∨ (1 : ObjRef) = 9 := Or.inl rfl
  have lo7 : (7 : ObjRef) = 1 ∨ (7 : ObjRef) = 2 ∨ (7 : ObjRef) = 7 ∨ (7 : ObjRef) = 9 := Or.inr (Or.inr (Or.inl rfl))
  refine ⟨fun tp e => ?_, ?_, fun y sc h => ?_, fun q h => absurd h (cc_nsw o q), fun q _ _ h => absurd h (cc_nsw o q)⟩
  · obtain rfl : (1 : ObjRef) = tp := Option.some.inj e
    refine ⟨fun c n h => ?_, y_read lo1, y1 false, cc_k1 o, fun q e => (Option.some.inj e : (7 : ObjRef) = q) ▸ y_read lo7⟩
    rw [cc_k7] at h; cases h; rw [ccB_eq]; rfl
  · have e : (ccM o).releaseQueue = [] := rfl
    unfold RelSorted; rw [e]; exact List.Pairwise.nil
  · unfold threadRead Lookup.oliftM at h
    have h' : (getTcb y (ccM o)).bind (fun a => some a.tcbSchedContext) = some (some sc) := h
    obtain ⟨x, hx, ex⟩ := Option.bind_eq_some_iff.1 h'
    have hk := getTcb_kheapZ hx
    have ne : y ≠ 7 := fun e => by rw [e, cc_k7] at hk; cases hk
    rw [cc_k o ne] at hk
    have pair : (y = 1 ∨ y = 2 ∨ y = 7 ∨ y = 9) ∧ (sc = 1 ∨ sc = 2 ∨ sc = 7 ∨ sc = 9) := by
      rcases y_tcb hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : (7 : ObjRef) = sc := Option.some.inj (Option.some.inj ex)
        exact ⟨lo1, lo7⟩
      · obtain rfl : (9 : ObjRef) = sc := Option.some.inj (Option.some.inj ex)
        exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
    refine ⟨fun _ => y_read pair.2, fun ha => ?_⟩
    unfold PAS.canAffect at ha ⊢
    rwa [show wAagS.objAbs sc = wAagS.objAbs y by rw [y_lo pair.2, y_lo pair.1]]

/-- The call has an outcome that keeps the hidden notification. -/
theorem cc_run (o : Notification) : ∃ x : Unit × State DetExt,
    x ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 7 MIN_BUDGET maxTime 2 5 0) : SMonad DetExt Unit) (yS false o)).1 ∧
    x.2.kheap 3 = some (.notification o) := by
  have res := ytResume_nop (cc_k7 o) (show ccB.scTcb = some 1 by rw [ccB_eq]; rfl) (cc_k1 o) (by rw [ccB_eq]; simp)
    (show refillReady (ccM o).curTime (refillHd ccB) = true by show refillReady 10 (refillHd ccB) = true; rw [ccB_eq]; simp [refillHd, the, refillReady'])
    (show refillSufficient 0 (refillHd ccB) = true by rw [ccB_eq]; exact (refill_scW 1 0).2)
  let σR : State DetExt := schedUpd (ccM o) .chooseNewThread
  have blk : (do schedContextResume 7
                 let tcbPtr ← NonDet.assertOpt scT.scTcb
                 let st ← getThreadState tcbPtr
                 let ct ← NonDet.gets fun s : State DetExt => s.curThread
                 if tcbPtr = ct then rescheduleRequired else NonDet.when (runnable st) <| possibleSwitchTo tcbPtr : SMonad DetExt Unit) (ccM o) =
      ({((), σR)}, False) := by
    unfold getThreadState
    rw [nd_bind_one res, nd_bind_one (show NonDet.assertOpt scT.scTcb (ccM o) = ({(1, ccM o)}, False) from rfl), nd_bind_one (threadGet_eq _ (cc_k1 o)), nd_gets_bind,
      if_pos (show (1 : ObjRef) = (ccM o).curThread from rfl)]
    exact rescheduleRequired_eq (cc_nsw o)
  have s7 : σR.kheap 7 = some (.schedContext ccB 0) := cc_k7 o
  have tail : ∃ x : Unit × State DetExt, x ∈ (cfgTail 7 scT 5 0 (ccM o)).1 ∧ x.2.kheap 3 = (ccM o).kheap 3 := by
    refine ⟨((), updK σR 7 (.schedContext (scSporadicUpdate (fun _ => testBit (0 : Data) scSporadicFlag) (scBadgeUpdate (fun _ => 5) ccB)) 0)), ?_, ?_⟩
    · have whole : cfgTail 7 scT 5 0 (ccM o) = ({((), updK σR 7 (.schedContext (scSporadicUpdate (fun _ => testBit (0 : Data) scSporadicFlag)
          (scBadgeUpdate (fun _ => 5) ccB)) 0))}, False) := by
        unfold cfgTail NonDet.when
        rw [if_pos (show scT.scTcb ≠ none by simp [scT])]
        refine (nd_bind_one blk _).trans ?_
        refine (nd_bind_one (updateSchedContext_eq _ s7) _).trans ?_
        exact upd_sc σR 7 (scBadgeUpdate (fun _ => 5) ccB) 0 (scSporadicUpdate fun _ => testBit (0 : Data) scSporadicFlag)
      rw [whole]; exact Set.mem_singleton _
    · rw [updK_kheap, Function.update_of_ne (by decide)]; rfl
  obtain ⟨x, hx, k3⟩ := tail
  refine ⟨x, ?_, by rw [k3, cc_k o (by decide)]; simp [yS, updK_kheap]⟩
  rw [cfg_split, nd_bind_one (getSchedContext_eq' (yS_k7 false o)), nd_bind_one (cc_pre o)]
  exact hx

/-- **`invokeSchedControl_rr` with `budget < period`, witnessed**: its premises hold in both runs, both have an outcome, the outcomes are related and differ. -/
theorem invokeSchedControl_witness2 (o o' : Notification) (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    MIN_BUDGET < maxTime ∧ PolicyWfNI wAagS ∧ PasRefined wAagS (yS false o) ∧ PasRefined wAagS (yS false o') ∧ yS false o ≠ yS false o' ∧
    CfgPre wAagS 7 (yS false o) ∧ CfgPre wAagS 7 (yS false o') ∧
    ∃ x y : Unit × State DetExt,
      x ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 7 MIN_BUDGET maxTime 2 5 0) : SMonad DetExt Unit) (yS false o)).1 ∧
      y ∈ ((invokeSchedControlConfigureFlags (.invokeSchedControlConfigureFlags 7 MIN_BUDGET maxTime 2 5 0) : SMonad DetExt Unit) (yS false o')).1 ∧
      ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  have h7 : wAagS.canRead 7 := y_read (Or.inr (Or.inr (Or.inl rfl)))
  have cp : ∀ o, CfgPre wAagS 7 (yS false o) := fun o => ⟨scT, 0, yS_k7 false o, fun tp e => by
    obtain rfl : (1 : ObjRef) = tp := Option.some.inj e
    exact ⟨y_read (Or.inl rfl), y1 false, yS_k1 false o⟩⟩
  have tp : ∀ o sc n, (yS false o).kheap 7 = some (.schedContext sc n) →
      ∀ z ∈ ((do cfgPre 7 sc; cfgRefill 7 sc MIN_BUDGET maxTime 2 : SMonad DetExt Unit) (yS false o)).1, TailPre wAagS ExL.lo 7 sc z.2 := fun o sc n h z hz => by
    rw [yS_k7] at h; cases h
    rw [cc_pre] at hz; obtain rfl := Set.mem_singleton_iff.mp hz
    exact cc_tailPre o
  obtain ⟨x, hx, kx⟩ := cc_run o
  obtain ⟨y, hy, ky⟩ := cc_run o'
  have r := invokeSchedControl_rr wAagS ExL.lo (y_pair false o o' hne).1 (y_pair false o o' hne).2.1 h7 (cp o) MIN_BUDGET maxTime 2 5 0 (tp o) (tp o') hx hy
  exact ⟨minBudget_lt, wAagS_wfNI, y_refined false o ho, y_refined false o' ho', (y_pair false o o' hne).2.2, cp o, cp o', x, y, hx, hy, r.1, r.2,
    fun h => hne (by rw [h, ky] at kx; cases kx; rfl)⟩


end
end Fl4ProofsA64.P4

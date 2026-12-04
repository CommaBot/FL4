/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 1): **`SwA` kept by one `send_signal`**.

`sendSignal_swa`: `SwA` (a pending switch target is `schedulable`) survives `send_signal`, given that the
notification's waiting threads are blocked (`SigQ`). Until the final `possible_switch_to`, the pending target is
`schedulable` and is not the woken thread (`SwN`): the woken thread was blocked, so it was not the target.
Spec only; no premise beyond `SigQ`.
-/
import Fl4ProofsA64.P3.Stage3ExitAtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Classical

noncomputable section

/-- A pending switch target is `schedulable` and is not `d`. -/
def SwN (d : ObjRef) (σ : State Unit) : Prop :=
  ∀ t, σ.schedulerAction = .switchThread t → schedulable t σ = true ∧ t ≠ d

theorem SwN.swa {d : ObjRef} {σ : State Unit} (h : SwN d σ) : SwA σ := fun t e => (h t e).1

theorem schedulable_tkeep {σ σ' : State Unit} (k : TKeepA σ σ') {t : ObjRef} (h : schedulable t σ = true) :
    schedulable t σ' = true := by
  obtain ⟨⟨x, sc, e, es, y, n, ey, ea⟩, nr, -⟩ := schedulable_actA h
  obtain ⟨-, -, x0, e0, hrun⟩ := schedulable_actA h
  obtain ⟨-, kr, -, -, -, kb, kf, ks, -⟩ := k
  obtain ⟨x', e', es'⟩ := kf t x e
  obtain ⟨y', ey', ea'⟩ := ks sc y n ey
  obtain ⟨x1, e1, -, st1⟩ := kb t x' e'
  refine schedulable_of_act ⟨x', sc, e', es'.trans es, y', n, ey', ea'.trans ea⟩ (by rw [kr]; exact nr)
    ⟨x', e', ?_⟩
  rw [e0] at e1
  have := KernelObject.tcb.inj (Option.some.inj e1)
  subst this
  rw [st1]; exact hrun

theorem SwN.tkeep {d : ObjRef} {σ σ' : State Unit} (k : TKeepA σ σ') (h : SwN d σ) : SwN d σ' := fun t e => by
  rw [k.2.2.2.2.1] at e
  exact ⟨schedulable_tkeep k (h t e).1, (h t e).2⟩

theorem SwA.tkeep {σ σ' : State Unit} (k : TKeepA σ σ') (h : SwA σ) : SwA σ' := fun t e => by
  rw [k.2.2.2.2.1] at e
  exact schedulable_tkeep k (h t e)

theorem HT.swn {α : Type} {m : SMonad Unit α} (h : TPres m) (d : ObjRef) : HT (SwN d) m (fun _ => SwN d) :=
  fun σ hσ r hr => hσ.tkeep (h σ r hr)

/-- Replacing the TCB of `d` keeps `SwN d`. -/
theorem SwN.updTcb {d : ObjRef} {σ : State Unit} {x x' : Tcb} (h : SwN d σ) (hx : σ.kheap d = some (.tcb x)) :
    SwN d { σ with kheap := Function.update σ.kheap d (some (.tcb x')) } := fun t e => by
  obtain ⟨hs, ne⟩ := h t e
  refine ⟨?_, ne⟩
  obtain ⟨⟨z, sc, ez, es, y, n, ey, ea⟩, nr, w, ew, hrun⟩ := schedulable_actA hs
  have nsc : sc ≠ d := fun c => by rw [c, hx] at ey; cases ey
  refine schedulable_of_act ⟨z, sc, ?_, es, y, n, ?_, ea⟩ nr ⟨w, ?_, hrun⟩
  · simpa [Function.update_of_ne ne] using ez
  · simpa [Function.update_of_ne nsc] using ey
  · simpa [Function.update_of_ne ne] using ew

theorem threadSet_swn (d : ObjRef) (f : Tcb → Tcb) : HT (SwN d) (threadSet (Z := Unit) f d) (fun _ => SwN d) :=
  fun σ hσ r hr => by
    obtain ⟨x, hx, e⟩ := threadSet_spec hr
    rw [e]; exact hσ.updTcb hx

theorem setChoose_swn (d : ObjRef) : HT (SwN d) (setSchedulerAction (Z := Unit) .chooseNewThread) (fun _ => SwN d) := by
  unfold setSchedulerAction
  exact HT.modify _ fun σ _ t e => by cases e

theorem setThreadState_swn (d : ObjRef) (ts : ThreadState) :
    HT (SwN d) (setThreadState (Z := Unit) d ts) (fun _ => SwN d) := by
  unfold setThreadState setThreadStateAct
  refine HT.bind (Q := fun _ => SwN d) (threadSet_swn d _) fun _ => ?_
  refine HT.bind (Q := fun _ => SwN d) (HT.gets _ fun σ h => h) fun cur => ?_
  refine HT.bind (Q := fun _ => SwN d) (HT.gets _ fun σ h => h) fun act => ?_
  refine HT.bind (Q := fun _ => SwN d) (HT.gets _ fun σ h => h) fun sch => ?_
  exact HT.when (fun _ => setChoose_swn d) (fun _ σ h => h)

theorem replyUnlinkTcb_swn (d r : ObjRef) : HT (SwN d) (replyUnlinkTcb (Z := Unit) d r) (fun _ => SwN d) := by
  unfold replyUnlinkTcb
  refine HT.bind (Q := fun _ => SwN d) (HT.swn (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => SwN d) (HT.swn (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => SwN d) (HT.swn (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => SwN d) (HT.swn (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => SwN d) (HT.swn (by tpres) d) fun _ => ?_
  exact setThreadState_swn d _

theorem cancelIpcRecv_swn (d : ObjRef) :
    HT (fun σ => SwN d σ ∧ RecvSt d σ) (cancelIpc (Z := Unit) d) (fun _ => SwN d) := by
  unfold cancelIpc
  refine HT.bind (Q := fun st σ => SwN d σ ∧ ∃ ep rp q, st = .blockedOnReceive ep rp q) ?_ fun st => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbState d) _
    exact HT.threadGet _ d fun σ hσ x hx => ⟨hσ.1, hσ.2 x hx⟩
  refine HT.bind (Q := fun _ σ => SwN d σ ∧ ∃ ep rp q, st = .blockedOnReceive ep rp q)
    (fun σ hσ r hr => ⟨threadSet_swn d _ σ hσ.1 r hr, hσ.2⟩) fun _ => ?_
  cases st with
  | blockedOnReceive ep rp q =>
    dsimp only
    refine HT.mono (P := SwN d) (Q := fun _ => SwN d) ?_ (fun σ h => h.1) (fun _ _ h => h)
    unfold blockedCancelIpc getBlockingObject
    refine HT.bind (Q := fun _ => SwN d) (HT.assertOpt _ fun a _ σ h => h) fun p => ?_
    refine HT.bind (Q := fun _ => SwN d) (HT.swn (by unfold tcbEpDequeue; tpres) d) fun _ => ?_
    cases rp with
    | none => exact setThreadState_swn d _
    | some r =>
      dsimp only
      exact HT.bind (Q := fun _ => SwN d) (replyUnlinkTcb_swn d r) fun _ => setThreadState_swn d _
  | _ => exact fun σ hσ _ _ => absurd hσ.2 (by rintro ⟨ep, rp, q, h⟩; cases h)

/-- `postpone` of an SC bound to `d` keeps `SwN d`: only `d` enters the release queue. -/
theorem postpone_swn (d p : ObjRef) :
    HT (fun σ => SwN d σ ∧ ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some d)
      (postpone (Z := Unit) p) (fun _ => SwN d) := by
  unfold postpone
  refine HT.bind (Q := fun o σ => SwN d σ ∧ o = some d) ?_ fun o => ?_
  · intro σ ⟨hs, y, k, hk, hv⟩ r hr
    obtain ⟨e, y', k', hk', hv'⟩ := getScObjRef_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at e hv' ⊢
    subst e
    rw [hk] at hk'
    have := Option.some.inj hk'
    injection this with e1 e2
    subst e1
    exact ⟨hs, by rw [hv']; exact hv⟩
  refine HT.bind (Q := fun t σ => SwN d σ ∧ t = d)
    (HT.assertOpt _ fun a ha σ h => ⟨h.1, by rw [h.2] at ha; exact (Option.some.inj ha).symm⟩) fun t => ?_
  have key : HT (SwN d) (do tcbSchedAction (Z := Unit) tcbSchedDequeue d
                            tcbReleaseEnqueue d
                            NonDet.modify fun s : State Unit => { s with reprogramTimer := true })
      (fun _ => SwN d) := by
    refine HT.bind (Q := fun _ => SwN d) (tcbSchedAction_keep _ d (SwN d) fun σ g h => h) fun _ => ?_
    refine HT.bind (Q := fun _ => SwN d) ?_ fun _ => HT.modify _ fun σ h => h
    unfold tcbReleaseEnqueue
    refine HT.bind (Q := fun q σ => SwN d σ ∧ q = σ.releaseQueue) (HT.gets _ fun σ h => ⟨h, rfl⟩) fun q => ?_
    refine HT.bind (Q := fun q' σ => (SwN d σ ∧ q = σ.releaseQueue) ∧ ∀ y ∈ q', y = d ∨ y ∈ q) ?_ fun q' => ?_
    · intro σ hσ r hr
      unfold readyTimesAppend at hr
      obtain ⟨hs, hm⟩ := orderedInsert_spec _ _ _ _ hr
      obtain ⟨a, s'⟩ := r
      simp only at hs hm ⊢
      subst hs
      exact ⟨hσ, hm⟩
    refine HT.bind (Q := fun _ => SwN d) ?_ fun _ => ?_
    · unfold setReleaseQueue
      refine HT.modify _ fun σ ⟨⟨hs, hq⟩, hm⟩ t e => ?_
      obtain ⟨h1, ne⟩ := hs t e
      obtain ⟨a, nr, w⟩ := schedulable_actA h1
      refine ⟨schedulable_of_act (a.ofKh rfl) (fun m => ?_) w, ne⟩
      rcases hm t m with e' | e'
      · exact ne e'
      · exact nr (hq ▸ e')
    · exact HT.when (fun _ => HT.modify _ fun σ h => h) (fun _ σ h => h)
  intro σ h r hr
  rw [h.2] at hr
  exact key σ h.1 r hr

/-- `maybe_donate_sc` to `d` keeps `SwN d`. -/
theorem maybeDonateSc_swn (d n : ObjRef) : HT (SwN d) (maybeDonateSc (Z := Unit) d n) (fun _ => SwN d) := by
  unfold maybeDonateSc
  refine HT.bind (Q := fun _ => SwN d) (HT.swn (by unfold getTcbObjRef; tpres) d) fun scOpt => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  refine HT.bind (Q := fun _ => SwN d) (HT.swn (by unfold getNtfnObjRef getSkObjRef; tpres) d) fun nsc => ?_
  cases nsc with
  | none => exact HT.pure () (fun σ h => h)
  | some p =>
    show HT _ ((do let scTcb ← getScObjRef SchedContext.scTcb p
                   NonDet.when (scTcb = none) (do schedContextDonate p d; schedContextResume p))) _
    refine HT.bind (Q := fun o σ => SwN d σ ∧ (o = none → ∀ y k, σ.kheap p = some (.schedContext y k) → y.scTcb = none))
      ?_ fun o => ?_
    · intro σ hσ r hr
      obtain ⟨e, y, k, hk, hv⟩ := getScObjRef_mem hr
      obtain ⟨a, s'⟩ := r
      simp only at e hv ⊢
      subst e
      refine ⟨hσ, fun hn y' k' hk' => ?_⟩
      rw [hk] at hk'
      have := Option.some.inj hk'
      injection this with e1 e2
      subst e1
      rw [← hv]; exact hn
    refine HT.when (fun hn => ?_) (fun _ σ h => h.1)
    refine HT.bind (Q := fun _ σ => SwN d σ ∧ ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some d)
      ?_ fun _ => ?_
    · intro σ hσ r hr
      unfold schedContextDonate at hr
      obtain ⟨⟨fromOpt, σ1⟩, h1, h2⟩ := mem_bindA.1 hr
      obtain ⟨e1, y, k, hk, hv⟩ := getScObjRef_mem h1
      have e1' : σ1 = σ := e1
      have hnone : fromOpt = none := by
        have : fromOpt = y.scTcb := hv
        rw [this]; exact hσ.2 hn y k hk
      rw [e1'] at h2
      obtain ⟨⟨u, σ2⟩, h3, h4⟩ := mem_bindA.1 h2
      have e3 : ((u, σ2) : Unit × State Unit) = ((), σ) := by
        unfold NonDet.when at h3
        rw [if_neg (by simp [hnone])] at h3
        exact h3
      have hσ2 : σ2 = σ := (Prod.mk.inj e3).2
      rw [hσ2] at h4
      obtain ⟨⟨u2, σ3⟩, h5, h6⟩ := mem_bindA.1 h4
      have h5' : (u2, σ3) ∈ (setScObjRef (Z := Unit) scTcbUpdate p (some d) σ).1 := h5
      obtain ⟨y', m, hk', hσ3⟩ := setScTcb_spec h5'
      have k3 : TKeepA σ σ3 := (by tpres : TPres (setScObjRef (Z := Unit) scTcbUpdate p (some d))) σ _ h5'
      have s3 : SwN d σ3 := hσ.1.tkeep k3
      obtain ⟨x, hx, hr2⟩ := threadSet_spec (r := r) (f := tcbSchedContextUpdate fun _ => some p) (c := d) h6
      have hne : p ≠ d := by
        intro c
        have : σ3.kheap p = some (.schedContext (scTcbUpdate (fun _ => some d) y') m) := by
          have e := hσ3
          dsimp only at e
          rw [e]; simp
        rw [c, hx] at this
        cases this
      rw [hr2]
      refine ⟨s3.updTcb hx, scTcbUpdate (fun _ => some d) y', m, ?_, rfl⟩
      simp only
      rw [Function.update_of_ne hne]
      have e := hσ3
      dsimp only at e
      rw [e]; simp
    unfold schedContextResume
    have T : ∀ {β : Type} {m : SMonad Unit β} {P : State Unit → Prop}, (∀ σ, P σ → ∀ r ∈ (m σ).1, r.2 = σ) →
        HT P m (fun _ => P) := fun h σ hσ r hr => by rw [h σ hσ r hr]; exact hσ
    let Pc : State Unit → Prop := fun σ => SwN d σ ∧ ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some d
    refine HT.bind (Q := fun sc σ => Pc σ ∧ sc.scTcb = some d) ?_ fun sc => ?_
    · intro σ hσ r hr
      obtain ⟨e, m, hk⟩ := getSchedContext_mem hr
      obtain ⟨a, s'⟩ := r
      simp only at e hk ⊢
      subst e
      refine ⟨hσ, ?_⟩
      obtain ⟨-, y, k, hk', hv⟩ := hσ
      rw [hk] at hk'
      have := Option.some.inj hk'
      injection this with e1 e2
      subst e1
      exact hv
    refine HT.bind (Q := fun _ => Pc) (HT.assertOpt _ fun a _ σ h => h.1) fun t => ?_
    refine HT.bind (Q := fun _ => Pc) (HT.gets _ fun σ h => h) fun sched => ?_
    refine HT.when (fun _ => ?_) (fun _ σ h => h.1)
    refine HT.bind (Q := fun _ => Pc) (HT.threadGet _ t fun σ h x hx => h) fun ts => ?_
    refine HT.bind (Q := fun _ => Pc) (HT.getsThe _ fun σ h a _ => h) fun ready => ?_
    refine HT.bind (Q := fun _ => Pc) (HT.getsThe _ fun σ h a _ => h) fun suf => ?_
    refine HT.when (fun _ => ?_) (fun _ σ h => h.1)
    refine HT.bind (Q := fun _ => Pc) (HT.threadGet _ t fun σ h x hx => h) fun dom => ?_
    refine HT.bind (Q := fun _ => Pc) (HT.threadGet _ t fun σ h x hx => h) fun prio => ?_
    refine HT.bind (Q := fun _ => Pc) ?_ fun q => ?_
    · unfold getTcbQueue
      exact HT.bind (Q := fun _ => Pc) (HT.gets _ fun σ h => h) fun qs => HT.pure _ fun σ h => h
    refine HT.bind (Q := fun _ => Pc) (HT.assert fun _ σ h => h) fun _ => ?_
    exact postpone_swn d p

/-- The wake-up tail of `update_waiting_ntfn` and the bound-thread arm. -/
theorem wakeTail_swa (d n : ObjRef) (badge : Badge) :
    HT (SwN d)
      (do setThreadState (Z := Unit) d .running
          asUser d (setRegister badge_register badge)
          maybeDonateSc d n
          let sched ← NonDet.gets (schedulable d)
          NonDet.when sched <| possibleSwitchTo d
          let scopt ← getTcbObjRef Tcb.tcbSchedContext d
          ifSporadicCurScTestRefillUnblockCheck scopt)
      (fun _ => SwA) := by
  refine HT.bind (Q := fun _ => SwN d) (setThreadState_swn d _) fun _ => ?_
  refine HT.bind (Q := fun _ => SwN d) (HT.swn (by tpres) d) fun _ => ?_
  refine HT.bind (Q := fun _ => SwN d) (maybeDonateSc_swn d n) fun _ => ?_
  refine HT.bind (Q := fun sched σ => SwA σ ∧ sched = schedulable d σ)
    (HT.gets _ fun σ h => ⟨h.swa, rfl⟩) fun sched => ?_
  refine HT.bind (Q := fun _ => SwA) ?_ fun _ => ?_
  · refine HT.when (fun hs => ?_) (fun _ σ h => h.1)
    exact HT.mono (possibleSwitchTo_swa d) (fun σ h => ⟨h.1, by rw [← h.2]; exact hs⟩) (fun _ _ h => h)
  have T : ∀ {β : Type} {m : SMonad Unit β}, TPres m → HT SwA m (fun _ => SwA) := fun h σ hσ r hr =>
    SwA.tkeep (h σ r hr) hσ
  refine HT.bind (Q := fun _ => SwA) (T (by unfold getTcbObjRef; tpres)) fun _ => ?_
  exact T (by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres)

theorem SwN.of_blocked {d : ObjRef} {σ : State Unit} (h : SwA σ)
    (hb : ∀ x, σ.kheap d = some (.tcb x) → runnable x.tcbState ≠ true) : SwN d σ := fun t e => by
  refine ⟨h t e, fun c => ?_⟩
  obtain ⟨-, -, x, ex, hr⟩ := schedulable_actA (h t e)
  rw [c] at ex
  exact hb x ex hr

/-- **`SwA` kept by `send_signal`** (module docstring). -/
theorem sendSignal_swa (n : ObjRef) (badge : Badge) :
    HT (fun σ => SwA σ ∧ SigQ n σ) (sendSignal (Z := Unit) n badge) (fun _ => SwA) := by
  unfold sendSignal
  refine HT.bind (Q := fun ntfn σ => (SwA σ ∧ SigQ n σ) ∧ σ.kheap n = some (.notification ntfn)) ?_
    fun ntfn => ?_
  · intro σ hσ r hr
    obtain ⟨hk, hs⟩ := getNotification_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hk hs ⊢
    subst hs
    exact ⟨hσ, hk⟩
  have ns : ∀ (o : Notification), HT (fun σ => (SwA σ ∧ SigQ n σ) ∧ σ.kheap n = some (.notification ntfn))
      (setNotification (Z := Unit) n o) (fun _ => SwA) := fun o σ hσ r hr =>
    SwA.tkeep ((by tpres : TPres (setNotification (Z := Unit) n o)) σ r hr) hσ.1.1
  rcases ntfn with ⟨o, bt, nsc⟩
  cases o with
  | idleNtfn =>
    cases bt with
    | none => exact ns _
    | some tcb =>
      dsimp only
      refine HT.bind (Q := fun st σ => ((SwA σ ∧ SigQ n σ) ∧
          σ.kheap n = some (.notification { ntfnObj := .idleNtfn, ntfnBoundTcb := some tcb, ntfnSc := nsc })) ∧
          ∃ x, σ.kheap tcb = some (.tcb x) ∧ x.tcbState = st) ?_ fun st => ?_
      · show HT _ (threadGet (Z := Unit) Tcb.tcbState tcb) _
        exact HT.threadGet _ tcb fun σ hσ x hx => ⟨hσ, x, hx, rfl⟩
      refine HT.ite (fun hc => ?_) (fun hc => HT.mono (ns _) (fun σ h => h.1) (fun _ _ h => h))
      cases st with
      | blockedOnReceive ep rp q =>
        refine HT.bind (Q := fun _ => SwN tcb) (HT.mono (cancelIpcRecv_swn tcb) (fun σ h => ?_) (fun _ _ h => h))
          fun _ => wakeTail_swa tcb n badge
        obtain ⟨⟨⟨hS, -⟩, -⟩, x, hx, hst⟩ := h
        refine ⟨SwN.of_blocked hS fun y hy => ?_, fun y hy => ?_⟩
        all_goals
          rw [hx] at hy
          have := KernelObject.tcb.inj (Option.some.inj hy)
          subst this
        · rw [hst]; simp [runnable]
        · exact ⟨ep, rp, q, hst⟩
      | _ => simp [receiveBlocked] at hc
  | waitingNtfn q =>
    dsimp only
    unfold updateWaitingNtfn
    refine HT.bind (Q := fun _ σ => ((SwA σ ∧ SigQ n σ) ∧
        σ.kheap n = some (.notification { ntfnObj := .waitingNtfn q, ntfnBoundTcb := bt, ntfnSc := nsc })) ∧ q ≠ [])
      (HT.assert fun h σ hσ => ⟨hσ, h⟩) fun _ => ?_
    refine HT.pure_bind ?_
    refine HT.bind (Q := fun _ => SwN (the q.head?))
      (HT.mono (HT.swn (by unfold tcbNtfnDequeue; tpres) (the q.head?)) (fun σ h => ?_) (fun _ _ h => h))
      fun _ => wakeTail_swa _ n badge
    obtain ⟨⟨⟨hS, hq⟩, hk⟩, hne⟩ := h
    have hm : the q.head? ∈ q := by
      cases q with
      | nil => exact absurd rfl hne
      | cons a l => exact List.mem_cons_self
    obtain ⟨y, hy, hst⟩ := hq _ q _ hk rfl hm
    refine SwN.of_blocked hS fun x hx => ?_
    rw [hy] at hx
    have := KernelObject.tcb.inj (Option.some.inj hx)
    subst this
    rw [hst]; simp [runnable]
  | activeNtfn b => exact ns _

end

end Fl4ProofsA64.P3.Sched

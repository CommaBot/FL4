/-
P3 (aarch64, A64-P3 line RecvPreA): **`NBSendRecv` / `NBSendWait` whose send half is a signal that wakes a thread**
ends in `RecvPreA`.

* `OffQA c`: `c` is in no ready or release queue and is not the pending switch target.
* **`sendSignal_offQ`**: `send_signal` keeps `OffQA c` for a runnable `c`: the thread it wakes is blocked, so it is
  not `c`, and only the woken thread is queued, postponed or switched to.
* **`JSyscallA.nbSignalWakeEpiA`**: from the end record of a waking signal, the success epilogue ends in `RecvPreA`.
* **`JSyscallA.nbSignalWaitingFirstA`**, **`JSyscallA.nbSignalBoundFirstA`**: the two waking arms
  (`signalWaitingA`, `signalBoundRecvA`) as first halves.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3NBSendRecvA
import Fl4ProofsA64.P3.Stage3SigWakeRecA
import Fl4ProofsA64.P3.Stage3SigBoundRecA
import Fl4ProofsA64.P3.Stage3BodyCurA
import Fl4ProofsA64.P3.DelSinvLoopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Classical

noncomputable section

/-- `c` is in no ready or release queue and is not the pending switch target. -/
def OffQA (c : ObjRef) (σ : State Unit) : Prop :=
  (∀ d p, c ∉ σ.readyQueues d p) ∧ c ∉ σ.releaseQueue ∧ ∀ u, σ.schedulerAction = .switchThread u → u ≠ c

theorem OffQA.congr {c : ObjRef} {σ σ' : State Unit} (h : OffQA c σ) (hq : σ'.readyQueues = σ.readyQueues)
    (hr : σ'.releaseQueue = σ.releaseQueue) (ha : σ'.schedulerAction = σ.schedulerAction) : OffQA c σ' :=
  ⟨fun d p => by rw [hq]; exact h.1 d p, by rw [hr]; exact h.2.1, fun u e => h.2.2 u (ha ▸ e)⟩

theorem OffQA.tkeep {c : ObjRef} {σ σ' : State Unit} (k : TKeepA σ σ') (h : OffQA c σ) : OffQA c σ' := by
  obtain ⟨-, er, eq, -, ea, -⟩ := k
  exact h.congr eq er ea

theorem HT.offqT {α : Type} {m : SMonad Unit α} (h : TPres m) (c : ObjRef) : HT (OffQA c) m (fun _ => OffQA c) :=
  fun σ hσ r hr => hσ.tkeep (h σ r hr)

theorem threadSet_offq (c d : ObjRef) (f : Tcb → Tcb) :
    HT (OffQA c) (threadSet (Z := Unit) f d) (fun _ => OffQA c) :=
  fun σ hσ r hr => by
    obtain ⟨x, -, e⟩ := threadSet_spec hr
    rw [e]
    exact hσ.congr rfl rfl rfl

theorem setThreadState_offq (c d : ObjRef) (ts : ThreadState) :
    HT (OffQA c) (setThreadState (Z := Unit) d ts) (fun _ => OffQA c) := by
  unfold setThreadState setThreadStateAct
  refine HT.bind (Q := fun _ => OffQA c) (threadSet_offq c d _) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.gets _ fun σ h => h) fun cur => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.gets _ fun σ h => h) fun act => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.gets _ fun σ h => h) fun sch => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  unfold setSchedulerAction
  refine HT.modify _ fun σ h => ⟨h.1, h.2.1, fun u e => ?_⟩
  cases e

theorem possibleSwitchTo_offq {c d : ObjRef} (ne : d ≠ c) :
    HT (OffQA c) (possibleSwitchTo (Z := Unit) d) (fun _ => OffQA c) := fun σ hσ r hr => by
  obtain ⟨Q, A⟩ := possibleSwitchTo_memA d hr
  refine ⟨fun dm p h => ?_, ?_, fun u e => ?_⟩
  · rcases Q.2 dm p c h with h | h | h
    · exact hσ.1 dm p h
    · exact ne h.symm
    · exact hσ.2.2 c h.1 rfl
  · have er : r.2.releaseQueue = σ.releaseQueue := by rw [Q.1]
    rw [er]; exact hσ.2.1
  · rcases A with a | a | a
    · exact hσ.2.2 u (a ▸ e)
    · rw [a] at e; cases e
    · rw [a] at e; cases e; exact ne

theorem tcbSchedDequeue_offq (c t : ObjRef) :
    HT (OffQA c) (tcbSchedAction (Z := Unit) tcbSchedDequeue t) (fun _ => OffQA c) := fun σ hσ r hr => by
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, hq', hr⟩ := eqPres_mem hq hr
  have eq : q = σ.readyQueues d pr := by
    unfold getTcbQueue at hq'
    obtain ⟨z, hz, hq'⟩ := mem_bindA.1 hq'
    have ez : z = (σ.readyQueues, σ) := hz
    subst ez
    have := congrArg Prod.fst (show (q, σ) = (σ.readyQueues d pr, σ) from hq')
    exact this
  obtain ⟨q', hq'', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t q, σ) := hq''
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) := hr
  rw [er]
  refine ⟨fun d' p h => ?_, hσ.2.1, hσ.2.2⟩
  simp only at h
  split_ifs at h
  · unfold tcbSchedDequeue at h
    rw [eq] at h
    exact hσ.1 d pr (List.mem_filter.1 h).1
  · exact hσ.1 d' p h

theorem tcbReleaseEnqueue_offq {c t : ObjRef} (ne : t ≠ c) :
    HT (OffQA c) (tcbReleaseEnqueue (Z := Unit) t) (fun _ => OffQA c) := by
  unfold tcbReleaseEnqueue
  refine HT.bind (Q := fun q σ => OffQA c σ ∧ c ∉ q) (HT.gets _ fun σ h => ⟨h, h.2.1⟩) fun q => ?_
  refine HT.bind (Q := fun q' σ => OffQA c σ ∧ c ∉ q') ?_ fun q' => ?_
  · intro σ hσ r hr
    unfold readyTimesAppend at hr
    obtain ⟨hs, hm⟩ := orderedInsert_spec _ _ _ _ hr
    rw [hs]
    exact ⟨hσ.1, fun h => (hm c h).elim (fun e => ne e.symm) hσ.2⟩
  refine HT.bind (Q := fun _ => OffQA c) ?_ fun _ => ?_
  · unfold setReleaseQueue
    exact HT.modify _ fun σ h => ⟨h.1.1, h.2, h.1.2.2⟩
  · exact HT.when (fun _ => HT.modify _ fun σ h => h.congr rfl rfl rfl) (fun _ σ h => h)

/-- The SC `p` is not bound to `c`. -/
def ScNotA (c p : ObjRef) (σ : State Unit) : Prop :=
  ∀ y k, σ.kheap p = some (.schedContext y k) → y.scTcb ≠ some c

theorem postpone_offq (c p : ObjRef) :
    HT (fun σ => OffQA c σ ∧ ScNotA c p σ) (postpone (Z := Unit) p) (fun _ => OffQA c) := by
  unfold postpone
  refine HT.bind (Q := fun o σ => OffQA c σ ∧ o ≠ some c) ?_ fun o => ?_
  · intro σ hσ r hr
    obtain ⟨e, y, k, hk, hv⟩ := getScObjRef_mem hr
    rw [e, hv]
    exact ⟨hσ.1, hσ.2 y k hk⟩
  refine HT.bind (Q := fun t σ => OffQA c σ ∧ t ≠ c)
    (HT.assertOpt _ fun a e σ h => ⟨h.1, fun x => h.2 (by rw [e, x])⟩) fun t => ?_
  intro σ hσ r hr
  have ne : t ≠ c := hσ.2
  have tail : HT (OffQA c)
      (do tcbSchedAction (Z := Unit) tcbSchedDequeue t
          tcbReleaseEnqueue t
          NonDet.modify fun s => { s with reprogramTimer := true }) (fun _ => OffQA c) :=
    HT.bind (Q := fun _ => OffQA c) (tcbSchedDequeue_offq c t) fun _ =>
      HT.bind (Q := fun _ => OffQA c) (tcbReleaseEnqueue_offq ne) fun _ =>
        HT.modify _ fun σ h => h.congr rfl rfl rfl
  exact tail σ hσ.1 r hr

theorem schedContextResume_offq (c p : ObjRef) :
    HT (fun σ => OffQA c σ ∧ ScNotA c p σ) (schedContextResume (Z := Unit) p) (fun _ => OffQA c) := by
  let P : State Unit → Prop := fun σ => OffQA c σ ∧ ScNotA c p σ
  have keep : ∀ {α : Type} {m : SMonad Unit α}, PresR (@Eq (State Unit)) m → HT P m (fun _ => P) :=
    fun h σ hσ r hr => by rw [← h σ r hr]; exact hσ
  unfold schedContextResume
  refine HT.mono (P := P) (Q := fun _ => OffQA c) ?_ (fun σ h => h) (fun _ _ h => h)
  refine HT.bind (Q := fun _ => P) (keep (getSchedContext_eqPres p)) fun sc => ?_
  refine HT.bind (Q := fun _ => P) (HT.assertOpt _ fun a _ σ h => h) fun t => ?_
  refine HT.bind (Q := fun _ => P) (HT.gets _ fun σ h => h) fun sched => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h.1)
  refine HT.bind (Q := fun _ => P) (keep (threadGet_eqPres _ t)) fun ts => ?_
  refine HT.bind (Q := fun _ => P) (keep (getScRefillReady_eqPres p)) fun ready => ?_
  refine HT.bind (Q := fun _ => P) (keep (getScRefillSufficient_eqPres p 0)) fun suf => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h.1)
  refine HT.bind (Q := fun _ => P) (keep (threadGet_eqPres _ t)) fun dom => ?_
  refine HT.bind (Q := fun _ => P) (keep (threadGet_eqPres _ t)) fun prio => ?_
  refine HT.bind (Q := fun _ => P) (keep (by unfold getTcbQueue; eqpres)) fun q => ?_
  refine HT.bind (Q := fun _ => P) (HT.assert fun _ σ h => h) fun _ => ?_
  exact postpone_offq c p

theorem maybeDonateSc_offq {c d : ObjRef} (ne : d ≠ c) (n : ObjRef) :
    HT (OffQA c) (maybeDonateSc (Z := Unit) d n) (fun _ => OffQA c) := by
  unfold maybeDonateSc
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by unfold getTcbObjRef; tpres) c) fun scOpt => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by unfold getNtfnObjRef getSkObjRef; tpres) c) fun nsc => ?_
  cases nsc with
  | none => exact HT.pure () (fun σ h => h)
  | some p =>
    show HT _ ((do let scTcb ← getScObjRef SchedContext.scTcb p
                   NonDet.when (scTcb = none) (do schedContextDonate p d; schedContextResume p))) _
    refine HT.bind (Q := fun o σ => OffQA c σ ∧ (o = none → ∀ y k, σ.kheap p = some (.schedContext y k) → y.scTcb = none))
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
    refine HT.bind (Q := fun _ σ => OffQA c σ ∧ ScNotA c p σ) ?_ fun _ => schedContextResume_offq c p
    intro σ hσ r hr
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
    obtain ⟨y5, k5, -, e5⟩ := setScTcb_spec h5
    have e5' : σ3 = { σ with kheap := (Function.update σ.kheap p
        (some (.schedContext (scTcbUpdate (fun _ => some d) y5) k5))) } := e5
    have h6' : r ∈ (threadSet (Z := Unit) (fun x => tcbSchedContextUpdate (fun _ => some p) x) d σ3).1 := h6
    obtain ⟨x6, -, e6⟩ := threadSet_spec h6'
    rw [e6]
    refine ⟨by rw [e5']; exact hσ.1.congr rfl rfl rfl, fun y' k' hy' => ?_⟩
    have hy'' : Function.update σ3.kheap d (some (.tcb (tcbSchedContextUpdate (fun _ => some p) x6))) p =
        some (.schedContext y' k') := hy'
    by_cases e : p = d
    · rw [e, Function.update_self] at hy''
      cases hy''
    · rw [Function.update_of_ne e, e5'] at hy''
      simp only [Function.update_self] at hy''
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy'')
      exact fun h => ne (Option.some.inj h)

theorem replyUnlinkTcb_offq (c d r : ObjRef) :
    HT (OffQA c) (replyUnlinkTcb (Z := Unit) d r) (fun _ => OffQA c) := by
  unfold replyUnlinkTcb
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by tpres) c) fun _ => ?_
  exact setThreadState_offq c d _

theorem cancelIpcRecv_offq (c d : ObjRef) :
    HT (fun σ => OffQA c σ ∧ RecvSt d σ) (cancelIpc (Z := Unit) d) (fun _ => OffQA c) := by
  unfold cancelIpc
  refine HT.bind (Q := fun st σ => OffQA c σ ∧ ∃ ep rp q, st = .blockedOnReceive ep rp q) ?_ fun st => ?_
  · show HT _ (threadGet (Z := Unit) Tcb.tcbState d) _
    exact HT.threadGet _ d fun σ hσ x hx => ⟨hσ.1, hσ.2 x hx⟩
  refine HT.bind (Q := fun _ σ => OffQA c σ ∧ ∃ ep rp q, st = .blockedOnReceive ep rp q)
    (fun σ hσ r hr => ⟨threadSet_offq c d _ σ hσ.1 r hr, hσ.2⟩) fun _ => ?_
  cases st with
  | blockedOnReceive ep rp q =>
    dsimp only
    refine HT.mono (P := OffQA c) (Q := fun _ => OffQA c) ?_ (fun σ h => h.1) (fun _ _ h => h)
    unfold blockedCancelIpc getBlockingObject
    refine HT.bind (Q := fun _ => OffQA c) (HT.assertOpt _ fun a _ σ h => h) fun p => ?_
    refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by unfold tcbEpDequeue; tpres) c) fun _ => ?_
    cases rp with
    | none => exact setThreadState_offq c d _
    | some r =>
      dsimp only
      exact HT.bind (Q := fun _ => OffQA c) (replyUnlinkTcb_offq c d r) fun _ => setThreadState_offq c d _
  | _ => exact fun σ hσ _ _ => absurd hσ.2 (by rintro ⟨ep, rp, q, h⟩; cases h)

theorem wakeTail_offq {c d : ObjRef} (ne : d ≠ c) (n : ObjRef) (badge : Badge) :
    HT (OffQA c)
      (do setThreadState (Z := Unit) d .running
          asUser d (setRegister badge_register badge)
          maybeDonateSc d n
          let sched ← NonDet.gets (schedulable d)
          NonDet.when sched <| possibleSwitchTo d
          let scopt ← getTcbObjRef Tcb.tcbSchedContext d
          ifSporadicCurScTestRefillUnblockCheck scopt)
      (fun _ => OffQA c) := by
  refine HT.bind (Q := fun _ => OffQA c) (setThreadState_offq c d _) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by tpres) c) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQA c) (maybeDonateSc_offq ne n) fun _ => ?_
  refine HT.bind (Q := fun _ => OffQA c) (HT.gets _ fun σ h => h) fun sched => ?_
  refine HT.bind (Q := fun _ => OffQA c) ?_ fun _ => ?_
  · exact HT.when (fun _ => possibleSwitchTo_offq ne) (fun _ σ h => h)
  refine HT.bind (Q := fun _ => OffQA c) (HT.offqT (by unfold getTcbObjRef; tpres) c) fun _ => ?_
  exact HT.offqT (by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres) c

/-- **`send_signal` keeps `OffQA c`** of a runnable `c` (module docstring). -/
theorem sendSignal_offQ (c n : ObjRef) (badge : Badge) :
    HT (fun σ => OffQA c σ ∧ (∃ x, σ.kheap c = some (.tcb x) ∧ runnable x.tcbState = true) ∧ SigQ n σ)
      (sendSignal (Z := Unit) n badge) (fun _ => OffQA c) := by
  unfold sendSignal
  let P : State Unit → Prop := fun σ =>
    OffQA c σ ∧ (∃ x, σ.kheap c = some (.tcb x) ∧ runnable x.tcbState = true) ∧ SigQ n σ
  refine HT.bind (Q := fun ntfn σ => P σ ∧ σ.kheap n = some (.notification ntfn)) ?_ fun ntfn => ?_
  · intro σ hσ r hr
    obtain ⟨hk, hs⟩ := getNotification_mem hr
    obtain ⟨a, s'⟩ := r
    simp only at hk hs ⊢
    subst hs
    exact ⟨hσ, hk⟩
  have ns : ∀ (o : Notification), HT (fun σ => P σ ∧ σ.kheap n = some (.notification ntfn))
      (setNotification (Z := Unit) n o) (fun _ => OffQA c) := fun o σ hσ r hr =>
    OffQA.tkeep ((by tpres : TPres (setNotification (Z := Unit) n o)) σ r hr) hσ.1.1
  rcases ntfn with ⟨o, bt, nsc⟩
  cases o with
  | idleNtfn =>
    cases bt with
    | none => exact ns _
    | some tcb =>
      dsimp only
      refine HT.bind (Q := fun st σ => (P σ ∧
          σ.kheap n = some (.notification { ntfnObj := .idleNtfn, ntfnBoundTcb := some tcb, ntfnSc := nsc })) ∧
          ∃ x, σ.kheap tcb = some (.tcb x) ∧ x.tcbState = st) ?_ fun st => ?_
      · show HT _ (threadGet (Z := Unit) Tcb.tcbState tcb) _
        exact HT.threadGet _ tcb fun σ hσ x hx => ⟨hσ, x, hx, rfl⟩
      refine HT.ite (fun hc => ?_) (fun hc => HT.mono (ns _) (fun σ h => h.1) (fun _ _ h => h))
      cases st with
      | blockedOnReceive ep rp q =>
        by_cases e : tcb = c
        · intro σ hσ r _
          obtain ⟨⟨⟨-, ⟨x, hx, hr⟩, -⟩, -⟩, y, hy, hs⟩ := hσ
          rw [e, hx] at hy
          obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
          rw [hs] at hr
          simp [runnable] at hr
        refine HT.bind (Q := fun _ => OffQA c) (HT.mono (cancelIpcRecv_offq c tcb) (fun σ h => ?_) (fun _ _ h => h))
          fun _ => wakeTail_offq e n badge
        obtain ⟨⟨⟨hq, -, -⟩, -⟩, x, hx, hst⟩ := h
        refine ⟨hq, fun y hy => ?_⟩
        rw [hx] at hy
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
        exact ⟨ep, rp, q, hst⟩
      | _ => simp [receiveBlocked] at hc
  | waitingNtfn q =>
    dsimp only
    unfold updateWaitingNtfn
    refine HT.bind (Q := fun _ σ => (P σ ∧
        σ.kheap n = some (.notification { ntfnObj := .waitingNtfn q, ntfnBoundTcb := bt, ntfnSc := nsc })) ∧ q ≠ [])
      (HT.assert fun h σ hσ => ⟨hσ, h⟩) fun _ => ?_
    refine HT.pure_bind ?_
    by_cases e : the q.head? = c
    · intro σ hσ r _
      obtain ⟨⟨⟨-, ⟨x, hx, hr⟩, hS⟩, hk⟩, hne⟩ := hσ
      have hm : the q.head? ∈ q := by
        cases q with
        | nil => exact absurd rfl hne
        | cons a l => exact List.mem_cons_self
      obtain ⟨y, hy, hs⟩ := hS _ q _ hk rfl hm
      rw [e, hx] at hy
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
      rw [hs] at hr
      simp [runnable] at hr
    refine HT.bind (Q := fun _ => OffQA c)
      (HT.mono (HT.offqT (by unfold tcbNtfnDequeue; tpres) c) (fun σ h => h.1.1.1) (fun _ _ h => h))
      fun _ => wakeTail_offq e n badge
  | activeNtfn b => exact ns _

end

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **From the end record of a waking signal to `RecvPreA`** (module docstring). -/
theorem JSyscallA.nbSignalWakeEpiA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {xc : Tcb} (hkc : σ.kheap σ.curThread = some (.tcb xc)) {p : ObjRef} {b : Badge}
    {σ2 : State Unit} {s2 : S}
    (hm : ((), σ2) ∈ (sendSignal (Z := Unit) p b (stUpdA σ σ.curThread xc .restart)).1)
    (hI : FIA (stUpdA σ σ.curThread xc .restart)) (hD : RqDomPrio (stUpdA σ σ.curThread xc .restart))
    (hid : IdleSt (stUpdA σ σ.curThread xc .restart)) (hQ : SigQ p (stUpdA σ σ.curThread xc .restart))
    {Q1 : U64 → U64 → List U64} {R1 : U64 → List U64}
    (J2 : JStage3A st AR { Z with Q := Q1, R := R1 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m) :
    getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
    ∃ σ3 s3, ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have P0' := J.toRecvPreA
  have B := Sched.BodyEndA.ofSignalA J hkc hm hI hD hid hQ J2.sr.inv J2.sinv.zc
  have thr : σ2.curThread = σ.curThread := B.2
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hk1 : σ1.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) := by
    simp [hσ1, stUpdA, setObjA]
  have BK : BKeepA σ1 σ2 := sendSignal_bkA p b _ _ hm
  have hxsc : xc.tcbSchedContext = some σ.curSc := by
    obtain ⟨y, hy, e, -⟩ := J.curInv.tcb
    rw [hkc] at hy
    cases hy
    exact e
  have CB : CurBA σ2 := by
    refine sendSignal_curBA p b σ1 ⟨⟨_, hk1, hxsc⟩, fun x hx => ?_, hQ⟩ _ hm
    have hx' : σ1.kheap σ.curThread = some (.tcb x) := hx
    rw [hk1] at hx'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
    rfl
  have off1 : OffQA σ.curThread σ1 :=
    ⟨fun d p => P0'.noQ d p, P0'.notRel, fun u e => absurd e (J.noSwitch u)⟩
  have off2 : OffQA σ.curThread σ2 := sendSignal_offQ σ.curThread p b σ1 ⟨off1, ⟨_, hk1, rfl⟩, hQ⟩ _ hm
  have ST := sendSignal_ctStMA p b _ hk1 (Or.inr (Or.inl rfl)) hI hD hid hQ hm
  obtain ⟨x2, hk2, hsc2⟩ := CB
  have hk2c : σ2.kheap σ.curThread = some (.tcb x2) := thr ▸ hk2
  have hst2 : x2.tcbState = .restart := ST x2 hk2c
  have csc2 : σ2.curSc = σ.curSc := BK.csc
  have act2 : ∀ sc, x2.tcbSchedContext = some sc → ScActiveAtA σ2 sc := fun sc hs => by
    have e : σ2.curSc = sc := Option.some.inj (hsc2.symm.trans hs)
    subst e
    obtain ⟨y', k, hy'⟩ := J2.sinv.curSc
    refine ⟨y', k, hy', ?_⟩
    obtain ⟨y, hy, -, e2⟩ := BK.sc y' k (by
      show σ2.kheap σ.curSc = _
      rw [← csc2]; exact hy')
    have ne : σ.curSc ≠ σ.curThread := fun e => by
      obtain ⟨y0, j, h0⟩ := J.curInv.sc
      rw [e, hkc] at h0; cases h0
    have hy0 : σ.kheap σ.curSc = some (.schedContext y k) := by
      have : σ1.kheap σ.curSc = some (.schedContext y k) := hy
      simpa [hσ1, stUpdA, setObjA, Function.update_of_ne ne] using this
    obtain ⟨z, j, hz, ha⟩ := P0'.scAct xc _ hkc hxsc
    rw [hy0] at hz
    obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hz)
    unfold scActive at ha ⊢
    rw [e2]; exact ha
  have get2 : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) := by
    rw [← hst2]; exact threadGet_eqA Tcb.tcbState hk2c
  obtain ⟨σ3, s3, mem3, hstate, eRun, haft, hcur3, c3, own3, Q3, R3, P3⟩ :=
    J.epiBridgeA hA hPl J2 B.1 thr hk2 hst2 (fun d p => by rw [thr]; exact off2.1 d p) (by rw [thr]; exact off2.2.1)
      act2 (fun e => off2.2.2 _ e thr)
  refine ⟨get2, σ3, s3, mem3, hstate, eRun, haft, hcur3, fun x hx => ?_, Q3, R3, P3⟩
  rw [own3 x hx, c3]
  exact hsc2

set_option maxHeartbeats 2000000 in
/-- **`NBSendRecv` / `NBSendWait` as a signal on a waiting notification ends in `RecvPreA`** (module docstring). -/
theorem JSyscallA.nbSignalWaitingFirstA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {q : List ObjRef} (hw : x.ntfnObj = .waitingNtfn q) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1 ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨xc, σ1, σ2, s2, hkc, hσ1, hsp, hsig, hdec, ⟨hI, hD, hid, hQ⟩, Q1, R1, J2⟩ :=
    J.signalWaitingA hA hM hPl hfm hCs h1 hn hmb hmax htu (lbl := lbl) (len := len) (buf := buf) (blk := blk)
      (call := call) (don := don) (fp := fp) hslot hcov hcap hext hSC hp hk hw
  subst hσ1
  obtain ⟨get2, σ3, s3, mem3, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩ :=
    J.nbSignalWakeEpiA hA hPl hkc hsig hI hD hid hQ J2
  exact ⟨xc, _, σ2, σ3, s2, s3, hkc, rfl, hsp, hsig, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩

set_option maxHeartbeats 2000000 in
/-- **`NBSendRecv` / `NBSendWait` as a signal to a bound receiver ends in `RecvPreA`** (module docstring). -/
theorem JSyscallA.nbSignalBoundFirstA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn) {t : ObjRef} (hb : x.ntfnBoundTcb = some t) {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt)) {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload}
    (hs : xt.tcbState = .blockedOnReceive e' ro d) :
    ∃ xc σ1 σ2 σ3 s2 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1 ∧
      getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) ∧
      ((), σ3) ∈ (setThreadState (Z := Unit) σ.curThread .running σ2).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      obj.Tcb.state st (L.curW s) s2 = ok sched.TS_RESTART ∧
      sched.set_thread_state st s2 (L.curW s) sched.TS_RUNNING = ok s3 ∧
      syscall.after_invocation st ar s3 a (.Ok ()) = ok (true, s3, a) ∧
      L.curW s3 = L.curW s ∧
      (∀ x, σ3.kheap σ3.curThread = some (.tcb x) → x.tcbSchedContext = some σ3.curSc) ∧
      ∃ Q Rl, RecvPreA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m := by
  obtain ⟨xc, σ1, σ2, s2, hkc, hσ1, hsp, hsig, hdec, ⟨hI, hD, hid, hQ⟩, Q1, R1, J2⟩ :=
    J.signalBoundRecvA hA hM hPl hfm hCs h1 hn hmb hmax htu (lbl := lbl) (len := len) (buf := buf) (blk := blk)
      (call := call) (don := don) (fp := fp) hslot hcov hcap hext hSC hp hk hidle hb hkt hs
  subst hσ1
  obtain ⟨get2, σ3, s3, mem3, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩ :=
    J.nbSignalWakeEpiA hA hPl hkc hsig hI hD hid hQ J2
  exact ⟨xc, _, σ2, σ3, s2, s3, hkc, rfl, hsp, hsig, get2, mem3, hdec, hstate, eRun, haft, hcur3, own3, Q3, R3, P3⟩

end

end

end Fl4ProofsA64.P3

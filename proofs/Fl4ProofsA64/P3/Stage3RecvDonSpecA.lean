/-
P3 (aarch64, A64-P3 line RecvPreA): **the spec tail of an active receive that donates** to a passive receiver
(`maybe_donate_sc`, then a body `k` that reads the receiver's SC: the sporadic unblock check).

* **`donTail_loopA`**, **`donTail_fiaA`**, **`donTail_swA`**: `LoopInvA`, `FIA` and `SwA` across it.
* **`donTail_notRelA`**: a thread other than the receiver does not enter the release queue.
* `completeSpecBodyA`'s preservation instances.

Used by `waitActiveA` (`specRecvTail`) and `recvBoundActiveA` (`specCompleteTailA`). No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3WakeInvA
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.Stage3NBSignalWakeA
import Fl4ProofsA64.P3.ScRecvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- `c` is not in the release queue. -/
def NotRelA (c : ObjRef) (σ : State Unit) : Prop := c ∉ σ.releaseQueue

theorem HT.notRelT {α : Type} {m : SMonad Unit α} (h : TPres m) (c : ObjRef) :
    HT (NotRelA c) m (fun _ => NotRelA c) := fun σ hσ r hr => by
  obtain ⟨-, er, -⟩ := h σ r hr
  unfold NotRelA at hσ ⊢
  rw [er]; exact hσ

theorem tcbSchedDequeue_notRel (c t : ObjRef) :
    HT (NotRelA c) (tcbSchedAction (Z := Unit) tcbSchedDequeue t) (fun _ => NotRelA c) := fun σ hσ r hr => by
  unfold tcbSchedAction at hr
  obtain ⟨d, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  obtain ⟨pr, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  have hq : PresR (@Eq (State Unit)) (getTcbQueue (Z := Unit) d pr) := by unfold getTcbQueue; eqpres
  obtain ⟨q, -, hr⟩ := eqPres_mem hq hr
  obtain ⟨q', hq', hr⟩ := mem_bindA.1 hr
  have eq' : q' = (tcbSchedDequeue t q, σ) := hq'
  subst eq'
  have er : r = ((), { σ with readyQueues := fun d' p =>
      if d' = d ∧ p = pr then tcbSchedDequeue t q else σ.readyQueues d' p }) := hr
  rw [er]
  exact hσ

theorem postpone_notRel (c p : ObjRef) :
    HT (fun σ => NotRelA c σ ∧ ScNotA c p σ) (postpone (Z := Unit) p) (fun _ => NotRelA c) := by
  unfold postpone
  refine HT.bind (Q := fun o σ => NotRelA c σ ∧ o ≠ some c) ?_ fun o => ?_
  · intro σ hσ r hr
    obtain ⟨e, y, k, hk, hv⟩ := getScObjRef_mem hr
    rw [e, hv]
    exact ⟨hσ.1, hσ.2 y k hk⟩
  refine HT.bind (Q := fun t σ => NotRelA c σ ∧ t ≠ c)
    (HT.assertOpt _ fun a e σ h => ⟨h.1, fun x => h.2 (by rw [e, x])⟩) fun t => ?_
  intro σ hσ r hr
  have ne : t ≠ c := hσ.2
  have enq : HT (NotRelA c) (tcbReleaseEnqueue (Z := Unit) t) (fun _ => NotRelA c) := by
    unfold tcbReleaseEnqueue
    refine HT.bind (Q := fun q σ => NotRelA c σ ∧ c ∉ q) (HT.gets _ fun σ h => ⟨h, h⟩) fun q => ?_
    refine HT.bind (Q := fun q' σ => NotRelA c σ ∧ c ∉ q') ?_ fun q' => ?_
    · intro σ hσ r hr
      unfold readyTimesAppend at hr
      obtain ⟨hs, hm⟩ := orderedInsert_spec _ _ _ _ hr
      rw [hs]
      exact ⟨hσ.1, fun h => (hm c h).elim (fun e => ne e.symm) hσ.2⟩
    refine HT.bind (Q := fun _ => NotRelA c) ?_ fun _ => ?_
    · unfold setReleaseQueue
      exact HT.modify _ fun σ h => h.2
    · exact HT.when (fun _ => HT.modify _ fun σ h => h) (fun _ σ h => h)
  have tail : HT (NotRelA c)
      (do tcbSchedAction (Z := Unit) tcbSchedDequeue t
          tcbReleaseEnqueue t
          NonDet.modify fun s => { s with reprogramTimer := true }) (fun _ => NotRelA c) :=
    HT.bind (Q := fun _ => NotRelA c) (tcbSchedDequeue_notRel c t)
      fun _ => HT.bind (Q := fun _ => NotRelA c) enq fun _ => HT.modify _ fun σ h => h
  exact tail σ hσ.1 r hr

theorem schedContextResume_notRel (c p : ObjRef) :
    HT (fun σ => NotRelA c σ ∧ ScNotA c p σ) (schedContextResume (Z := Unit) p) (fun _ => NotRelA c) := by
  let P : State Unit → Prop := fun σ => NotRelA c σ ∧ ScNotA c p σ
  have keep : ∀ {α : Type} {m : SMonad Unit α}, PresR (@Eq (State Unit)) m → HT P m (fun _ => P) :=
    fun h σ hσ r hr => by rw [← h σ r hr]; exact hσ
  unfold schedContextResume
  refine HT.mono (P := P) (Q := fun _ => NotRelA c) ?_ (fun σ h => h) (fun _ _ h => h)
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
  exact postpone_notRel c p

theorem maybeDonateSc_notRel {c d : ObjRef} (ne : d ≠ c) (n : ObjRef) :
    HT (NotRelA c) (maybeDonateSc (Z := Unit) d n) (fun _ => NotRelA c) := by
  unfold maybeDonateSc
  refine HT.bind (Q := fun _ => NotRelA c) (HT.notRelT (by unfold getTcbObjRef; tpres) c) fun scOpt => ?_
  refine HT.when (fun _ => ?_) (fun _ σ h => h)
  refine HT.bind (Q := fun _ => NotRelA c) (HT.notRelT (by unfold getNtfnObjRef getSkObjRef; tpres) c) fun nsc => ?_
  cases nsc with
  | none => exact HT.pure () (fun σ h => h)
  | some p =>
    show HT _ ((do let scTcb ← getScObjRef SchedContext.scTcb p
                   NonDet.when (scTcb = none) (do schedContextDonate p d; schedContextResume p))) _
    refine HT.bind (Q := fun o σ => NotRelA c σ ∧ (o = none → ∀ y k, σ.kheap p = some (.schedContext y k) → y.scTcb = none))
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
    refine HT.bind (Q := fun _ σ => NotRelA c σ ∧ ScNotA c p σ) ?_ fun _ => schedContextResume_notRel c p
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
    refine ⟨by rw [e5']; exact (show NotRelA c σ from hσ.1), fun y' k' hy' => ?_⟩
    have hy'' : Function.update σ3.kheap d (some (.tcb (tcbSchedContextUpdate (fun _ => some p) x6))) p =
        some (.schedContext y' k') := hy'
    by_cases e : p = d
    · rw [e, Function.update_self] at hy''
      cases hy''
    · rw [Function.update_of_ne e, e5'] at hy''
      simp only [Function.update_self] at hy''
      obtain ⟨rfl, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy'')
      exact fun h => ne (Option.some.inj h)

instance (o : Option ObjRef) (n : ObjRef) : SPresInst (completeSpecBodyA o n) :=
  ⟨by
    unfold completeSpecBodyA getNtfnObjRef getSkObjRef
    cases o <;> simp only [NonDet.maybeM] <;> spres⟩
instance (o : Option ObjRef) (n : ObjRef) : QInst (completeSpecBodyA o n) :=
  ⟨by
    unfold completeSpecBodyA getNtfnObjRef getSkObjRef
    cases o <;> simp only [NonDet.maybeM] <;> qpres⟩
instance (o : Option ObjRef) (n : ObjRef) : WkInst (completeSpecBodyA o n) :=
  ⟨by
    unfold completeSpecBodyA getNtfnObjRef getSkObjRef
    cases o <;> simp only [NonDet.maybeM] <;> wkpres⟩
instance (o : Option ObjRef) (n : ObjRef) : TPresInst (completeSpecBodyA o n) :=
  ⟨by
    unfold completeSpecBodyA getNtfnObjRef getSkObjRef
    cases o <;> simp only [NonDet.maybeM] <;> tpres⟩

theorem completeSpecBodyA_refK (o : Option ObjRef) (n : ObjRef) : PresR RefK (completeSpecBodyA o n) := by
  unfold completeSpecBodyA
  cases o with
  | none => exact PresR.pure _
  | some p =>
    show PresR RefK (_ >>= _)
    refine PresR.bind (eqPres_refK (getSchedContext_eqPres p)) (fun _ => ?_)
    refine PresR.when ?_
    refine PresR.bind (eqPres_refK (by unfold getNtfnObjRef getSkObjRef; eqpres)) (fun _ => ?_)
    exact PresR.bind (PresR.gets _) (fun _ => PresR.when (refillUnblockCheck_refK p))

/-- The spec tail: donate, read the receiver's SC, run `k`. -/
def donTailA (t np : ObjRef) (k : Option ObjRef → SMonad Unit Unit) : SMonad Unit Unit := do
  maybeDonateSc t np
  let o ← getTcbObjRef Tcb.tcbSchedContext t
  k o

theorem donTail_loopA {m : McState} {n : Nat} (t np : ObjRef) {k : Option ObjRef → SMonad Unit Unit}
    (hk : ∀ o, PresR RefK (k o)) {σ σ' : State Unit} (h : LoopInvA σ m n)
    (ht : t ≠ σ.idleThread) {y : Notification} (hkn : σ.kheap np = some (.notification y))
    (hsc : ∀ sc, y.ntfnSc = some sc → sc ≠ idleScPtr) (hnr : t ∉ σ.releaseQueue)
    (hsuf : y.ntfnSc = some σ.curSc → ∀ y k, σ.kheap σ.curSc = some (.schedContext y k) → scActive y = true →
      refillSufficient 0 (refillHd y) = true)
    (hr : ((), σ') ∈ (donTailA t np k σ).1) : LoopInvA σ' m n := by
  unfold donTailA at hr
  obtain ⟨u, hu, hr⟩ := mem_bindA.1 hr
  have D := maybeDonateSc_stepA t np h ht hkn hsc hnr hsuf hu
  obtain ⟨o, -, hr⟩ := eqPres_mem (threadGet_eqPres _ t) hr
  exact D.inv.refK (hk o u.2 _ hr)

theorem donTail_fiaA (t np : ObjRef) {k : Option ObjRef → SMonad Unit Unit} (hk : ∀ o, TPres (k o))
    {σ σ' : State Unit} (h : FIA σ) (hq : RqDomPrio σ) {ts : ThreadState} (hts : BlockedTsA ts = false)
    (hst : StIs t ts σ)
    (hr : ((), σ') ∈ (donTailA t np k σ).1) : FIA σ' := by
  have T : HT (fun σ => FIA σ ∧ RqDomPrio σ ∧ True ∧ StIs t ts σ) (donTailA t np k)
      (fun _ σ => FIA σ ∧ True) := by
    unfold donTailA
    refine HT.bind (maybeDonateSc_fia t np hts (fun _ => True)
      ⟨fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => trivial⟩) fun _ => ?_
    refine HT.ofTPres (PresR.bind (by unfold getTcbObjRef; tpres) hk) (fun _ => True) (fun _ _ _ h => h)
  exact (T σ ⟨h, hq, trivial, hst⟩ _ hr).1

theorem donTail_swA (t np : ObjRef) {k : Option ObjRef → SMonad Unit Unit} (hk : ∀ o, TPres (k o))
    {σ σ' : State Unit} (h : SwN t σ) (hr : ((), σ') ∈ (donTailA t np k σ).1) : SwA σ' := by
  have T : HT (SwN t) (donTailA t np k) (fun _ => SwN t) := by
    unfold donTailA
    refine HT.bind (maybeDonateSc_swn t np) fun _ => ?_
    exact HT.swn (PresR.bind (by unfold getTcbObjRef; tpres) hk) t
  exact (T σ h _ hr).swa

theorem donTail_notRelA {c t : ObjRef} (ne : t ≠ c) (np : ObjRef) {k : Option ObjRef → SMonad Unit Unit}
    (hk : ∀ o, TPres (k o)) {σ σ' : State Unit} (h : c ∉ σ.releaseQueue)
    (hr : ((), σ') ∈ (donTailA t np k σ).1) : c ∉ σ'.releaseQueue := by
  have T : HT (NotRelA c) (donTailA t np k) (fun _ => NotRelA c) := by
    unfold donTailA
    refine HT.bind (maybeDonateSc_notRel ne np) fun _ => ?_
    exact HT.notRelT (PresR.bind (by unfold getTcbObjRef; tpres) hk) c
  exact T σ h _ hr

end

end Fl4ProofsA64.P3.Sched

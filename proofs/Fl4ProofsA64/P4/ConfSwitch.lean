/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, donation round 1: `possibleSwitchTo` of a thread with a scheduling context**
(`ConfDonate` for the queue steps). With no scheduling context `possibleSwitchTo` is a no-op (the Send and Receive partner branches
used that); with one it enqueues the thread, reschedules, or sets the scheduler action.

The thread is the subject's partner (readable), so its domain and release-queue membership are equal in both runs; the queue it
enters is an observed domain's (equal queues, the same function) or an unobserved one's. **Scope: `NoSwitch`** ([S], removal line not
yet set), see `ConfDonate`. No other premise; no [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfDonate

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

/-- The state after `possibleSwitchTo target`, `x` the TCB of `target`. -/
def swStep (σ : State Z) (target : ObjRef) (x : Tcb) : State Z :=
  if x.tcbSchedContext ≠ none ∧ target ∉ σ.releaseQueue then
    if x.tcbDomain ≠ σ.curDomain then rqMap σ x.tcbDomain x.tcbPriority (tcbSchedEnqueue target)
    else if σ.schedulerAction ≠ .resumeCurThread then
      rqMap (schedUpd σ .chooseNewThread) x.tcbDomain x.tcbPriority (tcbSchedEnqueue target)
    else schedUpd σ (.switchThread target)
  else σ

theorem getTcbObjRef_eq {σ : State Z} {f : Tcb → Option ObjRef} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) :
    getTcbObjRef (Z := Z) f p σ = ({(f x, σ)}, False) := threadGet_eq f hk

theorem possibleSwitchTo_eq {σ : State Z} {target : ObjRef} {x : Tcb} (hk : σ.kheap target = some (.tcb x)) (hq : NoSwitch σ) :
    possibleSwitchTo (Z := Z) target σ = ({((), swStep σ target x)}, False) := by
  unfold possibleSwitchTo
  rw [nd_bind_one (getTcbObjRef_eq hk), nd_gets_bind]
  unfold NonDet.when swStep
  by_cases h : x.tcbSchedContext ≠ none ∧ ¬ inReleaseQueue target σ = true
  · have h' : x.tcbSchedContext ≠ none ∧ target ∉ σ.releaseQueue := ⟨h.1, fun m => h.2 (by simp [inReleaseQueue, m])⟩
    rw [if_pos h, if_pos h']
    simp only [nd_gets_bind]
    rw [nd_bind_one (threadGet_eq _ hk), nd_gets_bind]
    by_cases h1 : x.tcbDomain ≠ σ.curDomain
    · rw [if_pos h1, if_pos h1]; exact tcbSchedAction_eq _ hk
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : σ.schedulerAction ≠ .resumeCurThread
      · rw [if_pos h2, if_pos h2, nd_bind_one (rescheduleRequired_eq hq)]
        exact tcbSchedAction_eq _ (show (schedUpd σ .chooseNewThread).kheap target = _ from hk)
      · rw [if_neg h2, if_neg h2]; rfl
  · have h' : ¬(x.tcbSchedContext ≠ none ∧ target ∉ σ.releaseQueue) := fun c => h ⟨c.1, by simp [inReleaseQueue, c.2]⟩
    rw [if_neg h, if_neg h']
    exact np σ

/-- Membership of a readable thread in the release queue is the same in both runs. -/
theorem releaseQueue_mem_equiv {aag : PASA L} {s t : State Z} (hI : ReadsEquiv aag s t) {p : ObjRef} (hp : aag.canRead p) :
    p ∈ s.releaseQueue ↔ p ∈ t.releaseQueue := by
  have e := hI.releaseQueue
  have h : ∀ q : List ObjRef, p ∈ q ↔ p ∈ q.filter (fun x => decide (SubjectReads aag.policy aag.subject (aag.objAbs x))) := by
    intro q
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun m => ⟨m, hp⟩, fun m => m.1⟩
  rw [h s.releaseQueue, h t.releaseQueue, e]

/-- **`possibleSwitchTo` of the subject's readable partner keeps the equivalences.** -/
theorem swStep_equiv {aag : PASA L} {l : L} {s t : State Z} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {target : ObjRef} {xs xt : Tcb} (hp : aag.canRead target) (hs : s.kheap target = some (.tcb xs))
    (ht : t.kheap target = some (.tcb xt)) :
    ReadsEquiv aag (swStep s target xs) (swStep t target xt) ∧ AffectsEquiv aag l (swStep s target xs) (swStep t target xt) := by
  have e : xs = xt := by
    have c := kheap_eq_of_obs hI hA (Or.inl hp)
    rw [hs, ht] at c
    simpa using c
  subst e
  have hm := releaseQueue_mem_equiv hI hp
  unfold swStep
  rw [← hI.curDomain, ← hI.schedulerAction]
  by_cases h : xs.tcbSchedContext ≠ none ∧ target ∉ s.releaseQueue
  · have h' : xs.tcbSchedContext ≠ none ∧ target ∉ t.releaseQueue := ⟨h.1, fun m => h.2 (hm.2 m)⟩
    rw [if_pos h, if_pos h']
    by_cases h1 : xs.tcbDomain ≠ s.curDomain
    · rw [if_pos h1, if_pos h1]; exact rqMap_equiv hI hA _ _ _
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : s.schedulerAction ≠ .resumeCurThread
      · rw [if_pos h2, if_pos h2]
        exact rqMap_equiv (hI.schedUpd_same _) (hA.schedUpd_any _ _) _ _ _
      · rw [if_neg h2, if_neg h2]
        exact ⟨hI.schedUpd_same _, hA.schedUpd_any _ _⟩
  · have h' : ¬(xs.tcbSchedContext ≠ none ∧ target ∉ t.releaseQueue) := fun c => h ⟨c.1, fun m => c.2 (hm.1 m)⟩
    rw [if_neg h, if_neg h']
    exact ⟨hI, hA⟩

end

end Fl4ProofsA64.P4

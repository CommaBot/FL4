/-
P4 (DESIGN.md §9), confidentiality **C3b/C3c, donation round 1: the scheduler and scheduling-context steps** (`schedContextDonate`,
`bindScReply`, `tcbSchedAction`, `tcbReleaseRemove`, `testReschedule`).

Every step is a state function (`rqMap`, `relDeq`, `schedUpd`, `updK`) with its outcome equation, and the state function keeps
`ReadsEquiv` / `AffectsEquiv`: a ready-queue change is the same function of the queue of an observed domain in both runs
(`rqMap_equiv`), an object write is the same object when observed (`write2_equiv`).

**Scope preconditions (named, [S]).** `NoSwitch`: the scheduler action is not `switchThread` (the reschedule then reads the refills
of the target and asserts them; removed by the scheduler line, not by round 2). No other premise; no [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSendPartner
import Fl4ProofsA64.P4.ConfSc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- **[S] `NoSwitch`** (removed by the scheduler line): the scheduler action is not `switchThread`, so the reschedule steps read no
refills. -/
def NoSwitch (σ : State Unit) : Prop := ∀ p, σ.schedulerAction ≠ .switchThread p

/-! ### Ready queues -/

/-- The ready queue of domain `d` at priority `p` mapped by `f`. -/
def rqMap (σ : State Unit) (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) : State Unit :=
  rqUpd σ d p (f (σ.readyQueues d p))

theorem rqUpd_eq (σ : State Unit) (d : Domain) (p : Priority) (q : ReadyQueue) :
    rqUpd σ d p q = { σ with readyQueues := fun d' p' => if d' = d ∧ p' = p then q else σ.readyQueues d' p' } := by
  have h : Function.update σ.readyQueues d (Function.update (σ.readyQueues d) p q) =
      fun d' p' => if d' = d ∧ p' = p then q else σ.readyQueues d' p' := by
    funext d' p'
    by_cases h1 : d' = d <;> by_cases h2 : p' = p <;> simp [Function.update_apply, h1, h2]
  unfold rqUpd
  rw [h]

/-- The same function on the queue of one domain keeps the equivalences: an observed domain has equal queues, an unobserved one
may differ. -/
theorem rqMap_equiv {aag : PASA L} {l : L} {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) :
    ReadsEquiv aag (rqMap s d p f) (rqMap t d p f) ∧ AffectsEquiv aag l (rqMap s d p f) (rqMap t d p f) := by
  unfold rqMap
  constructor
  · by_cases hd : aag.canReadDomain d
    · obtain ⟨l', hm, hr⟩ := hd
      have e : s.readyQueues d = t.readyQueues d := (hI.states l' hr).readyQueues d ⟨l', hm, rfl⟩
      rw [e]
      exact hI.rqUpd_same d p _
    · exact hI.rqUpd_unobs hd p p _ _
  · by_cases hd : aag.canAffectDomain l d
    · obtain ⟨hc, l', hm, hr⟩ := hd
      have e : s.readyQueues d = t.readyQueues d := (hA hc).readyQueues d ⟨l', hm, hr⟩
      rw [e]
      exact hA.rqUpd_same d p _
    · exact hA.rqUpd_unobs hd p p _ _

theorem tcbSchedAction_eq {σ : State Unit} {t : ObjRef} {x : Tcb} (act : ObjRef → List ObjRef → List ObjRef)
    (hk : σ.kheap t = some (.tcb x)) :
    tcbSchedAction (Z := Unit) act t σ = ({((), rqMap σ x.tcbDomain x.tcbPriority (act t))}, False) := by
  unfold tcbSchedAction
  rw [nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hk)]
  have g : getTcbQueue (Z := Unit) x.tcbDomain x.tcbPriority σ = ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) := by
    unfold getTcbQueue; rw [nd_gets_bind]; rfl
  rw [nd_bind_one g, nd_pure_bind']
  show setTcbQueue _ _ _ σ = _
  unfold rqMap
  rw [rqUpd_eq]
  rfl

/-! ### Release queue, reschedule -/

theorem np (σ : State Unit) : (NonDet.pure () : NonDet (State Unit) Unit) σ = ({((), σ)}, False) := rfl

theorem tcbReleaseRemove_eq (σ : State Unit) (t : ObjRef) :
    tcbReleaseRemove (Z := Unit) t σ = ({((), relDeq σ t (if σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t then true
      else σ.reprogramTimer))}, False) := by
  unfold tcbReleaseRemove
  rw [nd_gets_bind]
  unfold NonDet.when
  by_cases h : σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t
  · rw [if_pos h, if_pos h, nd_bind_one (show (NonDet.modify (fun s : State Unit => { s with reprogramTimer := true }) :
      NonDet (State Unit) Unit) σ = ({((), { σ with reprogramTimer := true })}, False) from rfl), nd_pure_bind']
    rfl
  · rw [if_neg h, if_neg h, nd_bind_one (np σ), nd_pure_bind']
    rfl

theorem rescheduleRequired_eq {σ : State Unit} (h : NoSwitch σ) :
    rescheduleRequired (Z := Unit) σ = ({((), schedUpd σ .chooseNewThread)}, False) := by
  unfold rescheduleRequired
  rw [nd_gets_bind]
  cases ha : σ.schedulerAction with
  | resumeCurThread => rfl
  | chooseNewThread => rfl
  | switchThread p => exact absurd ha (h p)

theorem testReschedule_eq {σ : State Unit} (h : NoSwitch σ) (f : ObjRef) :
    testReschedule (Z := Unit) f σ = ({((), if f = σ.curThread then schedUpd σ .chooseNewThread else σ)}, False) := by
  unfold testReschedule
  simp only [nd_gets_bind]
  cases ha : σ.schedulerAction with
  | switchThread p => exact absurd ha (h p)
  | resumeCurThread =>
    simp only [ha, nd_pure_bind']
    unfold NonDet.when
    by_cases hc : f = σ.curThread
    · simp only [hc, or_false, if_true]; exact rescheduleRequired_eq h
    · simp only [hc, or_false, if_false]; exact np σ
  | chooseNewThread =>
    simp only [ha, nd_pure_bind']
    unfold NonDet.when
    by_cases hc : f = σ.curThread
    · simp only [hc, or_false, if_true]; exact rescheduleRequired_eq h
    · simp only [hc, or_false, if_false]; exact np σ

end

end Fl4ProofsA64.P4

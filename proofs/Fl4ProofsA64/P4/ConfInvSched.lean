/-
P4 (DESIGN.md §9), confidentiality **C4, scheduler-step equations at `Z = DetExt`** (namespace `D`).

The closed-form outcomes of the ready-queue and reschedule steps that `ConfDonate` / `ConfSwitch` state at `State Unit`, restated at `State DetExt` for the
C4 invoke side (`ConfInvDomain`, `ConfInvSetDomain`): `rqMap` / `rqMap_equiv`, `tcbSchedAction_eq`, `rescheduleRequired_eq` (under **[S] `NoSwitch`**: the scheduler action is
not `switchThread`, so the reschedule reads no refill), `releaseQueue_mem_equiv`. The proofs are those of the `State Unit` versions (none of these steps touches the extension).
Merging with the C3 line: these generalise to `StateExt Z` in place; the `D` copies are then deleted.

No premise beyond [S] `NoSwitch`; no [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSc
import Fl4ProofsA64.P3.NtfnSpecA

namespace Fl4ProofsA64.P4.D

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Fl4ProofsA64.P4
open Classical

noncomputable section

variable {L : Type}

/-- **[S] `NoSwitch`** (removal line not yet set): the scheduler action is not `switchThread`, so the reschedule steps read no
refills. -/
def NoSwitch (σ : State DetExt) : Prop := ∀ p, σ.schedulerAction ≠ .switchThread p

/-! ### Ready queues -/

/-- The ready queue of domain `d` at priority `p` mapped by `f`. -/
def rqMap (σ : State DetExt) (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) : State DetExt :=
  rqUpd σ d p (f (σ.readyQueues d p))

theorem rqUpd_eq (σ : State DetExt) (d : Domain) (p : Priority) (q : ReadyQueue) :
    rqUpd σ d p q = { σ with readyQueues := fun d' p' => if d' = d ∧ p' = p then q else σ.readyQueues d' p' } := by
  have h : Function.update σ.readyQueues d (Function.update (σ.readyQueues d) p q) =
      fun d' p' => if d' = d ∧ p' = p then q else σ.readyQueues d' p' := by
    funext d' p'
    by_cases h1 : d' = d <;> by_cases h2 : p' = p <;> simp [Function.update_apply, h1, h2]
  unfold rqUpd
  rw [h]

/-- The same function on the queue of one domain keeps the equivalences: an observed domain has equal queues, an unobserved one
may differ. -/
theorem rqMap_equiv {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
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

theorem tcbSchedAction_eq {σ : State DetExt} {t : ObjRef} {x : Tcb} (act : ObjRef → List ObjRef → List ObjRef)
    (hk : σ.kheap t = some (.tcb x)) :
    tcbSchedAction (Z := DetExt) act t σ = ({((), rqMap σ x.tcbDomain x.tcbPriority (act t))}, False) := by
  unfold tcbSchedAction
  rw [nd_bind_one (threadGet_eq _ hk), nd_bind_one (threadGet_eq _ hk)]
  have g : getTcbQueue (Z := DetExt) x.tcbDomain x.tcbPriority σ = ({(σ.readyQueues x.tcbDomain x.tcbPriority, σ)}, False) := by
    unfold getTcbQueue; rw [nd_gets_bind]; rfl
  rw [nd_bind_one g, nd_pure_bind']
  show setTcbQueue _ _ _ σ = _
  unfold rqMap
  rw [rqUpd_eq]
  rfl

/-! ### Release queue, reschedule -/

theorem np (σ : State DetExt) : (NonDet.pure () : NonDet (State DetExt) Unit) σ = ({((), σ)}, False) := rfl

theorem tcbReleaseRemove_eq (σ : State DetExt) (t : ObjRef) :
    tcbReleaseRemove (Z := DetExt) t σ = ({((), relDeq σ t (if σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t then true
      else σ.reprogramTimer))}, False) := by
  unfold tcbReleaseRemove
  rw [nd_gets_bind]
  unfold NonDet.when
  by_cases h : σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t
  · rw [if_pos h, if_pos h, nd_bind_one (show (NonDet.modify (fun s : State DetExt => { s with reprogramTimer := true }) :
      NonDet (State DetExt) Unit) σ = ({((), { σ with reprogramTimer := true })}, False) from rfl), nd_pure_bind']
    rfl
  · rw [if_neg h, if_neg h, nd_bind_one (np σ), nd_pure_bind']
    rfl

theorem rescheduleRequired_eq {σ : State DetExt} (h : NoSwitch σ) :
    rescheduleRequired (Z := DetExt) σ = ({((), schedUpd σ .chooseNewThread)}, False) := by
  unfold rescheduleRequired
  rw [nd_gets_bind]
  cases ha : σ.schedulerAction with
  | resumeCurThread => rfl
  | chooseNewThread => rfl
  | switchThread p => exact absurd ha (h p)


/-- Membership of a readable thread in the release queue is the same in both runs. -/
theorem releaseQueue_mem_equiv {aag : PASA L} {s t : State DetExt} (hI : ReadsEquiv aag s t) {p : ObjRef} (hp : aag.canRead p) :
    p ∈ s.releaseQueue ↔ p ∈ t.releaseQueue := by
  have e := hI.releaseQueue
  have h : ∀ q : List ObjRef, p ∈ q ↔ p ∈ q.filter (fun x => decide (SubjectReads aag.policy aag.subject (aag.objAbs x))) := by
    intro q
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun m => ⟨m, hp⟩, fun m => m.1⟩
  rw [h s.releaseQueue, h t.releaseQueue, e]


end

end Fl4ProofsA64.P4.D

/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1: invisible writes of the scheduler and the scheduler relation**.
Writes to `readyQueues`, `schedulerAction` and `reprogramTimer` against `SchedEqX`/`AffectsEquivX`; `Silent`, `SilentAct` and
`SchedRelX`. Port of the A64 `ConfSched` and the relation half of `ConfSchedChk`. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfEquivRelX
import Fl4Proofs.P4.ConfSchedOpsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

omit [HasIoAbs L] in
/-- The three fields: `reprogramTimer` and the action are not part of `StatesEquivForX`; the queues must agree where observed. -/
theorem StatesEquivForX.sfields {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) {q q' : Domain → Priority → ReadyQueue} (hq : ∀ d, S d → q d = q' d)
    (a a' : SchedulerAction) (b b' : Bool) :
    StatesEquivForX P Q R S T { s with readyQueues := q, schedulerAction := a, reprogramTimer := b }
      { t with readyQueues := q', schedulerAction := a', reprogramTimer := b' } :=
  { kheap := h.kheap, machine := h.machine, cdt := h.cdt, cdtList := h.cdtList, isOriginal := h.isOriginal,
    irqStates := h.irqStates, irqNode := h.irqNode, x64Irq := h.x64Irq, irqMasks := h.irqMasks, ioPorts := h.ioPorts,
    readyQueues := hq, asids := h.asids, fpu := h.fpu, releaseQueue := h.releaseQueue }

/-- Both runs may write different actions and flags: `SchedEqX` does not compare them. -/
theorem SchedEqX.sfields {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) {q q' : Domain → Priority → ReadyQueue}
    (hq : ∀ dd, SubjectReads aag.policy aag.subject dd → ∀ d, (∃ l ∈ aag.domainAbs d, l = dd) → q d = q' d)
    (a a' : SchedulerAction) (b b' : Bool) :
    SchedEqX aag { s with readyQueues := q, schedulerAction := a, reprogramTimer := b }
      { t with readyQueues := q', schedulerAction := a', reprogramTimer := b' } := fun c x =>
  { h c x with states := fun dd hd => StatesEquivForX.sfields ((h c x).states dd hd) (hq dd hd) x x b b' }

theorem AffectsEquivX.sfields {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t)
    {q q' : Domain → Priority → ReadyQueue}
    (hq : aag.canAffectLabel l → ∀ d, (∃ l' ∈ aag.domainAbs d, SubjectReads aag.policy l l') → q d = q' d)
    (a a' : SchedulerAction) (b b' : Bool) :
    AffectsEquivX aag l { s with readyQueues := q, schedulerAction := a, reprogramTimer := b }
      { t with readyQueues := q', schedulerAction := a', reprogramTimer := b' } :=
  fun hc => StatesEquivForX.sfields (h hc) (hq hc) a a' b b'

theorem rq_obs {s t : State DetExt} {x : Domain} (h : s.readyQueues x = t.readyQueues x) (d : Domain) (p : Priority)
    (f : ReadyQueue → ReadyQueue) : (rqMap s d p f).readyQueues x = (rqMap t d p f).readyQueues x := by
  by_cases e : x = d
  · subst e; simp [rqMap, rqUpd, h]
  · simp [rqMap, rqUpd, Function.update_of_ne e, h]

theorem rq_other (s : State DetExt) {d x : Domain} (e : x ≠ d) (p : Priority) (f : ReadyQueue → ReadyQueue) :
    s.readyQueues x = (rqMap s d p f).readyQueues x := by
  simp [rqMap, rqUpd, Function.update_of_ne e]

/-- The same function on one queue in both runs, whether the domain is observed or not. -/
theorem rqMap_equiv {aag : PASX L} {l : L} {s t : State DetExt} (h : SchedEqX aag s t) (hA : AffectsEquivX aag l s t)
    (d : Domain) (p : Priority) (f : ReadyQueue → ReadyQueue) :
    SchedEqX aag (rqMap s d p f) (rqMap t d p f) ∧ AffectsEquivX aag l (rqMap s d p f) (rqMap t d p f) :=
  ⟨SchedEqX.sfields h (fun dd hd x hx => rq_obs (((h s.curThread s.schedulerAction).states dd hd).readyQueues x hx) d p f)
      s.schedulerAction t.schedulerAction s.reprogramTimer t.reprogramTimer,
    AffectsEquivX.sfields hA (fun hc x hx => rq_obs ((hA hc).readyQueues x hx) d p f)
      s.schedulerAction t.schedulerAction s.reprogramTimer t.reprogramTimer⟩

/-- A change of one ready queue of an unobserved domain is invisible to both equivalences. -/
theorem rqMap_silent {aag : PASX L} {l : L} {σ : State DetExt} {d : Domain} (hr : ¬ aag.canReadDomain d)
    (ha : ¬ aag.canAffectDomain l d) (p : Priority) (f : ReadyQueue → ReadyQueue) :
    SchedEqX aag σ (rqMap σ d p f) ∧ AffectsEquivX aag l σ (rqMap σ d p f) :=
  ⟨SchedEqX.sfields (SchedEqX.refl aag σ) (fun dd hd x ⟨l', hl', e⟩ =>
      rq_other σ (d := d) (x := x) (fun ex : x = d => hr ⟨l', by rw [← ex]; exact hl', by rw [e]; exact hd⟩) p f) σ.schedulerAction σ.schedulerAction σ.reprogramTimer σ.reprogramTimer,
    AffectsEquivX.sfields (AffectsEquivX.refl aag l σ) (fun hc x ⟨l', hl', hs⟩ =>
      rq_other σ (d := d) (x := x) (fun ex : x = d => ha ⟨hc, l', by rw [← ex]; exact hl', hs⟩) p f) σ.schedulerAction σ.schedulerAction σ.reprogramTimer σ.reprogramTimer⟩

/-- The scheduler action and the timer flag may change differently in the two runs. -/
theorem SchedEqX.actUpd {aag : PASX L} {s t : State DetExt} (h : SchedEqX aag s t) (a a' : SchedulerAction) (b b' : Bool) :
    SchedEqX aag { s with schedulerAction := a, reprogramTimer := b } { t with schedulerAction := a', reprogramTimer := b' } :=
  SchedEqX.sfields h (fun dd hd x hx => ((h s.curThread s.schedulerAction).states dd hd).readyQueues x hx) a a' b b'

theorem AffectsEquivX.actUpd {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (a a' : SchedulerAction)
    (b b' : Bool) :
    AffectsEquivX aag l { s with schedulerAction := a, reprogramTimer := b } { t with schedulerAction := a', reprogramTimer := b' } :=
  AffectsEquivX.sfields h (fun hc x hx => (h hc).readyQueues x hx) a a' b b'

/-- The subject cannot read `x`, and nor can `l` when the subject can affect `l`. -/
def SilentX (aag : PASX L) (l : L) (x : ObjRef) : Prop := ¬ aag.canRead x ∧ ¬ aag.canAffect l x

/-- The `switchThread` candidate, if any, is silent. -/
def SilentActX (aag : PASX L) (l : L) (σ : State DetExt) : Prop := ∀ p, σ.schedulerAction = .switchThread p → SilentX aag l p

/-- A silent thread's domain is silent: `domMap` (`hp`) and one label per domain. -/
theorem silent_domain {aag : PASX L} {l : L} {σ : State DetExt}
    (hp : ∀ p t, σ.kheap p = some (.tcb t) → aag.objAbs p ∈ aag.domainAbs t.tcbDomain) (hd : aag.DomainsDistinct)
    {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (hs : SilentX aag l p) :
    ¬ aag.canReadDomain x.tcbDomain ∧ ¬ aag.canAffectDomain l x.tcbDomain := by
  have hm := hp p x hk
  obtain ⟨l0, e⟩ := hd x.tcbDomain
  rw [e] at hm
  have hl : aag.objAbs p = l0 := hm
  constructor
  · rintro ⟨l', hl', hr⟩
    rw [e] at hl'
    exact hs.1 (by have : l' = l0 := hl'; rw [PAS.canRead, hl, ← this]; exact hr)
  · rintro ⟨hc, l', hl', hr⟩
    rw [e] at hl'
    exact hs.2 ⟨hc, by have : l' = l0 := hl'; rw [hl, ← this]; exact hr⟩

/-- What the scheduler steps keep: equal current thread, and equal actions or both candidates silent. -/
structure SchedRelX (aag : PASX L) (l : L) (s t : State DetExt) : Prop where
  eq : SchedEqX aag s t
  aff : AffectsEquivX aag l s t
  ct : s.curThread = t.curThread
  act : s.schedulerAction = t.schedulerAction ∨ (SilentActX aag l s ∧ SilentActX aag l t)

theorem SchedRelX.ofReads {aag : PASX L} {l : L} {s t : State DetExt} (h : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) :
    SchedRelX aag l s t := ⟨h.sched, hA, h.curThread, Or.inl h.schedulerAction⟩

theorem SchedRelX.reprog {aag : PASX L} {l : L} {s t : State DetExt} (h : SchedRelX aag l s t) (b b' : Bool) :
    SchedRelX aag l { s with reprogramTimer := b } { t with reprogramTimer := b' } :=
  ⟨h.eq.actUpd s.schedulerAction t.schedulerAction b b', h.aff.actUpd s.schedulerAction t.schedulerAction b b', h.ct, h.act⟩

end

end Fl4Proofs.P4
